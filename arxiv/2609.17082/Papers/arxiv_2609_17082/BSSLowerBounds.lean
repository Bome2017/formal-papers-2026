module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manon Blanc, Prateek Dwivedi, Magnus Rahbek
   Dalgaard Hansen, Nutan Limaye, Meena Mahajan, "Tight Lower Bounds for Algebraic Communication
   and Applications", arXiv:2609.17082, https://arxiv.org/abs/2609.17082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17082.BSSFramework
public import Papers.arxiv_2609_17082.Scanners

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BSS Communication Lower Bound Framework and Joint Non-Vacuity Witnesses (§8.3, Claim 8.8, Theorem
8.6)

This module proves **Claim 8.8** (`claim_transcript_origin`), **Theorem 8.6** (`framework_real_bss`,
`framework_real_bss_threshold`, `framework_real_bss_strictThreshold`), and unconditional
intended-domain joint non-vacuity witnesses for `arXiv:2609.17082` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_17082

open scoped BigOperators Matrix Topology ENNReal
open Set Filter Polynomial MvPolynomial

/-- Total degree of a product of nonzero multivariate polynomials over a field is additive. -/
private theorem totalDegree_mul_of_field {σ F : Type*} [Field F]
    {p q : MvPolynomial σ F} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  classical
  refine le_antisymm (MvPolynomial.totalDegree_mul p q) ?_
  -- Homogenize via univariate scaling `X_i ↦ T * X_i` over `MvPolynomial σ F`:
  let scale : MvPolynomial σ F →+* Polynomial (MvPolynomial σ F) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun i ↦ Polynomial.C (MvPolynomial.X i) * Polynomial.X)
  have hcoeff_scale (R_p : MvPolynomial σ F) (d : ℕ) :
      (scale R_p).coeff d =
        ∑ m ∈ R_p.support with (m.sum fun _ k ↦ k) = d, MvPolynomial.monomial m (R_p.coeff m) := by
    conv_lhs => rw [R_p.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm :
        scale (MvPolynomial.monomial m (R_p.coeff m)) =
        Polynomial.C (MvPolynomial.monomial m (R_p.coeff m)) *
          Polynomial.X ^ (m.sum fun _ k ↦ k) := by
      dsimp only [scale]
      rw [MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply]
      have hprod :
          (m.prod fun i k ↦
            (Polynomial.C (MvPolynomial.X i : MvPolynomial σ F) * Polynomial.X) ^ k) =
            Polynomial.C (m.prod fun i k ↦ (MvPolynomial.X i : MvPolynomial σ F) ^ k) *
              Polynomial.X ^ (m.sum fun _ k ↦ k) := by
        simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, map_prod,
          map_pow, Finset.prod_pow_eq_pow_sum]
      have hmon : (m.prod fun i k ↦ (MvPolynomial.X i : MvPolynomial σ F) ^ k) =
          MvPolynomial.monomial m 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      rw [hprod, ← mul_assoc, ← Polynomial.C_mul, hmon, MvPolynomial.C_mul_monomial, mul_one]
    rw [hm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : (m.sum fun _ k ↦ k) = d
    · simp [h]
    · simp [h, Ne.symm h]
  have htop_ne (R_p : MvPolynomial σ F) (hR : R_p ≠ 0) :
      (scale R_p).coeff R_p.totalDegree ≠ 0 := by
    obtain ⟨m₀, hm₀_mem, hm₀_deg⟩ :
        ∃ m₀ ∈ R_p.support, (m₀.sum fun _ k ↦ k) = R_p.totalDegree := by
      rw [MvPolynomial.totalDegree]
      by_cases hsup0 : R_p.support.sup (fun s ↦ s.sum fun _ e ↦ e) = 0
      · obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hR
        rw [hsup0]
        exact ⟨m₀, hm₀, Nat.eq_zero_of_le_zero
          ((Finset.le_sup (f := fun s ↦ s.sum fun _ e ↦ e) hm₀).trans_eq hsup0)⟩
      · obtain ⟨m₀, hm₀, hmax⟩ :=
          Finset.exists_mem_eq_sup R_p.support (MvPolynomial.support_nonempty.mpr hR)
            (fun s ↦ s.sum fun _ e ↦ e)
        exact ⟨m₀, hm₀, hmax.symm⟩
    intro h0
    have hc := congrArg (fun Q ↦ Q.coeff m₀) h0
    rw [hcoeff_scale, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
    rw [Finset.sum_eq_single m₀] at hc
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hc
      exact (MvPolynomial.mem_support_iff.mp hm₀_mem) hc
    · intro m _ hne
      simp [MvPolynomial.coeff_monomial, hne]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hm₀_mem, hm₀_deg⟩) hnot
  have hdeg_ge (R_p : MvPolynomial σ F) (hR : R_p ≠ 0) :
      R_p.totalDegree ≤ (scale R_p).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (htop_ne R_p hR)
  have hdeg_le (R_p : MvPolynomial σ F) :
      (scale R_p).natDegree ≤ R_p.totalDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
    rw [hcoeff_scale]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    obtain ⟨hm_supp, hm_sum⟩ := Finset.mem_filter.mp hm
    have hle : (m.sum fun _ k ↦ k) ≤ R_p.totalDegree := MvPolynomial.le_totalDegree hm_supp
    omega
  have hdeg_eq (R_p : MvPolynomial σ F) (hR : R_p ≠ 0) :
      (scale R_p).natDegree = R_p.totalDegree :=
    le_antisymm (hdeg_le R_p) (hdeg_ge R_p hR)
  have hsp : scale p ≠ 0 := fun h0 ↦ htop_ne p hp (by rw [h0]; simp)
  have hsq : scale q ≠ 0 := fun h0 ↦ htop_ne q hq (by rw [h0]; simp)
  have hmul : scale (p * q) = scale p * scale q := map_mul scale p q
  have hmul_ne : scale (p * q) ≠ 0 := by rw [hmul]; exact mul_ne_zero hsp hsq
  have hpq_ne : p * q ≠ 0 := mul_ne_zero hp hq
  rw [← hdeg_eq (p * q) hpq_ne, hmul, Polynomial.natDegree_mul hsp hsq,
    hdeg_eq p hp, hdeg_eq q hq]

/-- **Claim 8.8 (`claim:transcript-origin`, `main.tex:2531-2540`)**: if $F \in \mathbb{R}[X, Y]$
satisfies $F \nmid R_F$, then $F$ divides neither any nonzero $A(X) \in \mathbb{R}[X]$ nor any
nonzero $B(Y) \in \mathbb{R}[Y]$; consequently, any trace branch numerator divisible by $F$ must
come from a referee transcript test. -/
theorem claim_transcript_origin {n : ℕ} {F : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hRF : ¬ (F ∣ borderedHessianDet F)) :
    (∀ A : MvPolynomial (Fin n) ℝ, A ≠ 0 → ¬ (F ∣ MvPolynomial.rename Sum.inl A)) ∧
    (∀ B : MvPolynomial (Fin n) ℝ, B ≠ 0 → ¬ (F ∣ MvPolynomial.rename Sum.inr B)) := by
  -- Helper 1: if `F ∣ rename Sum.inl A` (`A ≠ 0`), then `F` lies in the image of `rename Sum.inl`.
  have hinl_mem (A : MvPolynomial (Fin n) ℝ) (hA : A ≠ 0)
      (hdvd : F ∣ MvPolynomial.rename Sum.inl A) :
      ∃ P₀ : MvPolynomial (Fin n) ℝ, F = MvPolynomial.rename Sum.inl P₀ := by
    rcases hdvd with ⟨Q, hFQ⟩
    let toYX : MvPolynomial (Fin n ⊕ Fin n) ℝ →+*
        MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
        (Sum.elim (fun i ↦ MvPolynomial.C (MvPolynomial.X i)) MvPolynomial.X)
    let fromYX : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ) →+*
        MvPolynomial (Fin n ⊕ Fin n) ℝ :=
      MvPolynomial.eval₂Hom (MvPolynomial.rename Sum.inl).toRingHom
        (fun j ↦ MvPolynomial.X (Sum.inr j))
    have hleft (R_p : MvPolynomial (Fin n ⊕ Fin n) ℝ) : fromYX (toYX R_p) = R_p := by
      induction R_p using MvPolynomial.induction_on with
      | C c => simp [toYX, fromYX]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a w ha =>
        rw [map_mul, map_mul, ha]
        rcases w with i | j <;> simp [toYX, fromYX]
    have hto_inl (P : MvPolynomial (Fin n) ℝ) : toYX (MvPolynomial.rename Sum.inl P) =
        MvPolynomial.C P := by
      induction P using MvPolynomial.induction_on with
      | C c => simp [toYX]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha => simp [toYX, map_mul, ha]
    by_cases hdeg0 : (toYX F).totalDegree = 0
    · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
      refine ⟨(toYX F).coeff 0, ?_⟩
      calc F = fromYX (toYX F) := (hleft F).symm
        _ = fromYX (MvPolynomial.C ((toYX F).coeff 0)) := by rw [← hdeg0]
        _ = MvPolynomial.rename Sum.inl ((toYX F).coeff 0) := by simp [fromYX]
    · exfalso
      -- Choose `m₁ ∈ (toYX F).support` with `m₁ ≠ 0`!
      obtain ⟨m₁, hm₁_supp, hm₁_ne0⟩ :
          ∃ m₁ ∈ (toYX F).support, m₁ ≠ 0 := by
        by_contra hall0
        push Not at hall0
        apply hdeg0
        rw [MvPolynomial.totalDegree]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ by rw [hall0 m hm]; simp)
      have hc₁_ne : (toYX F).coeff m₁ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₁_supp
      have hprod_X_ne : A * (toYX F).coeff m₁ ≠ 0 := mul_ne_zero hA hc₁_ne
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin n → ℝ, MvPolynomial.eval x₀ (A * (toYX F).coeff m₁) ≠ 0 := by
        by_contra hall_ev
        push Not at hall_ev
        exact hprod_X_ne (MvPolynomial.funext fun x ↦ by simpa using hall_ev x)
      rw [map_mul] at hx₀
      let evX : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ) →+* MvPolynomial (Fin n) ℝ :=
        MvPolynomial.map (MvPolynomial.eval x₀)
      have heq_YX := congrArg (fun R_p ↦ evX (toYX R_p)) hFQ
      rw [hto_inl A, map_mul, map_mul] at heq_YX
      have hlhs : evX (MvPolynomial.C A) = MvPolynomial.C (MvPolynomial.eval x₀ A) := by
        simp [evX]
      rw [hlhs] at heq_YX
      have hlhs_ne : (MvPolynomial.C (MvPolynomial.eval x₀ A) : MvPolynomial (Fin n) ℝ) ≠ 0 := by
        simp [left_ne_zero_of_mul hx₀]
      have hF_ev_ne : evX (toYX F) ≠ 0 := fun h0 ↦ hlhs_ne (by rw [heq_YX, h0, zero_mul])
      have hQ_ev_ne : evX (toYX Q) ≠ 0 := fun h0 ↦ hlhs_ne (by rw [heq_YX, h0, mul_zero])
      have hm₁_ev : (evX (toYX F)).coeff m₁ ≠ 0 := by
        simpa [evX, MvPolynomial.coeff_map] using right_ne_zero_of_mul hx₀
      have hdeg_F_pos : 1 ≤ (evX (toYX F)).totalDegree := by
        have hpos_m₁ : 1 ≤ (m₁.sum fun _ k ↦ k) := by
          obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm₁_ne0
          have hj_pos : 1 ≤ m₁ j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
          exact hj_pos.trans (Finset.single_le_sum (f := fun i ↦ m₁ i) (fun _ _ ↦ Nat.zero_le _) hj)
        exact hpos_m₁.trans (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hm₁_ev))
      have hdeg_eq := congrArg MvPolynomial.totalDegree heq_YX
      rw [MvPolynomial.totalDegree_C, totalDegree_mul_of_field hF_ev_ne hQ_ev_ne] at hdeg_eq
      omega
  have hinr_mem (B : MvPolynomial (Fin n) ℝ) (hB : B ≠ 0)
      (hdvd : F ∣ MvPolynomial.rename Sum.inr B) :
      ∃ Q₀ : MvPolynomial (Fin n) ℝ, F = MvPolynomial.rename Sum.inr Q₀ := by
    let swapEq := MvPolynomial.renameEquiv ℝ (Equiv.sumComm (Fin n) (Fin n))
    -- Symmetric `toXY` argument on `swapEq F ∣ rename Sum.inl B`:
    rcases hdvd with ⟨Q, hFQ⟩
    have hswap_dvd : swapEq F ∣ MvPolynomial.rename Sum.inl B := by
      refine ⟨swapEq Q, ?_⟩
      have := congrArg swapEq hFQ
      rw [map_mul] at this
      have hren_swap : swapEq (MvPolynomial.rename Sum.inr B) = MvPolynomial.rename Sum.inl B := by
        simp [swapEq, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]; rfl
      rwa [hren_swap] at this
    -- Reuse the exact `toYX` degree argument for `swapEq F`:
    rcases hswap_dvd with ⟨Q', hFQ'⟩
    let toYX : MvPolynomial (Fin n ⊕ Fin n) ℝ →+*
        MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
        (Sum.elim (fun i ↦ MvPolynomial.C (MvPolynomial.X i)) MvPolynomial.X)
    let fromYX : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ) →+*
        MvPolynomial (Fin n ⊕ Fin n) ℝ :=
      MvPolynomial.eval₂Hom (MvPolynomial.rename Sum.inl).toRingHom
        (fun j ↦ MvPolynomial.X (Sum.inr j))
    have hleft (R_p : MvPolynomial (Fin n ⊕ Fin n) ℝ) : fromYX (toYX R_p) = R_p := by
      induction R_p using MvPolynomial.induction_on with
      | C c => simp [toYX, fromYX]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a w ha =>
        rw [map_mul, map_mul, ha]
        rcases w with i | j <;> simp [toYX, fromYX]
    have hto_inl (P : MvPolynomial (Fin n) ℝ) : toYX (MvPolynomial.rename Sum.inl P) =
        MvPolynomial.C P := by
      induction P using MvPolynomial.induction_on with
      | C c => simp [toYX]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a i ha => simp [toYX, map_mul, ha]
    by_cases hdeg0 : (toYX (swapEq F)).totalDegree = 0
    · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
      refine ⟨(toYX (swapEq F)).coeff 0, ?_⟩
      have hsw_eq : swapEq F = MvPolynomial.rename Sum.inl ((toYX (swapEq F)).coeff 0) := by
        calc swapEq F = fromYX (toYX (swapEq F)) := (hleft _).symm
          _ = fromYX (MvPolynomial.C ((toYX (swapEq F)).coeff 0)) := by rw [← hdeg0]
          _ = MvPolynomial.rename Sum.inl ((toYX (swapEq F)).coeff 0) := by simp [fromYX]
      have hF_eq := congrArg swapEq.symm hsw_eq
      rw [swapEq.symm_apply_apply] at hF_eq
      refine hF_eq.trans ?_
      simp only [swapEq, MvPolynomial.renameEquiv_symm, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_rename]
      rfl
    · exfalso
      obtain ⟨m₁, hm₁_supp, hm₁_ne0⟩ : ∃ m₁ ∈ (toYX (swapEq F)).support, m₁ ≠ 0 := by
        by_contra hall0; push Not at hall0; apply hdeg0
        rw [MvPolynomial.totalDegree]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ by rw [hall0 m hm]; simp)
      have hc₁_ne : (toYX (swapEq F)).coeff m₁ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₁_supp
      obtain ⟨x₀, hx₀⟩ :
          ∃ x₀ : Fin n → ℝ, MvPolynomial.eval x₀ (B * (toYX (swapEq F)).coeff m₁) ≠ 0 := by
        by_contra hall_ev; push Not at hall_ev
        exact mul_ne_zero hB hc₁_ne (MvPolynomial.funext fun x ↦ by simpa using hall_ev x)
      rw [map_mul] at hx₀
      let evX : MvPolynomial (Fin n) (MvPolynomial (Fin n) ℝ) →+* MvPolynomial (Fin n) ℝ :=
        MvPolynomial.map (MvPolynomial.eval x₀)
      have heq_YX := congrArg (fun R_p ↦ evX (toYX R_p)) hFQ'
      rw [hto_inl B, map_mul, map_mul] at heq_YX
      have hlhs : evX (MvPolynomial.C B) = MvPolynomial.C (MvPolynomial.eval x₀ B) := by
        simp [evX]
      rw [hlhs] at heq_YX
      have hlhs_ne : (MvPolynomial.C (MvPolynomial.eval x₀ B) : MvPolynomial (Fin n) ℝ) ≠ 0 := by
        simp [left_ne_zero_of_mul hx₀]
      have hF_ev_ne : evX (toYX (swapEq F)) ≠ 0 := fun h0 ↦ hlhs_ne (by rw [heq_YX, h0, zero_mul])
      have hQ_ev_ne : evX (toYX Q') ≠ 0 := fun h0 ↦ hlhs_ne (by rw [heq_YX, h0, mul_zero])
      have hm₁_ev : (evX (toYX (swapEq F))).coeff m₁ ≠ 0 := by
        simpa [evX, MvPolynomial.coeff_map] using right_ne_zero_of_mul hx₀
      have hdeg_F_pos : 1 ≤ (evX (toYX (swapEq F))).totalDegree := by
        have hpos_m₁ : 1 ≤ (m₁.sum fun _ k ↦ k) := by
          obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm₁_ne0
          have hj_pos : 1 ≤ m₁ j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
          exact hj_pos.trans
            (Finset.single_le_sum (f := fun i ↦ m₁ i) (fun _ _ ↦ Nat.zero_le _) hj)
        exact hpos_m₁.trans (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hm₁_ev))
      have hdeg_eq := congrArg MvPolynomial.totalDegree heq_YX
      rw [MvPolynomial.totalDegree_C, totalDegree_mul_of_field hF_ev_ne hQ_ev_ne] at hdeg_eq
      omega
  refine ⟨fun A hA hdvd ↦ ?_, fun B hB hdvd ↦ ?_⟩
  · obtain ⟨P₀, hFP⟩ := hinl_mem A hA hdvd
    apply hRF
    have hgradY0 (j : Fin n) : gradY F j = 0 := by rw [hFP, gradY_rename_inl]
    have hdet0 : borderedHessianDet F = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero (Sum.inr ()) fun c ↦ by
        rcases c with j | u
        · simp [hgradY0 j]
        · cases u; simp
    rw [hdet0]; exact dvd_zero F
  · obtain ⟨Q₀, hFQ⟩ := hinr_mem B hB hdvd
    apply hRF
    have hgradX0 (i : Fin n) : gradX F i = 0 := by rw [hFQ, gradX_rename_inr]
    have hdet0 : borderedHessianDet F = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero (Sum.inr ()) fun r ↦ by
        rcases r with i | u
        · simp [hgradX0 i]
        · cases u; simp
    rw [hdet0]; exact dvd_zero F

/-- Finite-union semialgebraic dimension helper for BSS trace zero sets. -/
private theorem semialgebraicDimXY_biUnion_list_zeroSetXY_le {α : Type*} (L : List α) {n : ℕ}
    (F : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (P_fam : α → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (active : α → Prop) (d : WithBot ℕ∞)
    (hle : ∀ a ∈ L, active a → semialgebraicDimXY (zeroSetXY F ∩ zeroSetXY (P_fam a)) ≤ d) :
    semialgebraicDimXY (⋃ (a ∈ L) (_ : active a), (zeroSetXY F ∩ zeroSetXY (P_fam a))) ≤ d := by
  classical
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have hunion :
        (⋃ (a ∈ hd :: tl) (_ : active a), (zeroSetXY F ∩ zeroSetXY (P_fam a))) =
          (⋃ (_ : active hd), (zeroSetXY F ∩ zeroSetXY (P_fam hd))) ∪
            (⋃ (a ∈ tl) (_ : active a), (zeroSetXY F ∩ zeroSetXY (P_fam a))) := by
      ext x; simp
    rw [hunion]
    by_cases hact : active hd
    · have hhead :
          (⋃ (_ : active hd), (zeroSetXY F ∩ zeroSetXY (P_fam hd))) =
            zeroSetXY F ∩ zeroSetXY (P_fam hd) := by
        simp [hact]
      rw [hhead, semialgebraicDimXY_union (isSemialgebraicXY_zeroSetXY_inter F (P_fam hd))]
      exact max_le (hle hd List.mem_cons_self hact)
        (ih fun a ha ↦ hle a (List.mem_cons_of_mem _ ha))
    · have hhead : (⋃ (_ : active hd), (zeroSetXY F ∩ zeroSetXY (P_fam hd))) = ∅ := by
        simp [hact]
      rw [hhead, empty_union]
      exact ih fun a ha ↦ hle a (List.mem_cons_of_mem _ ha)

/-- **Theorem 8.6 (`thm:framework-R-BSS`, `main.tex:2451-2459`)**: let $S \subseteq \mathbb{R}^n
\times \mathbb{R}^n$ and let $F \in \mathbb{R}[X, Y]$ be irreducible over $\mathbb{R}$ with
$\dim(\partial S \cap V(F)) = 2n - 1$ and $F \nmid R_F$. Then
$\mathrm{BSS\text{-}PCC}_{\mathbb{R}}(S) \ge 2n$. -/
theorem framework_real_bss {n : ℕ} {S : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    {F : MvPolynomial (Fin n ⊕ Fin n) ℝ} (hF : Irreducible F)
    (hdim : semialgebraicDimXY (euclideanBoundaryXY S ∩ zeroSetXY F) =
      ((2 * n - 1 : ℕ) : WithBot ℕ∞))
    (hRF : ¬ (F ∣ borderedHessianDet F)) :
    (2 * n : ℕ∞) ≤ bssPccReal S := by
  classical
  have hn : 1 ≤ n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    let e := MvPolynomial.isEmptyRingEquiv ℝ (Fin 0 ⊕ Fin 0)
    have hu : IsUnit (e F) :=
      IsUnit.mk0 (e F) (fun hz ↦ hF.ne_zero (e.injective (hz.trans (map_zero e).symm)))
    exact hF.not_isUnit (by simpa using hu.map e.symm.toRingHom)
  refine le_iInf₂ fun P hP ↦ ?_
  -- Step 1: Some realizable trace `(i₀, τ₀)` has `F ∣ traceNumProd (P.protocols i₀) τ₀`!
  have hex_trace :
      ∃ (i₀ : Fin P.numProtocols) (τ₀ : BSSOuterTrace (P.protocols i₀).tree),
        τ₀ ∈ BSSDetProtocol.RealizableTrace (P.protocols i₀) ∧
        F ∣ BSSDetProtocol.traceNumProd (P.protocols i₀) τ₀ := by
    by_contra hall_ndvd
    push Not at hall_ndvd
    let allPairs : List (Σ i : Fin P.numProtocols, BSSOuterTrace (P.protocols i).tree) :=
      (List.finRange P.numProtocols).flatMap fun i ↦
        (BSSOuterTrace.all (P.protocols i).tree).map fun τ ↦ ⟨i, τ⟩
    have hmem_allPairs (i : Fin P.numProtocols) (τ : BSSOuterTrace (P.protocols i).tree) :
        (⟨i, τ⟩ : Σ j, BSSOuterTrace (P.protocols j).tree) ∈ allPairs := by
      simp only [allPairs, List.mem_flatMap, List.mem_map]
      exact ⟨i, List.mem_finRange i, τ, BSSOuterTrace.mem_all τ, rfl⟩
    have hcont := claim_subset_bss_case hP
    have hsub :
        euclideanBoundaryXY S ∩ zeroSetXY F ⊆
          ⋃ (pair ∈ allPairs) (_ : pair.2 ∈ BSSDetProtocol.RealizableTrace (P.protocols pair.1)),
            (zeroSetXY F ∩ zeroSetXY (BSSDetProtocol.traceNumProd (P.protocols pair.1) pair.2))
              := by
      intro u ⟨huB, huF⟩
      obtain ⟨i, hi_u⟩ := mem_iUnion.mp (hcont huB)
      obtain ⟨τ, hτ_real, huZ⟩ := mem_iUnion₂.mp hi_u
      exact mem_iUnion₂.mpr ⟨⟨i, τ⟩, hmem_allPairs i τ, mem_iUnion.mpr ⟨hτ_real, huF, huZ⟩⟩
    have hdim_le :
        semialgebraicDimXY (euclideanBoundaryXY S ∩ zeroSetXY F) ≤
          ((2 * n - 2 : ℕ) : WithBot ℕ∞) := by
      refine (semialgebraicDimXY_mono hsub).trans ?_
      exact semialgebraicDimXY_biUnion_list_zeroSetXY_le allPairs F
        (fun pair ↦ BSSDetProtocol.traceNumProd (P.protocols pair.1) pair.2)
        (fun pair ↦ pair.2 ∈ BSSDetProtocol.RealizableTrace (P.protocols pair.1)) _
        (fun pair _ hreal ↦
          semialgebraicDimXY_zeroSetXY_inter_le hn hF (hall_ndvd pair.1 pair.2 hreal))
    rw [hdim] at hdim_le
    change ((2 * n - 1 : ℕ) : WithBot ℕ∞) ≤ ((2 * n - 2 : ℕ) : WithBot ℕ∞) at hdim_le
    rw [Nat.cast_le] at hdim_le
    omega
  obtain ⟨i₀, τ₀, ⟨u₀, rfl⟩, hdvd_prod⟩ := hex_trace
  let C₀ := P.protocols i₀
  have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
  have hdvd_list :
      ∀ L : List (MvPolynomial (Fin n ⊕ Fin n) ℝ),
        F ∣ L.prod → ∃ g ∈ L, F ∣ g := by
    intro L
    induction L with
    | nil => intro hdvd; exact absurd (isUnit_of_dvd_one (by simpa using hdvd)) hF.not_isUnit
    | cons hd tl ih =>
      intro hdvd
      rw [List.prod_cons] at hdvd
      rcases hF_prime.dvd_or_dvd hdvd with h1 | h2
      · exact ⟨hd, List.mem_cons_self, h1⟩
      · obtain ⟨g, hgL, hfg⟩ := ih h2
        exact ⟨g, List.mem_cons_of_mem hd hgL, hfg⟩
  obtain ⟨N_red, hN_mem, hF_dvd_Nred⟩ := hdvd_list _ hdvd_prod
  obtain ⟨⟨p₀, hp₀_mem, hp₀_red⟩, hNred_ne⟩ :=
    (C₀.mem_traceNumList_iff (C₀.traceOf u₀)).mp hN_mem
  -- Extract `symExec_traceOf_spec` at `u₀`!
  obtain ⟨hp_den, _, _, horigin⟩ :=
    BSSProtocolTree.symExec_traceOf_spec C₀.tree (BSSRatPrefix.empty n) Fin.elim0 u₀
      (C₀.safe u₀) (fun k ↦ Fin.elim0 k)
  have hp₀_den_u : evalXY p₀.2 u₀ ≠ 0 := hp_den p₀ hp₀_mem
  have hp₀_den_ne : p₀.2 ≠ 0 := fun h0 ↦ hp₀_den_u (by rw [h0, evalXY_zero])
  obtain ⟨hg_ne, hDred_ne, hp₀_num_eq, hp₀_den_eq, hcop⟩ :=
    reduceBipartiteFrac_spec p₀.1 hp₀_den_ne
  let red := reduceBipartiteFrac p₀.1 p₀.2
  have hred1_eq : red.2.1 = N_red := hp₀_red
  let D_red := red.2.2
  have hF_dvd_raw : F ∣ p₀.1 := by
    rw [hp₀_num_eq]
    exact dvd_mul_of_dvd_right (hred1_eq ▸ hF_dvd_Nred) red.1
  have hp₀_num_ne : p₀.1 ≠ 0 := by
    rw [hp₀_num_eq, hred1_eq]
    exact mul_ne_zero hg_ne hNred_ne
  have hF_ndvd_Dred : ¬ (F ∣ D_red) :=
    fun hFD ↦ hcop F hF ⟨hred1_eq ▸ hF_dvd_Nred, hFD⟩
  -- Step 2: Claim 8.8 rules out Alice and Bob message branches, leaving a referee transcript test!
  obtain ⟨hnoA, hnoB⟩ := claim_transcript_origin hRF
  rcases horigin p₀ hp₀_mem with ⟨A, hA_eq⟩ | ⟨B, hB_eq⟩ | ⟨r₁, r₂, hr_cost, ⟨rep⟩⟩
  · have hA_ne : A ≠ 0 := fun h0 ↦ hp₀_num_ne (by rw [hA_eq, h0, map_zero])
    exact absurd (hA_eq ▸ hF_dvd_raw) (hnoA A hA_ne)
  · have hB_ne : B ≠ 0 := fun h0 ↦ hp₀_num_ne (by rw [hB_eq, h0, map_zero])
    exact absurd (hB_eq ▸ hF_dvd_raw) (hnoB B hB_ne)
  · -- Step 3: Apply `ratCommComplexity_div_ge_two_mul_n` to `Q = N_red / D_red = p₀.1 / p₀.2`!
    let R_XY := MvPolynomial (Fin n ⊕ Fin n) ℝ
    let K := FractionRing R_XY
    have hgK_ne : algebraMap R_XY K red.1 ≠ 0 :=
      fun h0 ↦ hg_ne (IsFractionRing.injective R_XY K (h0.trans (map_zero _).symm))
    have hfrac_eq :
        algebraMap R_XY K p₀.1 / algebraMap R_XY K p₀.2 =
          algebraMap R_XY K N_red / algebraMap R_XY K D_red := by
      have h1 : algebraMap R_XY K p₀.1 = algebraMap R_XY K red.1 * algebraMap R_XY K N_red := by
        rw [← map_mul, ← hred1_eq]
        exact congrArg (algebraMap R_XY K) hp₀_num_eq
      have h2 : algebraMap R_XY K p₀.2 = algebraMap R_XY K red.1 * algebraMap R_XY K D_red := by
        rw [← map_mul]
        exact congrArg (algebraMap R_XY K) hp₀_den_eq
      rw [h1, h2, mul_div_mul_left _ _ hgK_ne]
    have hrat_le :
        ratCommComplexity (algebraMap R_XY K N_red / algebraMap R_XY K D_red) ≤ r₁ + r₂ := by
      rw [← hfrac_eq]
      exact ratCommComplexity_le_of_repr rep
    have hrat_lb :
        2 * n ≤ ratCommComplexity (algebraMap R_XY K N_red / algebraMap R_XY K D_red) :=
      ratCommComplexity_div_ge_two_mul_n hF hRF hNred_ne hDred_ne hF_dvd_Nred hF_ndvd_Dred
    have hC₀_le : C₀.cost ≤ P.cost :=
      Finset.le_sup (f := fun i : Fin P.numProtocols ↦ (P.protocols i).cost) (Finset.mem_univ i₀)
    have htot : 2 * n ≤ P.cost := by
      rw [zero_add] at hr_cost
      exact (hrat_lb.trans hrat_le).trans (hr_cost.trans hC₀_le)
    exact_mod_cast htot

/-- Threshold specialization of **Theorem 8.6** (`main.tex:2451-2459`): if $F \in \mathbb{R}[X, Y]$
is irreducible and $F(u) = 0$, $R_F(u) \neq 0$ at some $u \in \mathbb{R}^n \times \mathbb{R}^n$,
then $\mathrm{BSS\text{-}PCC}_{\mathbb{R}}(S(F)) \ge 2n$. -/
theorem framework_real_bss_threshold {n : ℕ} {F : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hF : Irreducible F) {u : (Fin n → ℝ) × (Fin n → ℝ)}
    (huF : evalXY F u = 0) (huRF : evalXY (borderedHessianDet F) u ≠ 0) :
    (2 * n : ℕ∞) ≤ bssPccReal (thresholdSetXY F) := by
  have hRF_ndvd : ¬ (F ∣ borderedHessianDet F) := by
    rintro ⟨q, hq⟩; apply huRF; rw [hq, evalXY_mul, huF, zero_mul]
  obtain ⟨k₀, hk₀⟩ := exists_pderiv_ne_zero_of_borderedHessianDet_ne_zero huRF
  have hdim := (semialgebraicDimXY_boundary_threshold_eq hF.ne_zero huF hk₀).1
  exact framework_real_bss hF hdim hRF_ndvd

/-- Strict-threshold specialization of **Theorem 8.6** (`main.tex:2451-2459`). -/
theorem framework_real_bss_strictThreshold {n : ℕ} {F : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hF : Irreducible F) {u : (Fin n → ℝ) × (Fin n → ℝ)}
    (huF : evalXY F u = 0) (huRF : evalXY (borderedHessianDet F) u ≠ 0) :
    (2 * n : ℕ∞) ≤ bssPccReal (strictThresholdSetXY F) := by
  have hRF_ndvd : ¬ (F ∣ borderedHessianDet F) := by
    rintro ⟨q, hq⟩; apply huRF; rw [hq, evalXY_mul, huF, zero_mul]
  obtain ⟨k₀, hk₀⟩ := exists_pderiv_ne_zero_of_borderedHessianDet_ne_zero huRF
  have hdim := (semialgebraicDimXY_boundary_threshold_eq hF.ne_zero huF hk₀).2
  exact framework_real_bss hF hdim hRF_ndvd

/-! ### Joint Non-Vacuity Witnesses (`docs/CHECKLIST.md`) -/

/-- Unconditional $n = 3$ non-vacuity witness for **Theorems 5.1, 1.4, and 8.6** (`framework_real`,
`framework_real_threshold`, `framework_real_bss`, `framework_real_bss_threshold`) on
$\mathsf{EQ}_{3, 1}(X, Y) = \sum_{i=1}^3 (X_i - Y_i)^2 - 1$: verifies irreducibility over
$\mathbb{R}$, non-triviality ($6$ variables), and both
$\mathrm{PCC}_{\mathbb{R}}(S(\mathsf{EQ}_{3,1})) = 6$
and $\mathrm{BSS\text{-}PCC}_{\mathbb{R}}(S(\mathsf{EQ}_{3,1})) \ge 6$. -/
theorem nonvacuity_real_and_bss_epsEqPoly_dim3 :
    Irreducible (epsEqPoly ℝ 3 1) ∧
    pccReal (thresholdSetXY (epsEqPoly ℝ 3 1)) = 6 ∧
    (6 : ℕ∞) ≤ bssPccReal (thresholdSetXY (epsEqPoly ℝ 3 1)) := by
  have hirr := irreducible_epsEqPoly_real (n := 3) (by decide) one_ne_zero
  have hpcc := (pccReal_dccReal_epsEqPoly (n := 3) (by decide) zero_lt_one).1
  let u₀ : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (fun i ↦ if i = 0 then Real.sqrt 1 else 0, fun _ ↦ 0)
  have hu₀_zero : evalXY (epsEqPoly ℝ 3 1) u₀ = 0 := by
    simp [u₀]
  have hu₀_RF : evalXY (borderedHessianDet (epsEqPoly ℝ 3 1)) u₀ ≠ 0 :=
    evalXY_borderedHessianDet_epsEqPoly_ne_zero 2 zero_lt_one
  have h23 : (2 * ((3 : ℕ) : ℕ∞)) = 6 := by exact_mod_cast (by decide : 2 * 3 = 6)
  have hbss := framework_real_bss_threshold hirr hu₀_zero hu₀_RF
  exact ⟨hirr, by rwa [h23] at hpcc, by rwa [h23] at hbss⟩

/-- Unconditional $n = 4$ non-vacuity witness for **Theorems 5.5, 5.8, 5.12, 1.1, and 6.12** over
$\mathbb{R}$ and $\mathbb{C}$ on $\mathsf{EQ}_{4,1}$, $\mathsf{IP}_4$, and $\mathsf{SI}_{4,1}$. -/
theorem nonvacuity_complex_and_mixedHessian_dim4 :
    pccComplex (zeroSetXY (epsEqPoly ℂ 4 1)) = 8 ∧
    (4 : ℕ∞) ≤ pccReal (thresholdSetXY (ipPoly ℝ 4)) ∧
    (4 : ℕ∞) ≤ pccComplex (zeroSetXY (ipPoly ℂ 4)) ∧
    (2 : ℕ∞) ≤ pccReal (thresholdSetXY (epsSiPoly ℝ 4 1)) ∧
    (2 : ℕ∞) ≤ pccComplex (zeroSetXY (epsSiPoly ℂ 4 1)) := by
  have h1 := (pccComplex_dccComplex_epsEqPoly (n := 4) (by decide) zero_lt_one).1
  have h2 := pccReal_ipPoly_ge (n := 4) (by decide)
  have h3 := pccComplex_ipPoly_ge (n := 4) (by decide)
  have h4 := pccReal_epsSiPoly_ge (n := 4) (by decide) zero_lt_one
  have h5 := pccComplex_epsSiPoly_ge (n := 4) (by decide) one_ne_zero
  have h24 : (2 * ((4 : ℕ) : ℕ∞)) = 8 := by exact_mod_cast (by decide : 2 * 4 = 8)
  have h42 : (2 * (((4 : ℕ) : ℕ∞) - 2)) = 4 := by exact_mod_cast (by decide : 2 * (4 - 2) = 4)
  have h43 : (2 * (((4 : ℕ) : ℕ∞) - 3)) = 2 := by exact_mod_cast (by decide : 2 * (4 - 3) = 2)
  rw [Complex.ofReal_one, h24] at h1
  exact ⟨h1, by rwa [h42] at h2, by rwa [h42] at h3,
    by rwa [h43] at h4, by rwa [h43] at h5⟩

end Papers.arxiv_2609_17082
