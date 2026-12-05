/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Two-Cut Coherence of
   Quintic Forms: Lifting Separations and Second-Derivative Completeness", arXiv:2608.07611,
   https://arxiv.org/abs/2608.07611. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2608_07611.ComputationalModel
public import Papers.arxiv_2608_07611.LiftingSeparation
public import Papers.arxiv_2608_07611.Sharpness
public import Papers.arxiv_2608_07611.TorObstruction
public import Papers.arxiv_2608_07611.TransferAndCompleteness

/-!
# Joint Non-Vacuity Witnesses

This module records concrete, non-degenerate, intended-domain witnesses over `AlgebraicClosure ℚ`
jointly inhabiting the hypotheses and conclusions of the main theorems in
`Papers.arxiv_2608_07611`:

1. **Lifted Fermat quintic `F_25`** (`witness_fermatLift_25`): jointly witnesses Theorem 1.1,
   Proposition 3.5, Theorem 5.1, Proposition 5.2, Corollary 5.3, Theorem 6.2, Corollary 6.3, and
   Proposition 8.1 on a concrete nonzero irreducible quintic in `29` variables over
   `AlgebraicClosure ℚ` where `C_1 = \underline{C}_1 = C_3 = \underline{C}_3 = 2`,
   `\underline{C}_{1,3} ≥ 5 > C_1 + C_3`, and `minABPWidth ≥ 5`.
2. **Sharpness quintic `H_2`** (`witness_sharpPoly_2`): jointly witnesses Lemma 4.1, Lemma A.1,
   and Proposition A.2 on the `16`-variable width-`2` quintic `H_2` over `AlgebraicClosure ℚ`,
   achieving `C_1((1/2) ∂_τ^2 H_2|_{τ=0}) = 5` and `5 ≤ C_1(∂_τ^2 H_2) ≤ 6`.
3. **Nonzero degree-5 `Tor₁` obstruction** (`witness_torObstruction_quintic`): jointly witnesses
   Proposition 7.1 and the fixed-endpoint ideal identities on `f = x_0^2 x_1^3 ∈ R_5` with
   `P = span {x_0} ≤ R_1` and `Q = span {x_0^2} ≤ R_2`, proving `f ∈ I_5 ∩ J_5`,
   `f ∉ (I J)_5 = P R_2 Q`, and `[f]_{P,Q} ≠ 0` in `((I ∩ J) / (I J))_5 ≅ Tor_1^R(R/I, R/J)_5`.

## Main results

* `Papers.arxiv_2608_07611.witness_fermatLift_25`
* `Papers.arxiv_2608_07611.witness_sharpPoly_2`
* `Papers.arxiv_2608_07611.witness_torObstruction_quintic`
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07611

open MvPolynomial

/-- Non-degenerate intended-domain witness over `AlgebraicClosure ℚ` jointly inhabiting
Theorems 1.1, 3.4, 5.1, 6.2, Propositions 3.5, 5.2, 8.1, and Corollaries 5.3, 6.3 on the
`29`-variable lifted Fermat quintic `F_25`. -/
theorem witness_fermatLift_25 :
    let F := AlgebraicClosure ℚ
    let f := fermatLift F 25
    f ≠ 0 ∧
      f.IsHomogeneous 5 ∧
      oneCutComplexity 1 5 f = 2 ∧
      borderOneCutComplexity 1 5 f = 2 ∧
      oneCutComplexity 3 5 f = 2 ∧
      borderOneCutComplexity 3 5 f = 2 ∧
      5 ≤ borderTwoCutComplexity 1 3 5 f ∧
      oneCutComplexity 1 5 f + oneCutComplexity 3 5 f < borderTwoCutComplexity 1 3 5 f ∧
      borderTwoCutComplexity 1 3 5 f ≤ twoCutComplexity 1 3 5 f ∧
      twoCutComplexity 1 3 5 f ≤ 2 * secondDerivSliceMax f + 8 ∧
      5 ≤ minABPWidth 5 f ∧
      twoCutComplexity 1 3 5 f ≤ threeFactorProductRank 1 3 5 f ∧
      threeFactorProductRank 1 3 5 f ≤ twoCutComplexity 1 3 5 f ^ 2 := by
  intro F f
  have hf : f.IsHomogeneous 5 := isHomogeneous_fermatLift F 25
  have hsep := fermat_lift_separation (F := F) (n := 25) (by omega)
  have hgt := fermat_lift_gt_sum_local_of_ge_25 (F := F) (n := 25) (by omega)
  have hsand := second_derivative_completeness hf
  have hcomp := quintic_abp_compilation hf
  have hlam := twoCutComplexity_le_threeFactorProductRank_le_sq hf (k := 1) (l := 3)
    (by omega) (by omega)
  have hf0 : f ≠ 0 := by
    intro h0
    have h1 := hsep.1.1
    rw [show fermatLift F 25 = 0 from h0, oneCutComplexity_zero] at h1
    omega
  have h5 : 5 ≤ borderTwoCutComplexity 1 3 5 f := by
    have : 2 + 2 < borderTwoCutComplexity 1 3 5 f := by
      simpa [hsep.1.1, hsep.1.2.2.1] using hgt
    omega
  have hup : twoCutComplexity 1 3 5 f ≤ 2 * secondDerivSliceMax f + 8 := by
    have h := hsand.2.2
    rw [hsep.1.2.2.1] at h
    omega
  refine ⟨hf0, hf, hsep.1.1, hsep.1.2.1, hsep.1.2.2.1, hsep.1.2.2.2, h5, hgt,
    hsand.2.1, hup, h5.trans (hsand.2.1.trans hcomp.1), hlam.1, hlam.2⟩

/-- Non-degenerate intended-domain witness over `AlgebraicClosure ℚ` jointly inhabiting Lemma 4.1,
Lemma A.1, and Proposition A.2 on the `16`-variable width-`2` sharpness quintic `H_2`. -/
theorem witness_sharpPoly_2 :
    let F := AlgebraicClosure ℚ
    let H := sharpPoly F 2
    H ≠ 0 ∧
      HasTwoCutWidth 1 3 5 H 2 ∧
      oneCutComplexity 1 3
        ((2 : F)⁻¹ • evalTauZero F 2 (dirDerivSq (dirTau (F := F) 2) H)) = 5 ∧
      5 ≤ oneCutComplexity 1 3 (dirDerivSq (dirTau (F := F) 2) H) ∧
      oneCutComplexity 1 3 (dirDerivSq (dirTau (F := F) 2) H) ≤ 6 := by
  intro F H
  have hw := hasTwoCutWidth_sharpPoly F 2
  have hsr := sharpness_sliceRank (F := F) (r := 2) (by omega)
  have hbd := sharpness_dirDerivSq_bounds (F := F) (r := 2) (by omega)
  have hH0 : H ≠ 0 := by
    intro h0
    rw [show sharpPoly F 2 = 0 from h0, dirDerivSq_apply, map_zero, map_zero, map_zero, smul_zero,
      oneCutComplexity_zero] at hsr
    omega
  exact ⟨hH0, hw, hsr, hbd.1, hbd.2⟩

/-- Non-degenerate intended-domain witness over `AlgebraicClosure ℚ` jointly inhabiting
Proposition 7.1 and the fixed-endpoint ideal identities on `f = x_0^2 x_1^3 ∈ R_5`, showing a
genuinely nonzero degree-`5` obstruction class in `((I ∩ J) / (I J))_5 ≅ Tor_1^R(R/I, R/J)_5`. -/
theorem witness_torObstruction_quintic :
    let F := AlgebraicClosure ℚ
    let P : Submodule F (MvPolynomial.homogeneousSubmodule (Fin 2) F 1) :=
      Submodule.span F {⟨X (0 : Fin 2), isHomogeneous_X F 0⟩}
    let Q : Submodule F (MvPolynomial.homogeneousSubmodule (Fin 2) F 2) :=
      Submodule.span F {⟨X (0 : Fin 2) ^ 2, by simpa using (isHomogeneous_X F 0).pow 2⟩}
    let f : MvPolynomial (Fin 2) F := X 0 ^ 2 * X 1 ^ 3
    f.IsHomogeneous 5 ∧
      f ∈ oneCutEndpointSpan 1 5 P ∧
      f ∈ oneCutEndpointSpan 2 5 Q ∧
      f ∉ twoCutEndpointSpan 1 3 5 P Q ∧
      ∃ z : (((CategoryTheory.Tor (ModuleCat (MvPolynomial (Fin 2) F)) 1).obj
          (ModuleCat.of (MvPolynomial (Fin 2) F)
            (MvPolynomial (Fin 2) F ⧸ endpointIdeal 1 P))).obj
          (ModuleCat.of (MvPolynomial (Fin 2) F)
            (MvPolynomial (Fin 2) F ⧸ endpointIdeal 2 Q))),
        z ≠ 0 ∧ z ∈ torOneDeg (endpointIdeal 1 P) (endpointIdeal 2 Q) 5 := by
  intro F P Q f
  have hf : f.IsHomogeneous 5 := by
    have h1 : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) F).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X F (0 : Fin 2)).pow 2
    have h2 : (X (1 : Fin 2) ^ 3 : MvPolynomial (Fin 2) F).IsHomogeneous 3 := by
      simpa using (isHomogeneous_X F (1 : Fin 2)).pow 3
    exact h1.mul h2
  have hfP : f ∈ oneCutEndpointSpan 1 5 P := by
    have hmemP : (⟨X (0 : Fin 2), isHomogeneous_X F 0⟩ :
        MvPolynomial.homogeneousSubmodule (Fin 2) F 1) ∈ P := Submodule.subset_span rfl
    have hq4 : (X (0 : Fin 2) * X (1 : Fin 2) ^ 3 : MvPolynomial (Fin 2) F).IsHomogeneous 4 := by
      have h1 := isHomogeneous_X F (0 : Fin 2)
      have h3 : (X (1 : Fin 2) ^ 3 : MvPolynomial (Fin 2) F).IsHomogeneous 3 := by
        simpa using (isHomogeneous_X F (1 : Fin 2)).pow 3
      simpa using h1.mul h3
    have hmul := mul_mem_oneCutEndpointSpan (d := 5) hmemP ⟨_, hq4⟩
    simpa [f, sq, mul_assoc] using hmul
  have hfQ : f ∈ oneCutEndpointSpan 2 5 Q := by
    have hmemQ : (⟨X (0 : Fin 2) ^ 2, by simpa using (isHomogeneous_X F 0).pow 2⟩ :
        MvPolynomial.homogeneousSubmodule (Fin 2) F 2) ∈ Q := Submodule.subset_span rfl
    have hq3 : (X (1 : Fin 2) ^ 3 : MvPolynomial (Fin 2) F).IsHomogeneous 3 := by
      simpa using (isHomogeneous_X F (1 : Fin 2)).pow 3
    have hmul := mul_mem_oneCutEndpointSpan (d := 5) hmemQ ⟨_, hq3⟩
    simpa [f] using hmul
  have hf_not_two : f ∉ twoCutEndpointSpan 1 3 5 P Q := by
    intro hmem
    have hf_cube : f ∈ Ideal.span {X (0 : Fin 2) ^ 3} := by
      have hle : twoCutEndpointSpan 1 3 5 P Q ≤
          (Ideal.span {(X (0 : Fin 2) ^ 3 : MvPolynomial (Fin 2) F)}).restrictScalars F := by
        rw [twoCutEndpointSpan_eq_span, Submodule.span_le]
        rintro _ ⟨p, hpP, m, q, hqQ, rfl⟩
        obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hpP
        obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hqQ
        have hp_eq : p.1 = C c₁ * X (0 : Fin 2) := by
          have := congrArg Subtype.val hc₁.symm
          simpa [smul_eq_C_mul] using this
        have hq_eq : q.1 = C c₂ * X (0 : Fin 2) ^ 2 := by
          have := congrArg Subtype.val hc₂.symm
          simpa [smul_eq_C_mul] using this
        change p.1 * m.1 * q.1 ∈ Ideal.span {X (0 : Fin 2) ^ 3}
        rw [hp_eq, hq_eq, show (C c₁ * X (0 : Fin 2)) * m.1 * (C c₂ * X (0 : Fin 2) ^ 2) =
          (C c₁ * m.1 * C c₂) * X (0 : Fin 2) ^ 3 by ring]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      exact hle hmem
    rw [Ideal.mem_span_singleton] at hf_cube
    rcases hf_cube with ⟨g, hg⟩
    -- Compare the coefficient of `x_0^2 x_1^3`: `1` on LHS, `0` on RHS since every term of
    -- `x_0^3 * g` has `x_0`-degree `≥ 3`.
    let m0 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 3
    have hc_lhs : f.coeff m0 = 1 := by
      have hf_mon : f = monomial m0 1 := by
        simp only [f, m0, X, monomial_pow, one_pow, monomial_mul_monomial, one_mul]
        exact congrArg (fun d ↦ monomial d (1 : F)) (Finsupp.ext fun i ↦ by fin_cases i <;> simp)
      rw [hf_mon, coeff_monomial]
      simp
    have hc_rhs : (X (0 : Fin 2) ^ 3 * g).coeff m0 = 0 := by
      have hpow : (X (0 : Fin 2) ^ 3 : MvPolynomial (Fin 2) F) =
          monomial (Finsupp.single 0 3) 1 := by
        simp [X, monomial_pow]
      rw [hpow, coeff_monomial_mul']
      have hnot : ¬ (Finsupp.single (0 : Fin 2) 3 ≤ m0) := by
        intro hle
        have := hle (0 : Fin 2)
        simp [m0] at this
      simp [hnot]
    have := congrArg (fun p : MvPolynomial (Fin 2) F ↦ p.coeff m0) hg
    rw [hc_lhs, hc_rhs] at this
    exact one_ne_zero this
  have hf_inf : f ∈ endpointIdeal 1 P ⊓ endpointIdeal 2 Q :=
    (mem_endpointIdeal_inf_iff (k := 1) (l := 3) (d := 5) (by omega) (by omega) P Q hf).mpr
      ⟨hfP, hfQ⟩
  let q_cls : IdealObstruction (endpointIdeal 1 P) (endpointIdeal 2 Q) :=
    Submodule.Quotient.mk ⟨f, hf_inf⟩
  have hq_ne : q_cls ≠ 0 := by
    intro h0
    exact hf_not_two ((fixedEndpointObstruction_eq_zero_iff (k := 1) (l := 3) (d := 5)
      (by omega) (by omega) P Q hf hfP hfQ).mp h0)
  let e := idealObstructionIsoTorOne (endpointIdeal 1 P) (endpointIdeal 2 Q)
  refine ⟨hf, hfP, hfQ, hf_not_two, e.hom.hom q_cls, ?_, ?_⟩
  · intro hz0
    apply hq_ne
    have hinv := congrArg e.inv.hom hz0
    simp only [map_zero] at hinv
    have hid : e.inv.hom (e.hom.hom q_cls) = q_cls := by
      have := congrArg (fun φ ↦ φ.hom q_cls) e.hom_inv_id
      simp
    exact hid.symm.trans hinv
  · rw [← idealObstructionIsoTorOne_graded (endpointIdeal 1 P) (endpointIdeal 2 Q) 5]
    exact ⟨q_cls, (mem_idealObstructionDeg_iff _ _ 5 q_cls).mpr ⟨f, hf_inf, hf, rfl⟩, rfl⟩

end Papers.arxiv_2608_07611
