module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev ®, "A Lower Bound for
   Polynomial Calculus with Extension Rule", toc-v022a004, DOI:
   https://doi.org/10.4086/toc.2026.v022a004. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v022a004.Defs
public import Papers.toc_v022a004.IntegerLowerBound
public import Papers.toc_v022a004.RationalReduction
public import Papers.toc_v022a004.ResLinSimulation
public import Papers.toc_v022a004.UnaryResLinSimulation

/-!
# Non-Vacuity Witnesses (`n = 2`, `m = 2`)

This module constructs concrete, non-degenerate (`n = 2`, `m = 2`) witnesses demonstrating that the
hypotheses of every main theorem in this formalization are jointly satisfiable:

* `Papers.toc_v022a004.witness_extPCSqrt_bvp2_int`: explicit `Ext-PC_ℤ^√` refutation of `BVP_2`
  ending in `C 12` (witnessing Claim 3.3 and Theorem 3.2).
* `Papers.toc_v022a004.witness_extPCSqrt_bvp2_rat`: explicit witnessed `Ext-PC_ℚ^√` refutation
  of `BVP_2` ending in `C 12` (witnessing Theorems 1.1, 3.4, and 3.5).
* `Papers.toc_v022a004.witness_extPC_bvp2Sq_int` and
  `Papers.toc_v022a004.witness_extPC_bvp2Sq_rat`: explicit square-root-free `Ext-PC_ℤ` and
  `Ext-PC_ℚ` derivations of `C 12 * BVP_2` and `BVP_2` from `BVP_2 ^ 2` (witnessing Claim 4.13
  and Theorem 4.12).
* `Papers.toc_v022a004.witness_resLin_bvp2_int` and
  `Papers.toc_v022a004.witness_resLin_bvp2_rat`: explicit `Res-Lin_ℤ` and `Res-Lin_ℚ`
  refutations of `BVP_2` exercising resolution, simplification, permutation, Boolean axioms, and
  idempotency (witnessing Theorems 4.7, 4.9, 4.10, and Corollaries 1.2 and 4.8).
-/

public section

namespace Papers.toc_v022a004

open MvPolynomial

/-! ### Non-degenerate `n = 2, m = 2` extension system -/

/-- A concrete non-trivial extension system on `n = 2` base variables and `m = 2` extensions
(`y_0 = x_0`, `y_1 = x_1`). -/
noncomputable def sampleExt2 (R : Type*) [CommRing R] : ExtSystem 2 2 R :=
  fun j =>
    match j with
    | ⟨0, _⟩ => X (Sum.inl 0)
    | ⟨1, _⟩ => X (Sum.inl 1)

/-! ### Concrete `Ext-PC_ℤ^√` and `Ext-PC_ℚ^√` refutations of `BVP_2` -/

private theorem bvpPoly_two (R : Type*) [CommRing R] :
    bvpPoly 2 R = 1 + X (0 : Fin 2) + C (2 : R) * X (1 : Fin 2) := by
  rw [← bvpLinearEq_toPoly, LinearEq.toPoly_eq, Fin.sum_univ_two, bvpLinearEq_coeffs,
    bvpLinearEq_coeffs, bvpLinearEq_rhs]
  simp
  ring

private theorem derive_twelve_from_bvp2 (R : Type*) [CommRing R] :
    ∃ ls : List (MvPolynomial (Fin 2 ⊕ Fin 2) R),
      IsExtPCDerivation true (bvpSystem 2 R) (sampleExt2 R) ls ∧ ls.head? = some (C (12 : R)) := by
  let Γ := liftOrig (bvpSystem 2 R) ++ extAxioms (sampleExt2 R)
  let x0 : MvPolynomial (Fin 2 ⊕ Fin 2) R := X (Sum.inl 0)
  let x1 : MvPolynomial (Fin 2 ⊕ Fin 2) R := X (Sum.inl 1)
  let G : MvPolynomial (Fin 2 ⊕ Fin 2) R := 1 + x0 + C (2 : R) * x1
  let b0 : MvPolynomial (Fin 2 ⊕ Fin 2) R := x0 ^ 2 - x0
  let b1 : MvPolynomial (Fin 2 ⊕ Fin 2) R := x1 ^ 2 - x1
  have hG_ax : G ∈ Γ := by
    have heq : rename (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) (bvpPoly 2 R) = G := by
      simp [bvpPoly_two, G, x0, x1]
    exact heq ▸ List.mem_append_left _
      (rename_inl_mem_liftOrig (mem_bvpSystem_iff.mpr (Or.inl rfl)))
  have hb0_ax : b0 ∈ Γ := by
    have heq : rename (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2)
        (Cslib.Logic.PL.Algebraic.boolAxiom (0 : Fin 2)) = b0 := by
      simp [Cslib.Logic.PL.Algebraic.boolAxiom, b0, x0]
    exact heq ▸ List.mem_append_left _
      (rename_inl_mem_liftOrig (mem_bvpSystem_iff.mpr (Or.inr ⟨0, rfl⟩)))
  have hb1_ax : b1 ∈ Γ := by
    have heq : rename (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2)
        (Cslib.Logic.PL.Algebraic.boolAxiom (1 : Fin 2)) = b1 := by
      simp [Cslib.Logic.PL.Algebraic.boolAxiom, b1, x1]
    exact heq ▸ List.mem_append_left _
      (rename_inl_mem_liftOrig (mem_bvpSystem_iff.mpr (Or.inr ⟨1, rfl⟩)))
  let l1 := [G]
  have h1 : IsPCDerivation true Γ l1 := IsPCDerivation.nil.mem hG_ax
  let l2 := b0 :: l1
  have h2 : IsPCDerivation true Γ l2 := h1.mem hb0_ax
  let l3 := b1 :: l2
  have h3 : IsPCDerivation true Γ l3 := h2.mem hb1_ax
  let l4 := (x0 * G) :: l3
  have h4 : IsPCDerivation true Γ l4 :=
    h3.mulVar (Sum.inl 0) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let p1 : MvPolynomial (Fin 2 ⊕ Fin 2) R := C 2 * x0 + C 2 * x0 * x1
  have hp1_eq : C (1 : R) * (x0 * G) + C (-1 : R) * b0 = p1 := by
    simp only [G, b0, p1, map_one, one_mul, map_neg, neg_mul, map_ofNat]; ring
  let l5 := p1 :: l4
  have h5 : IsPCDerivation true Γ l5 := by
    dsimp only [l5]
    rw [← hp1_eq]
    exact h4.linear 1 (-1) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let l6 := (x1 * G) :: l5
  have h6 : IsPCDerivation true Γ l6 :=
    h5.mulVar (Sum.inl 1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  let p2 : MvPolynomial (Fin 2 ⊕ Fin 2) R := C 3 * x1 + x0 * x1
  have hp2_eq : C (1 : R) * (x1 * G) + C (-2 : R) * b1 = p2 := by
    simp only [G, b1, p2, map_one, one_mul, map_neg, neg_mul, map_ofNat]; ring
  let l7 := p2 :: l6
  have h7 : IsPCDerivation true Γ l7 := by
    dsimp only [l7]
    rw [← hp2_eq]
    exact h6.linear 1 (-2) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let l8 := (x0 * p2) :: l7
  have h8 : IsPCDerivation true Γ l8 := h7.mulVar (Sum.inl 0) List.mem_cons_self
  let l9 := (x1 * b0) :: l8
  have h9 : IsPCDerivation true Γ l9 :=
    h8.mulVar (Sum.inl 1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))))
  let p3 : MvPolynomial (Fin 2 ⊕ Fin 2) R := C 4 * x0 * x1
  have hp3_eq : C (1 : R) * (x0 * p2) + C (-1 : R) * (x1 * b0) = p3 := by
    simp only [p2, b0, p3, map_one, one_mul, map_neg, neg_mul, map_ofNat]; ring
  let l10 := p3 :: l9
  have h10 : IsPCDerivation true Γ l10 := by
    dsimp only [l10]
    rw [← hp3_eq]
    exact h9.linear 1 (-1) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  let p4 : MvPolynomial (Fin 2 ⊕ Fin 2) R := C 4 * x0
  have hp4_eq : C (2 : R) * p1 + C (-1 : R) * p3 = p4 := by
    simp only [p1, p3, p4, map_neg, map_one, neg_mul, one_mul, map_ofNat]; ring
  let l11 := p4 :: l10
  have h11 : IsPCDerivation true Γ l11 := by
    dsimp only [l11]
    rw [← hp4_eq]
    exact h10.linear 2 (-1)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      List.mem_cons_self
  let p5 : MvPolynomial (Fin 2 ⊕ Fin 2) R := C 12 * x1
  have hp5_eq : C (4 : R) * p2 + C (-1 : R) * p3 = p5 := by
    simp only [p2, p3, p5, map_neg, map_one, neg_mul, one_mul, map_ofNat]; ring
  let l12 := p5 :: l11
  have h12 : IsPCDerivation true Γ l12 := by
    dsimp only [l12]
    rw [← hp5_eq]
    exact h11.linear 4 (-1)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
      (List.mem_cons_of_mem _ List.mem_cons_self)
  let p6 : MvPolynomial (Fin 2 ⊕ Fin 2) R := C 12 + C 24 * x1
  have hp6_eq : C (12 : R) * G + C (-3 : R) * p4 = p6 := by
    simp only [G, p4, p6, map_neg, neg_mul, map_ofNat]; ring
  let l13 := p6 :: l12
  have h13 : IsPCDerivation true Γ l13 := by
    dsimp only [l13]
    rw [← hp6_eq]
    exact h12.linear 12 (-3)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
      (List.mem_cons_of_mem _ List.mem_cons_self)
  have h12_eq : C (1 : R) * p6 + C (-2 : R) * p5 = C (12 : R) := by
    simp only [p6, p5, map_one, one_mul, map_neg, neg_mul, map_ofNat]; ring
  let l14 := C (12 : R) :: l13
  have h14 : IsPCDerivation true Γ l14 := by
    dsimp only [l14]
    rw [← h12_eq]
    exact h13.linear 1 (-2) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨l14, isExtPCDerivation_iff.mpr h14, rfl⟩

/-- Non-vacuity witness for Claim 3.3 and Theorem 3.2 (`n = 2`, `m = 2`). -/
theorem witness_extPCSqrt_bvp2_int :
    ∃ ls : List (MvPolynomial (Fin 2 ⊕ Fin 2) ℤ),
      IsExtPCRefutation true (bvpSystem 2 ℤ) (sampleExt2 ℤ) ls := by
  obtain ⟨ls, hderiv, hhead⟩ := derive_twelve_from_bvp2 ℤ
  exact ⟨ls, isExtPCRefutation_iff.mpr ⟨hderiv, 12, by norm_num, hhead⟩⟩

/-- Non-vacuity witness for Theorems 1.1, 3.4, and 3.5 (`n = 2`, `m = 2`, both line-only and
explicit-scalar forms). -/
theorem witness_extPCSqrt_bvp2_rat :
    ∃ ls : List (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ),
      IsExtPCRefutation true (bvpSystem 2 ℚ) (sampleExt2 ℚ) ls ∧
      Nonempty (PCDerivation (Fin 2 ⊕ Fin 2) ℚ true
        (liftOrig (bvpSystem 2 ℚ) ++ extAxioms (sampleExt2 ℚ)) ls) := by
  obtain ⟨ls, hderiv, hhead⟩ := derive_twelve_from_bvp2 ℚ
  obtain ⟨⟨d, _, _⟩⟩ := exists_normalized_pcDerivation (isExtPCDerivation_iff.mp hderiv)
  exact ⟨ls, isExtPCRefutation_iff.mpr ⟨hderiv, 12, by norm_num, hhead⟩, ⟨d⟩⟩

/-! ### Concrete square-root-free derivations from `BVP_2 ^ 2` (Claim 4.13 & Theorem 4.12) -/

private theorem derive_twelve_mul_bvp2_from_sq (R : Type*) [CommRing R] :
    ∃ ls : List (MvPolynomial (Fin 2 ⊕ Fin 2) R),
      IsExtPCDerivation false (bvpSqSystem 2 R) (sampleExt2 R) ls ∧
      C (12 : R) * rename Sum.inl (bvpPoly 2 R) ∈ ls := by
  let Γ := liftOrig (bvpSqSystem 2 R) ++ extAxioms (sampleExt2 R)
  let x0 : MvPolynomial (Fin 2 ⊕ Fin 2) R := X (Sum.inl 0)
  let x1 : MvPolynomial (Fin 2 ⊕ Fin 2) R := X (Sum.inl 1)
  let G : MvPolynomial (Fin 2 ⊕ Fin 2) R := 1 + x0 + C (2 : R) * x1
  let b0 : MvPolynomial (Fin 2 ⊕ Fin 2) R := x0 ^ 2 - x0
  let b1 : MvPolynomial (Fin 2 ⊕ Fin 2) R := x1 ^ 2 - x1
  have hG_def : rename (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) (bvpPoly 2 R) = G := by
    simp [bvpPoly_two, G, x0, x1]
  have hG2_ax : G ^ 2 ∈ Γ := by
    have heq : rename (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) ((bvpPoly 2 R) ^ 2) = G ^ 2 := by
      rw [map_pow, hG_def]
    exact heq ▸ List.mem_append_left _
      (rename_inl_mem_liftOrig (by rw [bvpSqSystem_eq]; exact List.mem_cons_self))
  have hb0_ax : b0 ∈ Γ := by
    have heq : rename (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2)
        (Cslib.Logic.PL.Algebraic.boolAxiom (0 : Fin 2)) = b0 := by
      simp [Cslib.Logic.PL.Algebraic.boolAxiom, b0, x0]
    exact heq ▸ List.mem_append_left _
      (rename_inl_mem_liftOrig (by
        rw [bvpSqSystem_eq]
        exact List.mem_cons_of_mem _ (Cslib.Logic.PL.Algebraic.boolAxiom_mem_boolAxioms 0)))
  have hb1_ax : b1 ∈ Γ := by
    have heq : rename (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2)
        (Cslib.Logic.PL.Algebraic.boolAxiom (1 : Fin 2)) = b1 := by
      simp [Cslib.Logic.PL.Algebraic.boolAxiom, b1, x1]
    exact heq ▸ List.mem_append_left _
      (rename_inl_mem_liftOrig (by
        rw [bvpSqSystem_eq]
        exact List.mem_cons_of_mem _ (Cslib.Logic.PL.Algebraic.boolAxiom_mem_boolAxioms 1)))
  -- First derive `G * b0` and `G * b1` from `b0` and `b1`.
  have hmulG : ∀ {ls₀ : List (MvPolynomial (Fin 2 ⊕ Fin 2) R)} {q : MvPolynomial (Fin 2 ⊕ Fin 2) R},
      IsPCDerivation false Γ ls₀ → q ∈ ls₀ →
      ∃ ls', IsPCDerivation false Γ ls' ∧ ls₀ ⊆ ls' ∧ G * q ∈ ls' := by
    intro ls₀ q h₀ hq
    let d1 := (x0 * q) :: ls₀
    have hd1 : IsPCDerivation false Γ d1 := h₀.mulVar (Sum.inl 0) hq
    let d2 := (x1 * q) :: d1
    have hd2 : IsPCDerivation false Γ d2 := hd1.mulVar (Sum.inl 1) (List.mem_cons_of_mem _ hq)
    let t1 := C (1 : R) * q + C (1 : R) * (x0 * q)
    let d3 := t1 :: d2
    have hd3 : IsPCDerivation false Γ d3 :=
      hd2.linear 1 1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
        (List.mem_cons_of_mem _ List.mem_cons_self)
    have hGq : C (1 : R) * t1 + C (2 : R) * (x1 * q) = G * q := by
      simp only [t1, G, map_one, one_mul, map_ofNat]; ring
    let d4 := (G * q) :: d3
    have hd4 : IsPCDerivation false Γ d4 := by
      dsimp only [d4]
      rw [← hGq]
      exact hd3.linear 1 2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    exact ⟨d4, hd4, fun r hr =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hr))), List.mem_cons_self⟩
  let d0 : List (MvPolynomial (Fin 2 ⊕ Fin 2) R) := [b1, b0, G ^ 2]
  have hd0 : IsPCDerivation false Γ d0 := ((IsPCDerivation.nil.mem hG2_ax).mem hb0_ax).mem hb1_ax
  obtain ⟨d1, hd1, hsub1, hGb0⟩ := hmulG hd0 (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨d2, hd2, hsub2, hGb1⟩ := hmulG hd1 (hsub1 List.mem_cons_self)
  have hG2_d2 : G ^ 2 ∈ d2 :=
    hsub2 (hsub1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hGb0_d2 : G * b0 ∈ d2 := hsub2 hGb0
  -- Mirror the 9-step refutation multiplied by `G`:
  let l1 := (x0 * G ^ 2) :: d2
  have hl1 : IsPCDerivation false Γ l1 := hd2.mulVar (Sum.inl 0) hG2_d2
  let q1 := G * (C 2 * x0 + C 2 * x0 * x1)
  have hq1_eq : C (1 : R) * (x0 * G ^ 2) + C (-1 : R) * (G * b0) = q1 := by
    simp only [G, b0, q1, map_one, one_mul, map_neg, neg_mul, map_ofNat]; ring
  let l2 := q1 :: l1
  have hl2 : IsPCDerivation false Γ l2 := by
    dsimp only [l2]
    rw [← hq1_eq]
    exact hl1.linear 1 (-1) List.mem_cons_self (List.mem_cons_of_mem _ hGb0_d2)
  let l3 := (x1 * G ^ 2) :: l2
  have hl3 : IsPCDerivation false Γ l3 :=
    hl2.mulVar (Sum.inl 1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hG2_d2))
  let q2 := G * (C 3 * x1 + x0 * x1)
  have hq2_eq : C (1 : R) * (x1 * G ^ 2) + C (-2 : R) * (G * b1) = q2 := by
    simp only [G, b1, q2, map_one, one_mul, map_neg, neg_mul, map_ofNat]; ring
  let l4 := q2 :: l3
  have hl4 : IsPCDerivation false Γ l4 := by
    dsimp only [l4]
    rw [← hq2_eq]
    exact hl3.linear 1 (-2) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hGb1)))
  let l5 := (x0 * q2) :: l4
  have hl5 : IsPCDerivation false Γ l5 := hl4.mulVar (Sum.inl 0) List.mem_cons_self
  let l6 := (x1 * (G * b0)) :: l5
  have hl6 : IsPCDerivation false Γ l6 :=
    hl5.mulVar (Sum.inl 1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hGb0_d2)))))
  let q3 := G * (C 4 * x0 * x1)
  have hq3_eq : C (1 : R) * (x0 * q2) + C (-1 : R) * (x1 * (G * b0)) = q3 := by
    simp only [q2, b0, q3, map_one, one_mul, map_neg, neg_mul, map_ofNat]; ring
  let l7 := q3 :: l6
  have hl7 : IsPCDerivation false Γ l7 := by
    dsimp only [l7]
    rw [← hq3_eq]
    exact hl6.linear 1 (-1) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  let q4 := G * (C 4 * x0)
  have hq4_eq : C (2 : R) * q1 + C (-1 : R) * q3 = q4 := by
    simp only [q1, q3, q4, map_neg, map_one, neg_mul, one_mul, map_ofNat]; ring
  let l8 := q4 :: l7
  have hl8 : IsPCDerivation false Γ l8 := by
    dsimp only [l8]
    rw [← hq4_eq]
    exact hl7.linear 2 (-1)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      List.mem_cons_self
  let q5 := G * (C 12 * x1)
  have hq5_eq : C (4 : R) * q2 + C (-1 : R) * q3 = q5 := by
    simp only [q2, q3, q5, map_neg, map_one, neg_mul, one_mul, map_ofNat]; ring
  let l9 := q5 :: l8
  have hl9 : IsPCDerivation false Γ l9 := by
    dsimp only [l9]
    rw [← hq5_eq]
    exact hl8.linear 4 (-1)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
      (List.mem_cons_of_mem _ List.mem_cons_self)
  let q6 := G * (C 12 + C 24 * x1)
  have hq6_eq : C (12 : R) * G ^ 2 + C (-3 : R) * q4 = q6 := by
    simp only [G, q4, q6, map_neg, neg_mul, map_ofNat]; ring
  let l10 := q6 :: l9
  have hl10 : IsPCDerivation false Γ l10 := by
    dsimp only [l10]
    rw [← hq6_eq]
    exact hl9.linear 12 (-3)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hG2_d2)))))))))
      (List.mem_cons_of_mem _ List.mem_cons_self)
  have hfin_eq : C (1 : R) * q6 + C (-2 : R) * q5 = C (12 : R) * G := by
    simp only [q6, q5, map_one, one_mul, map_neg, neg_mul, map_ofNat]; ring
  let l11 := (C (12 : R) * G) :: l10
  have hl11 : IsPCDerivation false Γ l11 := by
    dsimp only [l11]
    rw [← hfin_eq]
    exact hl10.linear 1 (-2) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨l11, isExtPCDerivation_iff.mpr hl11, hG_def.symm ▸ List.mem_cons_self⟩

/-- Non-vacuity witness for Claim 4.13 (`n = 2`, `m = 2`, `M = 12`). -/
theorem witness_extPC_bvp2Sq_int :
    ∃ ls : List (MvPolynomial (Fin 2 ⊕ Fin 2) ℤ),
      IsExtPCDerivation false (bvpSqSystem 2 ℤ) (sampleExt2 ℤ) ls ∧
      C (12 : ℤ) * rename Sum.inl (bvpPoly 2 ℤ) ∈ ls :=
  derive_twelve_mul_bvp2_from_sq ℤ

/-- Non-vacuity witness for Theorem 4.12 (`n = 2`, `m = 2`, square-root-free `Ext-PC_ℚ`). -/
theorem witness_extPC_bvp2Sq_rat :
    ∃ ls : List (MvPolynomial (Fin 2 ⊕ Fin 2) ℚ),
      IsExtPCDerivation false (bvpSqSystem 2 ℚ) (sampleExt2 ℚ) ls ∧
      rename Sum.inl (bvpPoly 2 ℚ) ∈ ls := by
  obtain ⟨ls, hderiv, hmem⟩ := derive_twelve_mul_bvp2_from_sq ℚ
  let p : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ := rename Sum.inl (bvpPoly 2 ℚ)
  have hscale : C ((12 : ℚ)⁻¹) * (C (12 : ℚ) * p) + C (0 : ℚ) * (C (12 : ℚ) * p) = p := by
    rw [map_zero, zero_mul, add_zero, ← mul_assoc, ← map_mul]
    norm_num
  have hderiv' : IsPCDerivation false
      (liftOrig (bvpSqSystem 2 ℚ) ++ extAxioms (sampleExt2 ℚ))
      (p :: ls) := by
    rw [← hscale]
    exact (isExtPCDerivation_iff.mp hderiv).linear (12 : ℚ)⁻¹ 0 hmem hmem
  exact ⟨p :: ls, isExtPCDerivation_iff.mpr hderiv', List.mem_cons_self⟩

/-! ### Concrete `Res-Lin_ℤ` and `Res-Lin_ℚ` refutations of `BVP_2` -/

/-- Non-vacuity witness for `Res-Lin_ℤ` on `BVP_2` (Theorems 4.7, 4.9, 4.10 and Corollary 4.8). -/
theorem witness_resLin_bvp2_int :
    ∃ π : List (LinearDisj 2 ℤ), IsResLinRefutation (bvpResLin 2 ℤ) π := by
  let K := bvpResLin 2 ℤ
  let Lbvp : LinearEq 2 ℤ := bvpLinearEq 2 ℤ
  let x0eq0 : LinearEq 2 ℤ := LinearEq.varEq 0 0
  let x0eq1 : LinearEq 2 ℤ := LinearEq.varEq 0 1
  let x1eq0 : LinearEq 2 ℤ := LinearEq.varEq 1 0
  let x1eq1 : LinearEq 2 ℤ := LinearEq.varEq 1 1
  let twox1m1 : LinearEq 2 ℤ := LinearEq.linComb 1 (-1) Lbvp x0eq0
  let twox1m2 : LinearEq 2 ℤ := LinearEq.linComb 1 (-1) Lbvp x0eq1
  let z_m2 : LinearEq 2 ℤ := LinearEq.linComb 1 (-2) twox1m2 x1eq0
  let z_m1 : LinearEq 2 ℤ := LinearEq.linComb 1 (-2) twox1m1 x1eq0
  let z_m4 : LinearEq 2 ℤ := LinearEq.linComb 1 (-2) twox1m2 x1eq1
  let z_m3 : LinearEq 2 ℤ := LinearEq.linComb 1 (-2) twox1m1 x1eq1
  have hz_m2_c : z_m2.coeffs = 0 := by
    ext i; fin_cases i <;> simp [z_m2, twox1m2, Lbvp, x0eq1, x1eq0,
      bvpLinearEq_coeffs, linearEq_varEq_coeffs]
  have hz_m2_r : z_m2.rhs ≠ 0 := by
    simp [z_m2, twox1m2, Lbvp, x0eq1, x1eq0, bvpLinearEq_rhs, linearEq_varEq_rhs]
  have hz_m1_c : z_m1.coeffs = 0 := by
    ext i; fin_cases i <;> simp [z_m1, twox1m1, Lbvp, x0eq0, x1eq0,
      bvpLinearEq_coeffs, linearEq_varEq_coeffs]
  have hz_m1_r : z_m1.rhs ≠ 0 := by
    simp [z_m1, twox1m1, Lbvp, x0eq0, x1eq0, bvpLinearEq_rhs, linearEq_varEq_rhs]
  have hz_m4_c : z_m4.coeffs = 0 := by
    ext i; fin_cases i <;> simp [z_m4, twox1m2, Lbvp, x0eq1, x1eq1,
      bvpLinearEq_coeffs, linearEq_varEq_coeffs]
  have hz_m4_r : z_m4.rhs ≠ 0 := by
    simp [z_m4, twox1m2, Lbvp, x0eq1, x1eq1, bvpLinearEq_rhs, linearEq_varEq_rhs]
  have hz_m3_c : z_m3.coeffs = 0 := by
    ext i; fin_cases i <;> simp [z_m3, twox1m1, Lbvp, x0eq0, x1eq1,
      bvpLinearEq_coeffs, linearEq_varEq_coeffs]
  have hz_m3_r : z_m3.rhs ≠ 0 := by
    simp [z_m3, twox1m1, Lbvp, x0eq0, x1eq1, bvpLinearEq_rhs, linearEq_varEq_rhs]
  -- 1. Load axioms `[Lbvp]`, `[x0=0, x0=1]`, `[x1=0, x1=1]`.
  let p1 : List (LinearDisj 2 ℤ) := [[Lbvp]]
  have h1 : IsResLinProof K p1 :=
    IsResLinProof.nil.mem (by dsimp only [K, Lbvp]; rw [bvpResLin_eq]; exact List.mem_cons_self)
  let p2 := [x0eq0, x0eq1] :: p1
  have h2 : IsResLinProof K p2 := by
    dsimp only [p2]
    rw [← resLinBoolAxiom_eq (R := ℤ) (0 : Fin 2)]
    exact h1.boolAxiom 0
  let p3 := [x1eq0, x1eq1] :: p2
  have h3 : IsResLinProof K p3 := by
    dsimp only [p3]
    rw [← resLinBoolAxiom_eq (R := ℤ) (1 : Fin 2)]
    exact h2.boolAxiom 1
  -- 2. Resolve `[Lbvp]` and `[x0=0, x0=1]` → `[2x1=-1, x0=1]`.
  let p4 := [twox1m1, x0eq1] :: p3
  have h4 : IsResLinProof K p4 :=
    h3.resolution 1 (-1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ List.mem_cons_self)
  -- 3. Permute `[2x1=-1, x0=1]` → `[x0=1, 2x1=-1]`.
  let p5 := [x0eq1, twox1m1] :: p4
  have h5 : IsResLinProof K p5 := h4.perm List.mem_cons_self (List.Perm.swap _ _ _)
  -- 4. Resolve `[Lbvp]` and `[x0=1, 2x1=-1]` → `[2x1=-2, 2x1=-1]`.
  let p6 := [twox1m2, twox1m1] :: p5
  have h6 : IsResLinProof K p6 :=
    h5.resolution 1 (-1)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
      List.mem_cons_self
  -- 5. Resolve `[2x1=-2, 2x1=-1]` and `[x1=0, x1=1]` → `[0=-2, 2x1=-1, x1=1]`.
  let p7 := [z_m2, twox1m1, x1eq1] :: p6
  have h7 : IsResLinProof K p7 :=
    h6.resolution 1 (-2) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  -- 6. Simplify `0 = -2` → `[2x1=-1, x1=1]`.
  let p8 := [twox1m1, x1eq1] :: p7
  have h8 : IsResLinProof K p8 := h7.simplification List.mem_cons_self hz_m2_c hz_m2_r
  -- 7. Resolve `[2x1=-1, x1=1]` and `[x1=0, x1=1]` → `[0=-1, x1=1, x1=1]`.
  let p9 := [z_m1, x1eq1, x1eq1] :: p8
  have h9 : IsResLinProof K p9 :=
    h8.resolution 1 (-2) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  -- 8. Simplify `0 = -1` → `[x1=1, x1=1]`.
  let p10 := [x1eq1, x1eq1] :: p9
  have h10 : IsResLinProof K p10 := h9.simplification List.mem_cons_self hz_m1_c hz_m1_r
  -- 9. Idempotency → `[x1=1]`.
  let p11 := [x1eq1] :: p10
  have h11 : IsResLinProof K p11 := h10.idempotency List.mem_cons_self
  -- 10. Resolve `[2x1=-2, 2x1=-1]` and `[x1=1]` → `[0=-4, 2x1=-1]`.
  let p12 := [z_m4, twox1m1] :: p11
  have h12 : IsResLinProof K p12 :=
    h11.resolution 1 (-2)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      List.mem_cons_self
  -- 11. Simplify `0 = -4` → `[2x1=-1]`.
  let p13 := [twox1m1] :: p12
  have h13 : IsResLinProof K p13 := h12.simplification List.mem_cons_self hz_m4_c hz_m4_r
  -- 12. Resolve `[2x1=-1]` and `[x1=1]` → `[0=-3]`.
  let p14 := [z_m3] :: p13
  have h14 : IsResLinProof K p14 :=
    h13.resolution 1 (-2) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  -- 13. Simplify `0 = -3` → `[]`.
  let p15 := ([] : LinearDisj 2 ℤ) :: p14
  have h15 : IsResLinProof K p15 := h14.simplification List.mem_cons_self hz_m3_c hz_m3_r
  exact ⟨p15, isResLinRefutation_iff.mpr ⟨h15, rfl⟩⟩

/-- Non-vacuity witness for `Res-Lin_ℚ` on `BVP_2` (Corollary 1.2, Theorem 4.7, Corollary 4.8). -/
theorem witness_resLin_bvp2_rat :
    ∃ π : List (LinearDisj 2 ℚ), IsResLinRefutation (bvpResLin 2 ℚ) π := by
  obtain ⟨π, href⟩ := witness_resLin_bvp2_int
  rcases isResLinRefutation_iff.mp href with ⟨hπ, hhead⟩
  have hmap : (bvpResLin 2 ℤ).map LinearDisj.toRat = bvpResLin 2 ℚ := by
    rw [bvpResLin_eq, bvpResLin_eq]; simp [bvpLinearEq_toRat]
  refine ⟨π.map LinearDisj.toRat, isResLinRefutation_iff.mpr ⟨hmap ▸ hπ.toRat, ?_⟩⟩
  cases π with
  | nil => simp at hhead
  | cons D π₀ =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead; simp

end Papers.toc_v022a004
