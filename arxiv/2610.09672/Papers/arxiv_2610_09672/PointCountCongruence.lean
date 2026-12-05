module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masaaki Homma and Seon Jeong Kim, "Rational points and inflexions on Hermitian-relative curves",
arXiv:2610.09672 (v1), https://arxiv.org/abs/2610.09672. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_09672.HermitianRelativeCurve

import PaperLib.FieldTheory.Finite.QuadraticInvolution

/-!
# Point-Count Congruence and Hermitian Curve Type

Point-count congruence `N_q(C_A) ≡ 1 (mod √q)`, nonemptiness `N_q(C_A) ≥ 1`, and the canonical
congruence and exact curve type `(√q³ + 1, √q³ + 1)` of Hermitian curves in `arXiv:2610.09672v1`
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.09672».ratPointCount_mod_sqrtCard_eq_one`,
  `Papers.«arxiv-2610.09672».one_le_ratPointCount`,
  `Papers.«arxiv-2610.09672».curveRatPoints_nonempty`
* `Papers.«arxiv-2610.09672».isHermitianCurve_one`,
  `Papers.«arxiv-2610.09672».isHermitianCurve_iff_areProjectivelyEquivalentCurve_one`,
  `Papers.«arxiv-2610.09672».ratPointCount_of_isHermitianCurve`,
  `Papers.«arxiv-2610.09672».ratInflexionPoints_eq_curveRatPoints_of_isHermitianCurve`,
  `Papers.«arxiv-2610.09672».curveType_of_isHermitianCurve`

## Source correspondence

* `Hom-Kim-arXiv.tex` (`arXiv:2610.09672v1`):
  * Lines 83--91, 172, 219: `N_q(C_A) ≥ 1`, `N_q(C_A) ≡ 1 (mod √q)`, and Hermitian curve type
    `(√q³ + 1, √q³ + 1)`.
-/

public section

open scoped Polynomial Matrix LinearAlgebra.Projectivization
open Matrix (GeneralLinearGroup)

namespace Papers.arxiv_2610_09672

section CongruenceAndHermitianType

variable {F : Type*} [Field F] [Fintype F]

private lemma sqrtCard_ne_zero (hq : IsSquare (Fintype.card F)) : sqrtCard F ≠ 0 := by
  have := two_le_sqrtCard hq; omega

private lemma sum_stdAddChar_norm_halfSubfield (hq : IsSquare (Fintype.card F)) :
    ∑ x : F, AddChar.FiniteField.stdAddChar (halfSubfield hq) (Algebra.norm (halfSubfield hq) x) =
      -(sqrtCard F : ℂ) := by
  classical
  let K := halfSubfield hq
  let ψ₀ := AddChar.FiniteField.stdAddChar K
  have hpart : (∑ x : F, ψ₀ (Algebra.norm K x)) =
      ∑ a : K, ∑ x ∈ Finset.univ.filter (fun x : F ↦ Algebra.norm K x = a),
        ψ₀ (Algebra.norm K x) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)
      (fun x ↦ ψ₀ (Algebra.norm K x))).symm
  rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  have h0 : (∑ x ∈ Finset.univ.filter (fun x : F ↦ Algebra.norm K x = 0), ψ₀ (Algebra.norm K x)) =
      1 := by
    have hfilt : Finset.univ.filter (fun x : F ↦ Algebra.norm K x = 0) = {0} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ (norm_halfSubfield_eq_zero_iff hq).mp h.2,
        fun h ↦ ⟨Finset.mem_univ _, (norm_halfSubfield_eq_zero_iff hq).mpr h⟩⟩
    rw [hfilt, Finset.sum_singleton, Algebra.norm_zero, AddChar.map_zero_eq_one]
  have hne (a : K) (ha : a ∈ Finset.univ.erase (0 : K)) :
      (∑ x ∈ Finset.univ.filter (fun x : F ↦ Algebra.norm K x = a), ψ₀ (Algebra.norm K x)) =
        ((sqrtCard F + 1 : ℕ) : ℂ) * ψ₀ a := by
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have hconst : (∑ x ∈ Finset.univ.filter (fun x : F ↦ Algebra.norm K x = a),
        ψ₀ (Algebra.norm K x)) =
        ((Finset.univ.filter (fun x : F ↦ Algebra.norm K x = a)).card : ℂ) * ψ₀ a := by
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2],
        Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun x : F ↦ Algebra.norm K x = a)).card =
        sqrtCard F + 1 := by
      have hc : (Finset.univ.filter (fun x : F ↦ Algebra.norm K x = a)).card =
          Nat.card {x : F // Algebra.norm K x = a} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hpos : 0 < sqrtCard F - 1 := Nat.sub_pos_of_lt (two_le_sqrtCard hq)
      rw [hc, FiniteField.natCard_norm_fiber_of_ne_zero ha0, natCard_halfSubfield hq,
        Nat.card_eq_fintype_card, card_sub_one_eq hq, Nat.mul_div_cancel_left _ hpos]
    rw [hconst, hcard]
  rw [h0, Finset.sum_congr rfl hne, ← Finset.mul_sum,
    AddChar.sum_erase_zero_of_ne_one (AddChar.FiniteField.stdAddChar_ne_one K)]
  push_cast
  ring

private lemma hermitianFormEval_mem_halfSubfield (hq : IsSquare (Fintype.card F))
    {H : Matrix (Fin 3) (Fin 3) F} (hH : H.IsSigmaHermitian (halfFrobenius hq))
    (v : Fin 3 → F) :
    Matrix.hermitianFormEval (halfFrobenius hq) H v ∈ halfSubfield hq := by
  rw [halfSubfield_def]
  exact Matrix.hermitianFormEval_mem_eqLocusField (σ := (halfFrobenius hq).toRingHom)
    (halfFrobenius_involutive hq) hH v

private lemma sum_stdAddChar_hermitianFormEval (hq : IsSquare (Fintype.card F))
    {H : Matrix (Fin 3) (Fin 3) F} (hH : H.IsSigmaHermitian (halfFrobenius hq)) :
    ∑ v : Fin 3 → F, AddChar.FiniteField.stdAddChar (halfSubfield hq)
        ⟨Matrix.hermitianFormEval (halfFrobenius hq) H v,
          hermitianFormEval_mem_halfSubfield hq hH v⟩ =
      (-1 : ℂ) ^ H.rank * (sqrtCard F : ℂ) ^ (6 - H.rank) := by
  classical
  let K := halfSubfield hq
  let ψ₀ := AddChar.FiniteField.stdAddChar K
  obtain ⟨P, hPunit, hPcongr⟩ := Matrix.exists_sigmaCongruence_eq_canonicalHermitianProj
    (σ := (halfFrobenius hq).toRingHom) (halfFrobenius_involutive hq) (halfFrobenius_ne_id hq) hH
  let Pgl : GeneralLinearGroup (Fin 3) F := Matrix.GeneralLinearGroup.mk'' P
    ((Matrix.isUnit_iff_isUnit_det P).mp hPunit)
  let eVec : (Fin 3 → F) ≃ (Fin 3 → F) :=
    { toFun := fun w ↦ Pgl.1 *ᵥ w
      invFun := fun v ↦ Pgl⁻¹.1 *ᵥ v
      left_inv := fun w ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, show Pgl⁻¹.1 * Pgl.1 = 1 from by simp, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only
        rw [Matrix.mulVec_mulVec, show Pgl.1 * Pgl⁻¹.1 = 1 from by simp, Matrix.one_mulVec] }
  have hP_herm : (Matrix.canonicalHermitianProj F 3 H.rank).IsSigmaHermitian (halfFrobenius hq) :=
    Matrix.isSigmaHermitian_canonicalHermitianProj (halfFrobenius hq).toRingHom 3 H.rank
  have hbij : (∑ v : Fin 3 → F, ψ₀ ⟨Matrix.hermitianFormEval (halfFrobenius hq) H v,
        hermitianFormEval_mem_halfSubfield hq hH v⟩) =
      ∑ w : Fin 3 → F, ψ₀ ⟨Matrix.hermitianFormEval (halfFrobenius hq)
          (Matrix.canonicalHermitianProj F 3 H.rank) w,
        hermitianFormEval_mem_halfSubfield hq hP_herm w⟩ := by
    rw [← Equiv.sum_comp eVec]
    refine Finset.sum_congr rfl fun w _ ↦ congrArg ψ₀ (Subtype.ext ?_)
    have hev := Matrix.hermitianFormEval_sigmaCongruence (halfFrobenius hq).toRingHom P H w
    rw [Matrix.sigmaCongruence_def, hPcongr] at hev
    exact hev.symm
  rw [hbij]
  have hterm (w : Fin 3 → F) :
      ψ₀ ⟨Matrix.hermitianFormEval (halfFrobenius hq)
          (Matrix.canonicalHermitianProj F 3 H.rank) w,
        hermitianFormEval_mem_halfSubfield hq hP_herm w⟩ =
      ∏ i : Fin 3, if (i : ℕ) < H.rank then ψ₀ (Algebra.norm K (w i)) else 1 := by
    have hsub : (⟨Matrix.hermitianFormEval (halfFrobenius hq)
          (Matrix.canonicalHermitianProj F 3 H.rank) w,
        hermitianFormEval_mem_halfSubfield hq hP_herm w⟩ : K) =
        ∑ i : Fin 3, if (i : ℕ) < H.rank then Algebra.norm K (w i) else 0 := by
      apply Subtype.ext
      change Matrix.hermitianFormEval (halfFrobenius hq)
          (Matrix.canonicalHermitianProj F 3 H.rank) w =
        ↑(∑ i : Fin 3, if (i : ℕ) < H.rank then Algebra.norm K (w i) else 0)
      rw [Matrix.canonicalHermitianProj_def, Matrix.hermitianFormEval_diagonal,
        Fin.sum_univ_three, Fin.sum_univ_three, Subfield.coe_add, Subfield.coe_add]
      have hcoord (i : Fin 3) :
          (w i ^ sqrtCard F * if (i : ℕ) < H.rank then (1 : F) else 0) * w i =
            ↑(if (i : ℕ) < H.rank then Algebra.norm K (w i) else (0 : K)) := by
        split_ifs with hi
        · rw [mul_one, ← pow_succ, coe_norm_halfSubfield hq]
        · simp
      simp only [halfFrobenius_apply]
      rw [hcoord 0, hcoord 1, hcoord 2]
    let f : Fin 3 → K := fun i ↦ if (i : ℕ) < H.rank then Algebra.norm K (w i) else 0
    have hsum3 : (∑ i : Fin 3, if (i : ℕ) < H.rank then Algebra.norm K (w i) else 0) =
        f 0 + f 1 + f 2 := by
      rw [Fin.sum_univ_three]
    rw [hsub, hsum3, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, Fin.prod_univ_three]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;>
      · dsimp only [f]; split_ifs <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin 3) (x : F) ↦
    if (i : ℕ) < H.rank then ψ₀ (Algebra.norm K x) else 1)]
  have hfac (i : Fin 3) :
      (∑ x : F, if (i : ℕ) < H.rank then ψ₀ (Algebra.norm K x) else 1) =
        if (i : ℕ) < H.rank then -(sqrtCard F : ℂ) else (sqrtCard F : ℂ) ^ 2 := by
    split_ifs
    · exact sum_stdAddChar_norm_halfSubfield hq
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← sqrtCard_sq hq]
      push_cast; rfl
  simp_rw [hfac]
  have hr_le : H.rank ≤ 3 := (Matrix.rank_le_card_width H).trans_eq (Fintype.card_fin 3)
  interval_cases hr : H.rank <;> simp [Fin.prod_univ_three] <;> ring

private lemma affine_curvePoly_double_char_sum (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) :
    ((Fintype.card F : ℂ) *
        (1 + ((Fintype.card F : ℂ) - 1) * (ratPointCount A : ℂ))) =
      ∑ c : F, (-1 : ℂ) ^ (c • A.1 +
          halfFrobenius hq c • A.1.sigmaConjTranspose (halfFrobenius hq)).rank *
        (sqrtCard F : ℂ) ^ (6 - (c • A.1 +
          halfFrobenius hq c • A.1.sigmaConjTranspose (halfFrobenius hq)).rank) := by
  classical
  have : Finite (ℙ F (Fin 3 → F)) := Quotient.finite _
  let K := halfSubfield hq
  let ψ₀ := AddChar.FiniteField.stdAddChar K
  let ψ : AddChar F ℂ := ψ₀.compAddMonoidHom (Algebra.trace K F).toAddMonoidHom
  have hψ_ne : ψ ≠ 1 := by
    obtain ⟨y, hy⟩ := AddChar.ne_one_iff.mp (AddChar.FiniteField.stdAddChar_ne_one K)
    obtain ⟨x, hx⟩ := trace_halfSubfield_surjective hq y
    refine AddChar.ne_one_iff.mpr ⟨x, ?_⟩
    change ψ₀ (Algebra.trace K F x) ≠ 1
    rw [hx]
    exact hy
  have hψ_prim : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ_ne
  let Z : Finset (Fin 3 → F) := Finset.univ.filter fun v ↦ MvPolynomial.eval v (curvePoly A.1) = 0
  have hZ_card : (Z.card : ℂ) = 1 + ((Fintype.card F : ℂ) - 1) * (ratPointCount A : ℂ) := by
    have h0mem : (0 : Fin 3 → F) ∈ Z := by
      simp [Z, eval_curvePoly, zero_pow (sqrtCard_ne_zero hq)]
    let Znz : Finset (Fin 3 → F) := Z.erase 0
    have hZ_split : Z.card = 1 + Znz.card := by
      have hadd := Finset.add_sum_erase Z (fun _ ↦ 1) h0mem
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hadd
      exact hadd.symm
    let hFinR : (curveRatPoints A).Finite := Set.toFinite (curveRatPoints A)
    let Rpts : Finset (ℙ F (Fin 3 → F)) := hFinR.toFinset
    have hR_card : Rpts.card = ratPointCount A := by
      rw [ratPointCount_def, Set.ncard_eq_toFinset_card (curveRatPoints A) hFinR]
    let projOf : {v : Fin 3 → F // v ∈ Znz} → ℙ F (Fin 3 → F) :=
      fun v ↦ Projectivization.mk F v.1 (Finset.mem_erase.mp v.2).1
    have hmaps : ∀ v ∈ Znz.attach, projOf v ∈ Rpts := fun v _ ↦ by
      rcases Finset.mem_erase.mp v.2 with ⟨hv0, hvZ⟩
      exact hFinR.mem_toFinset.mpr ((mem_curveRatPoints_mk_iff A hv0).mpr
        (Finset.mem_filter.mp hvZ).2)
    have hpart := Finset.card_eq_sum_card_fiberwise (f := projOf) (t := Rpts) hmaps
    have hfib (P : ℙ F (Fin 3 → F)) (hP : P ∈ Rpts) :
        (Znz.attach.filter (fun v ↦ projOf v = P)).card = Fintype.card F - 1 := by
      have hPrat : P ∈ curveRatPoints A := hFinR.mem_toFinset.mp hP
      have hu0 : MvPolynomial.eval P.rep (curvePoly A.1) = 0 := by
        have hmk : Projectivization.mk F P.rep P.rep_ne_zero ∈ curveRatPoints A := by
          rwa [Projectivization.mk_rep]
        exact (mem_curveRatPoints_mk_iff A P.rep_ne_zero).mp hmk
      have hsmul_eval (t : Fˣ) : MvPolynomial.eval ((t : F) • P.rep) (curvePoly A.1) = 0 := by
        have hhom := (isHomogeneous_curvePoly A.1).aeval_smul (t : F) P.rep
        rw [MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval, hu0, smul_zero] at hhom
        exact hhom
      have hsmul_mem (t : Fˣ) : (t : F) • P.rep ∈ Znz :=
        Finset.mem_erase.mpr ⟨smul_ne_zero t.ne_zero P.rep_ne_zero,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsmul_eval t⟩⟩
      have hmk_smul (t : Fˣ) :
          Projectivization.mk F ((t : F) • P.rep) (smul_ne_zero t.ne_zero P.rep_ne_zero) = P := by
        have h1 : Projectivization.mk F ((t : F) • P.rep) (smul_ne_zero t.ne_zero P.rep_ne_zero) =
            Projectivization.mk F P.rep P.rep_ne_zero :=
          (Projectivization.mk_eq_mk_iff' F _ P.rep _ P.rep_ne_zero).mpr ⟨t, rfl⟩
        exact h1.trans (Projectivization.mk_rep P)
      have hbij_card : (Finset.univ : Finset Fˣ).card =
          (Znz.attach.filter (fun v ↦ projOf v = P)).card := by
        refine Finset.card_bij (fun t _ ↦ ⟨(t : F) • P.rep, hsmul_mem t⟩)
          (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hmk_smul t⟩)
          (fun t₁ _ t₂ _ heq ↦ Units.ext <| by
            have hval : (t₁ : F) • P.rep = (t₂ : F) • P.rep := congrArg Subtype.val heq
            obtain ⟨i, hi⟩ := Function.ne_iff.mp P.rep_ne_zero
            exact mul_right_cancel₀ hi (congrFun hval i))
          (fun w hw ↦ ?_)
        have hwP : projOf w = P := (Finset.mem_filter.mp hw).2
        have hmk_eq : Projectivization.mk F w.1 (Finset.mem_erase.mp w.2).1 =
            Projectivization.mk F P.rep P.rep_ne_zero :=
          hwP.trans (Projectivization.mk_rep P).symm
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F w.1 P.rep
          (Finset.mem_erase.mp w.2).1 P.rep_ne_zero).mp hmk_eq
        have hc0 : c ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp w.2).1 (by
          rw [← hc, h0, zero_smul])
        exact ⟨Units.mk0 c hc0, Finset.mem_univ _, Subtype.ext hc⟩
      rw [← hbij_card, Finset.card_univ, Fintype.card_units]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Finset.card_attach,
      hR_card, mul_comm] at hpart
    have hcard_ge : 1 ≤ Fintype.card F := by have := four_le_card hq; omega
    rw [hZ_split, hpart]
    push_cast [hcard_ge]
    ring
  have hlhs : (∑ v : Fin 3 → F, ∑ c : F, ψ (c * MvPolynomial.eval v (curvePoly A.1))) =
      (Fintype.card F : ℂ) * (1 + ((Fintype.card F : ℂ) - 1) * (ratPointCount A : ℂ)) := by
    have hinner (v : Fin 3 → F) :
        (∑ c : F, ψ (c * MvPolynomial.eval v (curvePoly A.1))) =
          if v ∈ Z then (Fintype.card F : ℂ) else 0 := by
      split_ifs with hv
      · have hv0 : MvPolynomial.eval v (curvePoly A.1) = 0 := (Finset.mem_filter.mp hv).2
        simp [hv0]
      · have hv0 : MvPolynomial.eval v (curvePoly A.1) ≠ 0 := fun h0 ↦
          hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), zero_mul,
          AddChar.map_zero_eq_one, AddChar.sum_mulShift_erase_zero_of_ne_zero hψ_prim hv0,
          add_neg_cancel]
    simp_rw [hinner]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm, hZ_card]
  have hrhs : (∑ c : F, ∑ v : Fin 3 → F, ψ (c * MvPolynomial.eval v (curvePoly A.1))) =
      ∑ c : F, (-1 : ℂ) ^ (c • A.1 +
          halfFrobenius hq c • A.1.sigmaConjTranspose (halfFrobenius hq)).rank *
        (sqrtCard F : ℂ) ^ (6 - (c • A.1 +
          halfFrobenius hq c • A.1.sigmaConjTranspose (halfFrobenius hq)).rank) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let H : Matrix (Fin 3) (Fin 3) F :=
      c • A.1 + halfFrobenius hq c • A.1.sigmaConjTranspose (halfFrobenius hq)
    have hH : H.IsSigmaHermitian (halfFrobenius hq) := by
      dsimp only [H]
      rw [Matrix.isSigmaHermitian_iff]
      change (c • A.1 + halfFrobenius hq c •
          A.1.sigmaConjTranspose (halfFrobenius hq).toRingHom).sigmaConjTranspose
          (halfFrobenius hq).toRingHom = _
      rw [Matrix.sigmaConjTranspose_add, Matrix.sigmaConjTranspose_smul,
        Matrix.sigmaConjTranspose_smul,
        Matrix.sigmaConjTranspose_sigmaConjTranspose (σ := (halfFrobenius hq).toRingHom)
          (halfFrobenius_involutive hq)]
      change halfFrobenius hq c • A.1.sigmaConjTranspose (halfFrobenius hq) +
          halfFrobenius hq (halfFrobenius hq c) • A.1 = _
      rw [halfFrobenius_apply_apply hq, add_comm]
    have hval (v : Fin 3 → F) :
        ψ (c * MvPolynomial.eval v (curvePoly A.1)) =
          ψ₀ ⟨Matrix.hermitianFormEval (halfFrobenius hq) H v,
            hermitianFormEval_mem_halfSubfield hq hH v⟩ := by
      refine congrArg ψ₀ (Subtype.ext ?_)
      change ↑(Algebra.trace (halfSubfield hq) F (c * MvPolynomial.eval v (curvePoly A.1))) =
        Matrix.hermitianFormEval (halfFrobenius hq) H v
      rw [coe_trace_halfSubfield hq, eval_curvePoly_eq_hermitianFormEval hq,
        Matrix.hermitianFormEval_add_matrix]
      have h1 : Matrix.hermitianFormEval (halfFrobenius hq) (c • A.1) v =
          c * Matrix.hermitianFormEval (halfFrobenius hq) A.1 v := by
        simp [Matrix.hermitianFormEval_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have h2 : Matrix.hermitianFormEval (halfFrobenius hq)
          (halfFrobenius hq c • A.1.sigmaConjTranspose (halfFrobenius hq)) v =
          (c * Matrix.hermitianFormEval (halfFrobenius hq) A.1 v) ^ sqrtCard F := by
        rw [← eval_curvePoly_eq_hermitianFormEval hq, ← eval_curvePoly_eq_hermitianFormEval hq,
          curvePoly_smul, map_mul, MvPolynomial.eval_C, mul_pow, halfFrobenius_apply,
          ← val_mirrorMatrix hq A, eval_curvePoly_mirrorMatrix hq A v]
      rw [h1, h2]
    simp_rw [hval]
    exact sum_stdAddChar_hermitianFormEval hq hH
  rw [← hlhs, Finset.sum_comm, hrhs]

/-- Congruence `N_q(C_A) ≡ 1 (mod √q)` (`ratPointCount A % sqrtCard F = 1`) for every
Hermitian-relative curve `C_A`. -/
theorem ratPointCount_mod_sqrtCard_eq_one (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) :
    ratPointCount A % sqrtCard F = 1 := by
  have hsum := affine_curvePoly_double_char_sum hq A
  let r : ℤ := sqrtCard F
  have hr2 : 2 ≤ sqrtCard F := two_le_sqrtCard hq
  have hr_pos : 0 < r := by omega
  have hr_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
  let H : F → Matrix (Fin 3) (Fin 3) F := fun c ↦
    c • A.1 + halfFrobenius hq c • A.1.sigmaConjTranspose (halfFrobenius hq)
  have hterm_int (c : F) :
      ((-1 : ℂ) ^ (H c).rank * (sqrtCard F : ℂ) ^ (6 - (H c).rank)) =
        (((-1 : ℤ) ^ (H c).rank * r ^ (3 - (H c).rank) * r ^ 3 : ℤ) : ℂ) := by
    have hle : (H c).rank ≤ 3 := (Matrix.rank_le_card_width (H c)).trans_eq (Fintype.card_fin 3)
    have hexp : 6 - (H c).rank = (3 - (H c).rank) + 3 := by omega
    rw [hexp, pow_add, ← mul_assoc, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    dsimp only [r]
    rw [Int.cast_natCast]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm_int c, ← Int.cast_sum, ← Finset.sum_mul, Int.cast_mul,
    Int.cast_pow, ← sqrtCard_sq hq, Nat.cast_pow] at hsum
  let S : ℤ := ∑ c : F, (-1 : ℤ) ^ (H c).rank * r ^ (3 - (H c).rank)
  have hint_eq : r ^ 2 * (1 + (r ^ 2 - 1) * (ratPointCount A : ℤ)) = S * r ^ 3 := by
    apply Int.cast_injective (α := ℂ)
    have hL : ((r ^ 2 * (1 + (r ^ 2 - 1) * (ratPointCount A : ℤ)) : ℤ) : ℂ) =
        ((sqrtCard F : ℂ) ^ 2 * (1 + ((sqrtCard F : ℂ) ^ 2 - 1) * (ratPointCount A : ℂ))) := by
      dsimp only [r]; push_cast; rfl
    have hR : ((S * r ^ 3 : ℤ) : ℂ) = (S : ℂ) * (sqrtCard F : ℂ) ^ 3 := by
      dsimp only [r]; push_cast; rfl
    rw [hL, hR]
    exact hsum
  have hcancel : 1 + (r ^ 2 - 1) * (ratPointCount A : ℤ) = S * r := by
    apply mul_left_cancel₀ hr_ne
    linear_combination hint_eq
  have hdvd : r ∣ (ratPointCount A : ℤ) - 1 :=
    ⟨ratPointCount A * r - S, by linear_combination -hcancel⟩
  have hge1 : 1 ≤ ratPointCount A := by
    by_contra! h0
    have hN0 : ratPointCount A = 0 := by omega
    rw [hN0, Nat.cast_zero, zero_sub, dvd_neg] at hdvd
    have hle := Int.le_of_dvd zero_lt_one hdvd
    omega
  obtain ⟨k, hk⟩ := hdvd
  have hk_nonneg : 0 ≤ k := by nlinarith
  lift k to ℕ using hk_nonneg
  have hN_eq : ratPointCount A = 1 + sqrtCard F * k := by
    exact_mod_cast (show (ratPointCount A : ℤ) = 1 + (sqrtCard F : ℤ) * k by
      dsimp only [r] at hk; linarith)
  rw [hN_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Every Hermitian-relative curve `C_A` has at least one `𝔽_q`-rational point (`N_q(C_A) ≥ 1`). -/
theorem one_le_ratPointCount (hq : IsSquare (Fintype.card F)) (A : GeneralLinearGroup (Fin 3) F) :
    1 ≤ ratPointCount A := by
  have h := ratPointCount_mod_sqrtCard_eq_one hq A
  by_contra! h0
  have hN0 : ratPointCount A = 0 := by omega
  rw [hN0, Nat.zero_mod] at h
  exact zero_ne_one h

/-- The `𝔽_q`-rational point set `C_A(𝔽_q)` is nonempty for every `A ∈ GL(3, F)`. -/
theorem curveRatPoints_nonempty (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) :
    (curveRatPoints A).Nonempty := by
  have : Finite (ℙ F (Fin 3 → F)) := Quotient.finite _
  have hpos : 0 < (curveRatPoints A).ncard := by
    rw [← ratPointCount_def]; exact one_le_ratPointCount hq A
  exact (Set.ncard_pos (Set.toFinite _)).mp hpos

/-- The canonical identity matrix `1 ∈ GL(3, F)` defines the standard Fermat Hermitian curve
`X_0^{√q + 1} + X_1^{√q + 1} + X_2^{√q + 1} = 0`. -/
theorem isHermitianCurve_one (hq : IsSquare (Fintype.card F)) :
    IsHermitianCurve hq (1 : GeneralLinearGroup (Fin 3) F) :=
  (isHermitianCurve_iff hq).mpr
    ⟨1, by simpa using Matrix.isSigmaHermitian_one (halfFrobenius hq).toRingHom (n := Fin 3)⟩

/-- `C_A` is a Hermitian curve if and only if it is `𝔽_q`-projectively equivalent to the canonical
Hermitian curve `C_1`. -/
theorem isHermitianCurve_iff_areProjectivelyEquivalentCurve_one (hq : IsSquare (Fintype.card F))
    (A : GeneralLinearGroup (Fin 3) F) :
    IsHermitianCurve hq A ↔
      AreProjectivelyEquivalentCurve A (1 : GeneralLinearGroup (Fin 3) F) := by
  refine ⟨fun hA ↦ ?_,
    fun hEqv ↦ (hEqv.isHermitianCurve_iff hq).mpr (isHermitianCurve_one hq)⟩
  obtain ⟨c, hc⟩ := (isHermitianCurve_iff hq).mp hA
  obtain ⟨P, hPunit, hPcongr⟩ := Matrix.exists_sigmaCongruence_eq_canonicalHermitianProj
    (σ := (halfFrobenius hq).toRingHom) (halfFrobenius_involutive hq) (halfFrobenius_ne_id hq) hc
  have hrank : ((c : F) • A.1).rank = 3 := by
    have hdet : IsUnit ((c : F) • A.1).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact (c.isUnit.pow 3).mul A.det.isUnit
    exact (Matrix.rank_of_isUnit ((c : F) • A.1) (Matrix.isUnit_iff_isUnit_det _ |>.mpr hdet)).trans
      (Fintype.card_fin 3)
  rw [hrank, Matrix.canonicalHermitianProj_of_le F (le_refl 3)] at hPcongr
  let T : GeneralLinearGroup (Fin 3) F := Matrix.GeneralLinearGroup.mk'' P
    ((Matrix.isUnit_iff_isUnit_det P).mp hPunit)
  rw [← areProjectivelyCongruent_iff_areProjectivelyEquivalentCurve hq,
    areProjectivelyCongruent_iff]
  refine ⟨T, c, ?_⟩
  change (1 : Matrix (Fin 3) (Fin 3) F) =
    (c : F) • Matrix.sigmaCongruence (halfFrobenius hq).toRingHom P A.1
  rw [← Matrix.sigmaCongruence_smul_of_map_eq, Matrix.sigmaCongruence_def, hPcongr]

/-- Every Hermitian curve `C_A` has `N_q(C_A) = (√q)³ + 1` `𝔽_q`-rational points. -/
theorem ratPointCount_of_isHermitianCurve (hq : IsSquare (Fintype.card F))
    {A : GeneralLinearGroup (Fin 3) F} (hA : IsHermitianCurve hq A) :
    ratPointCount A = sqrtCard F ^ 3 + 1 := by
  classical
  have hEqv := (isHermitianCurve_iff_areProjectivelyEquivalentCurve_one hq A).mp hA
  rw [hEqv.ratPointCount_eq hq]
  have hsum := affine_curvePoly_double_char_sum hq (1 : GeneralLinearGroup (Fin 3) F)
  let K := halfSubfield hq
  let S0 : Finset F := Finset.univ.filter fun c ↦ Algebra.trace K F c = 0
  have hS0_card : S0.card = sqrtCard F := by
    have hc : S0.card = Nat.card (LinearMap.ker (Algebra.trace K F)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine congrArg Finset.card (Finset.ext fun c ↦ ?_)
      simp [S0]
    rw [hc, natCard_ker_trace_halfSubfield hq]
  have hterm (c : F) :
      ((-1 : ℂ) ^ (c • (1 : GeneralLinearGroup (Fin 3) F).1 +
          halfFrobenius hq c •
            (1 : GeneralLinearGroup (Fin 3) F).1.sigmaConjTranspose (halfFrobenius hq)).rank *
        (sqrtCard F : ℂ) ^ (6 - (c • (1 : GeneralLinearGroup (Fin 3) F).1 +
          halfFrobenius hq c •
            (1 : GeneralLinearGroup (Fin 3) F).1.sigmaConjTranspose (halfFrobenius hq)).rank)) =
      if c ∈ S0 then (sqrtCard F : ℂ) ^ 6 else -(sqrtCard F : ℂ) ^ 3 := by
    have hmat : c • (1 : GeneralLinearGroup (Fin 3) F).1 +
        halfFrobenius hq c •
          (1 : GeneralLinearGroup (Fin 3) F).1.sigmaConjTranspose (halfFrobenius hq) =
        (c + c ^ sqrtCard F) • (1 : Matrix (Fin 3) (Fin 3) F) := by
      change c • (1 : Matrix (Fin 3) (Fin 3) F) +
          halfFrobenius hq c • (1 : Matrix (Fin 3) (Fin 3) F).sigmaConjTranspose
            (halfFrobenius hq).toRingHom = _
      rw [Matrix.sigmaConjTranspose_one (halfFrobenius hq).toRingHom, halfFrobenius_apply, add_smul]
    rw [hmat]
    by_cases hc : c ∈ S0
    · have htr : c + c ^ sqrtCard F = 0 :=
        (trace_halfSubfield_eq_zero_iff hq).mp (Finset.mem_filter.mp hc).2
      simp [hc, htr]
    · have htr : c + c ^ sqrtCard F ≠ 0 := fun h0 ↦
        hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (trace_halfSubfield_eq_zero_iff hq).mpr h0⟩)
      have hdet : IsUnit ((c + c ^ sqrtCard F) • (1 : Matrix (Fin 3) (Fin 3) F)).det := by
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, isUnit_iff_ne_zero]
        exact pow_ne_zero 3 htr
      have hrk : ((c + c ^ sqrtCard F) • (1 : Matrix (Fin 3) (Fin 3) F)).rank = 3 :=
        (Matrix.rank_of_isUnit _ (Matrix.isUnit_iff_isUnit_det _ |>.mpr hdet)).trans
          (Fintype.card_fin 3)
      simp only [hc, hrk, ↓reduceIte]
      ring
  simp_rw [hterm] at hsum
  have hrhs_eval : (∑ c : F, if c ∈ S0 then (sqrtCard F : ℂ) ^ 6 else -(sqrtCard F : ℂ) ^ 3) =
      (sqrtCard F : ℂ) * (sqrtCard F : ℂ) ^ 6 -
        ((Fintype.card F : ℂ) - (sqrtCard F : ℂ)) * (sqrtCard F : ℂ) ^ 3 := by
    have hite (c : F) :
        (if c ∈ S0 then (sqrtCard F : ℂ) ^ 6 else -(sqrtCard F : ℂ) ^ 3) =
          -(sqrtCard F : ℂ) ^ 3 +
            if c ∈ S0 then (sqrtCard F : ℂ) ^ 6 + (sqrtCard F : ℂ) ^ 3 else 0 := by
      split_ifs <;> ring
    simp_rw [hite]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hS0_card]
    ring
  rw [hrhs_eval, ← sqrtCard_sq hq, Nat.cast_pow] at hsum
  let rZ : ℤ := sqrtCard F
  let N1 : ℕ := ratPointCount (1 : GeneralLinearGroup (Fin 3) F)
  have hr2 : 2 ≤ sqrtCard F := two_le_sqrtCard hq
  have hsumZ : ((rZ ^ 2 * (1 + (rZ ^ 2 - 1) * (N1 : ℤ)) : ℤ) : ℂ) =
      ((rZ * rZ ^ 6 - (rZ ^ 2 - rZ) * rZ ^ 3 : ℤ) : ℂ) := by
    dsimp only [rZ, N1]
    push_cast
    exact hsum
  have heqZ : rZ ^ 2 * (1 + (rZ ^ 2 - 1) * (N1 : ℤ)) = rZ * rZ ^ 6 - (rZ ^ 2 - rZ) * rZ ^ 3 :=
    Int.cast_injective hsumZ
  have hfac_ne : rZ ^ 2 * (rZ ^ 2 - 1) ≠ 0 := by
    have : 2 ≤ rZ := by omega
    exact mul_ne_zero (pow_ne_zero 2 (by omega)) (by nlinarith)
  have hlinZ : (rZ ^ 2 * (rZ ^ 2 - 1)) * (N1 : ℤ) = (rZ ^ 2 * (rZ ^ 2 - 1)) * (rZ ^ 3 + 1) := by
    linear_combination heqZ
  have hN1Z : (N1 : ℤ) = rZ ^ 3 + 1 := mul_left_cancel₀ hfac_ne hlinZ
  have hN1 : N1 = sqrtCard F ^ 3 + 1 := by
    dsimp only [rZ] at hN1Z
    exact Int.ofNat.inj (by simpa using hN1Z)
  exact hN1

/-- On any Hermitian curve `C_A`, every `𝔽_q`-rational point is an inflexion
(`ratInflexionPoints A = curveRatPoints A`). -/
theorem ratInflexionPoints_eq_curveRatPoints_of_isHermitianCurve (hq : IsSquare (Fintype.card F))
    {A : GeneralLinearGroup (Fin 3) F} (hA : IsHermitianCurve hq A) :
    ratInflexionPoints A = curveRatPoints A := by
  obtain ⟨T, hT⟩ := areProjectivelyEquivalentCurve_iff.mp
    ((isHermitianCurve_iff_areProjectivelyEquivalentCurve_one hq A).mp hA)
  have h1 : ratInflexionPoints (1 : GeneralLinearGroup (Fin 3) F) =
      curveRatPoints (1 : GeneralLinearGroup (Fin 3) F) := by
    refine Set.Subset.antisymm (ratInflexionPoints_subset_curveRatPoints _) fun P hP ↦ ?_
    have hP' : P ∈ curvePoints F (1 : GeneralLinearGroup (Fin 3) F) := by
      rwa [← curveRatPoints_def]
    rw [mem_ratInflexionPoints_iff, isRatInflexion_iff,
      isInflexion_iff_tangentResidualMap_eq_self F hq 1 hP',
      tangentResidualMap_eq_generalLinearProjectivizationEquiv]
    have ht1 : tangentMatrix hq (1 : GeneralLinearGroup (Fin 3) F) = 1 := by
      apply Units.ext
      rw [val_tangentMatrix]
      change (1 : Matrix (Fin 3) (Fin 3) F) *
          (1 : Matrix (Fin 3) (Fin 3) F).sigmaConjTranspose (halfFrobenius hq).toRingHom = 1
      rw [Matrix.one_mul, Matrix.sigmaConjTranspose_one]
    rw [ht1]
    induction P using Projectivization.ind with | h u hu => simp
  rw [← hT.image_ratInflexionPoints hq, h1, hT.image_curveRatPoints hq]

/-- Every Hermitian curve `C_A` has exact curve type `(√q³ + 1, √q³ + 1)`. -/
theorem curveType_of_isHermitianCurve (hq : IsSquare (Fintype.card F))
    {A : GeneralLinearGroup (Fin 3) F} (hA : IsHermitianCurve hq A) :
    curveType A = (sqrtCard F ^ 3 + 1, sqrtCard F ^ 3 + 1) := by
  rw [curveType_def, ratPointCount_of_isHermitianCurve hq hA, ratInflexionCount_def,
    ratInflexionPoints_eq_curveRatPoints_of_isHermitianCurve hq hA, ← ratPointCount_def,
    ratPointCount_of_isHermitianCurve hq hA]

end CongruenceAndHermitianType

end Papers.arxiv_2610_09672
