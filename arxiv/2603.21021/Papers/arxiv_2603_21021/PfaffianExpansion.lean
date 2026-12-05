module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Mona Gatzweiler, Álvaro Gutiérrez, Christian Krattenthaler, Nishu
   Kumari, Markus Reibnegger, Marcus Schönfelder, Atsuro Yoshida, "More minor summation
   formulae", arXiv:2603.21021, https://arxiv.org/abs/2603.21021. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21021.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Pfaffian Minor Summation Formulae for Block Skew-Symmetric Products

Formalization of Theorem 4 (`\label{thm:main2}`, `\label{eq:4}`), Remarks 5--6, and Section 3
(Lemma 10, `\label{lem:2}`, `\label{eq:6}`) of Chern et al., *More minor summation formulae*
(`minorsum.tex`, lines 322--368 and 642--766):

1. **Block factorization and alternating property**:
   `mul_sub_mul_transpose_eq_fromBlocks` factors
   `A * X * Bᵀ - B * Xᵀ * Aᵀ = C * fromBlocks 0 X (-Xᵀ) 0 * Cᵀ` for
   `C := Matrix.of fun i ↦ Sum.elim (A i) (B i)` (Remark 6), yielding
   `isAlternating_mul_sub_mul_transpose` over any commutative ring `R`.
2. **Even-size Pfaffian expansion (`\label{thm:main2}`, `\label{eq:4}`)**:
   `evenPfaffian_mul_sub_mul_transpose` proves
   `evenPfaffian hm (A * X * Bᵀ - B * Xᵀ * Aᵀ) = (-1 : R) ^ (m / 2).choose 2 * minorSumF A B X hm`
   by identifying both sides as alternating `R`-multilinear forms on the rows of `(A | B)` and
   evaluating on standard basis tuples via `Module.Basis.ext_alternating`,
   `evenPfaffian_blockAntiDiag`, and Cayley's identity
   (`IsAlternating.evenPfaffian_sq_eq_det`) combined with zero-block determinant vanishing.
3. **Identity specialization (Remark 5)**:
   `minorSumF_one` and `evenPfaffian_mul_transpose_sub` specialize `X = 1` to the
   Pfaffian Cauchy--Binet minor sum `∑_{|I| = m/2} det (A^I B^I)`.
4. **Odd-size cofactor Pfaffian expansion (`\label{lem:2}`, `\label{eq:6}`)**:
   `sum_rowSum_mul_principalSubPfaffian_eraseSingle` proves
   `∑ i, (-1)^i * A.rowSum i * (A * X * Bᵀ - B * Xᵀ * Aᵀ).principalSubPfaffian (eraseSingle hm i)`
   `= (-1) ^ ((m - 1) / 2).choose 2 * minorSumG A B X hm` via `AlternatingMap.wedge` and
   `det_prependOnesCol_eq_sum`.
5. **Non-vacuity witnesses**:
   Concrete `[Nontrivial R]` evaluations for `m = 2, n = 2`, `m = 4, n = 3`, and `m = 3, n = 2`
   verifying both sides independently with nonzero outputs.

## Main declarations

* `mul_sub_mul_transpose_eq_fromBlocks`, `isAlternating_mul_sub_mul_transpose`
* `evenPfaffian_mul_sub_mul_transpose`
* `minorSumF_one`, `evenPfaffian_mul_transpose_sub`
* `sum_rowSum_mul_principalSubPfaffian_eraseSingle`
* `evenPfaffian_mul_sub_mul_transpose_nontrivial_fin_two`,
  `evenPfaffian_mul_sub_mul_transpose_nontrivial_fin_four`,
  `sum_rowSum_mul_principalSubPfaffian_eraseSingle_nontrivial_fin_three`

## Source correspondence

* `minorsum.tex`:
  - Theorem 4, `\label{thm:main2}` (`\label{eq:4}`): `evenPfaffian_mul_sub_mul_transpose`
  - Remark 5 (`X = Id_n`): `minorSumF_one`, `evenPfaffian_mul_transpose_sub`
  - Remark 6 (block factorization): `mul_sub_mul_transpose_eq_fromBlocks`,
    `isAlternating_mul_sub_mul_transpose`
  - Lemma 10, `\label{lem:2}` (`\label{eq:6}`): `sum_rowSum_mul_principalSubPfaffian_eraseSingle`

-/

@[expose] public section

namespace Papers.arxiv_2603_21021

open Matrix

/-! ### 1. Block Factorization and Alternating Property -/

section BlockFactorization

private theorem isAlternating_fromBlocks_antiDiag {β R : Type*} [Ring R] (X : Matrix β β R) :
    (fromBlocks (0 : Matrix β β R) X (-Xᵀ) 0).IsAlternating :=
  isAlternating_iff.mpr
    ⟨by simp [fromBlocks_transpose, fromBlocks_neg], by rintro (a | a) <;> simp⟩

/-- Block factorization of `A * X * Bᵀ - B * Xᵀ * Aᵀ` as `C * fromBlocks 0 X (-Xᵀ) 0 * Cᵀ`,
where `C := Matrix.of fun i ↦ Sum.elim (A i) (B i)` concatenates `A` and `B` horizontally. -/
theorem mul_sub_mul_transpose_eq_fromBlocks {α β R : Type*} [Fintype β] [Ring R]
    (A B : Matrix α β R) (X : Matrix β β R) :
    A * X * Bᵀ - B * Xᵀ * Aᵀ =
      (Matrix.of fun i ↦ Sum.elim (A i) (B i)) *
        fromBlocks (0 : Matrix β β R) X (-Xᵀ) 0 *
        (Matrix.of fun i ↦ Sum.elim (A i) (B i))ᵀ := by
  ext i k
  simp only [Matrix.sub_apply, Matrix.mul_apply, transpose_apply, of_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
    mul_zero, Finset.sum_const_zero, zero_add, Matrix.neg_apply, mul_neg,
    Finset.sum_neg_distrib, neg_mul, sub_eq_add_neg, add_comm]

/-- For arbitrary matrices `A, B : Matrix α β R` and `X : Matrix β β R` over a commutative ring
`R`, `A * X * Bᵀ - B * Xᵀ * Aᵀ` is alternating (`Mᵀ = -M` and zero diagonal). -/
theorem isAlternating_mul_sub_mul_transpose {α β R : Type*} [Fintype β] [CommRing R]
    (A B : Matrix α β R) (X : Matrix β β R) :
    (A * X * Bᵀ - B * Xᵀ * Aᵀ).IsAlternating := by
  rw [mul_sub_mul_transpose_eq_fromBlocks]
  let C : Matrix α (β ⊕ β) R := Matrix.of fun i ↦ Sum.elim (A i) (B i)
  have hcongr :
      C * fromBlocks (0 : Matrix β β R) X (-Xᵀ) 0 * Cᵀ =
        (Cᵀ)ᵀ * fromBlocks (0 : Matrix β β R) X (-Xᵀ) 0 * Cᵀ := by
    rw [transpose_transpose]
  rw [hcongr]
  exact (isAlternating_fromBlocks_antiDiag X).congr Cᵀ

end BlockFactorization

/-! ### 2. Alternating-Form Infrastructure and Canonical Basis Reduction -/

section AlternatingInfrastructure

private def leftMat {m n : ℕ} {R : Type*} (v : Fin m → (Fin n ⊕ Fin n → R)) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ v i (.inl j)

private def rightMat {m n : ℕ} {R : Type*} (v : Fin m → (Fin n ⊕ Fin n → R)) :
    Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ v i (.inr j)

private theorem leftMat_sumElim {m n : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin n) R) :
    leftMat (fun i ↦ Sum.elim (A i) (B i)) = A := rfl

private theorem rightMat_sumElim {m n : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin n) R) :
    rightMat (fun i ↦ Sum.elim (A i) (B i)) = B := rfl

private def altMat {m n : ℕ} {R : Type*} [CommRing R]
    (v : Fin m → (Fin n ⊕ Fin n → R)) (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin m) (Fin m) R :=
  leftMat v * X * (rightMat v)ᵀ - rightMat v * Xᵀ * (leftMat v)ᵀ

private theorem altMat_eq_fromBlocks {m n : ℕ} {R : Type*} [CommRing R]
    (v : Fin m → (Fin n ⊕ Fin n → R)) (X : Matrix (Fin n) (Fin n) R) :
    altMat v X =
      Matrix.of v * fromBlocks (0 : Matrix (Fin n) (Fin n) R) X (-Xᵀ) 0 * (Matrix.of v)ᵀ := by
  have hv : (Matrix.of fun i ↦ Sum.elim (leftMat v i) (rightMat v i)) = Matrix.of v := by
    ext i (j | j) <;> rfl
  simpa [altMat, hv] using mul_sub_mul_transpose_eq_fromBlocks (leftMat v) (rightMat v) X

private theorem pfaffian_submatrix_altMat {m n p : ℕ} {R : Type*} [CommRing R]
    (v : Fin m → (Fin n ⊕ Fin n → R)) (X : Matrix (Fin n) (Fin n) R) (g : Fin (2 * p) → Fin m) :
    ((altMat v X).submatrix g g).pfaffian =
      AlternatingMap.dividedPow (isAlternating_fromBlocks_antiDiag X).toAlternatingMap p
        (v ∘ g) := by
  let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := fromBlocks 0 X (-Xᵀ) 0
  have hJ : J.IsAlternating := isAlternating_fromBlocks_antiDiag X
  let D : Matrix (Fin (2 * p)) (Fin n ⊕ Fin n) R := Matrix.of (v ∘ g)
  let M : Matrix (Fin (2 * p)) (Fin (2 * p)) R := (altMat v X).submatrix g g
  have hM_alt : M.IsAlternating :=
    (isAlternating_mul_sub_mul_transpose (leftMat v) (rightMat v) X).submatrix g
  have hM_eq : M = D * J * Dᵀ := by
    ext a b
    simp only [M, submatrix_apply, altMat_eq_fromBlocks, Matrix.mul_apply, transpose_apply,
      of_apply, D, Function.comp_apply, J]
  have hpull : hM_alt.toAlternatingMap = hJ.toAlternatingMap.compLinearMap Dᵀ.mulVecLin := by
    ext u
    rw [IsAlternating.toAlternatingMap_apply, AlternatingMap.compLinearMap_apply,
      IsAlternating.toAlternatingMap_apply, mulVecLin_apply]
    calc u 0 ⬝ᵥ M *ᵥ u 1
        = u 0 ⬝ᵥ (D * (J * Dᵀ)) *ᵥ u 1 := by rw [hM_eq, Matrix.mul_assoc]
      _ = u 0 ⬝ᵥ D *ᵥ (J *ᵥ (Dᵀ *ᵥ u 1)) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = (u 0 ᵥ* D) ⬝ᵥ J *ᵥ (Dᵀ *ᵥ u 1) := dotProduct_mulVec _ _ _
      _ = (Dᵀ *ᵥ u 0) ⬝ᵥ J *ᵥ (Dᵀ *ᵥ u 1) := by rw [← mulVec_transpose D (u 0)]
  have hsingle : (fun i : Fin (2 * p) ↦ Dᵀ.mulVecLin (Pi.single i 1)) = v ∘ g := by
    ext i x
    simp [D]
    rfl
  rw [← hM_alt.pfaffian_eq_pfaffian, hM_alt.pfaffian_def, hpull,
    ← AlternatingMap.dividedPow_compLinearMap, AlternatingMap.compLinearMap_apply, hsingle]

private theorem wedge_one_left_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    ∀ {l : ℕ} (α : M [⋀^Fin 1]→ₗ[R] R) (ψ : M [⋀^Fin l]→ₗ[R] R) (v : Fin (l + 1) → M),
      (AlternatingMap.wedge α ψ).domDomCongr (finCongr (Nat.add_comm 1 l)) v =
        ∑ j : Fin (l + 1), (-1 : R) ^ (j : ℕ) * (α ![v j] * ψ (v ∘ j.succAbove))
  | 0, α, ψ, v => by
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, AlternatingMap.domDomCongr_apply,
      AlternatingMap.wedge_zero_deg_right_apply]
    congr 1
    · exact congrArg α (funext fun i ↦ by fin_cases i; rfl)
    · exact congrArg ψ (Subsingleton.elim _ _)
  | l + 1, α, ψ, v => by
    let w : Fin ((0 + 1) + l) → M := Fin.tail v ∘ finCongr (Nat.add_comm 1 l)
    have hc := congr($(AlternatingMap.curryLeft_wedge α ψ (v 0)) w)
    simp only [AlternatingMap.curryLeft_apply_apply, add_apply,
      AlternatingMap.domDomCongr_apply, AlternatingMap.wedge_zero_deg_left_apply,
      zero_add, pow_one, neg_one_smul, neg_apply] at hc
    have hlhs :
        (AlternatingMap.wedge α ψ).domDomCongr (finCongr (Nat.add_comm 1 (l + 1))) v =
          AlternatingMap.wedge α ψ (Matrix.vecCons (v 0) w) := by
      rw [AlternatingMap.domDomCongr_apply]
      refine congrArg (AlternatingMap.wedge α ψ) (funext fun i ↦ ?_)
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        simp only [Function.comp_apply, Matrix.cons_val_succ, w, Fin.tail]
        exact congrArg v (Fin.ext (by simp))
    rw [hlhs, hc]
    have h0 : α (Matrix.vecCons (v 0) 0) = α ![v 0] :=
      congrArg α (funext fun i ↦ by fin_cases i; rfl)
    have htail :
        (w ∘ ⇑(finCongr (show 0 + (l + 1) = (0 + 1) + l by omega))) ∘ Fin.natAdd 0 =
          v ∘ (0 : Fin (l + 2)).succAbove := by
      ext i
      simp only [Function.comp_apply, w, Fin.tail, Fin.succAbove_zero]
      exact congrArg v (Fin.ext (by simp))
    have hrec := wedge_one_left_apply α (ψ.curryLeft (v 0)) (Fin.tail v)
    have htail2 :
        AlternatingMap.wedge α (ψ.curryLeft (v 0)) w =
          (AlternatingMap.wedge α (ψ.curryLeft (v 0))).domDomCongr
            (finCongr (Nat.add_comm 1 l)) (Fin.tail v) :=
      rfl
    rw [h0, htail, htail2, hrec, Fin.sum_univ_succ (f := fun j : Fin (l + 2) ↦
      (-1 : R) ^ (j : ℕ) * (α ![v j] * ψ (v ∘ j.succAbove)))]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvj : Fin.tail v j = v j.succ := rfl
    have hψ : (ψ.curryLeft (v 0)) (Fin.tail v ∘ j.succAbove) = ψ (v ∘ j.succ.succAbove) := by
      rw [AlternatingMap.curryLeft_apply_apply]
      refine congrArg ψ (funext fun k ↦ ?_)
      cases k using Fin.cases with
      | zero => simp [Matrix.vecCons]
      | succ k =>
        simp only [Matrix.cons_val_succ, Function.comp_apply, Fin.tail]
        exact congrArg v (Fin.succ_succAbove_succ j k).symm
    rw [hvj, hψ]
    ring

private def colIdx {m n p q : ℕ} (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) (hpq : p + q = m) : Fin m → Fin n ⊕ Fin n :=
  fun c ↦
    if hc : c.1 < p then .inl (I.val.orderEmbOfFin I.prop ⟨c.1, hc⟩)
    else .inr (J.val.orderEmbOfFin J.prop ⟨c.1 - p, by omega⟩)

private theorem colIdx_injective {m n p q : ℕ} (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) (hpq : p + q = m) :
    Function.Injective (colIdx I J hpq) := by
  intro c₁ c₂ h
  by_cases h₁ : c₁.1 < p <;> by_cases h₂ : c₂.1 < p
  · simp only [colIdx, h₁, h₂, ↓reduceDIte] at h
    have h' := (I.val.orderEmbOfFin I.prop).injective (Sum.inl.inj h)
    exact Fin.ext (by simpa using congrArg Fin.val h')
  · simp only [colIdx, h₁, h₂, ↓reduceDIte] at h
    cases h
  · simp only [colIdx, h₁, h₂, ↓reduceDIte] at h
    cases h
  · simp only [colIdx, h₁, h₂, ↓reduceDIte] at h
    have h' := (J.val.orderEmbOfFin J.prop).injective (Sum.inr.inj h)
    have hval := congrArg Fin.val h'
    dsimp at hval
    exact Fin.ext (by omega)

private theorem mem_range_colIdx_inl {m n p q : ℕ} (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) (hpq : p + q = m) (x : Fin n) :
    Sum.inl x ∈ Set.range (colIdx I J hpq) ↔ x ∈ I.val := by
  constructor
  · rintro ⟨c, hc⟩
    by_cases hcp : c.1 < p
    · simp only [colIdx, hcp, ↓reduceDIte] at hc
      rw [← Sum.inl.inj hc]
      exact Finset.orderEmbOfFin_mem I.val I.prop _
    · simp only [colIdx, hcp, ↓reduceDIte] at hc
      cases hc
  · intro hx
    obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I x).mpr hx
    refine ⟨⟨a.1, by omega⟩, ?_⟩
    simp only [colIdx, a.isLt, ↓reduceDIte]
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at ha
    exact congrArg Sum.inl ha

private theorem mem_range_colIdx_inr {m n p q : ℕ} (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) (hpq : p + q = m) (y : Fin n) :
    Sum.inr y ∈ Set.range (colIdx I J hpq) ↔ y ∈ J.val := by
  constructor
  · rintro ⟨c, hc⟩
    by_cases hcp : c.1 < p
    · simp only [colIdx, hcp, ↓reduceDIte] at hc
      cases hc
    · simp only [colIdx, hcp, ↓reduceDIte] at hc
      rw [← Sum.inr.inj hc]
      exact Finset.orderEmbOfFin_mem J.val J.prop _
  · intro hy
    obtain ⟨b, hb⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J y).mpr hy
    refine ⟨⟨p + b.1, by omega⟩, ?_⟩
    have hnot : ¬ (p + b.1 < p) := by omega
    simp only [colIdx, hnot, ↓reduceDIte]
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at hb
    refine congrArg Sum.inr ?_
    simpa [Nat.add_sub_cancel_left] using hb

private def colProjLinear {m n p q : ℕ} (R : Type*) [CommRing R]
    (I : Set.powersetCard (Fin n) p) (J : Set.powersetCard (Fin n) q) (hpq : p + q = m) :
    (Fin n ⊕ Fin n → R) →ₗ[R] (Fin m → R) where
  toFun u c := u (colIdx I J hpq c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem detRowAlternating_comp_colProjLinear {m n p q : ℕ} {R : Type*} [CommRing R]
    (I : Set.powersetCard (Fin n) p) (J : Set.powersetCard (Fin n) q) (hpq : p + q = m)
    (v : Fin m → (Fin n ⊕ Fin n → R)) :
    (Matrix.detRowAlternating.compLinearMap (colProjLinear R I J hpq)) v =
      (colConcat (leftMat v) (rightMat v) I J hpq).det := by
  rw [AlternatingMap.compLinearMap_apply]
  change (Matrix.of fun i ↦ colProjLinear R I J hpq (v i)).det = _
  congr 1
  ext i c
  simp only [of_apply, colProjLinear, LinearMap.coe_mk, AddHom.coe_mk, colConcat_apply, colIdx]
  split_ifs <;> rfl

private theorem ext_alternating_colIdx {m n : ℕ} {R : Type*} [CommRing R]
    {φ ψ : (Fin n ⊕ Fin n → R) [⋀^Fin m]→ₗ[R] R}
    (h : ∀ {p q : ℕ} (R₀ : Set.powersetCard (Fin n) p) (S₀ : Set.powersetCard (Fin n) q)
      (hpq : p + q = m),
      φ (fun i ↦ Pi.basisFun R (Fin n ⊕ Fin n) (colIdx R₀ S₀ hpq i)) =
        ψ (fun i ↦ Pi.basisFun R (Fin n ⊕ Fin n) (colIdx R₀ S₀ hpq i))) :
    φ = ψ := by
  classical
  refine Module.Basis.ext_alternating (Pi.basisFun R (Fin n ⊕ Fin n)) fun f hf ↦ ?_
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  let T : Finset (Fin (n + n)) := Finset.univ.image (e ∘ f)
  have hT : T.card = m := by
    rw [Finset.card_image_of_injective _ (e.injective.comp hf), Finset.card_fin]
  let R₀set : Finset (Fin n) := Finset.univ.filter fun j ↦ e (.inl j) ∈ T
  let S₀set : Finset (Fin n) := Finset.univ.filter fun j ↦ e (.inr j) ∈ T
  let R₀ : Set.powersetCard (Fin n) R₀set.card := ⟨R₀set, rfl⟩
  let S₀ : Set.powersetCard (Fin n) S₀set.card := ⟨S₀set, rfl⟩
  have hpq : R₀set.card + S₀set.card = m := by
    have hL : R₀set.card = (T.filter fun x : Fin (n + n) ↦ x.1 < n).card := by
      refine Finset.card_bij (fun j _ ↦ e (.inl j)) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ Sum.inl.inj (e.injective h)) (fun x hx ↦ ?_)
      · simp only [R₀set, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj, by simp [e]⟩
      · simp only [Finset.mem_filter] at hx
        obtain ⟨hxT, hxlt⟩ := hx
        refine ⟨⟨x.1, hxlt⟩, ?_, ?_⟩
        · simp only [R₀set, Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [show e (.inl ⟨x.1, hxlt⟩) = x from Fin.ext (by simp [e])]
        · exact Fin.ext (by simp [e])
    have hR : S₀set.card = (T.filter fun x : Fin (n + n) ↦ ¬ x.1 < n).card := by
      refine Finset.card_bij (fun j _ ↦ e (.inr j)) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ Sum.inr.inj (e.injective h)) (fun x hx ↦ ?_)
      · simp only [S₀set, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj, by simp [e]⟩
      · simp only [Finset.mem_filter] at hx
        obtain ⟨hxT, hxge⟩ := hx
        have hxlt : x.1 - n < n := by have := x.isLt; omega
        refine ⟨⟨x.1 - n, hxlt⟩, ?_, ?_⟩
        · simp only [S₀set, Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [show e (.inr ⟨x.1 - n, hxlt⟩) = x from Fin.ext (by dsimp [e]; omega)]
        · exact Fin.ext (by dsimp [e]; omega)
    rw [hL, hR, Finset.card_filter_add_card_filter_not, hT]
  let g : Fin m → Fin n ⊕ Fin n := colIdx R₀ S₀ hpq
  have hg : Function.Injective g := colIdx_injective R₀ S₀ hpq
  have hmono : StrictMono (e ∘ g) := by
    intro c₁ c₂ hc
    have h12 : c₁.1 < c₂.1 := hc
    dsimp only [Function.comp_apply, g, colIdx]
    by_cases h₁ : c₁.1 < R₀set.card <;> by_cases h₂ : c₂.1 < R₀set.card
    · simp only [h₁, h₂, ↓reduceDIte, e, finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd]
      exact (R₀.val.orderEmbOfFin R₀.prop).strictMono
        (Fin.mk_lt_mk.mpr h12 : (⟨c₁.1, h₁⟩ : Fin R₀set.card) < ⟨c₂.1, h₂⟩)
    · simp only [h₁, h₂, ↓reduceDIte, e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      have := (R₀.val.orderEmbOfFin R₀.prop ⟨c₁.1, h₁⟩).isLt
      omega
    · omega
    · simp only [h₁, h₂, ↓reduceDIte, e, finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd]
      have hsub := (S₀.val.orderEmbOfFin S₀.prop).strictMono
        (Fin.mk_lt_mk.mpr (by omega) :
          (⟨c₁.1 - R₀set.card, by omega⟩ : Fin S₀set.card) < ⟨c₂.1 - R₀set.card, by omega⟩)
      change (S₀.val.orderEmbOfFin S₀.prop ⟨c₁.1 - R₀set.card, by omega⟩ : ℕ) <
        (S₀.val.orderEmbOfFin S₀.prop ⟨c₂.1 - R₀set.card, by omega⟩ : ℕ) at hsub
      omega
  have himg : ∀ c : Fin m, (e ∘ g) c ∈ T := fun c ↦ by
    dsimp only [Function.comp_apply, g, colIdx]
    split_ifs with hc
    · exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem R₀set rfl ⟨c.1, hc⟩)).2
    · exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S₀set rfl ⟨c.1 - R₀set.card, _⟩)).2
  have hemb : e ∘ g = T.orderEmbOfFin hT := Finset.orderEmbOfFin_unique hT himg hmono
  have hrange : Set.range f = Set.range g := by
    apply Set.image_injective.mpr e.injective
    rw [← Set.range_comp, ← Set.range_comp, hemb, Finset.range_orderEmbOfFin,
      show T = Finset.univ.image (e ∘ f) from rfl, Finset.coe_image, Finset.coe_univ,
      Set.image_univ]
  let ef : Fin m ≃ Set.range f := Equiv.ofInjective f hf
  let eg : Fin m ≃ Set.range g := Equiv.ofInjective g hg
  let efg : Set.range f ≃ Set.range g :=
    { toFun := fun x ↦ ⟨x.1, hrange ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hrange.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let σ : Equiv.Perm (Fin m) := ef.trans (efg.trans eg.symm)
  have hcomp : f = g ∘ σ := by
    ext i
    have hi := congrArg Subtype.val (eg.apply_symm_apply (efg (ef i)))
    exact hi.symm
  have hv : (fun i ↦ Pi.basisFun R (Fin n ⊕ Fin n) (f i)) =
      (fun i ↦ Pi.basisFun R (Fin n ⊕ Fin n) (g i)) ∘ σ := by
    ext i x
    simp [hcomp]
  rw [hv, φ.map_perm, ψ.map_perm, h R₀ S₀ hpq]

private theorem det_colConcat_basis_colIdx {m n p q p' q' : ℕ} {R : Type*} [CommRing R]
    (R₀ : Set.powersetCard (Fin n) p) (S₀ : Set.powersetCard (Fin n) q) (hpq : p + q = m)
    (I : Set.powersetCard (Fin n) p') (J : Set.powersetCard (Fin n) q') (hpq' : p' + q' = m) :
    (colConcat
      (leftMat (fun i ↦ Pi.basisFun R (Fin n ⊕ Fin n) (colIdx R₀ S₀ hpq i)))
      (rightMat (fun i ↦ Pi.basisFun R (Fin n ⊕ Fin n) (colIdx R₀ S₀ hpq i)))
      I J hpq').det = if I.val = R₀.val ∧ J.val = S₀.val then 1 else 0 := by
  let v₀ : Fin m → (Fin n ⊕ Fin n → R) :=
    fun i ↦ Pi.basisFun R (Fin n ⊕ Fin n) (colIdx R₀ S₀ hpq i)
  change (colConcat (leftMat v₀) (rightMat v₀) I J hpq').det = _
  have hentry (i c : Fin m) :
      colConcat (leftMat v₀) (rightMat v₀) I J hpq' i c =
        if colIdx I J hpq' c = colIdx R₀ S₀ hpq i then 1 else 0 := by
    by_cases hc : c.1 < p'
    · simp only [colConcat_apply, hc, ↓reduceDIte, leftMat, of_apply, v₀, Pi.basisFun_apply]
      rw [Pi.single_apply,
        show Sum.inl (I.val.orderEmbOfFin I.prop ⟨c.1, hc⟩) = colIdx I J hpq' c by
          simp [colIdx, hc],
        eq_comm]
    · simp only [colConcat_apply, hc, ↓reduceDIte, rightMat, of_apply, v₀, Pi.basisFun_apply]
      rw [Pi.single_apply,
        show Sum.inr (J.val.orderEmbOfFin J.prop ⟨c.1 - p', by omega⟩) = colIdx I J hpq' c by
          simp [colIdx, hc],
        eq_comm]
  split_ifs with hIJ
  · obtain ⟨hI, hJ⟩ := hIJ
    have hp_eq : p' = p := by rw [← I.prop, hI, R₀.prop]
    have hq_eq : q' = q := by rw [← J.prop, hJ, S₀.prop]
    subst hp_eq hq_eq
    have hI' : I = R₀ := Subtype.ext hI
    have hJ' : J = S₀ := Subtype.ext hJ
    subst hI' hJ'
    have hone : colConcat (leftMat v₀) (rightMat v₀) I J hpq' = 1 := by
      ext i c
      rw [hentry, Matrix.one_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((colIdx_injective I J hpq').eq_iff.mp h1) (fun heq ↦ h2 heq.symm)
      · exact absurd ((colIdx_injective I J hpq').eq_iff.mpr h2.symm) h1
      · rfl
    rw [hone, det_one]
  · have hnot : ¬ Set.range (colIdx R₀ S₀ hpq) ⊆ Set.range (colIdx I J hpq') := by
      intro hsub
      have hRI : R₀.val ⊆ I.val := fun x hx ↦
        (mem_range_colIdx_inl I J hpq' x).mp (hsub ((mem_range_colIdx_inl R₀ S₀ hpq x).mpr hx))
      have hSJ : S₀.val ⊆ J.val := fun y hy ↦
        (mem_range_colIdx_inr I J hpq' y).mp (hsub ((mem_range_colIdx_inr R₀ S₀ hpq y).mpr hy))
      have hRc := Finset.card_le_card hRI
      have hSc := Finset.card_le_card hSJ
      rw [R₀.prop, I.prop] at hRc
      rw [S₀.prop, J.prop] at hSc
      exact hIJ ⟨(Finset.eq_of_subset_of_card_le hRI (by rw [R₀.prop, I.prop]; omega)).symm,
        (Finset.eq_of_subset_of_card_le hSJ (by rw [S₀.prop, J.prop]; omega)).symm⟩
    rw [Set.not_subset] at hnot
    obtain ⟨z, ⟨i, rfl⟩, hz⟩ := hnot
    refine Matrix.det_eq_zero_of_row_eq_zero i fun c ↦ ?_
    rw [hentry]
    have hne : colIdx I J hpq' c ≠ colIdx R₀ S₀ hpq i := fun heq ↦ hz ⟨c, heq⟩
    simp [hne]

private theorem minorSumF_basis_colIdx {m n p q : ℕ} {R : Type*} [CommRing R]
    (hm : Even m) (R₀ : Set.powersetCard (Fin n) p) (S₀ : Set.powersetCard (Fin n) q)
    (hpq : p + q = m) (X : Matrix (Fin n) (Fin n) R) :
    let v₀ : Fin m → (Fin n ⊕ Fin n → R) :=
      fun i ↦ Pi.basisFun R (Fin n ⊕ Fin n) (colIdx R₀ S₀ hpq i)
    minorSumF (leftMat v₀) (rightMat v₀) X hm =
      if hp : p = m / 2 then
        (X.submatrix (R₀.val.orderEmbOfFin (by rw [Set.powersetCard.mem_iff.mp R₀.prop, hp]))
          (S₀.val.orderEmbOfFin (by
            rw [Set.powersetCard.mem_iff.mp S₀.prop]
            obtain ⟨k, rfl⟩ := hm
            have : (k + k) / 2 = k := by omega
            omega))).det
      else 0 := by
  intro v₀
  rw [minorSumF_def]
  have hterm (I J : Set.powersetCard (Fin n) (m / 2)) :
      (X.submatrix (I.val.orderEmbOfFin I.prop) (J.val.orderEmbOfFin J.prop)).det *
          (colConcat (leftMat v₀) (rightMat v₀) I J
            (by obtain ⟨k, rfl⟩ := hm; omega)).det =
        if I.val = R₀.val ∧ J.val = S₀.val then
          (X.submatrix (I.val.orderEmbOfFin I.prop) (J.val.orderEmbOfFin J.prop)).det
        else 0 := by
    rw [det_colConcat_basis_colIdx]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ hterm I J]
  split_ifs with hp
  · have hq : q = m / 2 := by
      obtain ⟨k, rfl⟩ := hm
      have : (k + k) / 2 = k := by omega
      omega
    let I₀ : Set.powersetCard (Fin n) (m / 2) :=
      ⟨R₀.val, Set.powersetCard.mem_iff.mpr (by rw [Set.powersetCard.mem_iff.mp R₀.prop, hp])⟩
    let J₀ : Set.powersetCard (Fin n) (m / 2) :=
      ⟨S₀.val, Set.powersetCard.mem_iff.mpr (by rw [Set.powersetCard.mem_iff.mp S₀.prop, hq])⟩
    rw [Finset.sum_eq_single I₀]
    · rw [Finset.sum_eq_single J₀]
      · rw [ite_eq_left ⟨rfl, rfl⟩]
      · intro J _ hJ
        have hne : J.val ≠ S₀.val := fun heq ↦ hJ (Subtype.ext heq)
        rw [ite_eq_right (fun h ↦ hne h.2)]
      · intro hJ₀; exact absurd (Finset.mem_univ J₀) hJ₀
    · intro I _ hI
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      have hne : I.val ≠ R₀.val := fun heq ↦ hI (Subtype.ext heq)
      rw [ite_eq_right (fun h ↦ hne h.1)]
    · intro hI₀; exact absurd (Finset.mem_univ I₀) hI₀
  · refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun J _ ↦ ?_
    have hne : I.val ≠ R₀.val := fun heq ↦
      hp (by rw [← Set.powersetCard.mem_iff.mp R₀.prop, ← heq, Set.powersetCard.mem_iff.mp I.prop])
    rw [ite_eq_right (fun h ↦ hne h.1)]

private theorem minorSumG_basis_colIdx {m n p q : ℕ} {R : Type*} [CommRing R]
    (hm : Odd m) (R₀ : Set.powersetCard (Fin n) p) (S₀ : Set.powersetCard (Fin n) q)
    (hpq : p + q = m) (X : Matrix (Fin n) (Fin n) R) :
    let v₀ : Fin m → (Fin n ⊕ Fin n → R) :=
      fun i ↦ Pi.basisFun R (Fin n ⊕ Fin n) (colIdx R₀ S₀ hpq i)
    minorSumG (leftMat v₀) (rightMat v₀) X hm =
      if hp : p = (m - 1) / 2 + 1 then
        (prependOnesCol (X.submatrix
          (R₀.val.orderEmbOfFin (by rw [Set.powersetCard.mem_iff.mp R₀.prop, hp]))
          (S₀.val.orderEmbOfFin (by
            rw [Set.powersetCard.mem_iff.mp S₀.prop]
            obtain ⟨k, rfl⟩ := hm
            have : (2 * k + 1 - 1) / 2 = k := by omega
            omega)))).det
      else 0 := by
  intro v₀
  rw [minorSumG_def]
  have hterm (I : Set.powersetCard (Fin n) ((m - 1) / 2 + 1))
      (J : Set.powersetCard (Fin n) ((m - 1) / 2)) :
      (prependOnesCol (X.submatrix (I.val.orderEmbOfFin I.prop)
          (J.val.orderEmbOfFin J.prop))).det *
          (colConcat (leftMat v₀) (rightMat v₀) I J
            (by obtain ⟨k, rfl⟩ := hm; omega)).det =
        if I.val = R₀.val ∧ J.val = S₀.val then
          (prependOnesCol (X.submatrix (I.val.orderEmbOfFin I.prop)
            (J.val.orderEmbOfFin J.prop))).det
        else 0 := by
    rw [det_colConcat_basis_colIdx]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ hterm I J]
  split_ifs with hp
  · have hq : q = (m - 1) / 2 := by
      obtain ⟨k, rfl⟩ := hm
      have : (2 * k + 1 - 1) / 2 = k := by omega
      omega
    let I₀ : Set.powersetCard (Fin n) ((m - 1) / 2 + 1) :=
      ⟨R₀.val, Set.powersetCard.mem_iff.mpr (by rw [Set.powersetCard.mem_iff.mp R₀.prop, hp])⟩
    let J₀ : Set.powersetCard (Fin n) ((m - 1) / 2) :=
      ⟨S₀.val, Set.powersetCard.mem_iff.mpr (by rw [Set.powersetCard.mem_iff.mp S₀.prop, hq])⟩
    rw [Finset.sum_eq_single I₀]
    · rw [Finset.sum_eq_single J₀]
      · rw [ite_eq_left ⟨rfl, rfl⟩]
      · intro J _ hJ
        have hne : J.val ≠ S₀.val := fun heq ↦ hJ (Subtype.ext heq)
        rw [ite_eq_right (fun h ↦ hne h.2)]
      · intro hJ₀; exact absurd (Finset.mem_univ J₀) hJ₀
    · intro I _ hI
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      have hne : I.val ≠ R₀.val := fun heq ↦ hI (Subtype.ext heq)
      rw [ite_eq_right (fun h ↦ hne h.1)]
    · intro hI₀; exact absurd (Finset.mem_univ I₀) hI₀
  · refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun J _ ↦ ?_
    have hne : I.val ≠ R₀.val := fun heq ↦
      hp (by rw [← Set.powersetCard.mem_iff.mp R₀.prop, ← heq, Set.powersetCard.mem_iff.mp I.prop])
    rw [ite_eq_right (fun h ↦ hne h.1)]

private theorem evenPfaffian_reindex_finCongr {m₁ m₂ : ℕ} {R : Type*} [CommRing R]
    (h : m₁ = m₂) (hm₁ : Even m₁) (hm₂ : Even m₂) (M : Matrix (Fin m₁) (Fin m₁) R) :
    evenPfaffian hm₂ (reindex (finCongr h) (finCongr h) M) = evenPfaffian hm₁ M := by
  subst h
  simp

private theorem det_fromBlocks_antiDiag_zero_of_ne {p q : ℕ} {R : Type*} [CommRing R]
    (hne : p ≠ q) (Y : Matrix (Fin p) (Fin q) R) :
    (fromBlocks (0 : Matrix (Fin p) (Fin p) R) Y (-Yᵀ) 0).det = 0 := by
  let M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) R := fromBlocks 0 Y (-Yᵀ) 0
  change M.det = 0
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices hprod : ∏ x : Fin p ⊕ Fin q, M (σ x) x = 0 by simp [hprod]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases h : ∃ b : Fin q, ∃ b' : Fin q, σ (.inr b) = .inr b'
    · obtain ⟨b, b', hb⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ (.inr b)) (by simp [M, hb])
    · push Not at h
      have hex : ∀ b : Fin q, ∃ a : Fin p, σ (.inr b) = .inl a := fun b ↦ by
        cases hσ : σ (.inr b) with
        | inl a => exact ⟨a, rfl⟩
        | inr b' => exact absurd hσ (h b b')
      choose f hf using hex
      have hinj : Function.Injective f := fun b₁ b₂ heq ↦
        Sum.inr.inj (σ.injective ((hf b₁).trans ((congrArg Sum.inl heq).trans (hf b₂).symm)))
      have hle := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin] at hle
      omega
  · by_cases h : ∃ a : Fin p, ∃ a' : Fin p, σ (.inl a) = .inl a'
    · obtain ⟨a, a', ha⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ (.inl a)) (by simp [M, ha])
    · push Not at h
      have hex : ∀ a : Fin p, ∃ b : Fin q, σ (.inl a) = .inr b := fun a ↦ by
        cases hσ : σ (.inl a) with
        | inl a' => exact absurd hσ (h a a')
        | inr b => exact ⟨b, rfl⟩
      choose f hf using hex
      have hinj : Function.Injective f := fun a₁ a₂ heq ↦
        Sum.inl.inj (σ.injective ((hf a₁).trans ((congrArg Sum.inr heq).trans (hf a₂).symm)))
      have hle := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin] at hle
      omega

private theorem evenPfaffian_reindex_fromBlocks_zero_of_ne {m p q : ℕ} {R : Type*} [CommRing R]
    (hm : Even m) (hpq : p + q = m) (hne : p ≠ q) (Y : Matrix (Fin p) (Fin q) R) :
    evenPfaffian hm (reindex (finSumFinEquiv.trans (finCongr hpq))
      (finSumFinEquiv.trans (finCongr hpq)) (fromBlocks (0 : Matrix (Fin p) (Fin p) R) Y (-Yᵀ) 0)) =
      0 := by
  let e : Fin p ⊕ Fin q ≃ Fin m := finSumFinEquiv.trans (finCongr hpq)
  let P := MvPolynomial (Fin p × Fin q) ℤ
  let Ygen : Matrix (Fin p) (Fin q) P := Matrix.of fun a b ↦ MvPolynomial.X (a, b)
  let Mgen : Matrix (Fin m) (Fin m) P :=
    reindex e e (fromBlocks (0 : Matrix (Fin p) (Fin p) P) Ygen (-Ygenᵀ) 0)
  have hMgen_alt : Mgen.IsAlternating :=
    (isAlternating_iff.mpr
      ⟨by simp [fromBlocks_transpose, fromBlocks_neg], by rintro (a | a) <;> simp⟩).reindex e
  have hdet0 : Mgen.det = 0 := by
    have hM : Mgen =
        reindex e e (fromBlocks (0 : Matrix (Fin p) (Fin p) P) Ygen (-Ygenᵀ) 0) := rfl
    rw [hM, det_reindex_self]
    exact det_fromBlocks_antiDiag_zero_of_ne hne Ygen
  have hsq : evenPfaffian hm Mgen ^ 2 = 0 := by
    rw [IsAlternating.evenPfaffian_sq_eq_det hMgen_alt hm, hdet0]
  have hgen0 : evenPfaffian hm Mgen = 0 := sq_eq_zero_iff.mp hsq
  let φ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ab ↦ Y ab.1 ab.2)
  have hmap : Mgen.map φ =
      reindex e e (fromBlocks (0 : Matrix (Fin p) (Fin p) R) Y (-Yᵀ) 0) := by
    ext i j
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    rcases x with a | a <;> rcases y with b | b <;>
      simp [P, Mgen, Ygen, φ, reindex_apply]
  have hφ := congrArg φ hgen0
  rw [map_evenPfaffian φ hm Mgen, hmap, _root_.map_zero] at hφ
  exact hφ

private theorem altMat_basis_colIdx {m n p q : ℕ} {R : Type*} [CommRing R]
    (R₀ : Set.powersetCard (Fin n) p) (S₀ : Set.powersetCard (Fin n) q) (hpq : p + q = m)
    (X : Matrix (Fin n) (Fin n) R) :
    let v₀ : Fin m → (Fin n ⊕ Fin n → R) :=
      fun i ↦ Pi.basisFun R (Fin n ⊕ Fin n) (colIdx R₀ S₀ hpq i)
    altMat v₀ X =
      reindex (finSumFinEquiv.trans (finCongr hpq)) (finSumFinEquiv.trans (finCongr hpq))
        (fromBlocks (0 : Matrix (Fin p) (Fin p) R)
          (X.submatrix (R₀.val.orderEmbOfFin R₀.prop) (S₀.val.orderEmbOfFin S₀.prop))
          (-(X.submatrix (R₀.val.orderEmbOfFin R₀.prop) (S₀.val.orderEmbOfFin S₀.prop))ᵀ) 0) := by
  intro v₀
  let e : Fin p ⊕ Fin q ≃ Fin m := finSumFinEquiv.trans (finCongr hpq)
  let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := fromBlocks 0 X (-Xᵀ) 0
  have halt_entry (i₁ i₂ : Fin m) :
      altMat v₀ X i₁ i₂ = J (colIdx R₀ S₀ hpq i₁) (colIdx R₀ S₀ hpq i₂) := by
    rw [altMat_eq_fromBlocks]
    simp only [Matrix.mul_apply, transpose_apply, of_apply, v₀, Pi.basisFun_apply]
    rcases colIdx R₀ S₀ hpq i₁ with a₁ | b₁ <;> rcases colIdx R₀ S₀ hpq i₂ with a₂ | b₂ <;>
      simp [J, Pi.single_apply]
  ext i₁ i₂
  obtain ⟨x₁, rfl⟩ := e.surjective i₁
  obtain ⟨x₂, rfl⟩ := e.surjective i₂
  rw [halt_entry, reindex_apply, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
  have hcol_inl (a : Fin p) :
      colIdx R₀ S₀ hpq (e (.inl a)) = .inl (R₀.val.orderEmbOfFin R₀.prop a) := by
    simp [e, colIdx, a.isLt]
  have hcol_inr (b : Fin q) :
      colIdx R₀ S₀ hpq (e (.inr b)) = .inr (S₀.val.orderEmbOfFin S₀.prop b) := by
    have hnot : ¬ (p + b.1 < p) := by omega
    simp [e, colIdx, hnot]
  rcases x₁ with a₁ | b₁ <;> rcases x₂ with a₂ | b₂
  · rw [hcol_inl, hcol_inl]; simp [J]
  · rw [hcol_inl, hcol_inr]; simp [J]
  · rw [hcol_inr, hcol_inl]; simp [J]
  · rw [hcol_inr, hcol_inr]; simp [J]

end AlternatingInfrastructure

/-! ### 3. Even-Size Pfaffian Expansion and Identity Specialization -/

section Main2

/-- Even-size Pfaffian expansion: for any even `m : ℕ`, `A, B : Matrix (Fin m) (Fin n) R`, and
`X : Matrix (Fin n) (Fin n) R` over a commutative ring `R`,
`evenPfaffian hm (A * X * Bᵀ - B * Xᵀ * Aᵀ) = (-1 : R) ^ (m / 2).choose 2 * minorSumF A B X hm`. -/
theorem evenPfaffian_mul_sub_mul_transpose {m n : ℕ} {R : Type*} [CommRing R]
    (hm : Even m) (A B : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    evenPfaffian hm (A * X * Bᵀ - B * Xᵀ * Aᵀ) =
      (-1 : R) ^ (m / 2).choose 2 * minorSumF A B X hm := by
  let k := m / 2
  have hk : m = 2 * k := (Nat.mul_div_cancel' (even_iff_two_dvd.mp hm)).symm
  let e : Fin (2 * k) ≃ Fin m := finCongr hk.symm
  let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := fromBlocks 0 X (-Xᵀ) 0
  have hJ : J.IsAlternating := isAlternating_fromBlocks_antiDiag X
  let lhsAlt : (Fin n ⊕ Fin n → R) [⋀^Fin m]→ₗ[R] R :=
    (AlternatingMap.dividedPow hJ.toAlternatingMap k).domDomCongr e
  let rhsAlt : (Fin n ⊕ Fin n → R) [⋀^Fin m]→ₗ[R] R :=
    (-1 : R) ^ k.choose 2 •
      ∑ I : Set.powersetCard (Fin n) k, ∑ J' : Set.powersetCard (Fin n) k,
        (X.submatrix (I.val.orderEmbOfFin I.prop) (J'.val.orderEmbOfFin J'.prop)).det •
          Matrix.detRowAlternating.compLinearMap (colProjLinear R I J' (by omega))
  have hlhs_eval (v : Fin m → (Fin n ⊕ Fin n → R)) :
      lhsAlt v = evenPfaffian hm (altMat v X) := by
    rw [evenPfaffian_eq_of_strictMono hm (altMat v X) (f := e) (fun _ _ h ↦ h) hk,
      pfaffian_submatrix_altMat]
    rfl
  have hrhs_eval (v : Fin m → (Fin n ⊕ Fin n → R)) :
      rhsAlt v = (-1 : R) ^ k.choose 2 * minorSumF (leftMat v) (rightMat v) X hm := by
    simp only [rhsAlt, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
      detRowAlternating_comp_colProjLinear, minorSumF_def]
    dsimp only [k]
  have heq : lhsAlt = rhsAlt := by
    refine ext_alternating_colIdx fun {p q} R₀ S₀ hpq ↦ ?_
    let v₀ : Fin m → (Fin n ⊕ Fin n → R) :=
      fun i ↦ Pi.basisFun R (Fin n ⊕ Fin n) (colIdx R₀ S₀ hpq i)
    rw [hlhs_eval v₀, hrhs_eval v₀, altMat_basis_colIdx, minorSumF_basis_colIdx]
    by_cases hp : p = k
    · have hq : q = k := by omega
      subst hp hq
      let Y := X.submatrix (R₀.val.orderEmbOfFin R₀.prop) (S₀.val.orderEmbOfFin S₀.prop)
      have hre :
          reindex (finSumFinEquiv.trans (finCongr hpq)) (finSumFinEquiv.trans (finCongr hpq))
              (fromBlocks (0 : Matrix (Fin k) (Fin k) R) Y (-Yᵀ) 0) =
            reindex (finCongr hpq) (finCongr hpq)
              (reindex finSumFinEquiv finSumFinEquiv
                (fromBlocks (0 : Matrix (Fin k) (Fin k) R) Y (-Yᵀ) 0)) := by
        ext i j; rfl
      have hk2 : Even (k + k) := ⟨k, rfl⟩
      rw [hre, evenPfaffian_reindex_finCongr hpq hk2 hm, evenPfaffian_blockAntiDiag]
      simp [Y, k]
    · have hne : p ≠ q := by omega
      rw [evenPfaffian_reindex_fromBlocks_zero_of_ne hm hpq hne, dite_eq_right hp, mul_zero]
  have happ := congrArg (fun f : (Fin n ⊕ Fin n → R) [⋀^Fin m]→ₗ[R] R ↦
    f (fun i ↦ Sum.elim (A i) (B i))) heq
  rw [hlhs_eval, hrhs_eval, leftMat_sumElim, rightMat_sumElim] at happ
  exact happ

/-- Identity specialization of `minorSumF`: when `X = 1`, off-diagonal terms `I ≠ J` vanish
and `minorSumF A B 1 hm = ∑ I, (colConcat A B I I _).det`. -/
theorem minorSumF_one {m n : ℕ} {R : Type*} [CommRing R]
    (hm : Even m) (A B : Matrix (Fin m) (Fin n) R) :
    minorSumF A B (1 : Matrix (Fin n) (Fin n) R) hm =
      ∑ I : Set.powersetCard (Fin n) (m / 2),
        (colConcat A B I I (by obtain ⟨k, rfl⟩ := hm; omega)).det := by
  rw [minorSumF_def]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.sum_eq_single I]
  · have hone :
        (1 : Matrix (Fin n) (Fin n) R).submatrix
            (I.val.orderEmbOfFin I.prop) (I.val.orderEmbOfFin I.prop) = 1 := by
      ext a b
      simp [Matrix.one_apply]
    rw [hone, det_one, one_mul]
  · intro J _ hJI
    have hnot : ¬ I.val ⊆ J.val := fun hsub ↦
      hJI.symm (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I.prop, J.prop])))
    obtain ⟨x, hxI, hxJ⟩ := Finset.not_subset.mp hnot
    obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I x).mpr hxI
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply] at ha
    have hdet0 :
        ((1 : Matrix (Fin n) (Fin n) R).submatrix
            (I.val.orderEmbOfFin I.prop) (J.val.orderEmbOfFin J.prop)).det = 0 := by
      refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
      rw [submatrix_apply, ha, Matrix.one_apply]
      have hne : x ≠ J.val.orderEmbOfFin J.prop b :=
        fun h ↦ hxJ (h ▸ Finset.orderEmbOfFin_mem J.val J.prop b)
      simp [hne]
    rw [hdet0, zero_mul]
  · intro hI; exact absurd (Finset.mem_univ I) hI

/-- Pfaffian analogue of the Cauchy--Binet theorem (`X = 1`): for even `m`,
`evenPfaffian hm (A * Bᵀ - B * Aᵀ) = (-1 : R) ^ (m / 2).choose 2 * ∑ I, det (A^I B^I)`. -/
theorem evenPfaffian_mul_transpose_sub {m n : ℕ} {R : Type*} [CommRing R]
    (hm : Even m) (A B : Matrix (Fin m) (Fin n) R) :
    evenPfaffian hm (A * Bᵀ - B * Aᵀ) =
      (-1 : R) ^ (m / 2).choose 2 *
        ∑ I : Set.powersetCard (Fin n) (m / 2),
          (colConcat A B I I (by obtain ⟨k, rfl⟩ := hm; omega)).det := by
  have h := evenPfaffian_mul_sub_mul_transpose hm A B (1 : Matrix (Fin n) (Fin n) R)
  simpa [minorSumF_one hm A B] using h

end Main2

/-! ### 4. Odd-Size Cofactor Pfaffian Expansion -/

section Lemma2

private def rowSumLeftAlt (n : ℕ) (R : Type*) [CommRing R] :
    (Fin n ⊕ Fin n → R) [⋀^Fin 1]→ₗ[R] R :=
  AlternatingMap.ofSubsingleton R (Fin n ⊕ Fin n → R) R (0 : Fin 1)
    { toFun := fun u ↦ ∑ j : Fin n, u (.inl j)
      map_add' := fun u₁ u₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Finset.mul_sum] }

private theorem rowSumLeftAlt_eval {n : ℕ} {R : Type*} [CommRing R] (u : Fin n ⊕ Fin n → R) :
    rowSumLeftAlt n R ![u] = ∑ j : Fin n, u (.inl j) := rfl

private theorem principalSubPfaffian_altMat_eraseSingle {m n p' q : ℕ} {R : Type*} [CommRing R]
    (hm : Odd m) (R₀ : Set.powersetCard (Fin n) (p' + 1)) (S₀ : Set.powersetCard (Fin n) q)
    (hpq : p' + 1 + q = m) (X : Matrix (Fin n) (Fin n) R) (r : Fin (p' + 1)) :
    let v₀ : Fin m → (Fin n ⊕ Fin n → R) :=
      fun i ↦ Pi.basisFun R (Fin n ⊕ Fin n) (colIdx R₀ S₀ hpq i)
    (altMat v₀ X).principalSubPfaffian
        (EvenFinset.eraseSingle hm (Fin.cast hpq (Fin.castAdd q r))) =
      if _hp' : p' = (m - 1) / 2 then
        (-1 : R) ^ ((m - 1) / 2).choose 2 *
          ((X.submatrix (R₀.val.orderEmbOfFin R₀.prop)
            (S₀.val.orderEmbOfFin S₀.prop)).submatrix r.succAbove
              (finCongr (show p' = q by obtain ⟨k', rfl⟩ := hm; omega))).det
      else 0 := by
  intro v₀
  let k := (m - 1) / 2
  have hcard_erase :
      (EvenFinset.eraseSingle hm (Fin.cast hpq (Fin.castAdd q r))).1.card = 2 * k := by
    rw [EvenFinset.card_eraseSingle]
    obtain ⟨k', rfl⟩ := hm
    omega
  let Y := X.submatrix (R₀.val.orderEmbOfFin R₀.prop) (S₀.val.orderEmbOfFin S₀.prop)
  let Y_r : Matrix (Fin p') (Fin q) R := Y.submatrix r.succAbove id
  let e_pq : Fin p' ⊕ Fin q ≃ Fin (p' + q) := finSumFinEquiv
  let g : Fin (p' + q) → Fin m := fun x ↦ match e_pq.symm x with
    | .inl a => Fin.cast hpq (Fin.castAdd q (r.succAbove a))
    | .inr b => Fin.cast hpq (Fin.natAdd (p' + 1) b)
  have hg_mono : StrictMono g := by
    intro x₁ x₂ hx
    obtain ⟨y₁, rfl⟩ := e_pq.surjective x₁
    obtain ⟨y₂, rfl⟩ := e_pq.surjective x₂
    have hy : e_pq y₁ < e_pq y₂ := hx
    dsimp only [g]
    rw [e_pq.symm_apply_apply, e_pq.symm_apply_apply]
    rcases y₁ with a₁ | b₁ <;> rcases y₂ with a₂ | b₂
    · simp only [e_pq, Fin.lt_def] at hy
      simp only [Fin.lt_def, Fin.val_cast, Fin.val_castAdd]
      exact r.strictMono_succAbove hy
    · simp only [Fin.lt_def, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      have := (r.succAbove a₁).isLt
      omega
    · simp only [e_pq, Fin.lt_def, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left,
        Fin.val_natAdd, Fin.val_castAdd] at hy
      omega
    · simp only [e_pq, Fin.lt_def, finSumFinEquiv_apply_right, Fin.val_natAdd] at hy
      simp only [Fin.lt_def, Fin.val_cast, Fin.val_natAdd]
      omega
  have hdim : 2 * k = p' + q := by obtain ⟨k', rfl⟩ := hm; omega
  let g' : Fin (2 * k) → Fin m := g ∘ finCongr hdim
  have hg'_mem (t : Fin (2 * k)) :
      g' t ∈ (EvenFinset.eraseSingle hm (Fin.cast hpq (Fin.castAdd q r))).1 := by
    rw [EvenFinset.mem_eraseSingle_iff]
    dsimp only [g', Function.comp_apply, g]
    cases hy : e_pq.symm (finCongr hdim t) with
    | inl a =>
      intro h
      apply Fin.succAbove_ne r a
      exact Fin.ext (by simpa using congrArg Fin.val h)
    | inr b =>
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd] at hval
      have := r.isLt
      omega
  have hsub_eq :
      (altMat v₀ X).submatrix g g =
        reindex e_pq e_pq (fromBlocks (0 : Matrix (Fin p') (Fin p') R) Y_r (-Y_rᵀ) 0) := by
    ext x₁ x₂
    obtain ⟨z₁, rfl⟩ := e_pq.surjective x₁
    obtain ⟨z₂, rfl⟩ := e_pq.surjective x₂
    rw [submatrix_apply, reindex_apply, submatrix_apply, e_pq.symm_apply_apply,
      e_pq.symm_apply_apply]
    dsimp only [g]
    rw [e_pq.symm_apply_apply, e_pq.symm_apply_apply, altMat_basis_colIdx]
    have hinl (a : Fin (p' + 1)) :
        (finSumFinEquiv.trans (finCongr hpq)).symm (Fin.cast hpq (Fin.castAdd q a)) = .inl a :=
      (finSumFinEquiv.trans (finCongr hpq)).symm_apply_eq.mpr rfl
    have hinr (b : Fin q) :
        (finSumFinEquiv.trans (finCongr hpq)).symm (Fin.cast hpq (Fin.natAdd (p' + 1) b)) =
          .inr b :=
      (finSumFinEquiv.trans (finCongr hpq)).symm_apply_eq.mpr rfl
    rcases z₁ with a₁ | b₁ <;> rcases z₂ with a₂ | b₂
    · simp [Y, Y_r]
    · simp [Y, Y_r]
    · simp [Y, Y_r]
    · simp [Y, Y_r]
  have hev_pq : Even (p' + q) := ⟨k, by omega⟩
  rw [principalSubPfaffian_eq_of_strictMono _ _ (hg_mono.comp (fun _ _ h ↦ h)) hg'_mem
    hcard_erase]
  have hpf_eq :
      ((altMat v₀ X).submatrix g' g').pfaffian =
        evenPfaffian hev_pq ((altMat v₀ X).submatrix g g) := by
    rw [evenPfaffian_eq_of_strictMono hev_pq ((altMat v₀ X).submatrix g g)
      (f := finCongr hdim) (fun _ _ h ↦ h) hdim.symm]
    rfl
  rw [hpf_eq, hsub_eq]
  split_ifs with hp'
  · have hq : q = k := by omega
    subst hq hp'
    rw [evenPfaffian_blockAntiDiag]
    rfl
  · exact evenPfaffian_reindex_fromBlocks_zero_of_ne hev_pq rfl (by omega) Y_r

private theorem odd_left_sum_basis_colIdx {m n p q : ℕ} {R : Type*} [CommRing R]
    (hm : Odd m) (R₀ : Set.powersetCard (Fin n) p) (S₀ : Set.powersetCard (Fin n) q)
    (hpq : p + q = m) (X : Matrix (Fin n) (Fin n) R) :
    let v₀ : Fin m → (Fin n ⊕ Fin n → R) :=
      fun i ↦ Pi.basisFun R (Fin n ⊕ Fin n) (colIdx R₀ S₀ hpq i)
    ∑ i : Fin m, (-1 : R) ^ (i : ℕ) * (leftMat v₀).rowSum i *
        (altMat v₀ X).principalSubPfaffian (EvenFinset.eraseSingle hm i) =
      if hp : p = (m - 1) / 2 + 1 then
        (-1 : R) ^ ((m - 1) / 2).choose 2 *
          (prependOnesCol (X.submatrix (R₀.val.orderEmbOfFin (by rw [R₀.prop, hp]))
            (S₀.val.orderEmbOfFin (by rw [S₀.prop]; obtain ⟨k, rfl⟩ := hm; omega)))).det
      else 0 := by
  intro v₀
  have hrow (i : Fin m) : (leftMat v₀).rowSum i = if i.1 < p then 1 else 0 := by
    rw [rowSum_apply]
    simp only [leftMat, of_apply, v₀, Pi.basisFun_apply, colIdx]
    split_ifs with hi
    · simp [Pi.single_apply, Finset.sum_ite_eq']
    · simp
  simp_rw [hrow]
  have hsum_cast :
      ∑ i : Fin m, (-1 : R) ^ (i : ℕ) * (if i.1 < p then (1 : R) else 0) *
          (altMat v₀ X).principalSubPfaffian (EvenFinset.eraseSingle hm i) =
        ∑ r : Fin p, (-1 : R) ^ (r : ℕ) *
          (altMat v₀ X).principalSubPfaffian
            (EvenFinset.eraseSingle hm (Fin.cast hpq (Fin.castAdd q r))) := by
    rw [← Equiv.sum_comp (finSumFinEquiv.trans (finCongr hpq)), Fintype.sum_sum_type]
    have hzero :
        ∑ s : Fin q,
          (-1 : R) ^ ((finSumFinEquiv.trans (finCongr hpq)) (.inr s) : ℕ) *
            (if ((finSumFinEquiv.trans (finCongr hpq)) (.inr s) : ℕ) < p then (1 : R) else 0) *
            (altMat v₀ X).principalSubPfaffian
              (EvenFinset.eraseSingle hm ((finSumFinEquiv.trans (finCongr hpq)) (.inr s))) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [r.isLt]
  rw [hsum_cast]
  cases p with
  | zero => simp
  | succ p' =>
    let k := (m - 1) / 2
    have hterm' : ∀ r : Fin (p' + 1),
        (-1 : R) ^ (r : ℕ) * (altMat v₀ X).principalSubPfaffian
            (EvenFinset.eraseSingle hm (Fin.cast hpq (Fin.castAdd q r))) =
          (-1 : R) ^ (r : ℕ) *
            if hp' : p' = k then
              (-1 : R) ^ k.choose 2 *
                ((X.submatrix (R₀.val.orderEmbOfFin R₀.prop)
                  (S₀.val.orderEmbOfFin S₀.prop)).submatrix r.succAbove
                    (finCongr (show p' = q by obtain ⟨k', rfl⟩ := hm; omega))).det
            else 0 := fun r ↦ by
      rw [principalSubPfaffian_altMat_eraseSingle hm R₀ S₀ hpq X r]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm' r]
    by_cases hp' : p' = k
    · have hp_eq : p' + 1 = (m - 1) / 2 + 1 := by omega
      have hq : q = (m - 1) / 2 := by obtain ⟨k', rfl⟩ := hm; omega
      have hterm'' : ∀ r : Fin (p' + 1),
          (-1 : R) ^ (r : ℕ) *
              (if hp'' : p' = k then
                (-1 : R) ^ k.choose 2 *
                  ((X.submatrix (R₀.val.orderEmbOfFin R₀.prop)
                    (S₀.val.orderEmbOfFin S₀.prop)).submatrix r.succAbove
                      (finCongr (show p' = q by obtain ⟨k', rfl⟩ := hm; omega))).det
              else 0) =
            (-1 : R) ^ k.choose 2 * ((-1 : R) ^ (r : ℕ) *
              ((X.submatrix (R₀.val.orderEmbOfFin R₀.prop)
                (S₀.val.orderEmbOfFin S₀.prop)).submatrix r.succAbove
                  (finCongr (show p' = q by obtain ⟨k', rfl⟩ := hm; omega))).det) := by
        intro r; rw [dite_eq_left hp']; ring
      rw [Finset.sum_congr rfl fun r _ ↦ hterm'' r, ← Finset.mul_sum, dite_eq_left hp_eq]
      have hsum_det :
          ∑ r : Fin (p' + 1), (-1 : R) ^ (r : ℕ) *
              ((X.submatrix (R₀.val.orderEmbOfFin R₀.prop)
                (S₀.val.orderEmbOfFin S₀.prop)).submatrix r.succAbove
                  (finCongr (show p' = q by obtain ⟨k', rfl⟩ := hm; omega))).det =
            (prependOnesCol (X.submatrix
              (R₀.val.orderEmbOfFin (k := (m - 1) / 2 + 1)
                (by rw [Set.powersetCard.mem_iff.mp R₀.prop, hp_eq]))
              (S₀.val.orderEmbOfFin (k := (m - 1) / 2)
                (by rw [Set.powersetCard.mem_iff.mp S₀.prop, hq])))).det := by
        let eL : Fin (k + 1) ≃ Fin (p' + 1) := finCongr (by omega)
        let eR : Fin k ≃ Fin p' := finCongr hp'.symm
        rw [← Equiv.sum_comp eL, det_prependOnesCol_eq_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hval : (eL i : ℕ) = (i : ℕ) := rfl
        rw [hval]
        congr 1
        let M' := X.submatrix
          (R₀.val.orderEmbOfFin (k := (m - 1) / 2 + 1)
            (by rw [Set.powersetCard.mem_iff.mp R₀.prop, hp_eq]))
          (S₀.val.orderEmbOfFin (k := (m - 1) / 2)
            (by rw [Set.powersetCard.mem_iff.mp S₀.prop, hq]))
        have hmat :
            (X.submatrix (R₀.val.orderEmbOfFin R₀.prop)
                (S₀.val.orderEmbOfFin S₀.prop)).submatrix (eL i).succAbove
                  (finCongr (show p' = q by obtain ⟨k', rfl⟩ := hm; omega)) =
              ((M'.submatrix i.succAbove id).reindex eR eR) := by
          ext a b
          simp only [submatrix_apply, reindex_apply, id_eq, M']
          have hrow :
              R₀.val.orderEmbOfFin R₀.prop ((eL i).succAbove a) =
                R₀.val.orderEmbOfFin (k := (m - 1) / 2 + 1)
                  (by rw [Set.powersetCard.mem_iff.mp R₀.prop, hp_eq])
                  (i.succAbove (eR.symm a)) := by
            have hidx : ((eL i).succAbove a : ℕ) = (i.succAbove (eR.symm a) : ℕ) := by
              simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hval, eR, finCongr_symm,
                finCongr_apply, Fin.val_cast]
              split_ifs <;> rfl
            exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr hidx
          have hcol :
              S₀.val.orderEmbOfFin S₀.prop
                  (finCongr (show p' = q by obtain ⟨k', rfl⟩ := hm; omega) b) =
                S₀.val.orderEmbOfFin (k := (m - 1) / 2)
                  (by rw [Set.powersetCard.mem_iff.mp S₀.prop, hq]) (eR.symm b) :=
            Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp [eR])
          rw [hrow, hcol]
        rw [hmat, det_reindex_self]
      rw [hsum_det]
    · have hp_ne : ¬ (p' + 1 = (m - 1) / 2 + 1) := by omega
      simp_rw [dite_eq_right hp', mul_zero, Finset.sum_const_zero]
      rw [dite_eq_right hp_ne]

/-- Odd-size cofactor Pfaffian expansion: for any odd `m : ℕ`, `A, B : Matrix (Fin m) (Fin n) R`,
and `X : Matrix (Fin n) (Fin n) R` over a commutative ring `R`,
`∑ i, (-1)^i * A.rowSum i * (A * X * Bᵀ - B * Xᵀ * Aᵀ).principalSubPfaffian (eraseSingle hm i)`
`= (-1 : R) ^ ((m - 1) / 2).choose 2 * minorSumG A B X hm`. -/
theorem sum_rowSum_mul_principalSubPfaffian_eraseSingle {m n : ℕ} {R : Type*} [CommRing R]
    (hm : Odd m) (A B : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    ∑ i : Fin m, (-1 : R) ^ (i : ℕ) * A.rowSum i *
        (A * X * Bᵀ - B * Xᵀ * Aᵀ).principalSubPfaffian (EvenFinset.eraseSingle hm i) =
      (-1 : R) ^ ((m - 1) / 2).choose 2 * minorSumG A B X hm := by
  let k := (m - 1) / 2
  have hk_m : 2 * k + 1 = m := by obtain ⟨k', rfl⟩ := hm; omega
  let e₁ : Fin (2 * k + 1) ≃ Fin m := finCongr hk_m
  let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := fromBlocks 0 X (-Xᵀ) 0
  have hJ : J.IsAlternating := isAlternating_fromBlocks_antiDiag X
  let lhsAlt : (Fin n ⊕ Fin n → R) [⋀^Fin m]→ₗ[R] R :=
    ((AlternatingMap.wedge (rowSumLeftAlt n R)
      (AlternatingMap.dividedPow hJ.toAlternatingMap k)).domDomCongr
        (finCongr (Nat.add_comm 1 (2 * k)))).domDomCongr e₁
  let rhsAlt : (Fin n ⊕ Fin n → R) [⋀^Fin m]→ₗ[R] R :=
    (-1 : R) ^ k.choose 2 •
      ∑ I : Set.powersetCard (Fin n) (k + 1), ∑ J' : Set.powersetCard (Fin n) k,
        (prependOnesCol (X.submatrix (I.val.orderEmbOfFin I.prop)
          (J'.val.orderEmbOfFin J'.prop))).det •
          Matrix.detRowAlternating.compLinearMap (colProjLinear R I J' (by omega))
  have hlhs_eval (v : Fin m → (Fin n ⊕ Fin n → R)) :
      lhsAlt v =
        ∑ i : Fin m, (-1 : R) ^ (i : ℕ) * (leftMat v).rowSum i *
          (altMat v X).principalSubPfaffian (EvenFinset.eraseSingle hm i) := by
    rw [AlternatingMap.domDomCongr_apply, wedge_one_left_apply, ← Equiv.sum_comp e₁.symm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let j := e₁.symm i
    have hj_val : (j : ℕ) = (i : ℕ) := by simp [j, e₁]
    have hej : e₁ j = i := e₁.apply_symm_apply i
    have hrow : rowSumLeftAlt n R ![(v ∘ e₁) j] = (leftMat v).rowSum i := by
      simp [rowSumLeftAlt_eval, hej, rowSum_apply, leftMat]
    let f : Fin (2 * k) → Fin m := e₁ ∘ j.succAbove
    have hf_mono : StrictMono f := fun a b hab ↦ Fin.strictMono_succAbove j hab
    have hf_mem (r : Fin (2 * k)) : f r ∈ (EvenFinset.eraseSingle hm i).1 := by
      rw [EvenFinset.mem_eraseSingle_iff]
      intro heq
      exact Fin.succAbove_ne j r (e₁.injective (heq.trans hej.symm))
    have hcard : (EvenFinset.eraseSingle hm i).1.card = 2 * k := by
      rw [EvenFinset.card_eraseSingle]; omega
    have hpf :
        AlternatingMap.dividedPow hJ.toAlternatingMap k ((v ∘ e₁) ∘ j.succAbove) =
          (altMat v X).principalSubPfaffian (EvenFinset.eraseSingle hm i) := by
      rw [show (v ∘ e₁) ∘ j.succAbove = v ∘ f from rfl, ← pfaffian_submatrix_altMat v X f,
        principalSubPfaffian_eq_of_strictMono (altMat v X) (EvenFinset.eraseSingle hm i) hf_mono
          hf_mem hcard]
    rw [hj_val, hrow, hpf, mul_assoc]
  have hrhs_eval (v : Fin m → (Fin n ⊕ Fin n → R)) :
      rhsAlt v = (-1 : R) ^ k.choose 2 * minorSumG (leftMat v) (rightMat v) X hm := by
    simp only [rhsAlt, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
      detRowAlternating_comp_colProjLinear, minorSumG_def]
    dsimp only [k]
  have heq : lhsAlt = rhsAlt := by
    refine ext_alternating_colIdx fun {p q} R₀ S₀ hpq ↦ ?_
    let v₀ : Fin m → (Fin n ⊕ Fin n → R) :=
      fun i ↦ Pi.basisFun R (Fin n ⊕ Fin n) (colIdx R₀ S₀ hpq i)
    rw [hlhs_eval v₀, hrhs_eval v₀, odd_left_sum_basis_colIdx hm, minorSumG_basis_colIdx hm]
    by_cases hp : p = (m - 1) / 2 + 1 <;> simp [hp, k]
  have happ := congrArg (fun f : (Fin n ⊕ Fin n → R) [⋀^Fin m]→ₗ[R] R ↦
    f (fun i ↦ Sum.elim (A i) (B i))) heq
  rw [hlhs_eval, hrhs_eval, leftMat_sumElim, rightMat_sumElim] at happ
  exact happ

end Lemma2

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete `m = 2, n = 2` non-vacuity check for `evenPfaffian_mul_sub_mul_transpose`:
over any nontrivial commutative ring `R`, both sides evaluate independently to `1 ≠ 0`. -/
theorem evenPfaffian_mul_sub_mul_transpose_nontrivial_fin_two
    {R : Type*} [CommRing R] [Nontrivial R] :
    let hm : Even 2 := even_two
    let A : Matrix (Fin 2) (Fin 2) R := 1
    let B : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    let X : Matrix (Fin 2) (Fin 2) R := 1
    evenPfaffian hm (A * X * Bᵀ - B * Xᵀ * Aᵀ) = 1 ∧
      (-1 : R) ^ (2 / 2).choose 2 * minorSumF A B X hm = 1 ∧
      evenPfaffian hm (A * X * Bᵀ - B * Xᵀ * Aᵀ) ≠ 0 := by
  intro hm A B X
  have hM : A * X * Bᵀ - B * Xᵀ * Aᵀ = upperOnesAlt R 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, X, upperOnesAlt_apply]
  have hlhs : evenPfaffian hm (A * X * Bᵀ - B * Xᵀ * Aᵀ) = 1 := by
    rw [hM, evenPfaffian_eq_of_strictMono hm (upperOnesAlt R 2) (k := 1) (f := id)
        strictMono_id rfl,
      submatrix_id_id, ← (isAlternating_upperOnesAlt R (2 * 1)).pfaffian_eq_pfaffian,
      pfaffian_upperOnesAlt]
  have hrhs : (-1 : R) ^ (2 / 2).choose 2 * minorSumF A B X hm = 1 := by
    rw [show X = 1 from rfl, minorSumF_one hm A B]
    have hp : (2 / 2 : ℕ).choose 2 = 0 := by decide
    rw [hp, pow_zero, one_mul]
    let I₀ : Set.powersetCard (Fin 2) (2 / 2) := ⟨{0}, by simp⟩
    rw [Finset.sum_eq_single I₀]
    · have hord0 : I₀.val.orderEmbOfFin I₀.prop 0 = 0 := by
        have hmem : I₀.val.orderEmbOfFin I₀.prop 0 ∈ ({0} : Finset (Fin 2)) :=
          Finset.orderEmbOfFin_mem I₀.val I₀.prop 0
        exact Finset.mem_singleton.mp hmem
      have hmat : colConcat A B I₀ I₀ (by decide) = 1 := by
        ext i c
        fin_cases i <;> fin_cases c <;> simp [colConcat_apply, hord0, A, B, Matrix.one_apply]
      rw [hmat, det_one]
    · intro I _ hI
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp I.prop
      have ha1 : a = 1 := by
        fin_cases a
        · exact absurd (Subtype.ext (by simp [I₀, ha])) hI
        · rfl
      have hord : I.val.orderEmbOfFin I.prop 0 = 1 := by
        have hmem := (Finset.ext_iff.mp ha (I.val.orderEmbOfFin I.prop 0)).mp
          (Finset.orderEmbOfFin_mem I.val I.prop 0)
        subst ha1
        exact Finset.mem_singleton.mp hmem
      refine Matrix.det_eq_zero_of_column_eq_zero 1 fun i ↦ ?_
      fin_cases i <;> simp [colConcat_apply, hord, B]
    · intro hI₀; exact absurd (Finset.mem_univ I₀) hI₀
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs]; exact one_ne_zero

/-- Concrete `m = 4, n = 3` non-vacuity check for `evenPfaffian_mul_sub_mul_transpose`:
over any nontrivial commutative ring `R`, the `(-1)^C(2, 2) = -1` sign manifests explicitly and
both sides evaluate independently to `-1 ≠ 0`. -/
theorem evenPfaffian_mul_sub_mul_transpose_nontrivial_fin_four
    {R : Type*} [CommRing R] [Nontrivial R] :
    let hm : Even 4 := ⟨2, rfl⟩
    let A : Matrix (Fin 4) (Fin 3) R := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 2 then 1 else 0
    let B : Matrix (Fin 4) (Fin 3) R := Matrix.of fun i j ↦
      if i = 2 ∧ j = 1 then 1 else if i = 3 ∧ j = 2 then 1 else 0
    let X : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j ↦ if i ≤ j then 1 else 0
    evenPfaffian hm (A * X * Bᵀ - B * Xᵀ * Aᵀ) = -1 ∧
      (-1 : R) ^ (4 / 2).choose 2 * minorSumF A B X hm = -1 ∧
      evenPfaffian hm (A * X * Bᵀ - B * Xᵀ * Aᵀ) ≠ 0 := by
  intro hm A B X
  have hlhs : evenPfaffian hm (A * X * Bᵀ - B * Xᵀ * Aᵀ) = -1 := by
    rw [evenPfaffian_eq_of_strictMono hm _ (k := 2) (f := id) strictMono_id rfl, pfaffian_fin_four]
    have h01 : (A * X * Bᵀ - B * Xᵀ * Aᵀ) 0 1 = 0 := by
      simp [A, B, X, Matrix.mul_apply, Fin.sum_univ_three]
    have h02 : (A * X * Bᵀ - B * Xᵀ * Aᵀ) 0 2 = 1 := by
      simp [A, B, X, Matrix.mul_apply, Fin.sum_univ_three]
    have h13 : (A * X * Bᵀ - B * Xᵀ * Aᵀ) 1 3 = 1 := by
      simp [A, B, X, Matrix.mul_apply, Fin.sum_univ_three]
    have h12 : (A * X * Bᵀ - B * Xᵀ * Aᵀ) 1 2 = 0 := by
      simp [A, B, X, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [submatrix_id_id, h01, h02, h13, h12]
    ring
  have hrhs : (-1 : R) ^ (4 / 2).choose 2 * minorSumF A B X hm = -1 := by
    have hp : (4 / 2 : ℕ).choose 2 = 1 := by decide
    rw [hp, pow_one, minorSumF_def]
    let I₀ : Set.powersetCard (Fin 3) (4 / 2) :=
      ⟨{0, 2}, by rw [Set.powersetCard.mem_iff, Finset.card_pair (by decide)]⟩
    let J₀ : Set.powersetCard (Fin 3) (4 / 2) :=
      ⟨{1, 2}, by rw [Set.powersetCard.mem_iff, Finset.card_pair (by decide)]⟩
    have hpair_ord (a b : Fin 3) (hab : a < b)
        (S : Set.powersetCard (Fin 3) (4 / 2)) (hS : S.val = {a, b}) :
        S.val.orderEmbOfFin S.prop 0 = a ∧ S.val.orderEmbOfFin S.prop 1 = b := by
      have hlt := (S.val.orderEmbOfFin S.prop).strictMono (show (0 : Fin 2) < 1 by decide)
      have h0 := (Finset.ext_iff.mp hS _).mp (Finset.orderEmbOfFin_mem S.val S.prop 0)
      have h1 := (Finset.ext_iff.mp hS _).mp (Finset.orderEmbOfFin_mem S.val S.prop 1)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
      have hlt' : (S.val.orderEmbOfFin S.prop 0 : ℕ) < (S.val.orderEmbOfFin S.prop 1 : ℕ) := hlt
      have hab' : (a : ℕ) < (b : ℕ) := hab
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exfalso; rw [h0, h1] at hlt'; exact lt_irrefl _ hlt'
      · exact ⟨h0, h1⟩
      · exfalso; rw [h0, h1] at hlt'; omega
      · exfalso; rw [h0, h1] at hlt'; exact lt_irrefl _ hlt'
    have hI0 := hpair_ord 0 2 (by decide) I₀ rfl
    have hJ0 := hpair_ord 1 2 (by decide) J₀ rfl
    have hcol0 : ∀ (I J : Set.powersetCard (Fin 3) (4 / 2)),
        (I ≠ I₀ ∨ J ≠ J₀) → (colConcat A B I J (by decide)).det = 0 := by
      rintro I J (hI | hJ)
      · have hnot : ¬ ({0, 2} : Finset (Fin 3)) ⊆ I.val := fun hsub ↦
          hI (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by simp)).symm)
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, not_and_or] at hnot
        rcases hnot with h0 | h2
        · refine Matrix.det_eq_zero_of_row_eq_zero 0 fun c ↦ ?_
          simp only [colConcat_apply]
          split_ifs with hc
          · have hmem := Finset.orderEmbOfFin_mem I.val I.prop ⟨c.1, hc⟩
            have hne : I.val.orderEmbOfFin I.prop ⟨c.1, hc⟩ ≠ 0 := fun heq ↦ h0 (heq ▸ hmem)
            simp [A, hne]
          · simp [B]
        · refine Matrix.det_eq_zero_of_row_eq_zero 1 fun c ↦ ?_
          simp only [colConcat_apply]
          split_ifs with hc
          · have hmem := Finset.orderEmbOfFin_mem I.val I.prop ⟨c.1, hc⟩
            have hne : I.val.orderEmbOfFin I.prop ⟨c.1, hc⟩ ≠ 2 := fun heq ↦ h2 (heq ▸ hmem)
            simp [A, hne]
          · simp [B]
      · have hnot : ¬ ({1, 2} : Finset (Fin 3)) ⊆ J.val := fun hsub ↦
          hJ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by simp)).symm)
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, not_and_or] at hnot
        rcases hnot with h1 | h2
        · refine Matrix.det_eq_zero_of_row_eq_zero 2 fun c ↦ ?_
          simp only [colConcat_apply]
          split_ifs with hc
          · simp [A]
          · have hmem := Finset.orderEmbOfFin_mem J.val J.prop ⟨c.1 - 4 / 2, by omega⟩
            have hne : J.val.orderEmbOfFin J.prop ⟨c.1 - 4 / 2, by omega⟩ ≠ 1 :=
              fun heq ↦ h1 (heq ▸ hmem)
            simp [B, hne]
        · refine Matrix.det_eq_zero_of_row_eq_zero 3 fun c ↦ ?_
          simp only [colConcat_apply]
          split_ifs with hc
          · simp [A]
          · have hmem := Finset.orderEmbOfFin_mem J.val J.prop ⟨c.1 - 4 / 2, by omega⟩
            have hne : J.val.orderEmbOfFin J.prop ⟨c.1 - 4 / 2, by omega⟩ ≠ 2 :=
              fun heq ↦ h2 (heq ▸ hmem)
            simp [B, hne]
    rw [Finset.sum_eq_single I₀]
    · rw [Finset.sum_eq_single J₀]
      · have hX :
            (X.submatrix (I₀.val.orderEmbOfFin I₀.prop) (J₀.val.orderEmbOfFin J₀.prop)).det =
              1 := by
          rw [Matrix.det_fin_two]
          simp [X, hI0.1, hI0.2, hJ0.1, hJ0.2]
        have hC : colConcat A B I₀ J₀ (by decide) = 1 := by
          ext i c
          fin_cases i <;> fin_cases c <;>
            simp [colConcat_apply, hI0.1, hI0.2, hJ0.1, hJ0.2, A, B]
        rw [hX, hC, det_one, mul_one, mul_one]
      · intro J _ hJ
        rw [hcol0 I₀ J (Or.inr hJ), mul_zero]
      · intro hJ₀; exact absurd (Finset.mem_univ J₀) hJ₀
    · intro I _ hI
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      rw [hcol0 I J (Or.inl hI), mul_zero]
    · intro hI₀; exact absurd (Finset.mem_univ I₀) hI₀
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs]; exact neg_ne_zero.mpr one_ne_zero

/-- Concrete `m = 3, n = 2` non-vacuity check for
`sum_rowSum_mul_principalSubPfaffian_eraseSingle`: over any nontrivial commutative ring `R`,
both sides evaluate independently to `1 ≠ 0`. -/
theorem sum_rowSum_mul_principalSubPfaffian_eraseSingle_nontrivial_fin_three
    {R : Type*} [CommRing R] [Nontrivial R] :
    let hm : Odd 3 := ⟨1, rfl⟩
    let A : Matrix (Fin 3) (Fin 2) R := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let B : Matrix (Fin 3) (Fin 2) R := Matrix.of fun i j ↦ if i = 2 ∧ j = 1 then 1 else 0
    let X : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if j = 0 ∨ i = 1 then 1 else 0
    ∑ i : Fin 3, (-1 : R) ^ (i : ℕ) * A.rowSum i *
        (A * X * Bᵀ - B * Xᵀ * Aᵀ).principalSubPfaffian (EvenFinset.eraseSingle hm i) = 1 ∧
      (-1 : R) ^ ((3 - 1) / 2).choose 2 * minorSumG A B X hm = 1 ∧
      ∑ i : Fin 3, (-1 : R) ^ (i : ℕ) * A.rowSum i *
        (A * X * Bᵀ - B * Xᵀ * Aᵀ).principalSubPfaffian (EvenFinset.eraseSingle hm i) ≠ 0 := by
  intro hm A B X
  let M := A * X * Bᵀ - B * Xᵀ * Aᵀ
  have hM02 : M 0 2 = 0 := by simp [M, A, B, X, Matrix.mul_apply, Fin.sum_univ_two]
  have hM12 : M 1 2 = 1 := by simp [M, A, B, X, Matrix.mul_apply, Fin.sum_univ_two]
  have hrow0 : A.rowSum 0 = 1 := by rw [rowSum_apply, Fin.sum_univ_two]; simp [A]
  have hrow1 : A.rowSum 1 = 1 := by rw [rowSum_apply, Fin.sum_univ_two]; simp [A]
  have hrow2 : A.rowSum 2 = 0 := by rw [rowSum_apply, Fin.sum_univ_two]; simp [A]
  have he12 : EvenFinset.eraseSingle hm 0 = EvenFinset.pair (show (1 : Fin 3) < 2 by decide) := by
    ext x; fin_cases x <;> simp [EvenFinset.mem_eraseSingle_iff]
  have he02 : EvenFinset.eraseSingle hm 1 = EvenFinset.pair (show (0 : Fin 3) < 2 by decide) := by
    ext x; fin_cases x <;> simp [EvenFinset.mem_eraseSingle_iff]
  have hlhs :
      ∑ i : Fin 3, (-1 : R) ^ (i : ℕ) * A.rowSum i *
          M.principalSubPfaffian (EvenFinset.eraseSingle hm i) = 1 := by
    rw [Fin.sum_univ_three]
    simp [hrow0, hrow1, hrow2, he12, he02, principalSubPfaffian_pair, hM12, hM02]
  have hrhs : (-1 : R) ^ ((3 - 1) / 2).choose 2 * minorSumG A B X hm = 1 := by
    have hp : ((3 - 1) / 2 : ℕ).choose 2 = 0 := by decide
    rw [hp, pow_zero, one_mul, minorSumG_def]
    let I₀ : Set.powersetCard (Fin 2) ((3 - 1) / 2 + 1) := ⟨Finset.univ, by simp⟩
    let J₀ : Set.powersetCard (Fin 2) ((3 - 1) / 2) := ⟨{1}, by simp⟩
    rw [Finset.sum_eq_single I₀]
    · rw [Finset.sum_eq_single J₀]
      · have hI0 : ∀ a : Fin 2, I₀.val.orderEmbOfFin I₀.prop a = a := fun a ↦ by
          have hlt := (I₀.val.orderEmbOfFin I₀.prop).strictMono (show (0 : Fin 2) < 1 by decide)
          have hlt' :
              (I₀.val.orderEmbOfFin I₀.prop 0 : ℕ) <
                (I₀.val.orderEmbOfFin I₀.prop 1 : ℕ) := hlt
          fin_cases a <;> exact Fin.ext (by dsimp; omega)
        have hJ0 : J₀.val.orderEmbOfFin J₀.prop 0 = 1 := by
          have hmem : J₀.val.orderEmbOfFin J₀.prop 0 ∈ ({1} : Finset (Fin 2)) :=
            Finset.orderEmbOfFin_mem J₀.val J₀.prop 0
          exact Finset.mem_singleton.mp hmem
        have hP :
            (prependOnesCol (X.submatrix (I₀.val.orderEmbOfFin I₀.prop)
              (J₀.val.orderEmbOfFin J₀.prop))).det = 1 := by
          rw [Matrix.det_fin_two, prependOnesCol_apply_zero, prependOnesCol_apply_zero,
            show (1 : Fin 2) = Fin.succ 0 from rfl, prependOnesCol_apply_succ,
            prependOnesCol_apply_succ]
          simp [hI0, hJ0, X]
        have hC : colConcat A B I₀ J₀ (by decide) = 1 := by
          ext i c
          fin_cases i <;> fin_cases c <;>
            simp [colConcat_apply, hI0, hJ0, A, B]
        rw [hP, hC, det_one, mul_one]
      · intro J _ hJ
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp J.prop
        have hb0 : b = 0 := by
          fin_cases b
          · rfl
          · exact absurd (Subtype.ext (by simp [J₀, hb])) hJ
        have hord : J.val.orderEmbOfFin J.prop 0 = 0 := by
          have hmem := (Finset.ext_iff.mp hb (J.val.orderEmbOfFin J.prop 0)).mp
            (Finset.orderEmbOfFin_mem J.val J.prop 0)
          subst hb0
          exact Finset.mem_singleton.mp hmem
        have hdet0 : (colConcat A B I₀ J (by decide)).det = 0 := by
          refine Matrix.det_eq_zero_of_column_eq_zero 2 fun i ↦ ?_
          fin_cases i <;> simp [colConcat_apply, hord, B]
        rw [hdet0, mul_zero]
      · intro hJ₀; exact absurd (Finset.mem_univ J₀) hJ₀
    · intro I _ hI
      exfalso
      exact hI (Subtype.ext (Finset.eq_univ_of_card I.val (by simp)))
    · intro hI₀; exact absurd (Finset.mem_univ I₀) hI₀
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs]; exact one_ne_zero

end NonVacuity

end Papers.arxiv_2603_21021
