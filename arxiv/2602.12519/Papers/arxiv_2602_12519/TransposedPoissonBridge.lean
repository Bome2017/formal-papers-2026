module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Transposed
   Novikov-Poisson algebras", arXiv:2602.12519, https://arxiv.org/abs/2602.12519. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12519/README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2602_12519.Defs

/-!
# Transposed Poisson Bridges, Affinizations, Centroids, and Novikov-Poisson Independence

Formalizes Section 1 (Balinsky–Novikov Laurent affinization, Theorem 1.1, L329–335) and Sections
2.1–2.2.2 of Jiarou Jin and Yanyong Hong, *Transposed Novikov-Poisson algebras*
(`arXiv:2602.12519v1`, L440–801):
- **Sec. 1 & 2.1**: Tensor Lie bracket and Theorem 1.1 (`isLieBracket_tensorLieBracket`,
  `isLieBracket_laurentNovikovBracket_iff`), Theorem 2.1 & Remark 2.2
  (`IsTransposedNovikovPoisson.isTransposedPoissonPair_commBracket`,
  `IsTransposedNovikovPoisson.isTransposedPoissonPair_derivationNovikovBracket`,
  `IsNovikovPoisson.isTransposedPoissonPair_commBracket`,
  `exists_isNovikovPoisson_not_isTransposedPoissonPair_derivationNovikovBracket`), Theorem 2.3 &
  Example 2.4 (`isTransposedPoissonPair_laurent_iff`, `dimOneDot`,
  `isTransposedPoissonPair_laurent_dimOneDot`), Remark 2.6, Proposition 2.7, Example 2.8,
  Proposition 2.9 & Remark 2.10 (`isRightDiffNovikovPoisson_iff_flip`,
  `IsRightDiffNovikovPoisson.diam_dot_sub`, `isRightDiffNovikovPoisson_rightDiffMulOfDerivation`,
  `isRightDiffNovikovPoisson_laurentRightDiffMul`, `isTransposedPoissonPair_tensor`,
  `tensor_laurentRightDiffMul_eq`).
- **Sec. 2.2.1–2.2.2**: Remark 2.12, Proposition 2.13, Corollary 2.14 & Example 2.15
  (`IsCommAssocBilin.isBilinCentroid_leftMul`, `isTransposedNovikovPoisson_centroidNovikovMul`,
  `isTransposedNovikovPoisson_rescaleBilin_self`, `isTransposedNovikovPoisson_smul_self`,
  `isBilinCentroid_threeDimIdempotentDot_iff`, `isTransposedNovikovPoisson_threeDimCentroidCirc`),
  Proposition 2.17, Corollary 2.18 & Example 2.19
  (`IsTransposedNovikovPoisson.novikovPoisson_tfae`,
  `IsTransposedNovikovPoisson.comm_and_isNovikovPoisson_of_unit`,
  `isTransposedAndNovikovPoisson_nullSquareSymmDot`).
-/

public section

namespace Papers.arxiv_2602_12519

open scoped TensorProduct Polynomial
open LaurentPolynomial

section InternalHelpers
variable {R A B M : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup M]

variable (R) in
private lemma eq_zero_of_two_nsmul [Module R M] [Invertible (2 : R)] {x : M}
    (hx : (2 : ℕ) • x = 0) : x = 0 := by
  have hc : ((2 : ℕ) : R) = (2 : R) := by norm_num
  have h2 : (2 : R) • x = 0 := by rw [← hc, Nat.cast_smul_eq_nsmul]; exact hx
  rw [← invOf_smul_smul (2 : R) x, h2, smul_zero]

variable (R) in
private lemma eq_of_two_nsmul [Module R M] [Invertible (2 : R)] {x y : M}
    (h : (2 : ℕ) • x = (2 : ℕ) • y) : x = y :=
  sub_eq_zero.mp <| eq_zero_of_two_nsmul R (by rw [smul_sub, h, sub_self])

private lemma left_symm_cancel {circ : A →ₗ[R] A →ₗ[R] A} (hc : IsLeftNovikovBilin circ)
    (u v w : A) :
    circ u (circ v w) - circ v (circ u w) - circ (circ u v) w + circ (circ v u) w = 0 := by
  calc circ u (circ v w) - circ v (circ u w) - circ (circ u v) w + circ (circ v u) w
      = (circ (circ v u) w - circ v (circ u w)) - (circ (circ u v) w - circ u (circ v w)) := by abel
    _ = 0 := by rw [hc.left_symm u v w, sub_self]

private noncomputable def coeffZeroProj : (A ⊗[R] R[T;T⁻¹]) →ₗ[R] A :=
  TensorProduct.lift
    { toFun a := { toFun f := f.coeff 0 • a, map_add' _ _ := by simp [add_smul],
                   map_smul' _ _ := by simp [mul_smul] }
      map_add' _ _ := by ext f; simp [smul_add]
      map_smul' _ _ := by ext f; simp }

@[simp] private lemma coeffZeroProj_tmul_one (a : A) :
    coeffZeroProj (a ⊗ₜ[R] (1 : R[T;T⁻¹])) = a := by
  have h1 : (1 : R[T;T⁻¹]).coeff 0 = 1 := by
    rw [← map_one C, ← mul_one (C 1), ← T_zero, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  change (1 : R[T;T⁻¹]).coeff 0 • a = a; rw [h1, one_smul]

@[simp] private lemma laurentBracket_one_one (circ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    laurentNovikovBracket circ (x ⊗ₜ[R] (1 : R[T;T⁻¹])) (y ⊗ₜ[R] 1) = 0 := by
  rw [← T_zero, laurentNovikovBracket_tmul_T]; simp
@[simp] private lemma laurentBracket_T1_one (circ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    laurentNovikovBracket circ (x ⊗ₜ[R] (T 1 : R[T;T⁻¹])) (y ⊗ₜ[R] 1) = circ x y ⊗ₜ[R] 1 := by
  rw [← T_zero, laurentNovikovBracket_tmul_T]; norm_num
@[simp] private lemma laurentBracket_one_T1 (circ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    laurentNovikovBracket circ (x ⊗ₜ[R] (1 : R[T;T⁻¹])) (y ⊗ₜ[R] T 1) = (-circ y x) ⊗ₜ[R] 1 := by
  rw [← T_zero, laurentNovikovBracket_tmul_T]; norm_num
private lemma laurentBracket_T1_T1 (circ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    laurentNovikovBracket circ (x ⊗ₜ[R] (T 1 : R[T;T⁻¹])) (y ⊗ₜ[R] T 1) =
      (circ x y - circ y x) ⊗ₜ[R] T 1 := by rw [laurentNovikovBracket_tmul_T]; norm_num
@[simp] private lemma laurentBracket_T2_one (circ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    laurentNovikovBracket circ (x ⊗ₜ[R] (T 2 : R[T;T⁻¹])) (y ⊗ₜ[R] 1) =
      (circ x y + circ x y) ⊗ₜ[R] T 1 := by
  rw [← T_zero, laurentNovikovBracket_tmul_T]; norm_num; rw [two_zsmul]
@[simp] private lemma laurentBracket_one_T2 (circ : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    laurentNovikovBracket circ (x ⊗ₜ[R] (1 : R[T;T⁻¹])) (y ⊗ₜ[R] T 2) =
      (-(circ y x + circ y x)) ⊗ₜ[R] T 1 := by
  rw [← T_zero, laurentNovikovBracket_tmul_T]; norm_num; rw [two_zsmul, neg_add]

private lemma tensor_eq_zero₂ (f : (A ⊗[R] B) → (A ⊗[R] B) → M)
    (ha₁ : ∀ u₁ u₂ v, f (u₁ + u₂) v = f u₁ v + f u₂ v)
    (ha₂ : ∀ u v₁ v₂, f u (v₁ + v₂) = f u v₁ + f u v₂)
    (htmul : ∀ x y a b, f (x ⊗ₜ[R] a) (y ⊗ₜ[R] b) = 0) (u v : A ⊗[R] B) : f u v = 0 :=
  TensorProduct.inductionOn u (fun x a ↦ TensorProduct.inductionOn v (fun y b ↦ htmul x y a b)
    (fun _ _ h₁ h₂ ↦ by rw [ha₂, h₁, h₂, add_zero])) (fun _ _ h₁ h₂ ↦ by rw [ha₁, h₁, h₂, add_zero])

private lemma tensor_eq_zero₃ (f : (A ⊗[R] B) → (A ⊗[R] B) → (A ⊗[R] B) → M)
    (ha₁ : ∀ u₁ u₂ v w, f (u₁ + u₂) v w = f u₁ v w + f u₂ v w)
    (ha₂ : ∀ u v₁ v₂ w, f u (v₁ + v₂) w = f u v₁ w + f u v₂ w)
    (ha₃ : ∀ u v w₁ w₂, f u v (w₁ + w₂) = f u v w₁ + f u v w₂)
    (htmul : ∀ x y z a b c, f (x ⊗ₜ[R] a) (y ⊗ₜ[R] b) (z ⊗ₜ[R] c) = 0)
    (u v w : A ⊗[R] B) : f u v w = 0 :=
  TensorProduct.inductionOn u (fun x a ↦ TensorProduct.inductionOn v
    (fun y b ↦ TensorProduct.inductionOn w (fun z c ↦ htmul x y z a b c)
      (fun _ _ h₁ h₂ ↦ by rw [ha₃, h₁, h₂, add_zero]))
    (fun _ _ h₁ h₂ ↦ by rw [ha₂, h₁, h₂, add_zero])) (fun _ _ h₁ h₂ ↦ by rw [ha₁, h₁, h₂, add_zero])
end InternalHelpers

/-! ### 1. Tensor Lie Bracket and Balinsky–Novikov Affinization (Section 1, Theorem 1.1) -/

section BalinskyNovikov
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- The skew-symmetrized tensor bracket `tensorLieBracket circ diam` of a left Novikov operation
`circ` on `A` and a right Novikov operation `diam` on `B` is a Lie bracket on `A ⊗[R] B`. -/
theorem isLieBracket_tensorLieBracket {circ : A →ₗ[R] A →ₗ[R] A} {diam : B →ₗ[R] B →ₗ[R] B}
    (hc : IsLeftNovikovBilin circ) (hd : IsRightNovikovBilin diam) :
    (tensorLieBracket circ diam).IsLieBracket := by
  obtain ⟨hdrs, hdlc⟩ := isRightNovikovBilin_iff.mp hd
  refine LinearMap.isLieBracket_iff.mpr ⟨fun u ↦ ?_, ?_⟩
  · rw [tensorLieBracket_def]; exact LinearMap.commBracket_self _ u
  · refine tensor_eq_zero₃
      (fun u v w ↦ tensorLieBracket circ diam u (tensorLieBracket circ diam v w) +
        tensorLieBracket circ diam v (tensorLieBracket circ diam w u) +
        tensorLieBracket circ diam w (tensorLieBracket circ diam u v))
      (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp; abel)
      fun x y z a b c ↦ ?_
    have step (u v w : A) (p q r : B) :
        circ (circ u w) v ⊗ₜ[R] diam (diam p r) q - circ (circ u v) w ⊗ₜ[R] diam (diam p q) r =
        circ (circ u w) v ⊗ₜ[R] diam r (diam p q) - circ (circ u v) w ⊗ₜ[R] diam p (diam q r) := by
      have hsub : diam (diam p r) q - diam (diam p q) r =
          diam r (diam p q) - diam p (diam q r) := by
        calc diam (diam p r) q - diam (diam p q) r
            = diam p (diam r q) - diam p (diam q r) - (diam (diam p q) r - diam p (diam q r) -
                (diam (diam p r) q - diam p (diam r q))) := by abel
          _ = diam r (diam p q) - diam p (diam q r) := by
            rw [hdrs p q r, sub_self, sub_zero, hdlc p r q]
      rw [hc.mul_right_comm u w v, ← TensorProduct.tmul_sub, hsub, TensorProduct.tmul_sub]
    have cancel (u v w : A) (r : B) :
        circ u (circ v w) ⊗ₜ[R] r - circ v (circ u w) ⊗ₜ[R] r -
          circ (circ u v) w ⊗ₜ[R] r + circ (circ v u) w ⊗ₜ[R] r = 0 := by
      rw [← TensorProduct.sub_tmul, ← TensorProduct.sub_tmul, ← TensorProduct.add_tmul,
        left_symm_cancel hc u v w, TensorProduct.zero_tmul]
    simp only [tensorLieBracket_tmul, map_sub]; rw [hdlc b a c, hdlc c b a, hdlc a c b]
    let dab := diam c (diam a b); let dbc := diam a (diam b c); let dca := diam b (diam c a)
    calc _ = (circ (circ x z) y ⊗ₜ[R] diam (diam a c) b -
            circ (circ x y) z ⊗ₜ[R] diam (diam a b) c) +
          (circ (circ y x) z ⊗ₜ[R] diam (diam b a) c -
            circ (circ y z) x ⊗ₜ[R] diam (diam b c) a) +
          (circ (circ z y) x ⊗ₜ[R] diam (diam c b) a -
            circ (circ z x) y ⊗ₜ[R] diam (diam c a) b) +
          (circ x (circ y z) ⊗ₜ[R] dbc - circ y (circ x z) ⊗ₜ[R] dbc) +
          (circ y (circ z x) ⊗ₜ[R] dca - circ z (circ y x) ⊗ₜ[R] dca) +
          (circ z (circ x y) ⊗ₜ[R] dab - circ x (circ z y) ⊗ₜ[R] dab) := by abel
      _ = (circ x (circ y z) ⊗ₜ[R] dbc - circ y (circ x z) ⊗ₜ[R] dbc -
            circ (circ x y) z ⊗ₜ[R] dbc + circ (circ y x) z ⊗ₜ[R] dbc) +
          (circ y (circ z x) ⊗ₜ[R] dca - circ z (circ y x) ⊗ₜ[R] dca -
            circ (circ y z) x ⊗ₜ[R] dca + circ (circ z y) x ⊗ₜ[R] dca) +
          (circ z (circ x y) ⊗ₜ[R] dab - circ x (circ z y) ⊗ₜ[R] dab -
            circ (circ z x) y ⊗ₜ[R] dab + circ (circ x z) y ⊗ₜ[R] dab) := by
        rw [step x y z a b c, step y z x b c a, step z x y c a b]; abel
      _ = 0 := by rw [cancel x y z dbc, cancel y z x dca, cancel z x y dab, add_zero, add_zero]

private lemma isRightNovikovBilin_comp_derivation {dot : B →ₗ[R] B →ₗ[R] B}
    (hdot : IsCommAssocBilin dot) {D : B →ₗ[R] B}
    (hD : ∀ a b : B, D (dot a b) = dot (D a) b + dot a (D b)) :
    IsRightNovikovBilin (dot.comp D) :=
  isRightNovikovBilin_iff.mpr ⟨fun a b c ↦ by
      simp only [LinearMap.comp_apply, hD, map_add, LinearMap.add_apply]
      rw [hdot.assoc (D a) (D b) c, hdot.assoc (D a) (D c) b, hdot.assoc (D (D a)) b c,
        hdot.assoc (D (D a)) c b, hdot.comm b c]; abel,
    fun a b c ↦ by simp only [LinearMap.comp_apply]; rw [← hdot.assoc (D a) (D b) c,
      hdot.comm (D a) (D b), hdot.assoc (D b) (D a) c]⟩

private lemma isRightNovikovBilin_laurentRightDiffMul :
    IsRightNovikovBilin (laurentRightDiffMul R) := by
  rw [laurentRightDiffMul_def, rightDiffMulOfDerivation_def]
  exact isRightNovikovBilin_comp_derivation isCommAssocBilin_mul fun _ _ ↦ by
    simp [smul_eq_mul]; ring

private lemma isLieBracket_laurentNovikovBracket_iff_invTwo [Invertible (2 : R)]
    (circ : A →ₗ[R] A →ₗ[R] A) :
    (laurentNovikovBracket circ).IsLieBracket ↔ IsLeftNovikovBilin circ := by
  refine ⟨fun hL ↦ ?_, fun hc ↦ by
    rw [laurentNovikovBracket_def]
    exact isLieBracket_tensorLieBracket hc isRightNovikovBilin_laurentRightDiffMul⟩
  have hjac := (LinearMap.isLieBracket_iff.mp hL).2
  refine isLeftNovikovBilin_iff.mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · have h1 := congrArg (coeffZeroProj (R := R) (A := A))
      (hjac (x ⊗ₜ[R] T 1) (y ⊗ₜ[R] T 1) (z ⊗ₜ[R] 1))
    simp only [laurentBracket_T1_one, laurentBracket_one_T1, laurentBracket_T1_T1, map_neg,
      map_sub, TensorProduct.neg_tmul, TensorProduct.sub_tmul, map_add, map_zero,
      coeffZeroProj_tmul_one] at h1
    exact sub_eq_zero.mp <| neg_eq_zero.mp (by rw [← h1]; abel)
  · have h2 := congrArg (coeffZeroProj (R := R) (A := A))
      (hjac (x ⊗ₜ[R] T 2) (y ⊗ₜ[R] 1) (z ⊗ₜ[R] 1))
    simp only [laurentBracket_one_one, laurentBracket_one_T2, laurentBracket_T2_one,
      laurentBracket_one_T1, map_zero, map_neg, neg_neg, map_add, LinearMap.add_apply,
      TensorProduct.neg_tmul, zero_add, coeffZeroProj_tmul_one] at h2
    have h2' : (2 : ℕ) • (circ (circ x z) y - circ (circ x y) z) = 0 := by
      rw [two_nsmul, ← h2]; abel
    exact (sub_eq_zero.mp (eq_zero_of_two_nsmul R h2')).symm

/-- Over a field `k` of characteristic zero, `laurentNovikovBracket circ` on `V ⊗[k] k[T;T⁻¹]` is a
Lie bracket if and only if `circ` defines a Novikov algebra on `V`. -/
theorem isLieBracket_laurentNovikovBracket_iff {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (circ : V →ₗ[k] V →ₗ[k] V) :
    (laurentNovikovBracket circ).IsLieBracket ↔ IsLeftNovikovBilin circ :=
  let _ : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  isLieBracket_laurentNovikovBracket_iff_invTwo circ
end BalinskyNovikov

/-! ### 2. Direct and Derivation Transposed Poisson Constructions (Theorem 2.1, Remark 2.2) -/

section DirectAndDerivationConstructions
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- The commutator `[x, y] = x ∘ y - y ∘ x` of a transposed Novikov-Poisson algebra `(A, dot, circ)`
forms a transposed Poisson algebra `(A, dot, circ.commBracket)`. -/
theorem IsTransposedNovikovPoisson.isTransposedPoissonPair_commBracket
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) :
    IsTransposedPoissonPair dot circ.commBracket := by
  have hls : circ.IsLeftSymmetric := (Eq.mp (isLeftNovikovBilin_def circ) h.leftNovikov).1
  refine isTransposedPoissonPair_iff.mpr
    ⟨h.commAssoc, hls.isLieAdmissible.isLieBracket_commBracket, fun x y z ↦ ?_⟩
  simp only [LinearMap.commBracket_apply, map_sub, smul_sub, h.two_nsmul_dot_circ]; abel

/-- Canonical `NonUnitalCommRing` form of the commutator transposed Poisson construction. -/
theorem isTransposedPoissonBracket_commBracket_of_isTransposedNovikovPoisson {C : Type*}
    [NonUnitalCommRing C] [Module R C] [IsScalarTower R C C] [SMulCommClass R C C]
    {circ : C →ₗ[R] C →ₗ[R] C} (h : IsTransposedNovikovPoisson (LinearMap.mul R C) circ) :
    circ.commBracket.IsTransposedPoissonBracket :=
  isTransposedPoissonPair_mul_iff.mp h.isTransposedPoissonPair_commBracket

/-- If `circ` is a left Novikov operation and `D` is a derivation of `circ`, then
`derivationNovikovBracket circ D` (`[x, y]_D = D(x) ∘ y - D(y) ∘ x`) is a Lie bracket. -/
theorem IsLeftNovikovBilin.isLieBracket_derivationNovikovBracket {circ : A →ₗ[R] A →ₗ[R] A}
    (hc : IsLeftNovikovBilin circ) {D : A →ₗ[R] A}
    (hD : ∀ x y : A, D (circ x y) = circ (D x) y + circ x (D y)) :
    (derivationNovikovBracket circ D).IsLieBracket := by
  refine LinearMap.isLieBracket_iff.mpr ⟨fun x ↦ ?_, fun x y z ↦ ?_⟩
  · rw [derivationNovikovBracket_def]; exact LinearMap.commBracket_self _ x
  · simp only [derivationNovikovBracket_apply, map_sub, hD, map_add, LinearMap.add_apply]
    rw [hc.mul_right_comm (D (D x)) z y, hc.mul_right_comm (D (D y)) z x,
      hc.mul_right_comm (D (D z)) y x]
    calc _ = (circ (D x) (circ (D y) z) - circ (D y) (circ (D x) z) -
            circ (circ (D x) (D y)) z + circ (circ (D y) (D x)) z) +
          (circ (D y) (circ (D z) x) - circ (D z) (circ (D y) x) -
            circ (circ (D y) (D z)) x + circ (circ (D z) (D y)) x) +
          (circ (D z) (circ (D x) y) - circ (D x) (circ (D z) y) -
            circ (circ (D z) (D x)) y + circ (circ (D x) (D z)) y) := by abel
      _ = 0 := by rw [left_symm_cancel hc (D x) (D y) z, left_symm_cancel hc (D y) (D z) x,
        left_symm_cancel hc (D z) (D x) y, add_zero, add_zero]

/-- If `(A, dot, circ)` is a transposed Novikov-Poisson algebra and `D` is a derivation of both
`dot` and `circ`, then `(A, dot, derivationNovikovBracket circ D)` is transposed Poisson. -/
theorem IsTransposedNovikovPoisson.isTransposedPoissonPair_derivationNovikovBracket
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) {D : A →ₗ[R] A}
    (hDdot : ∀ x y : A, D (dot x y) = dot (D x) y + dot x (D y))
    (hDcirc : ∀ x y : A, D (circ x y) = circ (D x) y + circ x (D y)) :
    IsTransposedPoissonPair dot (derivationNovikovBracket circ D) := by
  refine isTransposedPoissonPair_iff.mpr
    ⟨h.commAssoc, h.leftNovikov.isLieBracket_derivationNovikovBracket hDcirc, fun x y z ↦ ?_⟩
  simp only [derivationNovikovBracket_apply, map_sub, smul_sub, h.two_nsmul_dot_circ,
    hDdot, map_add, LinearMap.add_apply]; rw [h.mul_circ_comm (D z) x y]; abel

/-- Canonical `NonUnitalCommRing` form of the derivation-twisted transposed Poisson construction. -/
theorem isTransposedPoissonBracket_derivationNovikovBracket_of_isTransposedNovikovPoisson
    {C : Type*} [NonUnitalCommRing C] [Module R C] [IsScalarTower R C C] [SMulCommClass R C C]
    {circ : C →ₗ[R] C →ₗ[R] C} (h : IsTransposedNovikovPoisson (LinearMap.mul R C) circ)
    {D : C →ₗ[R] C} (hDmul : ∀ x y : C, D (x * y) = D x * y + x * D y)
    (hDcirc : ∀ x y : C, D (circ x y) = circ (D x) y + circ x (D y)) :
    (derivationNovikovBracket circ D).IsTransposedPoissonBracket :=
  isTransposedPoissonPair_mul_iff.mp
    (h.isTransposedPoissonPair_derivationNovikovBracket hDmul hDcirc)

/-- Every classical Novikov-Poisson algebra `(A, dot, circ)` induces a transposed Poisson algebra
`(A, dot, circ.commBracket)` under the commutator of `circ`. -/
theorem IsNovikovPoisson.isTransposedPoissonPair_commBracket {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsNovikovPoisson dot circ) : IsTransposedPoissonPair dot circ.commBracket := by
  obtain ⟨hdot, hcirc, hnp1, hnp2⟩ := isNovikovPoisson_iff.mp h
  have hls : circ.IsLeftSymmetric := (Eq.mp (isLeftNovikovBilin_def circ) hcirc).1
  refine isTransposedPoissonPair_iff.mpr
    ⟨hdot, hls.isLieAdmissible.isLieBracket_commBracket, fun x y z ↦ ?_⟩
  simp only [LinearMap.commBracket_apply, map_sub, two_nsmul]
  have h1 : circ x (dot z y) - circ y (dot z x) = dot z (circ x y) - dot z (circ y x) := by
    rw [hdot.comm z y, hdot.comm z x, ← hnp2 x y z, hdot.comm (circ x y) z, hdot.comm (circ y x) z]
  rw [hnp1 z x y, hnp1 z y x]
  calc _ = dot z (circ x y) - dot z (circ y x) + (circ x (dot z y) - circ y (dot z x)) := by rw [h1]
    _ = dot z (circ x y) - circ y (dot z x) + (circ x (dot z y) - dot z (circ y x)) := by abel

/-- Every differential Novikov-Poisson algebra is a classical Novikov-Poisson algebra. -/
theorem IsDiffNovikovPoisson.isNovikovPoisson {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsDiffNovikovPoisson dot circ) : IsNovikovPoisson dot circ := by
  obtain ⟨hdot, hcirc, hd1, hd2⟩ := isDiffNovikovPoisson_iff.mp h
  refine isNovikovPoisson_iff.mpr ⟨hdot, hcirc,
    fun x y z ↦ by rw [hdot.comm x y, ← hd1 z y x, hdot.comm],
    fun x y z ↦ by
      rw [hd2 y z x, hd2 x z y, hdot.comm y (circ x z), hd1 z x y, hdot.comm x (circ y z),
        hd1 z y x, hdot.comm y x]; abel⟩

/-- There exists a Novikov-Poisson algebra `(ℂ[X] ⊗[ℂ] ℂ[X], *, circ)` with a derivation `D` of
both `*` and `circ` such that `derivationNovikovBracket circ D` is not transposed Poisson. -/
theorem exists_isNovikovPoisson_not_isTransposedPoissonPair_derivationNovikovBracket :
    ∃ (circ : (Polynomial ℂ ⊗[ℂ] Polynomial ℂ) →ₗ[ℂ]
        (Polynomial ℂ ⊗[ℂ] Polynomial ℂ) →ₗ[ℂ] (Polynomial ℂ ⊗[ℂ] Polynomial ℂ))
      (D : (Polynomial ℂ ⊗[ℂ] Polynomial ℂ) →ₗ[ℂ] (Polynomial ℂ ⊗[ℂ] Polynomial ℂ)),
      IsNovikovPoisson (LinearMap.mul ℂ (Polynomial ℂ ⊗[ℂ] Polynomial ℂ)) circ ∧
      (∀ x y, D (x * y) = D x * y + x * D y) ∧ (∀ x y, D (circ x y) = circ (D x) y + circ x (D y)) ∧
      ¬ IsTransposedPoissonPair (LinearMap.mul ℂ (Polynomial ℂ ⊗[ℂ] Polynomial ℂ))
          (derivationNovikovBracket circ D) := by
  let d0 : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ) := 0
  let dx : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ) := Polynomial.derivative'
  let d1 := Derivation.tensorAdd dx d0; let d2 := Derivation.tensorAdd d0 dx
  let circ := (rightDiffMulOfDerivation d1).flip
  have hcomm_map : d2.toLinearMap.comp d1.toLinearMap = d1.toLinearMap.comp d2.toLinearMap :=
    TensorProduct.ext' fun p q ↦ by simp [d1, d2, d0]
  have hcomm (u : Polynomial ℂ ⊗[ℂ] Polynomial ℂ) : d2 (d1 u) = d1 (d2 u) :=
    LinearMap.congr_fun hcomm_map u
  have hln : IsLeftNovikovBilin circ := by
    rw [← isRightNovikovBilin_def, rightDiffMulOfDerivation_def]
    exact isRightNovikovBilin_comp_derivation isCommAssocBilin_mul fun _ _ ↦ by
      simp [smul_eq_mul]; ring
  have hdiff : IsDiffNovikovPoisson (LinearMap.mul ℂ (Polynomial ℂ ⊗[ℂ] Polynomial ℂ)) circ :=
    isDiffNovikovPoisson_iff.mpr ⟨isCommAssocBilin_mul, hln, fun _ _ _ ↦ by simp [circ]; ring,
      fun _ _ _ ↦ by simp [circ, smul_eq_mul]; ring⟩
  refine ⟨circ, d2.toLinearMap, hdiff.isNovikovPoisson,
    fun _ _ ↦ by simp [smul_eq_mul]; ring, fun x y ↦ ?_, fun htp ↦ ?_⟩
  · simp only [circ, LinearMap.flip_apply, rightDiffMulOfDerivation_apply, Derivation.coeFn_coe]
    rw [d2.leibniz (d1 y) x, smul_eq_mul, smul_eq_mul, hcomm y]; ring
  · have htl := (isTransposedPoissonPair_iff.mp htp).2.2
    have hone (w : Polynomial ℂ ⊗[ℂ] Polynomial ℂ) :
        derivationNovikovBracket circ d2.toLinearMap 1 w = 0 := by simp [circ]
    have hzero := htl 1 (Polynomial.X ⊗ₜ[ℂ] 1) (1 ⊗ₜ[ℂ] Polynomial.X)
    simp only [LinearMap.mul_apply', mul_one, hone, mul_zero, smul_zero, add_zero] at hzero
    have heval : derivationNovikovBracket circ d2.toLinearMap
        (1 ⊗ₜ[ℂ] Polynomial.X) (Polynomial.X ⊗ₜ[ℂ] 1) = 1 ⊗ₜ[ℂ] 1 := by
      simp [circ, d1, d2, d0, dx, Algebra.TensorProduct.tmul_mul_tmul]
    rw [heval] at hzero
    exact one_ne_zero (α := Polynomial ℂ)
      (by simpa using congrArg (Algebra.TensorProduct.lmul' ℂ (S := Polynomial ℂ)) hzero.symm)
end DirectAndDerivationConstructions

/-! ### 3. Right Differential Novikov-Poisson Algebras & Tensor Affinization (2.5–2.10, 2.3–2.4) -/

section RightDiffAndTensorAffinization
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- `(B, dot, diam)` is right differential Novikov-Poisson if and only if `(B, dot, diam.flip)` is
differential Novikov-Poisson. -/
theorem isRightDiffNovikovPoisson_iff_flip (dot diam : B →ₗ[R] B →ₗ[R] B) :
    IsRightDiffNovikovPoisson dot diam ↔ IsDiffNovikovPoisson dot diam.flip := by
  rw [isRightDiffNovikovPoisson_iff, isDiffNovikovPoisson_iff, isRightNovikovBilin_def]
  simp only [LinearMap.flip_apply]

/-- In any right differential Novikov-Poisson algebra, `(a · b) ⋄ c - (a · c) ⋄ b = a · (b ⋄ c) -
a · (c ⋄ b)`. -/
theorem IsRightDiffNovikovPoisson.diam_dot_sub {dot diam : B →ₗ[R] B →ₗ[R] B}
    (h : IsRightDiffNovikovPoisson dot diam) (a b c : B) :
    diam (dot a b) c - diam (dot a c) b = dot a (diam b c) - dot a (diam c b) := by
  obtain ⟨hdot, _, hrd1, hrd2⟩ := isRightDiffNovikovPoisson_iff.mp h
  rw [hrd2 a b c, hrd2 a c b, hrd1 a c b, hrd1 a b c, hdot.comm c b]; abel

/-- For any commutative associative `dot` on `B` and derivation `D` of `dot`, `dot.comp D` makes
`(B, dot, dot.comp D)` right differential Novikov-Poisson. -/
theorem isRightDiffNovikovPoisson_comp_derivation {dot : B →ₗ[R] B →ₗ[R] B}
    (hdot : IsCommAssocBilin dot) {D : B →ₗ[R] B}
    (hD : ∀ a b : B, D (dot a b) = dot (D a) b + dot a (D b)) :
    IsRightDiffNovikovPoisson dot (dot.comp D) :=
  isRightDiffNovikovPoisson_iff.mpr
    ⟨hdot, isRightNovikovBilin_comp_derivation hdot hD,
      fun _ _ _ ↦ by simp only [LinearMap.comp_apply, hdot.assoc], fun a b c ↦ by
        simp only [LinearMap.comp_apply, hD, map_add, LinearMap.add_apply]
        rw [hdot.assoc (D a) b c, hdot.comm b c, ← hdot.assoc (D a) c b, hdot.assoc a (D b) c]⟩

/-- Every commutative `R`-algebra `C` with `D : Derivation R C C` forms a right differential
Novikov-Poisson algebra under `rightDiffMulOfDerivation D`. -/
theorem isRightDiffNovikovPoisson_rightDiffMulOfDerivation {C : Type*} [CommRing C] [Algebra R C]
    (D : Derivation R C C) :
    IsRightDiffNovikovPoisson (LinearMap.mul R C) (rightDiffMulOfDerivation D) := by
  rw [rightDiffMulOfDerivation_def]
  exact isRightDiffNovikovPoisson_comp_derivation isCommAssocBilin_mul fun _ _ ↦ by
    simp [smul_eq_mul]; ring

variable (R) in
/-- `R[T;T⁻¹]` with `d/dT` is right differential Novikov-Poisson under `laurentRightDiffMul R`. -/
theorem isRightDiffNovikovPoisson_laurentRightDiffMul :
    IsRightDiffNovikovPoisson (LinearMap.mul R R[T;T⁻¹]) (laurentRightDiffMul R) := by
  rw [laurentRightDiffMul_def]; exact isRightDiffNovikovPoisson_rightDiffMulOfDerivation _

/-- Tensor product of two commutative associative bilinear operations is commutative associative. -/
theorem isCommAssocBilin_tensorBilin {dot₁ : A →ₗ[R] A →ₗ[R] A} {dot₂ : B →ₗ[R] B →ₗ[R] B}
    (h₁ : IsCommAssocBilin dot₁) (h₂ : IsCommAssocBilin dot₂) :
    IsCommAssocBilin (tensorBilin dot₁ dot₂) :=
  isCommAssocBilin_iff.mpr
    ⟨fun u v w ↦ sub_eq_zero.mp <| tensor_eq_zero₃
      (fun u v w ↦ tensorBilin dot₁ dot₂ (tensorBilin dot₁ dot₂ u v) w -
        tensorBilin dot₁ dot₂ u (tensorBilin dot₁ dot₂ v w))
      (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp; abel) (fun _ _ _ _ ↦ by simp; abel)
      (fun _ _ _ _ _ _ ↦ by simp [h₁.assoc, h₂.assoc]) u v w,
     fun u v ↦ sub_eq_zero.mp <| tensor_eq_zero₂
      (fun u v ↦ tensorBilin dot₁ dot₂ u v - tensorBilin dot₁ dot₂ v u)
      (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp; abel)
      (fun x y a b ↦ by simp [h₁.comm x y, h₂.comm a b]) u v⟩

/-- The tensor product of a transposed Novikov-Poisson algebra `(A, dot₁, circ)` and a right
differential Novikov-Poisson algebra `(B, dot₂, diam)` is transposed Poisson. -/
theorem isTransposedPoissonPair_tensor {dot₁ circ : A →ₗ[R] A →ₗ[R] A}
    {dot₂ diam : B →ₗ[R] B →ₗ[R] B} (hA : IsTransposedNovikovPoisson dot₁ circ)
    (hB : IsRightDiffNovikovPoisson dot₂ diam) :
    IsTransposedPoissonPair (tensorBilin dot₁ dot₂) (tensorLieBracket circ diam) := by
  obtain ⟨hdot₂, hdiam, hrd1, _⟩ := isRightDiffNovikovPoisson_iff.mp hB
  refine isTransposedPoissonPair_iff.mpr
    ⟨isCommAssocBilin_tensorBilin hA.commAssoc hdot₂,
      isLieBracket_tensorLieBracket hA.leftNovikov hdiam, fun u v w ↦ sub_eq_zero.mp ?_⟩
  refine tensor_eq_zero₃
    (fun u v w ↦ (2 : ℕ) • tensorBilin dot₁ dot₂ w (tensorLieBracket circ diam u v) -
      (tensorLieBracket circ diam (tensorBilin dot₁ dot₂ w u) v +
        tensorLieBracket circ diam u (tensorBilin dot₁ dot₂ w v)))
    (fun _ _ _ _ ↦ by simp [smul_add]; abel) (fun _ _ _ _ ↦ by simp [smul_add]; abel)
    (fun _ _ _ _ ↦ by simp [smul_add]; abel) (fun x y z a b c ↦ ?_) u v w
  have hc1 : dot₂ c (diam a b) = diam a (dot₂ c b) := by
    rw [hdot₂.comm c (diam a b), hrd1 a b c, hdot₂.comm b c]
  have hc2 : dot₂ c (diam b a) = diam b (dot₂ c a) := by
    rw [hdot₂.comm c (diam b a), hrd1 b a c, hdot₂.comm a c]
  have hdiff : circ (dot₁ z x) y ⊗ₜ[R] diam (dot₂ c a) b -
      circ (dot₁ z x) y ⊗ₜ[R] diam (dot₂ c b) a =
      circ (dot₁ z x) y ⊗ₜ[R] dot₂ c (diam a b) - circ (dot₁ z x) y ⊗ₜ[R] dot₂ c (diam b a) := by
    rw [← TensorProduct.tmul_sub, hB.diam_dot_sub c a b, TensorProduct.tmul_sub]
  have h2t (p : A) (q : B) : (2 : ℕ) • (p ⊗ₜ[R] q) = ((2 : ℕ) • p) ⊗ₜ[R] q := by
    rw [two_nsmul, two_nsmul, TensorProduct.add_tmul]
  simp only [tensorLieBracket_tmul, tensorBilin_tmul, map_sub, smul_sub, h2t,
    hA.two_nsmul_dot_circ, TensorProduct.add_tmul]; rw [hA.mul_circ_comm z y x]
  calc _ = (circ (dot₁ z x) y ⊗ₜ[R] dot₂ c (diam a b) -
          circ (dot₁ z x) y ⊗ₜ[R] dot₂ c (diam b a)) -
        (circ (dot₁ z x) y ⊗ₜ[R] diam (dot₂ c a) b - circ (dot₁ z x) y ⊗ₜ[R] diam (dot₂ c b) a) +
        (circ x (dot₁ z y) ⊗ₜ[R] dot₂ c (diam a b) - circ x (dot₁ z y) ⊗ₜ[R] diam a (dot₂ c b)) -
        (circ y (dot₁ z x) ⊗ₜ[R] dot₂ c (diam b a) -
          circ y (dot₁ z x) ⊗ₜ[R] diam b (dot₂ c a)) := by abel
    _ = 0 := by rw [hdiff, hc1, hc2]; abel

/-- Specializing the tensor-product transposed Poisson construction to `R[T;T⁻¹]` recovers
`(laurentDot dot, laurentNovikovBracket circ)`. -/
theorem tensor_laurentRightDiffMul_eq (dot circ : A →ₗ[R] A →ₗ[R] A) :
    tensorBilin dot (LinearMap.mul R R[T;T⁻¹]) = laurentDot dot ∧
      tensorLieBracket circ (laurentRightDiffMul R) = laurentNovikovBracket circ :=
  ⟨(laurentDot_def dot).symm, (laurentNovikovBracket_def circ).symm⟩

/-- `laurentDot dot` is commutative associative if and only if `dot` is commutative associative. -/
theorem isCommAssocBilin_laurentDot_iff (dot : A →ₗ[R] A →ₗ[R] A) :
    IsCommAssocBilin (laurentDot dot) ↔ IsCommAssocBilin dot := by
  refine ⟨fun hL ↦ isCommAssocBilin_iff.mpr ⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩,
    fun h ↦ by rw [laurentDot_def]; exact isCommAssocBilin_tensorBilin h isCommAssocBilin_mul⟩
  · simpa only [laurentDot_tmul, mul_one, coeffZeroProj_tmul_one] using
      congrArg (coeffZeroProj (R := R) (A := A)) (hL.assoc (x ⊗ₜ[R] 1) (y ⊗ₜ[R] 1) (z ⊗ₜ[R] 1))
  · simpa only [laurentDot_tmul, mul_one, coeffZeroProj_tmul_one] using
      congrArg (coeffZeroProj (R := R) (A := A)) (hL.comm (x ⊗ₜ[R] 1) (y ⊗ₜ[R] 1))

private lemma isTransposedPoissonPair_laurent_iff_invTwo [Invertible (2 : R)]
    (dot circ : A →ₗ[R] A →ₗ[R] A) :
    IsTransposedPoissonPair (laurentDot dot) (laurentNovikovBracket circ) ↔
      IsTransposedNovikovPoisson dot circ := by
  refine ⟨fun hTP ↦ ?_, fun hTNP ↦ by
    rw [laurentDot_def, laurentNovikovBracket_def]
    exact isTransposedPoissonPair_tensor hTNP (isRightDiffNovikovPoisson_laurentRightDiffMul R)⟩
  obtain ⟨hdotL, hlieL, htl⟩ := isTransposedPoissonPair_iff.mp hTP
  refine isTransposedNovikovPoisson_iff.mpr
    ⟨(isCommAssocBilin_laurentDot_iff dot).mp hdotL,
      (isLieBracket_laurentNovikovBracket_iff_invTwo circ).mp hlieL,
      fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · have h1 := congrArg (coeffZeroProj (R := R) (A := A))
      (htl (y ⊗ₜ[R] 1) (z ⊗ₜ[R] 1) (x ⊗ₜ[R] T 1))
    simp only [laurentBracket_one_one, laurentDot_tmul, mul_one, laurentBracket_T1_one,
      laurentBracket_one_T1, TensorProduct.neg_tmul, map_zero, smul_zero, map_add, map_neg,
      coeffZeroProj_tmul_one] at h1
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg, ← h1])
  · simpa only [laurentBracket_T1_one, laurentDot_tmul, mul_one, one_mul, map_nsmul, map_add,
      coeffZeroProj_tmul_one] using
      congrArg (coeffZeroProj (R := R) (A := A)) (htl (x ⊗ₜ[R] T 1) (y ⊗ₜ[R] 1) (z ⊗ₜ[R] 1))

/-- Over a field `k` of characteristic zero, `(V ⊗[k] k[T;T⁻¹], laurentDot dot,
laurentNovikovBracket circ)` is transposed Poisson if and only if `(V, dot, circ)` is transposed
Novikov-Poisson. -/
theorem isTransposedPoissonPair_laurent_iff {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] (dot circ : V →ₗ[k] V →ₗ[k] V) :
    IsTransposedPoissonPair (laurentDot dot) (laurentNovikovBracket circ) ↔
      IsTransposedNovikovPoisson dot circ :=
  let _ : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  isTransposedPoissonPair_laurent_iff_invTwo dot circ

/-- One-dimensional commutative associative multiplication `e · e = α e` on `R` (`e = 1`). -/
def dimOneDot (α : R) : R →ₗ[R] R →ₗ[R] R := α • LinearMap.mul R R
/-- Evaluation formula for `dimOneDot`. -/
@[simp] theorem dimOneDot_apply (α x y : R) : dimOneDot α x y = α * (x * y) := by rfl

/-- `(R, dimOneDot α, LinearMap.mul R R)` is transposed Novikov-Poisson for every `α : R`. -/
theorem isTransposedNovikovPoisson_dimOneDot (α : R) :
    IsTransposedNovikovPoisson (dimOneDot α) (LinearMap.mul R R) :=
  isTransposedNovikovPoisson_iff.mpr ⟨isCommAssocBilin_iff.mpr
      ⟨fun _ _ _ ↦ by simp; ring, fun _ _ ↦ by simp; ring⟩,
    isCommAssocBilin_mul.isLeftNovikovBilin, fun _ _ _ ↦ by simp; ring,
    fun _ _ _ ↦ by rw [two_nsmul]; simp; ring⟩

/-- Affinizing `(R, dimOneDot α, *)` yields a transposed Poisson algebra on `R ⊗[R] R[T;T⁻¹]` with
`(1 ⊗ T^m) · (1 ⊗ T^n) = α ⊗ T^{m+n}` and `[1 ⊗ T^m, 1 ⊗ T^n] = (m - n) • 1 ⊗ T^{m+n-1}`. -/
theorem isTransposedPoissonPair_laurent_dimOneDot (α : R) :
    IsTransposedPoissonPair (laurentDot (dimOneDot α)) (laurentNovikovBracket (LinearMap.mul R R)) ∧
      (∀ m n : ℤ, laurentDot (dimOneDot α) ((1 : R) ⊗ₜ[R] T m) ((1 : R) ⊗ₜ[R] T n) =
        (α • (1 : R)) ⊗ₜ[R] T (m + n)) ∧
      (∀ m n : ℤ, laurentNovikovBracket (LinearMap.mul R R) ((1 : R) ⊗ₜ[R] T m) ((1 : R) ⊗ₜ[R] T n)
        = ((m - n) • (1 : R)) ⊗ₜ[R] T (m + n - 1)) := by
  refine ⟨?_, fun m n ↦ ?_, fun m n ↦ ?_⟩
  · rw [laurentDot_def, laurentNovikovBracket_def]
    exact isTransposedPoissonPair_tensor (isTransposedNovikovPoisson_dimOneDot α)
      (isRightDiffNovikovPoisson_laurentRightDiffMul R)
  · rw [laurentDot_tmul_T, dimOneDot_apply, mul_one, mul_one, smul_eq_mul, mul_one]
  · rw [laurentNovikovBracket_tmul_T, LinearMap.mul_apply', mul_one]; congr 1; simp [zsmul_eq_mul]
end RightDiffAndTensorAffinization

/-! ### 4. Centroid Constructions and 3D Centroid Example (Section 2.2.1, 2.12–2.15) -/

section CentroidConstructions
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Left multiplication `dot p` belongs to the centroid of any commutative associative `dot`. -/
theorem IsCommAssocBilin.isBilinCentroid_leftMul {dot : A →ₗ[R] A →ₗ[R] A}
    (hdot : IsCommAssocBilin dot) (p : A) : IsBilinCentroid dot (dot p) :=
  isBilinCentroid_iff.mpr fun x y ↦
    ⟨by rw [← hdot.assoc p x y, hdot.comm p x, hdot.assoc x p y], (hdot.assoc p x y).symm⟩

/-- Scalar multiplication `α • LinearMap.id` belongs to the centroid of any bilinear `op`. -/
theorem isBilinCentroid_smul_id (op : A →ₗ[R] A →ₗ[R] A) (α : R) :
    IsBilinCentroid op (α • LinearMap.id) := isBilinCentroid_iff.mpr fun _ _ ↦ by simp

variable (R) in
/-- Canonical `NonAssocRing.IsCentroidMap` form of left multiplication on a `NonUnitalCommRing`. -/
theorem isCentroidMap_mulLeft {C : Type*} [NonUnitalCommRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] (p : C) :
    NonAssocRing.IsCentroidMap (LinearMap.mulLeft R p) :=
  isBilinCentroid_mul_iff.mp (isCommAssocBilin_mul.isBilinCentroid_leftMul p)

/-- For any commutative associative `dot` and centroid map `φ`, `centroidNovikovMul dot φ`
(`x ∘ y = x · φ(y)`) defines a transposed Novikov-Poisson algebra. -/
theorem isTransposedNovikovPoisson_centroidNovikovMul {dot : A →ₗ[R] A →ₗ[R] A}
    (hdot : IsCommAssocBilin dot) {φ : A →ₗ[R] A} (hφ : IsBilinCentroid dot φ) :
    IsTransposedNovikovPoisson dot (centroidNovikovMul dot φ) := by
  have hφ' := isBilinCentroid_iff.mp hφ
  have hca : IsCommAssocBilin (centroidNovikovMul dot φ) := isCommAssocBilin_iff.mpr
    ⟨fun x y z ↦ by simp only [centroidNovikovMul_apply]; rw [hdot.assoc, ← (hφ' y (φ z)).2],
     fun x y ↦ by simp only [centroidNovikovMul_apply]; rw [← (hφ' x y).1, hdot.comm, (hφ' y x).1]⟩
  refine isTransposedNovikovPoisson_iff.mpr ⟨hdot, hca.isLeftNovikovBilin,
    fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [centroidNovikovMul_apply]
    rw [hdot.assoc x y (φ z), ← (hφ' y z).1, hdot.comm y z, (hφ' z y).1, ← hdot.assoc x z (φ y)]
  · simp only [centroidNovikovMul_apply, two_nsmul]
    rw [(hφ' z y).1, ← hdot.assoc x z (φ y), hdot.comm x z, hdot.assoc z x (φ y)]

/-- Canonical `NonUnitalCommRing` form of the centroid transposed Novikov-Poisson construction. -/
theorem isTransposedNovikovPoisson_centroidNovikovMul_of_isCentroidMap {C : Type*}
    [NonUnitalCommRing C] [Module R C] [IsScalarTower R C C] [SMulCommClass R C C]
    {φ : C →ₗ[R] C} (hφ : NonAssocRing.IsCentroidMap φ) :
    IsTransposedNovikovPoisson (LinearMap.mul R C) (centroidNovikovMul (LinearMap.mul R C) φ) :=
  isTransposedNovikovPoisson_centroidNovikovMul isCommAssocBilin_mul
    (isBilinCentroid_mul_iff.mpr hφ)

/-- For any commutative associative `dot` and `p : A`, `rescaleBilin dot dot p`
(`x ∘ y = p · (x · y)`) defines a transposed Novikov-Poisson algebra. -/
theorem isTransposedNovikovPoisson_rescaleBilin_self {dot : A →ₗ[R] A →ₗ[R] A}
    (hdot : IsCommAssocBilin dot) (p : A) :
    IsTransposedNovikovPoisson dot (rescaleBilin dot dot p) := by
  have heq : rescaleBilin dot dot p = centroidNovikovMul dot (dot p) := by
    ext x y; simp only [rescaleBilin_apply, centroidNovikovMul_apply]
    rw [← hdot.assoc p x y, hdot.comm p x, hdot.assoc x p y]
  rw [heq]
  exact isTransposedNovikovPoisson_centroidNovikovMul hdot (hdot.isBilinCentroid_leftMul p)

/-- For any commutative associative `dot` and `α : R`, `α • dot` (`x ∘ y = α • (x · y)`) defines a
transposed Novikov-Poisson algebra. -/
theorem isTransposedNovikovPoisson_smul_self {dot : A →ₗ[R] A →ₗ[R] A}
    (hdot : IsCommAssocBilin dot) (α : R) : IsTransposedNovikovPoisson dot (α • dot) := by
  have heq : α • dot = centroidNovikovMul dot (α • LinearMap.id) := by ext x y; simp
  rw [heq]; exact isTransposedNovikovPoisson_centroidNovikovMul hdot (isBilinCentroid_smul_id dot α)

private lemma ext_fin3 {u v : Fin 3 → ℂ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  funext ⟨i, hi⟩; match i, hi with | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2

/-- Three-dimensional commutative associative multiplication on `Fin 3 → ℂ` with basis products
`e₁ · e₃ = e₃ · e₁ = e₁`, `e₂ · e₃ = e₃ · e₂ = e₂`, and `e₃ · e₃ = e₃`. -/
noncomputable def threeDimIdempotentDot : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y ↦ ![x 0 * y 2 + x 2 * y 0, x 1 * y 2 + x 2 * y 1, x 2 * y 2])
    (fun _ _ _ ↦ ext_fin3 (by simp; ring) (by simp; ring) (by simp; ring))
    (fun _ _ _ ↦ ext_fin3 (by simp; ring) (by simp; ring) (by simp; ring))
    (fun _ _ _ ↦ ext_fin3 (by simp; ring) (by simp; ring) (by simp; ring))
    (fun _ _ _ ↦ ext_fin3 (by simp; ring) (by simp; ring) (by simp; ring))
/-- Evaluation formula for `threeDimIdempotentDot`. -/
@[simp] theorem threeDimIdempotentDot_apply (x y : Fin 3 → ℂ) :
    threeDimIdempotentDot x y = ![x 0 * y 2 + x 2 * y 0, x 1 * y 2 + x 2 * y 1, x 2 * y 2] := by rfl

/-- `threeDimIdempotentDot` is commutative and associative on `Fin 3 → ℂ`. -/
theorem isCommAssocBilin_threeDimIdempotentDot : IsCommAssocBilin threeDimIdempotentDot :=
  isCommAssocBilin_iff.mpr ⟨fun _ _ _ ↦ ext_fin3 (by simp; ring) (by simp; ring) (by simp; ring),
    fun _ _ ↦ ext_fin3 (by simp; ring) (by simp; ring) (by simp; ring)⟩

/-- Three-parameter centroid endomorphism on `Fin 3 → ℂ` sending `e₁ ↦ a₁₁ e₁`, `e₂ ↦ a₁₁ e₂`, and
`e₃ ↦ a₁₃ e₁ + a₂₃ e₂ + a₁₁ e₃`. -/
noncomputable def threeDimCentroidEnd (a₁₁ a₁₃ a₂₃ : ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x := ![a₁₁ * x 0 + a₁₃ * x 2, a₁₁ * x 1 + a₂₃ * x 2, a₁₁ * x 2]
  map_add' _ _ := ext_fin3 (by simp; ring) (by simp; ring) (by simp; ring)
  map_smul' _ _ := ext_fin3 (by simp; ring) (by simp; ring) (by simp; ring)
/-- Evaluation formula for `threeDimCentroidEnd`. -/
@[simp] theorem threeDimCentroidEnd_apply (a₁₁ a₁₃ a₂₃ : ℂ) (x : Fin 3 → ℂ) :
    threeDimCentroidEnd a₁₁ a₁₃ a₂₃ x =
      ![a₁₁ * x 0 + a₁₃ * x 2, a₁₁ * x 1 + a₂₃ * x 2, a₁₁ * x 2] := by rfl

/-- Complete characterization of the centroid of `(Fin 3 → ℂ, threeDimIdempotentDot)`. -/
theorem isBilinCentroid_threeDimIdempotentDot_iff (φ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) :
    IsBilinCentroid threeDimIdempotentDot φ ↔
      ∃ a₁₁ a₁₃ a₂₃ : ℂ, φ = threeDimCentroidEnd a₁₁ a₁₃ a₂₃ := by
  refine ⟨fun hφ ↦ ?_, fun ⟨a₁₁, a₁₃, a₂₃, h⟩ ↦ h ▸ isBilinCentroid_iff.mpr fun _ _ ↦
    ⟨ext_fin3 (by simp; ring) (by simp; ring) (by simp; ring),
     ext_fin3 (by simp; ring) (by simp; ring) (by simp; ring)⟩⟩
  have hφ' := isBilinCentroid_iff.mp hφ
  let e₀ : Fin 3 → ℂ := ![1, 0, 0]; let e₁ : Fin 3 → ℂ := ![0, 1, 0]
  let e₂ : Fin 3 → ℂ := ![0, 0, 1]
  refine ⟨φ e₂ 2, φ e₂ 0, φ e₂ 1, LinearMap.ext fun x ↦ ?_⟩
  have hx : x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ :=
    ext_fin3 (by simp [e₀, e₁, e₂]) (by simp [e₀, e₁, e₂]) (by simp [e₀, e₁, e₂])
  have hφ0 : φ e₀ = ![φ e₂ 2, 0, 0] := by
    have hd : threeDimIdempotentDot e₀ e₂ = e₀ := ext_fin3 (by simp [e₀, e₂]) (by simp [e₀, e₂])
      (by simp [e₀, e₂])
    exact (hd ▸ (hφ' e₀ e₂).1).trans (ext_fin3 (by simp [e₀]) (by simp [e₀]) (by simp [e₀]))
  have hφ1 : φ e₁ = ![0, φ e₂ 2, 0] := by
    have hd : threeDimIdempotentDot e₁ e₂ = e₁ := ext_fin3 (by simp [e₁, e₂]) (by simp [e₁, e₂])
      (by simp [e₁, e₂])
    exact (hd ▸ (hφ' e₁ e₂).1).trans (ext_fin3 (by simp [e₁]) (by simp [e₁]) (by simp [e₁]))
  conv_lhs => rw [hx]
  rw [map_add, map_add, map_smul, map_smul, map_smul, hφ0, hφ1]
  exact ext_fin3 (by simp; ring) (by simp; ring) (by simp; ring)

/-- Three-parameter Novikov multiplication on `Fin 3 → ℂ` induced by `threeDimCentroidEnd`. -/
noncomputable def threeDimCentroidCirc (a₁₁ a₁₃ a₂₃ : ℂ) :
    (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  centroidNovikovMul threeDimIdempotentDot (threeDimCentroidEnd a₁₁ a₁₃ a₂₃)

/-- `(Fin 3 → ℂ, threeDimIdempotentDot, threeDimCentroidCirc a₁₁ a₁₃ a₂₃)` is a transposed
Novikov-Poisson algebra with the stated basis multiplication table. -/
theorem isTransposedNovikovPoisson_threeDimCentroidCirc (a₁₁ a₁₃ a₂₃ : ℂ) :
    IsTransposedNovikovPoisson threeDimIdempotentDot (threeDimCentroidCirc a₁₁ a₁₃ a₂₃) ∧
      threeDimCentroidCirc a₁₁ a₁₃ a₂₃ ![1, 0, 0] ![0, 0, 1] = ![a₁₁, 0, 0] ∧
      threeDimCentroidCirc a₁₁ a₁₃ a₂₃ ![0, 0, 1] ![1, 0, 0] = ![a₁₁, 0, 0] ∧
      threeDimCentroidCirc a₁₁ a₁₃ a₂₃ ![0, 1, 0] ![0, 0, 1] = ![0, a₁₁, 0] ∧
      threeDimCentroidCirc a₁₁ a₁₃ a₂₃ ![0, 0, 1] ![0, 1, 0] = ![0, a₁₁, 0] ∧
      threeDimCentroidCirc a₁₁ a₁₃ a₂₃ ![0, 0, 1] ![0, 0, 1] = ![a₁₃, a₂₃, a₁₁] := by
  refine ⟨isTransposedNovikovPoisson_centroidNovikovMul isCommAssocBilin_threeDimIdempotentDot
    ((isBilinCentroid_threeDimIdempotentDot_iff _).mpr ⟨a₁₁, a₁₃, a₂₃, rfl⟩),
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ext_fin3 (by simp [threeDimCentroidCirc]) (by simp [threeDimCentroidCirc])
      (by simp [threeDimCentroidCirc])
end CentroidConstructions

/-! ### 5. Independence of Novikov-Poisson and Transposed Novikov-Poisson Algebras (2.17–2.19) -/

section NovikovPoissonIndependence
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- In a transposed Novikov-Poisson algebra `(A, dot, circ)` over a ring in which `2` is
invertible, `IsNovikovPoisson dot circ`, `(x · y) ∘ z = z ∘ (x · y)`,
`∀ x, IsBilinCentroid circ (dot x)`, and `∀ x, IsBilinCentroid dot (circ x)` are equivalent. -/
theorem IsTransposedNovikovPoisson.novikovPoisson_tfae [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) :
    [IsNovikovPoisson dot circ, ∀ x y z : A, circ (dot x y) z = circ z (dot x y),
      ∀ x : A, IsBilinCentroid circ (dot x), ∀ x : A, IsBilinCentroid dot (circ x)].TFAE := by
  have h12 : IsNovikovPoisson dot circ → ∀ x y z : A, circ (dot x y) z = circ z (dot x y) := by
    intro hnp x y z; have ht := h.two_nsmul_dot_circ z y x
    rw [← (isNovikovPoisson_iff.mp hnp).2.2.1 x z y, h.mul_circ_comm x z y, two_nsmul] at ht
    exact add_left_cancel ht
  have h23 : (∀ x y z : A, circ (dot x y) z = circ z (dot x y)) →
      ∀ z : A, IsBilinCentroid circ (dot z) := by
    intro h2 z; refine isBilinCentroid_iff.mpr fun x y ↦ ?_
    have hsym : circ x (dot z y) = circ (dot z x) y := by rw [← h2 z y x, h.mul_circ_comm z y x]
    have ht := h.two_nsmul_dot_circ x y z
    exact ⟨eq_of_two_nsmul R (by rw [ht, ← hsym, two_nsmul]),
      eq_of_two_nsmul R (by rw [ht, hsym, two_nsmul])⟩
  have h31 : (∀ x : A, IsBilinCentroid circ (dot x)) → IsNovikovPoisson dot circ := fun h3 ↦
    isNovikovPoisson_iff.mpr ⟨h.commAssoc, h.leftNovikov,
      fun x y z ↦ ((isBilinCentroid_iff.mp (h3 x)) y z).2.symm, fun x y z ↦ by
        rw [h.commAssoc.comm (circ x y) z, ((isBilinCentroid_iff.mp (h3 z)) x y).1,
          h.commAssoc.comm (circ y x) z, ((isBilinCentroid_iff.mp (h3 z)) y x).1,
          h.commAssoc.comm z y, h.commAssoc.comm z x]⟩
  have h24 : (∀ x y z : A, circ (dot x y) z = circ z (dot x y)) ↔
      ∀ z : A, IsBilinCentroid dot (circ z) := by
    have hbase (x y z : A) : dot x (circ z y) = dot (circ z x) y := eq_of_two_nsmul R (by
      rw [h.commAssoc.comm (circ z x) y, h.two_nsmul_dot_circ z y x, h.two_nsmul_dot_circ z x y,
        h.commAssoc.comm y x, h.commAssoc.comm x z, h.commAssoc.comm y z, h.mul_circ_comm z x y])
    have hdiff (x y z : A) :
        (2 : ℕ) • (circ z (dot x y) - dot (circ z x) y) = circ z (dot x y) - circ (dot x y) z := by
      rw [smul_sub, h.commAssoc.comm (circ z x) y, h.two_nsmul_dot_circ z x y, h.commAssoc.comm y x,
        h.mul_circ_comm y z x, h.commAssoc.comm y x, two_nsmul]; abel
    refine ⟨fun h2 z ↦ isBilinCentroid_iff.mpr fun x y ↦ ?_, fun h4 x y z ↦ ?_⟩
    · have heq : circ z (dot x y) = dot (circ z x) y := sub_eq_zero.mp <|
        eq_zero_of_two_nsmul R (by rw [hdiff x y z, h2 x y z, sub_self])
      exact ⟨heq.trans (hbase x y z).symm, heq⟩
    · have hz := hdiff x y z
      rw [sub_eq_zero.mpr ((isBilinCentroid_iff.mp (h4 z)) x y).2, smul_zero] at hz
      exact (sub_eq_zero.mp hz.symm).symm
  tfae_have 1 → 2 := h12; tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31; tfae_have 2 ↔ 4 := h24
  tfae_finish

/-- When `2` is invertible in `R`, a transposed Novikov-Poisson algebra `(A, dot, circ)` is
Novikov-Poisson if and only if `(x · y) ∘ z = z ∘ (x · y)` for all `x, y, z : A`. -/
theorem IsTransposedNovikovPoisson.isNovikovPoisson_iff_circ_dot_comm [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) :
    IsNovikovPoisson dot circ ↔ ∀ x y z : A, circ (dot x y) z = circ z (dot x y) :=
  h.novikovPoisson_tfae.out 1 2

/-- If `(A, dot, circ)` is transposed Novikov-Poisson over a ring with invertible `2` and `(A, dot)`
admits a right unit `e`, then `circ` is commutative and `(A, dot, circ)` is Novikov-Poisson. -/
theorem IsTransposedNovikovPoisson.comm_and_isNovikovPoisson_of_unit [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ)
    (he : ∃ e : A, ∀ x : A, dot x e = x) :
    (∀ x y : A, circ x y = circ y x) ∧ IsNovikovPoisson dot circ := by
  obtain ⟨e, he⟩ := he
  have hcomm (x y : A) : circ x y = circ y x := by
    conv_lhs => rw [← he x]
    rw [h.mul_circ_comm x e y, h.commAssoc.comm x y, ← h.mul_circ_comm y e x, he y]
  exact ⟨hcomm, h.isNovikovPoisson_iff_circ_dot_comm.mpr fun x y z ↦ hcomm (dot x y) z⟩

/-- Skew-symmetric three-dimensional Novikov multiplication on `Fin 3 → ℂ` with basis products
`e₂ ∘ e₃ = e₁` and `e₃ ∘ e₂ = -e₁`. -/
noncomputable def heisenbergNovikovCirc : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y ↦ ![x 1 * y 2 - x 2 * y 1, 0, 0])
    (fun _ _ _ ↦ ext_fin3 (by simp; ring) (by simp) (by simp))
    (fun _ _ _ ↦ ext_fin3 (by simp; ring) (by simp) (by simp))
    (fun _ _ _ ↦ ext_fin3 (by simp; ring) (by simp) (by simp))
    (fun _ _ _ ↦ ext_fin3 (by simp; ring) (by simp) (by simp))
/-- Evaluation formula for `heisenbergNovikovCirc`. -/
@[simp] theorem heisenbergNovikovCirc_apply (x y : Fin 3 → ℂ) :
    heisenbergNovikovCirc x y = ![x 1 * y 2 - x 2 * y 1, 0, 0] := by rfl

/-- Three-parameter nilpotent commutative associative multiplication on `Fin 3 → ℂ` with basis
products `e₂ · e₂ = n e₁`, `e₂ · e₃ = e₃ · e₂ = l e₁`, and `e₃ · e₃ = k e₁`. -/
noncomputable def nullSquareSymmDot (n l k : ℂ) :
    (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ ![n * x 1 * y 1 + l * (x 1 * y 2 + x 2 * y 1) + k * x 2 * y 2, 0, 0])
    (fun _ _ _ ↦ ext_fin3 (by simp; ring) (by simp) (by simp))
    (fun _ _ _ ↦ ext_fin3 (by simp; ring) (by simp) (by simp))
    (fun _ _ _ ↦ ext_fin3 (by simp; ring) (by simp) (by simp))
    (fun _ _ _ ↦ ext_fin3 (by simp; ring) (by simp) (by simp))
/-- Evaluation formula for `nullSquareSymmDot`. -/
@[simp] theorem nullSquareSymmDot_apply (n l k : ℂ) (x y : Fin 3 → ℂ) :
    nullSquareSymmDot n l k x y =
      ![n * x 1 * y 1 + l * (x 1 * y 2 + x 2 * y 1) + k * x 2 * y 2, 0, 0] := by rfl

/-- For any `n, l, k : ℂ`, `(Fin 3 → ℂ, nullSquareSymmDot n l k, heisenbergNovikovCirc)` is both
transposed Novikov-Poisson and Novikov-Poisson, whereas `heisenbergNovikovCirc` is not
commutative. -/
theorem isTransposedAndNovikovPoisson_nullSquareSymmDot (n l k : ℂ) :
    IsTransposedNovikovPoisson (nullSquareSymmDot n l k) heisenbergNovikovCirc ∧
      IsNovikovPoisson (nullSquareSymmDot n l k) heisenbergNovikovCirc ∧
      ¬ (∀ x y : Fin 3 → ℂ, heisenbergNovikovCirc x y = heisenbergNovikovCirc y x) := by
  have z0 : (![0, 0, 0] : Fin 3 → ℂ) = 0 := ext_fin3 (by simp) (by simp) (by simp)
  have hca : IsCommAssocBilin (nullSquareSymmDot n l k) := isCommAssocBilin_iff.mpr
    ⟨fun _ _ _ ↦ by simp, fun _ _ ↦ ext_fin3 (by simp; ring) (by simp) (by simp)⟩
  have hln : IsLeftNovikovBilin heisenbergNovikovCirc :=
    isLeftNovikovBilin_iff.mpr ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  refine ⟨isTransposedNovikovPoisson_iff.mpr ⟨hca, hln, fun _ _ _ ↦ by simp,
      fun _ _ _ ↦ by simp [z0]⟩,
    isNovikovPoisson_iff.mpr ⟨hca, hln, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩,
    fun hcomm ↦ ?_⟩
  have h0 := congrFun (hcomm ![0, 1, 0] ![0, 0, 1]) 0
  norm_num [heisenbergNovikovCirc_apply] at h0
end NovikovPoissonIndependence

end Papers.arxiv_2602_12519
