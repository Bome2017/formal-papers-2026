module

/- Source paper attribution (adapted work):
Title: Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix Algebras
Author: Oksana Bezushchak
Source: https://arxiv.org/abs/2601.06950 (arXiv:2601.06950v1)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Copyright: Copyright © 2026 Oksana Bezushchak
Adaptation notice: Formalized in Lean 4 from the arXiv preprint above; modified from the
original LaTeX source.
Disclaimer: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
Endorsement: This adaptation does not imply endorsement by the author or licensor.
-/

public import Papers.arxiv_2601_06950.RankPreservers
public import PaperLib.RingTheory.SimpleRing.GlimmClassification
public import PaperLib.RingTheory.SimpleRing.LocallyMatrix
public import PaperLib.RingTheory.SimpleRing.LocallyMatrixInvariants
public import PaperLib.RingTheory.TensorProduct.InfiniteTensorAlgebra
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Section 2 (Corollary 2): Normalized Rank-Preserving Self-Maps of Locally Matrix Algebras

This module formalizes Corollary 2 of Bezushchak, *Normalized Rank- and Determinant-Preserving
Mappings of Locally Matrix Algebras*:

- `Papers.arxiv_2601_06950.corollary2_locallyFinite_general`,
  `Papers.arxiv_2601_06950.corollary2_locallyFinite_unital`,
  `Papers.arxiv_2601_06950.corollary2_erratum_counterexample`, and
  `Papers.arxiv_2601_06950.corollary2_not_locallyFinite_countable`: dichotomy for normalized
  rank-preserving self-maps `A →ₗ[F] A` according to whether the Steinitz number
  `Algebra.steinitzNumber F A` is locally finite, including the sharp unitality hypothesis in the
  locally finite branch and the non-unital counterexample `-id` on `Matrix (Fin 2) (Fin 2) ℚ`.
- `Papers.arxiv_2601_06950.corollary2_locallyFinite_infiniteDim_witness`: non-vacuity witness
  realizing an infinite-dimensional unital locally matrix algebra with locally finite Steinitz
  number `∏_p p` via `⨂_{k ∈ ℕ} M_{p_k}(F)`.
- `Papers.arxiv_2601_06950.corollary2_not_locallyFinite_countable_witness`: non-vacuity witness
  realizing an infinite-dimensional unital locally matrix algebra of countable dimension
  (`Module.rank F A = Cardinal.aleph0`) whose Steinitz number `2 ^ ∞` is not locally finite via
  `⨂_{k ∈ ℕ} M_2(F)`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2601_06950

open PaperLib

public section

/-! ### Private Block-Matrix Helpers -/

private noncomputable def matrixMatrixAlgEquiv {F : Type*} [CommSemiring F] (n k : ℕ) :
    Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) F) ≃ₐ[F]
      Matrix (Fin (n * k)) (Fin (n * k)) F where
  toFun M := Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.of fun p q : Fin n × Fin k ↦ M p.1 q.1 p.2 q.2)
  invFun N i j := Matrix.of fun p q : Fin k ↦ N (finProdFinEquiv (i, p)) (finProdFinEquiv (j, q))
  left_inv M := by ext i j p q; simp
  right_inv N := by
    ext r s
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      finProdFinEquiv.apply_symm_apply]
  map_mul' M₁ M₂ := by
    ext r s
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.sum_apply]
    let g : Fin (n * k) → F := fun x ↦
      M₁ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm x).1
        (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm x).2 *
      M₂ (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm s).1
        (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm s).2
    calc ∑ c : Fin n, ∑ j : Fin k,
          M₁ (finProdFinEquiv.symm r).1 c (finProdFinEquiv.symm r).2 j *
            M₂ c (finProdFinEquiv.symm s).1 j (finProdFinEquiv.symm s).2
        = ∑ c : Fin n, ∑ j : Fin k, g (finProdFinEquiv (c, j)) := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [g, finProdFinEquiv.symm_apply_apply]
      _ = ∑ p : Fin n × Fin k, g (finProdFinEquiv p) :=
          (Fintype.sum_prod_type (fun p : Fin n × Fin k ↦ g (finProdFinEquiv p))).symm
      _ = ∑ x : Fin (n * k), g x := Equiv.sum_comp finProdFinEquiv g
  map_add' A B := by ext; simp
  commutes' r := by
    ext a b
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab; simp
    · by_cases h1 : a.divNat = b.divNat
      · have h2 : a.modNat ≠ b.modNat :=
          fun h2 ↦ hab (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
        simp [hab, h1, h2]
      · simp [hab, h1]

private theorem mapMatrix_val_injective {F C : Type*} [CommSemiring F] [Semiring C] [Algebra F C]
    (D : Subalgebra F C) (r : ℕ) :
    Function.Injective (D.val.mapMatrix (m := Fin r)) := fun X Y hXY ↦ by
  ext i j; exact congrFun (congrFun hXY i) j

private theorem rank_blockDiagonal_matrix {F : Type*} [Field F] {p n : ℕ}
    (M : Fin p → Matrix (Fin n) (Fin n) F) :
    (matrixMatrixAlgEquiv p n
      (Matrix.diagonal M : Matrix (Fin p) (Fin p) (Matrix (Fin n) (Fin n) F))).rank =
      ∑ i : Fin p, (M i).rank := by
  let B := matrixMatrixAlgEquiv p n
    (Matrix.diagonal M : Matrix (Fin p) (Fin p) (Matrix (Fin n) (Fin n) F))
  let φ : (Fin (p * n) → F) ≃ₗ[F] (Fin p → (Fin n → F)) :=
    { toFun := fun v i j ↦ v (finProdFinEquiv (i, j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun w x ↦ w (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
      left_inv := fun v ↦ by ext x; exact congrArg v (finProdFinEquiv.apply_symm_apply x)
      right_inv := fun w ↦ by ext i j; simp }
  have hcomm : ∀ v : Fin (p * n) → F, φ (B.mulVec v) = fun i ↦ (M i).mulVec (φ v i) := by
    intro v
    ext i j
    have hBij : ∀ x : Fin (p * n),
        B (finProdFinEquiv (i, j)) x =
          if i = (finProdFinEquiv.symm x).1 then M i j (finProdFinEquiv.symm x).2 else 0 := by
      intro x
      have h1 : B (finProdFinEquiv (i, j)) x =
          (Matrix.diagonal M) (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
            (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
            (finProdFinEquiv.symm x).2 := rfl
      rw [h1, finProdFinEquiv.symm_apply_apply, Matrix.diagonal_apply]
      split_ifs with h
      · subst h; rfl
      · rfl
    change ∑ x : Fin (p * n), B (finProdFinEquiv (i, j)) x * v x =
      ∑ l : Fin n, M i j l * v (finProdFinEquiv (i, l))
    simp_rw [hBij]
    calc ∑ x : Fin (p * n),
          (if i = (finProdFinEquiv.symm x).1 then M i j (finProdFinEquiv.symm x).2 else 0) * v x
        = ∑ q : Fin p × Fin n,
            (if i = (finProdFinEquiv.symm (finProdFinEquiv q)).1 then
              M i j (finProdFinEquiv.symm (finProdFinEquiv q)).2 else 0) *
              v (finProdFinEquiv q) := (Equiv.sum_comp finProdFinEquiv _).symm
      _ = ∑ c : Fin p, ∑ l : Fin n,
            (if i = c then M i j l else 0) * v (finProdFinEquiv (c, l)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [finProdFinEquiv.symm_apply_apply]
      _ = ∑ l : Fin n, M i j l * v (finProdFinEquiv (i, l)) := by
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
            (fun c _ hci ↦ by simp [Ne.symm hci])]
          simp
  have hrange : Submodule.map φ.toLinearMap (LinearMap.range B.mulVecLin) =
      Submodule.pi Set.univ (fun i : Fin p ↦ LinearMap.range (M i).mulVecLin) := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ,
      forall_true_left, LinearEquiv.coe_coe]
    refine ⟨fun ⟨_, ⟨v, rfl⟩, hvw⟩ i ↦
        ⟨φ v i, by rw [← hvw]; exact (congrFun (hcomm v) i).symm⟩,
      fun hw ↦ ?_⟩
    choose u hu using hw
    refine ⟨B.mulVecLin (φ.symm u), ⟨φ.symm u, rfl⟩, ?_⟩
    ext i j
    have h1 := congrFun (congrFun (hcomm (φ.symm u)) i) j
    have h2 : φ (φ.symm u) i = u i := congrFun (φ.apply_symm_apply u) i
    rw [h2] at h1
    exact h1.trans (congrFun (hu i) j)
  let piEquiv : (Submodule.pi Set.univ (fun i : Fin p ↦ LinearMap.range (M i).mulVecLin)) ≃ₗ[F]
      (∀ i : Fin p, LinearMap.range (M i).mulVecLin) :=
    { toFun := fun w i ↦ ⟨w.1 i, w.2 i trivial⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun u ↦ ⟨fun i ↦ (u i).1, fun i _ ↦ (u i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Matrix.rank, ← LinearEquiv.finrank_map_eq φ, hrange, piEquiv.finrank_eq,
    Module.finrank_pi_fintype]
  rfl

/-! ### 4. Corollary 2: Locally Finite vs. Countable Non-Locally-Finite Dichotomy -/

section Corollary2

/-- **Corollary 2 (Part 1, General Form)**: If `Algebra.steinitzNumber F A`
is locally finite (`IsLocallyFiniteSteinitz F A`) and `char F ≠ 2`, then every normalized
rank-preserving linear mapping `φ : A →ₗ[F] A` has the form `φ a = X.val * ψ a * Y.val` or
`φ a = X.val * (ψ a).unop * Y.val` for units `X, Y : Aˣ` and a unital endomorphism `ψ : A →ₐ[F] A`
or anti-endomorphism `ψ : A →ₐ[F] Aᵐᵒᵖ`. -/
theorem corollary2_locallyFinite_general {F A : Type*} [Field F] [NeZero (2 : F)]
    [Ring A] [Algebra F A] (hA : Algebra.IsLocallyMatrix F A)
    (hfin : IsLocallyFiniteSteinitz F A) (φ : A →ₗ[F] A)
    (hφ : PreservesNormalizedRank hA hA φ) :
    ∃ (X Y : Aˣ),
      (∃ ψ : A →ₐ[F] A, ∀ a : A, φ a = X.val * ψ a * Y.val) ∨
      (∃ ψ : A →ₐ[F] Aᵐᵒᵖ, ∀ a : A, φ a = X.val * (ψ a).unop * Y.val) := by
  obtain ⟨e₁, e₂, he₁, he₂, φ₁, φ₂, X, Y, _, _, hsum, hdecomp⟩ :=
    theorem1_normalizedRankPreserving hA hA φ hφ
  let _ : IsSimpleRing A := hA.isSimpleRing
  have he_dich : e₁ = 0 ∨ e₂ = 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨he1_ne, he2_ne⟩
    have hCorner_nt : Nontrivial he₁.Corner :=
      ⟨⟨1, 0, fun h ↦ he1_ne (congrArg Subtype.val h)⟩⟩
    have hφ₁_inj : Function.Injective φ₁ := RingHom.injective φ₁.toRingHom
    have hs_le : Algebra.steinitzNumber F A ≤ Algebra.steinitzNumber F he₁.Corner := by
      refine iSup₂_le fun d ⟨B, ⟨eB⟩⟩ ↦
        le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d) d
          ⟨B.map φ₁, ⟨(B.equivMapOfInjective φ₁ hφ₁_inj).symm.trans eB⟩⟩
    obtain ⟨n, hn, B, he₁B_set, ⟨eB⟩⟩ := hA {e₁}
    have he₁B : e₁ ∈ B := he₁B_set (by simp)
    have he₂_eq : e₂ = 1 - e₁ := eq_sub_of_add_eq' hsum
    have he₂B : e₂ ∈ B := he₂_eq ▸ B.sub_mem B.one_mem he₁B
    let P₁ : Matrix (Fin n) (Fin n) F := eB ⟨e₁, he₁B⟩
    let P₂ : Matrix (Fin n) (Fin n) F := eB ⟨e₂, he₂B⟩
    have hP₁_idem : IsIdempotentElem P₁ := by
      rw [IsIdempotentElem, ← map_mul]
      exact congrArg eB (Subtype.ext he₁.eq)
    have hP₁_ne : P₁ ≠ 0 := fun h0 ↦ he1_ne <| by
      have hsub : (⟨e₁, he₁B⟩ : B) = 0 := eB.injective (h0.trans (map_zero eB).symm)
      exact congrArg Subtype.val hsub
    have hP₂_ne : P₂ ≠ 0 := fun h0 ↦ he2_ne <| by
      have hsub : (⟨e₂, he₂B⟩ : B) = 0 := eB.injective (h0.trans (map_zero eB).symm)
      exact congrArg Subtype.val hsub
    have hmat_rank_pos : ∀ {M : Matrix (Fin n) (Fin n) F}, M ≠ 0 → 0 < M.rank := by
      intro M hM
      refine Nat.pos_of_ne_zero fun hr0 ↦ hM ?_
      have hrange_bot : LinearMap.range M.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hr0
      ext i j
      have hcol : M.mulVecLin (Pi.single j 1) = 0 := by
        rw [← Submodule.mem_bot (R := F), ← hrange_bot]
        exact LinearMap.mem_range_self _ _
      have hi := congrFun hcol i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
    have hr₁_pos : 0 < P₁.rank := hmat_rank_pos hP₁_ne
    have hr₂_pos : 0 < P₂.rank := hmat_rank_pos hP₂_ne
    have hP₂_eq : P₂ = 1 - P₁ := by
      have hsub : (⟨e₂, he₂B⟩ : B) = 1 - ⟨e₁, he₁B⟩ := Subtype.ext he₂_eq
      change eB ⟨e₂, he₂B⟩ = 1 - eB ⟨e₁, he₁B⟩
      rw [hsub, map_sub, map_one]
    have hrank_sum : P₁.rank + P₂.rank = n := by
      have h := (Matrix.isIdempotentElem_iff_rank_add_one_sub P₁).mp hP₁_idem
      rw [Fintype.card_fin, ← hP₂_eq] at h
      exact h
    have hr₁_lt_n : P₁.rank < n := by omega
    have hcorner := hA.steinitzNumber_corner hn hr₁_pos B eB he₁ he₁B rfl
    have hdvd_n : n ∣ P₁.rank := by
      rw [← Nat.factorization_le_iff_dvd hn.ne' hr₁_pos.ne']
      intro q
      by_cases hq : q.Prime
      · let qp : Nat.Primes := ⟨q, hq⟩
        have hq_eq := congrArg (fun s : TauCeti.Supernatural ↦ s qp) hcorner
        simp only [TauCeti.Supernatural.mul_apply] at hq_eq
        rw [TauCeti.Supernatural.ofNat_apply_eq_factorization ⟨n, hn⟩ qp,
          TauCeti.Supernatural.ofNat_apply_eq_factorization ⟨P₁.rank, hr₁_pos⟩ qp] at hq_eq
        have hle_q := TauCeti.Supernatural.le_iff.mp hs_le qp
        obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hfin qp).ne
        rw [← hk] at hq_eq hle_q
        have hle_sum : ((n.factorization q : ℕ∞) + (k : ℕ∞)) ≤
            ((P₁.rank.factorization q : ℕ∞) + (k : ℕ∞)) := by
          calc
            (n.factorization q : ℕ∞) + (k : ℕ∞)
              ≤ (n.factorization q : ℕ∞) + Algebra.steinitzNumber F he₁.Corner qp :=
                add_le_add le_rfl hle_q
            _ = (P₁.rank.factorization q : ℕ∞) + (k : ℕ∞) := hq_eq
        have hnat_sum : n.factorization q + k ≤ P₁.rank.factorization q + k := by
          exact_mod_cast hle_sum
        exact Nat.add_le_add_iff_right.mp hnat_sum
      · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
        exact Nat.zero_le _
    exact Nat.not_le_of_lt hr₁_lt_n (Nat.le_of_dvd hr₁_pos hdvd_n)
  refine ⟨X, Y, ?_⟩
  rcases he_dich with he1_0 | he2_0
  · right
    have he2_1 : e₂ = 1 := by simpa [he1_0] using hsum
    have hφ₁_0 : ∀ a : A, (φ₁ a).1 = 0 := fun a ↦
      ((he₁.mul_corner_val (φ₁ a)).symm.trans (congrArg (· * (φ₁ a).1) he1_0)).trans (zero_mul _)
    let ψ : A →ₐ[F] Aᵐᵒᵖ :=
      { toFun := fun a ↦ MulOpposite.op (φ₂ a).unop.1
        map_one' := by simp [he2_1]
        map_mul' := fun a₁ a₂ ↦ by simp [map_mul]
        map_zero' := by simp
        map_add' := fun a₁ a₂ ↦ by simp
        commutes' := fun r ↦ by
          simp [he2_1, Algebra.algebraMap_eq_smul_one] }
    refine ⟨ψ, fun a ↦ ?_⟩
    rw [hdecomp a, hφ₁_0 a, zero_add]
    rfl
  · left
    have he1_1 : e₁ = 1 := by simpa [he2_0] using hsum
    have hφ₂_0 : ∀ a : A, (φ₂ a).unop.1 = 0 := fun a ↦
      ((he₂.mul_corner_val (φ₂ a).unop).symm.trans
        (congrArg (· * (φ₂ a).unop.1) he2_0)).trans (zero_mul _)
    let ψ : A →ₐ[F] A :=
      { toFun := fun a ↦ (φ₁ a).1
        map_one' := by simp [he1_1]
        map_mul' := fun a₁ a₂ ↦ by simp
        map_zero' := by simp
        map_add' := fun a₁ a₂ ↦ by simp
        commutes' := fun r ↦ by
          simp [he1_1, Algebra.algebraMap_eq_smul_one] }
    refine ⟨ψ, fun a ↦ ?_⟩
    rw [hdecomp a, hφ₂_0 a, add_zero]
    rfl

/-- **Corollary 2 (Part 1, Unital Specialization)**: When
`IsLocallyFiniteSteinitz F A`, `char F ≠ 2`, and `φ : A →ₗ[F] A` is unital (`φ 1 = 1`) and
preserves normalized rank, `φ` is either a ring homomorphism or an antihomomorphism. -/
theorem corollary2_locallyFinite_unital {F A : Type*} [Field F] [NeZero (2 : F)]
    [Ring A] [Algebra F A] (hA : Algebra.IsLocallyMatrix F A)
    (hfin : IsLocallyFiniteSteinitz F A) (φ : A →ₗ[F] A)
    (h1 : φ 1 = 1) (hφ : PreservesNormalizedRank hA hA φ) :
    (∀ a b : A, φ (a * b) = φ a * φ b) ∨ IsAntiHom φ := by
  obtain ⟨X, Y, hcase⟩ := corollary2_locallyFinite_general hA hfin φ hφ
  rcases hcase with ⟨ψ, hψ⟩ | ⟨ψ, hψ⟩
  · have hXY1 : X.val * Y.val = 1 := by
      have h := hψ 1
      rw [h1, map_one, mul_one] at h
      exact h.symm
    have hYX1 : Y.val * X.val = 1 := by
      have hunit : X * Y = 1 := Units.ext hXY1
      have hinv : Y * X = 1 := mul_eq_one_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right hunit)
      exact congrArg Units.val hinv
    left
    intro a b
    calc
      φ (a * b) = X.val * (ψ a * ψ b) * Y.val := by rw [hψ (a * b), map_mul]
      _ = (X.val * ψ a) * ((Y.val * X.val) * (ψ b * Y.val)) := by
            rw [hYX1, one_mul]; simp only [mul_assoc]
      _ = φ a * φ b := by rw [hψ a, hψ b]; simp only [mul_assoc]
  · have hXY1 : X.val * Y.val = 1 := by
      have h := hψ 1
      rw [h1, map_one, MulOpposite.unop_one, mul_one] at h
      exact h.symm
    have hYX1 : Y.val * X.val = 1 := by
      have hunit : X * Y = 1 := Units.ext hXY1
      have hinv : Y * X = 1 := mul_eq_one_iff_eq_inv.mpr (eq_inv_of_mul_eq_one_right hunit)
      exact congrArg Units.val hinv
    right
    intro a b
    calc
      φ (a * b) = X.val * ((ψ b).unop * (ψ a).unop) * Y.val := by
            rw [hψ (a * b), map_mul, MulOpposite.unop_mul]
      _ = (X.val * (ψ b).unop) * ((Y.val * X.val) * ((ψ a).unop * Y.val)) := by
            rw [hYX1, one_mul]; simp only [mul_assoc]
      _ = φ b * φ a := by rw [hψ b, hψ a]; simp only [mul_assoc]

/-- **Counterexample for Corollary 2 without unitality**: On `A = Matrix (Fin 2) (Fin 2) ℚ`
(whose Steinitz number is `2`, hence locally finite), `φ = -LinearMap.id` preserves normalized
rank yet is neither a homomorphism nor an antihomomorphism. -/
theorem corollary2_erratum_counterexample :
    let A := Matrix (Fin 2) (Fin 2) ℚ
    ∃ (hA : Algebra.IsLocallyMatrix ℚ A) (φ : A →ₗ[ℚ] A),
      IsLocallyFiniteSteinitz ℚ A ∧
      PreservesNormalizedRank hA hA φ ∧
      ¬ (∀ a b : A, φ (a * b) = φ a * φ b) ∧
      ¬ IsAntiHom φ := by
  let A := Matrix (Fin 2) (Fin 2) ℚ
  let hA : Algebra.IsLocallyMatrix ℚ A := Algebra.isLocallyMatrix_matrix ℚ (by decide)
  refine ⟨hA, -LinearMap.id, ?_, ?_, ?_, ?_⟩
  · exact isLocallyFiniteSteinitz_of_exists_ofNat
      ⟨⟨2, by decide⟩, Algebra.steinitzNumber_matrix ℚ (by decide)⟩
  · intro M
    have hneg : ((-LinearMap.id : A →ₗ[ℚ] A) M) = (-1 : Aˣ).val * M := by simp
    change Algebra.normalizedRank ℚ hA ((-LinearMap.id : A →ₗ[ℚ] A) M) =
      Algebra.normalizedRank ℚ hA M
    rw [hneg, Algebra.normalizedRank_mul_unit_left hA (-1 : Aˣ).isUnit]
  · intro hhom
    have h1 := congrFun (congrFun (hhom 1 1) 0) 0
    simp at h1
    norm_num at h1
  · intro hanti
    have h1 := congrFun (congrFun (hanti 1 1) 0) 0
    simp at h1
    norm_num at h1

private theorem infiniteTensor_not_finiteDimensional (F : Type*) [Field F]
    (n : ℕ → ℕ+) (hn2 : ∀ k : ℕ, 2 ≤ (n k : ℕ)) :
    ¬ FiniteDimensional F
      (InfiniteTensorAlgebra F (fun k : ℕ ↦ Matrix (Fin (n k)) (Fin (n k)) F)) := by
  intro hfd
  let A := InfiniteTensorAlgebra F (fun k : ℕ ↦ Matrix (Fin (n k)) (Fin (n k)) F)
  have _ : FiniteDimensional F A := hfd
  let m : ℕ := Module.finrank F A + 1
  obtain ⟨B, ⟨eB⟩⟩ :=
    InfiniteTensorAlgebra.exists_matrixSubalgebra_prod_finset F n (Finset.range m)
  let d : ℕ := ∏ i ∈ Finset.range m, (n i : ℕ)
  have hpow_le : 2 ^ m ≤ d := by
    calc 2 ^ m = ∏ _i ∈ Finset.range m, 2 := by simp
      _ ≤ ∏ i ∈ Finset.range m, (n i : ℕ) :=
        Finset.prod_le_prod fun i _ ↦ hn2 i
  have hm_lt_d : m < d := lt_of_lt_of_le Nat.lt_two_pow_self hpow_le
  have hfinB : Module.finrank F B = d * d := by
    rw [eB.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one]
  have hd_le_finB : d ≤ Module.finrank F B := by
    rw [hfinB]
    exact Nat.le_mul_self d
  have hsub : Module.finrank F B ≤ Module.finrank F A := Submodule.finrank_le B.toSubmodule
  omega

/-- Non-vacuity witness for `corollary2_locallyFinite_unital` and
`corollary2_locallyFinite_general`: over any field `F`, the infinite tensor product
`⨂_{k ∈ ℕ} M_{p_k}(F)` over all primes `p_k = Nat.nth Nat.Prime k` is an infinite-dimensional
unital locally matrix `F`-algebra whose Steinitz number `∏_p p` is locally finite
(`IsLocallyFiniteSteinitz`), and `LinearMap.id` is a unital normalized rank-preserving
self-map. -/
theorem corollary2_locallyFinite_infiniteDim_witness (F : Type*) [Field F] :
    let n : ℕ → ℕ+ := fun k ↦ ⟨Nat.nth Nat.Prime k, (Nat.prime_nth_prime k).pos⟩
    let A := InfiniteTensorAlgebra F (fun k : ℕ ↦ Matrix (Fin (n k)) (Fin (n k)) F)
    ∃ (hA : Algebra.IsLocallyMatrix F A) (φ : A →ₗ[F] A),
      ¬ FiniteDimensional F A ∧
      IsLocallyFiniteSteinitz F A ∧
      φ 1 = 1 ∧
      PreservesNormalizedRank hA hA φ := by
  let n : ℕ → ℕ+ := fun k ↦ ⟨Nat.nth Nat.Prime k, (Nat.prime_nth_prime k).pos⟩
  let A := InfiniteTensorAlgebra F (fun k : ℕ ↦ Matrix (Fin (n k)) (Fin (n k)) F)
  let hA : Algebra.IsLocallyMatrix F A := example1_infiniteTensorProduct_isLocallyMatrix F n
  refine ⟨hA, LinearMap.id, ?_, ?_, rfl, fun _ ↦ rfl⟩
  · exact infiniteTensor_not_finiteDimensional F n fun k ↦ (Nat.prime_nth_prime k).two_le
  · intro p
    rw [example1_infiniteTensorProduct_steinitzNumber F n, TauCeti.Supernatural.iSup_apply]
    refine lt_of_le_of_lt (iSup_le fun J ↦ ?_) (ENat.natCast_lt_top 1)
    let dJ : ℕ+ := ⟨∏ i ∈ J, (n i : ℕ), Finset.prod_pos fun i _ ↦ (n i).pos⟩
    rw [TauCeti.Supernatural.ofNat_apply_eq_factorization dJ p]
    refine Nat.cast_le.mpr ?_
    have hprod_ne : ∀ i ∈ J, (n i : ℕ) ≠ 0 := fun i _ ↦ (n i).pos.ne'
    have hfac_prod : (∏ i ∈ J, (n i : ℕ)).factorization (p : ℕ) =
        ∑ i ∈ J, (n i : ℕ).factorization (p : ℕ) := by
      induction J using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have ha0 : (n a : ℕ) ≠ 0 := hprod_ne a (Finset.mem_insert_self a s)
        have hs0 : ∏ i ∈ s, (n i : ℕ) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i hi ↦ hprod_ne i (Finset.mem_insert_of_mem hi)
        rw [Finset.prod_insert ha, Nat.factorization_mul ha0 hs0, Finsupp.add_apply,
          Finset.sum_insert ha, ih fun i hi ↦ hprod_ne i (Finset.mem_insert_of_mem hi)]
    change (∏ i ∈ J, (n i : ℕ)).factorization (p : ℕ) ≤ 1
    rw [hfac_prod]
    let idx : ℕ := Nat.count Nat.Prime (p : ℕ)
    have hnth_idx : Nat.nth Nat.Prime idx = (p : ℕ) := Nat.nth_count p.prop
    have hsum_le : (∑ i ∈ J, (n i : ℕ).factorization (p : ℕ)) ≤
        ∑ i ∈ J, if i = idx then 1 else 0 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hi
      · subst hi
        have hni : (n idx : ℕ) = (p : ℕ) := hnth_idx
        rw [hni, Nat.Prime.factorization_self p.prop]
      · have hp_i : Nat.Prime (n i : ℕ) := Nat.prime_nth_prime i
        have hne : (n i : ℕ) ≠ (p : ℕ) := fun heq ↦
          hi (Nat.nth_injective Nat.infinite_setOfPred_prime (heq.trans hnth_idx.symm))
        have hndvd : ¬ ((p : ℕ) ∣ (n i : ℕ)) := by
          intro hdvd
          rcases (Nat.dvd_prime hp_i).mp hdvd with h1 | h2
          · exact p.prop.ne_one h1
          · exact hne h2.symm
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
    have hite_le : (∑ i ∈ J, if i = idx then (1 : ℕ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> decide
    exact hsum_le.trans hite_le

/-- **Corollary 2 (Part 2, Countable Non-Locally-Finite Construction)**: If
`¬ IsLocallyFiniteSteinitz F A` and `Module.rank F A = Cardinal.aleph0`, then there exists a
unital linear map `φ : A →ₗ[F] A` (`φ 1 = 1`) preserving normalized rank that is neither a
homomorphism nor an antihomomorphism. -/
theorem corollary2_not_locallyFinite_countable {F A : Type*} [Field F]
    [Ring A] [Algebra F A] (hA : Algebra.IsLocallyMatrix F A)
    (hnotfin : ¬ IsLocallyFiniteSteinitz F A) (hrank : Module.rank F A = Cardinal.aleph0) :
    ∃ φ : A →ₗ[F] A,
      φ 1 = 1 ∧
      PreservesNormalizedRank hA hA φ ∧
      ¬ (∀ a b : A, φ (a * b) = φ a * φ b) ∧
      ¬ IsAntiHom φ := by
  classical
  obtain ⟨p, hp_top⟩ := (not_isLocallyFiniteSteinitz_iff_exists_prime_top F A).mp hnotfin
  have hp : Nat.Prime (p : ℕ) := p.prop
  have hp2 : 2 ≤ (p : ℕ) := hp.two_le
  have hp_pos : 0 < (p : ℕ) := hp.pos
  have hex_B : ∃ (B : Subalgebra F A),
      Nonempty (B ≃ₐ[F] Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) F) := by
    have hnot_le : ¬ (Algebra.steinitzNumber F A p ≤ (0 : ℕ∞)) := by
      simp [hp_top]
    rw [Algebra.steinitzNumber_def, TauCeti.Supernatural.iSup_apply, not_le] at hnot_le
    obtain ⟨d, hgt⟩ := lt_iSup_iff.mp hnot_le
    rw [TauCeti.Supernatural.iSup_apply] at hgt
    obtain ⟨⟨U, ⟨eU⟩⟩, hlt⟩ := lt_iSup_iff.mp hgt
    rw [TauCeti.Supernatural.ofNat_apply_eq_factorization d p] at hlt
    have hfac_pos : 0 < (d : ℕ).factorization p := Nat.cast_lt.mp hlt
    have hdvd : (p : ℕ) ∣ (d : ℕ) := Nat.dvd_of_factorization_pos hfac_pos.ne'
    rcases hdvd with ⟨k, hdk⟩
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [d.ne_zero] at hdk
      · exact hk
    let reidx : Matrix (Fin (p : ℕ) × Fin k) (Fin (p : ℕ) × Fin k) F ≃ₐ[F]
        Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) F :=
      Matrix.reindexAlgEquiv F F (finProdFinEquiv.trans (finCongr hdk.symm))
    let κ : Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) F →ₐ[F] Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) F :=
      { toFun := fun M ↦ reidx (Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin k) (Fin k) F))
        map_one' := by
          have hone : Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) F)
              (1 : Matrix (Fin k) (Fin k) F) = 1 := by
            ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
            simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
            by_cases hi : i₁ = j₁ <;> by_cases hj : i₂ = j₂ <;> simp [hi, hj]
          rw [hone, map_one]
        map_mul' := fun M₁ M₂ ↦ by
          rw [← map_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        map_zero' := by
          have hzero : Matrix.kroneckerMap (· * ·) (0 : Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) F)
              (1 : Matrix (Fin k) (Fin k) F) = 0 := by
            ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply]
          rw [hzero, map_zero]
        map_add' := fun M₁ M₂ ↦ by
          rw [← map_add]
          congr 1
          ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
          simp [Matrix.kroneckerMap_apply, add_mul]
        commutes' := fun r ↦ by
          have hcomm : Matrix.kroneckerMap (· * ·)
              (algebraMap F (Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) F) r)
              (1 : Matrix (Fin k) (Fin k) F) =
              algebraMap F (Matrix (Fin (p : ℕ) × Fin k) (Fin (p : ℕ) × Fin k) F) r := by
            ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
            simp only [Algebra.algebraMap_eq_smul_one, Matrix.kroneckerMap_apply,
              Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
            by_cases hi : i₁ = j₁ <;> by_cases hj : i₂ = j₂ <;> simp [hi, hj]
          rw [hcomm, AlgEquiv.commutes] }
    have hκ_inj : Function.Injective κ := by
      intro M₁ M₂ hM
      have hK := reidx.injective hM
      ext i j
      have h0 := congrFun (congrFun hK (i, ⟨0, hk_pos⟩)) (j, ⟨0, hk_pos⟩)
      simpa [Matrix.kroneckerMap_apply] using h0
    let ι : Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) F →ₐ[F] A :=
      U.val.comp (eU.symm.toAlgHom.comp κ)
    have hι_inj : Function.Injective ι :=
      Subtype.val_injective.comp (eU.symm.injective.comp hκ_inj)
    exact ⟨Subalgebra.map ι ⊤,
      ⟨((⊤ : Subalgebra F (Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) F)).equivMapOfInjective
        ι hι_inj).symm.trans Subalgebra.topEquiv⟩⟩
  obtain ⟨B, ⟨eB⟩⟩ := hex_B
  let A' := Subalgebra.centralizer F (B : Set A)
  have hA' : Algebra.IsLocallyMatrix F A' := hA.isLocallyMatrix_centralizer hp_pos B eB
  let σ : A ≃ₐ[F] Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) A' :=
    Algebra.IsLocallyMatrix.algEquivMatrixCentralizer hp_pos B eB
  have hrankA' : Module.rank F A' = Cardinal.aleph0 := by
    have h1 : Module.rank F (Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) A') = Cardinal.aleph0 := by
      rw [← σ.toLinearEquiv.rank_eq, hrank]
    rcases lt_trichotomy (Module.rank F A') Cardinal.aleph0 with hlt | heq | hgt
    · exfalso
      have hmul_lt : Module.rank F (Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) A') < Cardinal.aleph0 := by
        let e₁ : Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) A' ≃ₗ[F] (Fin (p : ℕ) × Fin (p : ℕ) → A') :=
          { toFun := fun M q ↦ M q.1 q.2
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            invFun := fun f i j ↦ f (i, j)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let e₂ : (Fin (p : ℕ) × Fin (p : ℕ) → A') ≃ₗ[F] (Fin (p : ℕ) × Fin (p : ℕ) →₀ A') :=
          (Finsupp.linearEquivFunOnFinite F A' (Fin (p : ℕ) × Fin (p : ℕ))).symm
        rw [e₁.rank_eq, e₂.rank_eq, rank_finsupp]
        simp only [Cardinal.mk_fintype, Cardinal.lift_natCast]
        have hlt' : Cardinal.lift.{0} (Module.rank F A') < Cardinal.lift.{0} Cardinal.aleph0 :=
          Cardinal.lift_lt.mpr hlt
        rw [Cardinal.lift_aleph0] at hlt'
        exact Cardinal.mul_lt_aleph0 Cardinal.natCast_lt_aleph0 hlt'
      exact hmul_lt.ne h1
    · exact heq
    · exfalso
      have hle : Module.rank F A' ≤ Module.rank F (Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) A') := by
        let emb : A' →ₗ[F] Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) A' :=
          { toFun := fun x ↦ Matrix.single ⟨0, hp_pos⟩ ⟨0, hp_pos⟩ x
            map_add' := fun x y ↦ by
              ext i j
              simp only [Matrix.single_apply, Matrix.add_apply]
              split_ifs <;> simp
            map_smul' := fun r x ↦ by
              ext i j
              simp only [Matrix.single_apply, Matrix.smul_apply, RingHom.id_apply]
              split_ifs <;> simp }
        refine emb.rank_le_of_injective fun x y hxy ↦ ?_
        have h0 := congrFun (congrFun hxy ⟨0, hp_pos⟩) ⟨0, hp_pos⟩
        simpa [emb, Matrix.single_apply] using h0
      exact (hgt.trans_le hle).ne' h1
  have hst_eq : Algebra.steinitzNumber F A' = Algebra.steinitzNumber F A := by
    have hcent := hA.steinitzNumber_centralizer hp_pos B eB
    ext q
    have hq := congrArg (fun s : TauCeti.Supernatural ↦ s q) hcent
    simp only [TauCeti.Supernatural.mul_apply] at hq
    rw [TauCeti.Supernatural.ofNat_apply_eq_factorization ⟨(p : ℕ), hp_pos⟩ q] at hq
    simp only [PNat.mk_coe] at hq
    by_cases hqp : q = p
    · subst hqp
      rw [hp_top] at hq ⊢
      have hfac : ((q : ℕ).factorization (q : ℕ)) = 1 := Nat.Prime.factorization_self hp
      rw [hfac, Nat.cast_one] at hq
      rcases eq_top_or_lt_top (Algebra.steinitzNumber F A' q) with htop | hlt
      · exact htop
      · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne
        rw [← hk] at hq
        exact absurd hq (by norm_cast)
    · have hndvd : ¬ ((q : ℕ) ∣ (p : ℕ)) := by
        intro hdvd
        rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
        · exact q.prop.ne_one h1
        · exact hqp (Subtype.ext h2)
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.cast_zero, zero_add] at hq
      exact hq
  obtain ⟨ψ⟩ := Algebra.isLocallyMatrix_algEquiv_of_countable_rank hA hA' hrank hrankA' hst_eq.symm
  obtain ⟨τ⟩ := hA.exists_antiAlgEquiv_of_countable_rank hrank
  let lastIdx : Fin (p : ℕ) := ⟨(p : ℕ) - 1, Nat.sub_lt hp_pos Nat.one_pos⟩
  let firstIdx : Fin (p : ℕ) := ⟨0, hp_pos⟩
  have hfirst_ne_last : firstIdx ≠ lastIdx := by
    intro h
    have hv : (0 : ℕ) = (p : ℕ) - 1 := congrArg Fin.val h
    omega
  let diagMap : A →ₗ[F] Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) A' :=
    { toFun := fun a ↦ Matrix.diagonal fun i : Fin (p : ℕ) ↦
        if i = lastIdx then ψ (τ a).unop else ψ a
      map_add' := fun a b ↦ by
        ext i j
        simp only [Matrix.diagonal_apply, Matrix.add_apply, MulOpposite.unop_add, map_add]
        split_ifs <;> simp
      map_smul' := fun r a ↦ by
        ext i j
        simp only [Matrix.diagonal_apply, Matrix.smul_apply, RingHom.id_apply,
          MulOpposite.unop_smul, map_smul]
        split_ifs <;> simp }
  let φ : A →ₗ[F] A := σ.symm.toLinearEquiv.toLinearMap.comp diagMap
  have hdiag_one : diagMap 1 = 1 := by
    ext i j
    simp only [diagMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply, Matrix.one_apply,
      map_one, MulOpposite.unop_one]
    split_ifs <;> rfl
  have hφ_one : φ 1 = 1 := by
    change σ.symm (diagMap 1) = 1
    rw [hdiag_one, map_one]
  have hMatA' : Algebra.IsLocallyMatrix F (Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) A') :=
    Algebra.isLocallyMatrix_of_algEquiv F hA σ
  have hφ_rank : PreservesNormalizedRank hA hA φ := by
    intro a
    have hphi_eq : φ a = σ.symm.toAlgHom (diagMap a) := rfl
    rw [hphi_eq, Algebra.normalizedRank_algHom hMatA' hA σ.symm.toAlgHom (diagMap a)]
    obtain ⟨n, hn, D, hmemD, ⟨eD⟩⟩ := hA' {ψ a, ψ (τ a).unop}
    have hψa_mem : ψ a ∈ D := hmemD (by simp)
    have hψτa_mem : ψ (τ a).unop ∈ D := hmemD (by simp)
    let inclD : Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) D →ₐ[F]
        Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) A' := D.val.mapMatrix
    let eMatD : inclD.range ≃ₐ[F] Matrix (Fin ((p : ℕ) * n)) (Fin ((p : ℕ) * n)) F :=
      (AlgEquiv.ofInjective inclD (mapMatrix_val_injective D (p : ℕ))).symm.trans
        (eD.mapMatrix.trans (matrixMatrixAlgEquiv (p : ℕ) n))
    let M₁ : Matrix (Fin n) (Fin n) F := eD ⟨ψ a, hψa_mem⟩
    let M₂ : Matrix (Fin n) (Fin n) F := eD ⟨ψ (τ a).unop, hψτa_mem⟩
    let diagD : Matrix (Fin (p : ℕ)) (Fin (p : ℕ)) D :=
      Matrix.diagonal fun i : Fin (p : ℕ) ↦
        if i = lastIdx then ⟨ψ (τ a).unop, hψτa_mem⟩ else ⟨ψ a, hψa_mem⟩
    have hdiag_mem : diagMap a ∈ inclD.range := by
      refine ⟨diagD, Matrix.ext fun i j ↦ ?_⟩
      change D.val (diagD i j) = diagMap a i j
      simp only [diagD, diagMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply]
      split_ifs <;> rfl
    have heMatD_val : eMatD ⟨diagMap a, hdiag_mem⟩ =
        matrixMatrixAlgEquiv (p : ℕ) n
          (Matrix.diagonal fun i : Fin (p : ℕ) ↦ if i = lastIdx then M₂ else M₁) := by
      have hpre : (⟨diagMap a, hdiag_mem⟩ : inclD.range) =
          (AlgEquiv.ofInjective inclD (mapMatrix_val_injective D (p : ℕ))) diagD := by
        apply Subtype.ext
        refine Matrix.ext fun i j ↦ ?_
        change diagMap a i j = D.val (diagD i j)
        simp only [diagD, diagMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply]
        split_ifs <;> rfl
      simp only [eMatD, AlgEquiv.trans_apply, hpre, AlgEquiv.symm_apply_apply]
      congr 1
      ext i j r s
      simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, diagD, Matrix.diagonal_apply]
      split_ifs
      · rfl
      · rfl
      · simp
    have hM₁_rank : ((M₁.rank : ℚ) / (n : ℚ)) = Algebra.normalizedRank F hA a := by
      rw [← Algebra.normalizedRank_eq_of_mem_matrixSubalgebra hA' hn D eD hψa_mem]
      exact Algebra.normalizedRank_algHom hA hA' ψ.toAlgHom a
    have hM₂_rank : ((M₂.rank : ℚ) / (n : ℚ)) = Algebra.normalizedRank F hA a := by
      rw [← Algebra.normalizedRank_eq_of_mem_matrixSubalgebra hA' hn D eD hψτa_mem]
      exact (Algebra.normalizedRank_algHom hA hA' ψ.toAlgHom (τ a).unop).trans
        (Algebra.normalizedRank_antiAlgHom hA hA τ.toAlgHom a)
    have hM₁_eq_M₂ : M₂.rank = M₁.rank := by
      have hq : ((M₂.rank : ℚ) / (n : ℚ)) = ((M₁.rank : ℚ) / (n : ℚ)) :=
        hM₂_rank.trans hM₁_rank.symm
      have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [div_eq_div_iff hn0 hn0] at hq
      exact_mod_cast (mul_right_cancel₀ hn0 hq)
    have hbig_rank : (eMatD ⟨diagMap a, hdiag_mem⟩).rank = (p : ℕ) * M₁.rank := by
      rw [heMatD_val, rank_blockDiagonal_matrix]
      have hsum : (∑ i : Fin (p : ℕ), (if i = lastIdx then M₂ else M₁).rank) =
          (∑ i : Fin (p : ℕ), M₁.rank) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs
        · exact hM₁_eq_M₂
        · rfl
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Algebra.normalizedRank_eq_of_mem_matrixSubalgebra hMatA' (Nat.mul_pos hp_pos hn)
      inclD.range eMatD hdiag_mem, hbig_rank, ← hM₁_rank]
    have hp0 : ((p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    push_cast
    rw [mul_div_mul_left _ _ hp0]
  let i₀ : Fin (p : ℕ) := ⟨0, hp_pos⟩
  let i₁ : Fin (p : ℕ) := ⟨1, lt_of_lt_of_le (by decide) hp2⟩
  have hi₀₁ : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  let u : A := (eB.symm (Matrix.single i₀ i₁ 1) : A)
  let v : A := (eB.symm (Matrix.single i₁ i₀ 1) : A)
  have huv_ne : u * v ≠ v * u := by
    intro heq
    have hu_sub : (⟨u, (eB.symm (Matrix.single i₀ i₁ 1)).2⟩ : B) =
        eB.symm (Matrix.single i₀ i₁ 1) := Subtype.ext rfl
    have hv_sub : (⟨v, (eB.symm (Matrix.single i₁ i₀ 1)).2⟩ : B) =
        eB.symm (Matrix.single i₁ i₀ 1) := Subtype.ext rfl
    have hsub : eB.symm (Matrix.single i₀ i₁ 1) * eB.symm (Matrix.single i₁ i₀ 1) =
        eB.symm (Matrix.single i₁ i₀ 1) * eB.symm (Matrix.single i₀ i₁ 1) := by
      rw [← hu_sub, ← hv_sub]
      exact Subtype.ext heq
    have hmat := congrArg eB hsub
    simp only [map_mul, eB.apply_symm_apply] at hmat
    rw [Matrix.single_mul_single_same, mul_one, Matrix.single_mul_single_same, mul_one] at hmat
    have h00 := congrFun (congrFun hmat i₀) i₀
    simp [Matrix.single_apply] at h00
    exact hi₀₁ h00.symm
  have hnot_hom : ¬ (∀ a b : A, φ (a * b) = φ a * φ b) := by
    intro hhom
    let a₁ : A := τ.symm (MulOpposite.op u)
    let a₂ : A := τ.symm (MulOpposite.op v)
    have h1 : σ.symm (diagMap (a₁ * a₂)) = σ.symm (diagMap a₁ * diagMap a₂) := by
      have h := hhom a₁ a₂
      change σ.symm (diagMap (a₁ * a₂)) = σ.symm (diagMap a₁) * σ.symm (diagMap a₂) at h
      rwa [← map_mul σ.symm] at h
    have hdiag_eq : diagMap (a₁ * a₂) = diagMap a₁ * diagMap a₂ := σ.symm.injective h1
    have hlast := congrFun (congrFun hdiag_eq lastIdx) lastIdx
    simp only [diagMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply, ↓reduceIte,
      Matrix.mul_apply, mul_ite, ite_mul, zero_mul, mul_zero] at hlast
    rw [Finset.sum_eq_single_of_mem lastIdx (Finset.mem_univ lastIdx)
      (fun j _ hjl ↦ by simp [hjl])] at hlast
    simp only [↓reduceIte, map_mul τ, MulOpposite.unop_mul] at hlast
    have ha1 : (τ a₁).unop = u :=
      congrArg MulOpposite.unop (τ.apply_symm_apply (MulOpposite.op u))
    have ha2 : (τ a₂).unop = v :=
      congrArg MulOpposite.unop (τ.apply_symm_apply (MulOpposite.op v))
    rw [ha1, ha2, ← map_mul ψ] at hlast
    exact huv_ne (ψ.injective hlast).symm
  have hnot_anti : ¬ IsAntiHom φ := by
    intro hanti
    have h1 : σ.symm (diagMap (u * v)) = σ.symm (diagMap v * diagMap u) := by
      have h := hanti u v
      change σ.symm (diagMap (u * v)) = σ.symm (diagMap v) * σ.symm (diagMap u) at h
      rwa [← map_mul σ.symm] at h
    have hdiag_eq : diagMap (u * v) = diagMap v * diagMap u := σ.symm.injective h1
    have hfirst := congrFun (congrFun hdiag_eq firstIdx) firstIdx
    simp only [diagMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply, hfirst_ne_last,
      ↓reduceIte, Matrix.mul_apply, mul_ite, ite_mul, zero_mul, mul_zero] at hfirst
    rw [Finset.sum_eq_single_of_mem firstIdx (Finset.mem_univ firstIdx)
      (fun j _ hjf ↦ by simp [hjf])] at hfirst
    simp only [hfirst_ne_last, ↓reduceIte, ← map_mul ψ] at hfirst
    exact huv_ne (ψ.injective hfirst)
  exact ⟨φ, hφ_one, hφ_rank, hnot_hom, hnot_anti⟩

/-- Non-vacuity witness for `corollary2_not_locallyFinite_countable`: over any field `F`, the
infinite tensor product `⨂_{k ∈ ℕ} M_2(F)` is an infinite-dimensional unital locally matrix
`F`-algebra of countable dimension (`Module.rank F A = Cardinal.aleph0`) whose Steinitz number
`2 ^ ∞` is not locally finite (`¬ IsLocallyFiniteSteinitz F A`). -/
theorem corollary2_not_locallyFinite_countable_witness (F : Type*) [Field F] :
    let A := InfiniteTensorAlgebra F (fun _ : ℕ ↦ Matrix (Fin 2) (Fin 2) F)
    ∃ (_hA : Algebra.IsLocallyMatrix F A),
      ¬ FiniteDimensional F A ∧
      ¬ IsLocallyFiniteSteinitz F A ∧
      Module.rank F A = Cardinal.aleph0 := by
  classical
  let n2 : ℕ → ℕ+ := fun _ : ℕ ↦ ⟨2, by decide⟩
  let A := InfiniteTensorAlgebra F (fun _ : ℕ ↦ Matrix (Fin 2) (Fin 2) F)
  let hA : Algebra.IsLocallyMatrix F A := example1_infiniteTensorProduct_isLocallyMatrix F n2
  have hnotfd : ¬ FiniteDimensional F A :=
    infiniteTensor_not_finiteDimensional F n2 fun _ ↦ le_rfl
  refine ⟨hA, hnotfd, ?_, ?_⟩
  · rw [not_isLocallyFiniteSteinitz_iff_exists_prime_top]
    refine ⟨⟨2, Nat.prime_two⟩, eq_top_iff.mpr (le_of_forall_lt fun m hm ↦ ?_)⟩
    obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hm.ne
    let J : Finset ℕ := Finset.range (k + 1)
    let dJ : ℕ+ := ⟨∏ i ∈ J, (n2 i : ℕ), Finset.prod_pos fun i _ ↦ (n2 i).pos⟩
    have hdJ_val : (dJ : ℕ) = 2 ^ (k + 1) := by
      simp [dJ, n2, J]
    have hle_sup : TauCeti.Supernatural.ofNat dJ ≤
        ⨆ K : Finset ℕ,
          TauCeti.Supernatural.ofNat
            ⟨∏ i ∈ K, (n2 i : ℕ), Finset.prod_pos fun i _ ↦ (n2 i).pos⟩ :=
      le_iSup (fun K : Finset ℕ ↦
        TauCeti.Supernatural.ofNat
          ⟨∏ i ∈ K, (n2 i : ℕ), Finset.prod_pos fun i _ ↦ (n2 i).pos⟩) J
    have hle := TauCeti.Supernatural.le_iff.mp hle_sup ⟨2, Nat.prime_two⟩
    rw [← example1_infiniteTensorProduct_steinitzNumber F n2,
      TauCeti.Supernatural.ofNat_apply_eq_factorization dJ ⟨2, Nat.prime_two⟩, hdJ_val,
      Nat.Prime.factorization_pow Nat.prime_two] at hle
    simp only [Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one] at hle
    exact (Nat.cast_lt.mpr (Nat.lt_succ_self k)).trans_le hle
  · apply le_antisymm
    · let M : Finset ℕ → Type _ :=
        fun J ↦ PiTensorProduct F fun _ : J ↦ Matrix (Fin 2) (Fin 2) F
      let fJ : ∀ J : Finset ℕ, M J →ₗ[F] A := fun J ↦
        (InfiniteTensorAlgebra.ofFinset F
          (fun _ : ℕ ↦ Matrix (Fin 2) (Fin 2) F) J).toLinearMap
      let Φ : (Π₀ J : Finset ℕ, M J) →ₗ[F] A := DFinsupp.lsum ℕ fJ
      have hΦ_surj : Function.Surjective Φ := by
        intro z
        obtain ⟨J, x, rfl⟩ := InfiniteTensorAlgebra.exists_ofFinset F _ z
        exact ⟨DFinsupp.single J x, DFinsupp.lsum_single (S := ℕ) fJ J x⟩
      have hterm_le : ∀ J : Finset ℕ, Module.rank F (M J) ≤ Cardinal.aleph0 := by
        intro J
        let eJ := Matrix.piTensorAlgEquiv F (fun _ : J ↦ 2)
        rw [eJ.toLinearEquiv.rank_eq]
        exact le_of_lt (Module.rank_lt_aleph0_iff.mpr inferInstance)
      have hsum_le : Cardinal.sum (fun J : Finset ℕ ↦ Module.rank F (M J)) ≤ Cardinal.aleph0 := by
        have hlift : Cardinal.lift (Cardinal.mk (Finset ℕ)) ≤ Cardinal.aleph0 := by
          simp
        calc Cardinal.sum (fun J : Finset ℕ ↦ Module.rank F (M J))
            ≤ Cardinal.sum (fun _ : Finset ℕ ↦ (Cardinal.aleph0 : Cardinal.{_})) :=
              Cardinal.sum_le_sum _ _ hterm_le
          _ = Cardinal.lift (Cardinal.mk (Finset ℕ)) * Cardinal.aleph0 := by
              simp [Cardinal.sum_const]
          _ ≤ Cardinal.aleph0 * Cardinal.aleph0 :=
              mul_le_mul_of_nonneg_right hlift zero_le
          _ = Cardinal.aleph0 := Cardinal.aleph0_mul_aleph0
      have hrank_dfinsupp :
          Module.rank F (Π₀ J : Finset ℕ, M J) =
            Cardinal.sum fun J : Finset ℕ ↦ Module.rank F (M J) := by
        rw [← (DFinsupp.basis fun J ↦ Module.Free.chooseBasis F (M J)).mk_eq_rank'',
          Cardinal.mk_sigma]
        exact congrArg Cardinal.sum
          (funext fun J ↦ (Module.Free.chooseBasis F (M J)).mk_eq_rank'')
      calc Module.rank F A
          = Module.rank F (LinearMap.range Φ) := (rank_range_of_surjective Φ hΦ_surj).symm
        _ ≤ Module.rank F (Π₀ J : Finset ℕ, M J) := rank_range_le Φ
        _ = Cardinal.sum fun J : Finset ℕ ↦ Module.rank F (M J) := hrank_dfinsupp
        _ ≤ Cardinal.aleph0 := hsum_le
    · exact not_lt.mp fun hlt ↦ hnotfd (Module.rank_lt_aleph0_iff.mp hlt)

end Corollary2

end

end Papers.arxiv_2601_06950
