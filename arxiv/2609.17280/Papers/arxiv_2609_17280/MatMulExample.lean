module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Holtrup, Jeroen Zuiddam, "Concise
   tensors with maximal symmetries", arXiv:2609.17280, https://arxiv.org/abs/2609.17280.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17280.Defs
public import Papers.arxiv_2609_17280.SliceDefs
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.SimpleRing.Matrix
import Papers.arxiv_2609_17280.BoundedRank
import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# Matrix multiplication tensor stabilizer (`ex:matmul`)

Explicit conciseness, sandwich stabilizer group homomorphism, kernel, de Groote surjectivity onto
the stabilizer group, and stabilizer Lie-algebra dimension for the `m × m` matrix multiplication
tensor `⟨m, m, m⟩`, built on Mathlib, TauCeti, and PaperLib under standard Lean axioms.

## Main declarations

* `isConcise_matMulTensor`, `sandwichHom`, `sandwichHom_mem_stabilizerSubgroup`,
  `ker_sandwichHom`, `range_sandwichHom_eq_stabilizerSubgroup`, `finrank_stabLie_matMulTensor`.

## Source correspondence

Formalizes `ex:matmul` in `arXiv:2609.17280v1`, Section 1.1 (de Groote theorem for `⟨m, m, m⟩`).

-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2609_17280

private lemma finrank_sliceSpan_eq_of_linearIndependent {n : ℕ} (m : Fin 3) (T : CubeTensor n)
    (h : LinearIndependent ℂ (slice m T)) :
    Module.finrank ℂ (sliceSpan m T) = n := by
  rw [sliceSpan_def, finrank_span_eq_card h, Fintype.card_fin]

/-! ### Example 2: Matrix multiplication tensor (`ex:matmul`) -/

section MatMulExample

/-- The `m × m` matrix multiplication tensor is concise for every `m : ℕ`. -/
theorem isConcise_matMulTensor (m : ℕ) : IsConcise (matMulTensor m) := by
  rw [isConcise_iff_finrank_sliceSpan]
  intro r
  refine finrank_sliceSpan_eq_of_linearIndependent r (matMulTensor m) ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc u
  let e := matMulIndexEquiv m
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective u
  match r with
  | 0 =>
    have h := congrArg (fun M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ ↦
        M (e (j, i)) (e (i, i))) hc
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      slice_zero_apply] at h
    rw [Finset.sum_eq_single_of_mem (e (i, j)) (Finset.mem_univ _)] at h
    · simpa [e] using h
    · intro v _ hv
      obtain ⟨⟨p, q⟩, rfl⟩ := e.surjective v
      have hne : ¬ (q = j ∧ i = p) := fun h' ↦ hv (congrArg e (Prod.ext h'.2.symm h'.1))
      simp only [e, tensorCoord_matMulTensor, true_and, hne, ↓reduceIte, mul_zero]
  | 1 =>
    have h := congrArg (fun M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ ↦
        M (e (i, i)) (e (j, i))) hc
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      slice_one_apply] at h
    rw [Finset.sum_eq_single_of_mem (e (i, j)) (Finset.mem_univ _)] at h
    · simpa [e] using h
    · intro v _ hv
      obtain ⟨⟨p, q⟩, rfl⟩ := e.surjective v
      have hne : ¬ (i = p ∧ q = j) := fun h' ↦ hv (congrArg e (Prod.ext h'.1.symm h'.2))
      simp only [e, tensorCoord_matMulTensor, and_true, hne, ↓reduceIte, mul_zero]
  | 2 =>
    have h := congrArg (fun M : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ ↦
        M (e (j, i)) (e (i, i))) hc
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      slice_two_apply] at h
    rw [Finset.sum_eq_single_of_mem (e (i, j)) (Finset.mem_univ _)] at h
    · simpa [e] using h
    · intro v _ hv
      obtain ⟨⟨p, q⟩, rfl⟩ := e.surjective v
      have hne : ¬ (i = p ∧ q = j) := fun h' ↦ hv (congrArg e (Prod.ext h'.1.symm h'.2))
      simp only [e, tensorCoord_matMulTensor, true_and, hne, ↓reduceIte, mul_zero]

private def sandwichMatrix {m : ℕ} (P Q : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ :=
  Matrix.of fun u v ↦
    let p := (matMulIndexEquiv m).symm u
    let q := (matMulIndexEquiv m).symm v
    P p.1 q.1 * Q q.2 p.2

private lemma sandwichMatrix_mul {m : ℕ} (P₁ P₂ Q₁ Q₂ : Matrix (Fin m) (Fin m) ℂ) :
    sandwichMatrix P₁ Q₁ * sandwichMatrix P₂ Q₂ = sandwichMatrix (P₁ * P₂) (Q₂ * Q₁) := by
  ext u v
  simp only [Matrix.mul_apply, sandwichMatrix, Matrix.of_apply]
  rw [← (matMulIndexEquiv m).sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  calc ∑ a : Fin m, ∑ b : Fin m,
        (P₁ ((matMulIndexEquiv m).symm u).1 a * Q₁ b ((matMulIndexEquiv m).symm u).2) *
          (P₂ a ((matMulIndexEquiv m).symm v).1 * Q₂ ((matMulIndexEquiv m).symm v).2 b)
      = ∑ a : Fin m, (P₁ ((matMulIndexEquiv m).symm u).1 a *
          P₂ a ((matMulIndexEquiv m).symm v).1) *
          ∑ b : Fin m, Q₂ ((matMulIndexEquiv m).symm v).2 b *
            Q₁ b ((matMulIndexEquiv m).symm u).2 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = (∑ a : Fin m, P₁ ((matMulIndexEquiv m).symm u).1 a *
          P₂ a ((matMulIndexEquiv m).symm v).1) *
          ∑ b : Fin m, Q₂ ((matMulIndexEquiv m).symm v).2 b *
            Q₁ b ((matMulIndexEquiv m).symm u).2 := by
        rw [Finset.sum_mul]

private lemma sandwichMatrix_one {m : ℕ} :
    sandwichMatrix (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext u v
  simp only [sandwichMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hne : (matMulIndexEquiv m).symm u ≠ (matMulIndexEquiv m).symm v :=
      fun h ↦ huv ((matMulIndexEquiv m).symm.injective h)
    by_cases h1 : ((matMulIndexEquiv m).symm u).1 = ((matMulIndexEquiv m).symm v).1
    · have h2 : ((matMulIndexEquiv m).symm v).2 ≠ ((matMulIndexEquiv m).symm u).2 :=
        fun h ↦ hne (Prod.ext h1 h.symm)
      simp [huv, h1, h2]
    · simp [huv, h1]

private def sandwichGL {m : ℕ} (P Q : Matrix.GeneralLinearGroup (Fin m) ℂ) :
    Matrix.GeneralLinearGroup (Fin (m ^ 2)) ℂ where
  val := sandwichMatrix (P : Matrix (Fin m) (Fin m) ℂ) Q.inv
  inv := sandwichMatrix P.inv (Q : Matrix (Fin m) (Fin m) ℂ)
  val_inv := by rw [sandwichMatrix_mul, P.val_inv, Q.val_inv, sandwichMatrix_one]
  inv_val := by rw [sandwichMatrix_mul, P.inv_val, Q.inv_val, sandwichMatrix_one]

/-- The sandwiching homomorphism `GL_m(ℂ)^3 →* GL_{m^2}(ℂ)^3` sending `(A, B, C)` to
`(X ↦ A X B⁻¹, Y ↦ B Y C⁻¹, Z ↦ C Z A⁻¹)` in `matMulIndexEquiv m` coordinates. -/
def sandwichHom (m : ℕ) : TensorGroup m →* TensorGroup (m ^ 2) where
  toFun g := ![sandwichGL (g 0) (g 1), sandwichGL (g 1) (g 2), sandwichGL (g 2) (g 0)]
  map_one' := by
    funext a; apply Units.ext
    match a with
    | 0 => exact sandwichMatrix_one
    | 1 => exact sandwichMatrix_one
    | 2 => exact sandwichMatrix_one
  map_mul' g h := by
    funext a; apply Units.ext
    match a with
    | 0 => exact (sandwichMatrix_mul _ _ _ _).symm
    | 1 => exact (sandwichMatrix_mul _ _ _ _).symm
    | 2 => exact (sandwichMatrix_mul _ _ _ _).symm

@[simp, grind =] theorem sandwichHom_apply_zero (m : ℕ) (g : TensorGroup m)
    (p q : Fin m × Fin m) :
    (sandwichHom m g 0 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ)
        (matMulIndexEquiv m p) (matMulIndexEquiv m q) =
      (g 0 : Matrix (Fin m) (Fin m) ℂ) p.1 q.1 *
        (((g 1)⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) q.2 p.2 := by
  simp [sandwichHom, sandwichGL, sandwichMatrix]

@[simp, grind =] theorem sandwichHom_apply_one (m : ℕ) (g : TensorGroup m)
    (p q : Fin m × Fin m) :
    (sandwichHom m g 1 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ)
        (matMulIndexEquiv m p) (matMulIndexEquiv m q) =
      (g 1 : Matrix (Fin m) (Fin m) ℂ) p.1 q.1 *
        (((g 2)⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) q.2 p.2 := by
  simp [sandwichHom, sandwichGL, sandwichMatrix]

@[simp, grind =] theorem sandwichHom_apply_two (m : ℕ) (g : TensorGroup m)
    (p q : Fin m × Fin m) :
    (sandwichHom m g 2 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ)
        (matMulIndexEquiv m p) (matMulIndexEquiv m q) =
      (g 2 : Matrix (Fin m) (Fin m) ℂ) p.1 q.1 *
        (((g 0)⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) q.2 p.2 := by
  simp [sandwichHom, sandwichGL, sandwichMatrix]

/-- Every element in the image of `sandwichHom m` stabilizes `matMulTensor m`. -/
theorem sandwichHom_mem_stabilizerSubgroup (m : ℕ) (g : TensorGroup m) :
    sandwichHom m g ∈ stabilizerSubgroup (matMulTensor m) := by
  rw [mem_stabilizerSubgroup_iff]
  apply tensorCoord_ext; intro u v w
  let e := matMulIndexEquiv m
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective u
  obtain ⟨⟨c, d⟩, rfl⟩ := e.surjective v
  obtain ⟨⟨r, s⟩, rfl⟩ := e.surjective w
  rw [tensorCoord_tensorAction, ← e.sum_comp]
  conv_rhs => dsimp only [e]; rw [tensorCoord_matMulTensor]
  have h1 : ∀ p : Fin m × Fin m,
      (∑ x : Fin (m ^ 2), ∑ y : Fin (m ^ 2),
        (sandwichHom m g 0 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) (e (a, b)) (e p) *
          (sandwichHom m g 1 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) (e (c, d)) x *
          (sandwichHom m g 2 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) (e (r, s)) y *
          tensorCoord (matMulTensor m) (e p) x y) =
      ∑ k : Fin m,
        ((g 0 : Matrix (Fin m) (Fin m) ℂ) a p.1 * (g 0).inv p.1 s) *
        ((g 1 : Matrix (Fin m) (Fin m) ℂ) c p.2 * (g 1).inv p.2 b) *
        ((g 2 : Matrix (Fin m) (Fin m) ℂ) r k * (g 2).inv k d) := by
    intro ⟨i, j⟩
    rw [← e.sum_comp]
    have h2 : ∀ q : Fin m × Fin m,
        (∑ y : Fin (m ^ 2),
          (sandwichHom m g 0 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) (e (a, b)) (e (i, j)) *
            (sandwichHom m g 1 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) (e (c, d)) (e q) *
            (sandwichHom m g 2 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) (e (r, s)) y *
            tensorCoord (matMulTensor m) (e (i, j)) (e q) y) =
        if j = q.1 then
          ((g 0 : Matrix (Fin m) (Fin m) ℂ) a i * (g 0).inv i s) *
          ((g 1 : Matrix (Fin m) (Fin m) ℂ) c j * (g 1).inv j b) *
          ((g 2 : Matrix (Fin m) (Fin m) ℂ) r q.2 * (g 2).inv q.2 d)
        else 0 := by
      intro ⟨q₁, q₂⟩
      rw [← e.sum_comp]
      rw [Finset.sum_eq_single_of_mem (q₂, i) (Finset.mem_univ _)]
      · simp only [e, sandwichHom_apply_zero, sandwichHom_apply_one, sandwichHom_apply_two,
          tensorCoord_matMulTensor, and_true]
        split_ifs with hq
        · subst hq
          have hinv (t : Fin 3) :
              (((g t)⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℂ) :
                Matrix (Fin m) (Fin m) ℂ) = (g t).inv := rfl
          rw [hinv 0, hinv 1, hinv 2]
          ring
        · simp
      · intro ⟨t₁, t₂⟩ _ ht
        have hne : ¬ (j = q₁ ∧ q₂ = t₁ ∧ t₂ = i) := fun h ↦
          ht (Prod.ext h.2.1.symm h.2.2)
        simp [e, hne]
    simp_rw [h2]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro q₁ _ hq₁; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hq₁]
  simp_rw [h1]
  rw [Fintype.sum_prod_type]
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        ((g 0 : Matrix (Fin m) (Fin m) ℂ) a i * (g 0).inv i s) *
        ((g 1 : Matrix (Fin m) (Fin m) ℂ) c j * (g 1).inv j b) *
        ((g 2 : Matrix (Fin m) (Fin m) ℂ) r k * (g 2).inv k d)) =
      ((g 0 : Matrix (Fin m) (Fin m) ℂ) * (g 0).inv) a s *
      ((g 1 : Matrix (Fin m) (Fin m) ℂ) * (g 1).inv) c b *
      ((g 2 : Matrix (Fin m) (Fin m) ℂ) * (g 2).inv) r d := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Matrix.mul_apply]
  rw [hsum, (g 0).val_inv, (g 1).val_inv, (g 2).val_inv]
  simp only [Matrix.one_apply]
  by_cases h1 : c = b
  · subst h1
    by_cases h2 : r = d
    · subst h2
      by_cases h3 : a = s
      · subst h3; simp
      · simp [h3, Ne.symm h3]
    · simp [h2, Ne.symm h2]
  · simp [h1, Ne.symm h1]

private lemma eq_scalar_of_commute_all {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ X : Matrix (Fin m) (Fin m) ℂ, A * X = X * A) :
    ∃ c : ℂ, A = c • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  let i₀ : Fin m := ⟨0, hm⟩
  refine ⟨A i₀ i₀, ?_⟩
  ext i j
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hij : i = j
  · subst hij
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i i₀) (hA (Matrix.single i i₀ 1))
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, mul_ite, ite_mul, mul_one,
      one_mul, mul_zero, zero_mul] at h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),
      Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)] at h
    · simpa using h
    · intro k _ hki₀; simp [Ne.symm hki₀]
    · intro k _ hki; simp [Ne.symm hki]
  · simp only [hij, ↓reduceIte]
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j) (hA (Matrix.single j j 1))
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, mul_ite, ite_mul, mul_one,
      one_mul, mul_zero, zero_mul] at h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at h
    · have h0 : ∑ k : Fin m, (if j = i ∧ j = k then A k j else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hij]
      simpa [h0] using h
    · intro k _ hkj; simp [Ne.symm hkj]

/-- The kernel of `sandwichHom m` (for `m > 0`) consists of scalar triples `(c I, c I, c I)`. -/
theorem ker_sandwichHom (m : ℕ) (hm : 0 < m) (g : TensorGroup m) :
    sandwichHom m g = 1 ↔
      ∃ c : ℂˣ, ∀ a : Fin 3,
        (g a : Matrix (Fin m) (Fin m) ℂ) = (c : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  constructor
  · intro hg
    have hpair (a b : Fin 3)
        (hab : sandwichGL (g a) (g b) = 1) :
        ∀ X : Matrix (Fin m) (Fin m) ℂ,
          (g a : Matrix (Fin m) (Fin m) ℂ) * X = X * (g b : Matrix (Fin m) (Fin m) ℂ) := by
      intro X
      have hmul : (g a : Matrix (Fin m) (Fin m) ℂ) * X * (g b).inv = X := by
        ext i j
        have hent (p q : Fin m × Fin m) :
            (g a : Matrix (Fin m) (Fin m) ℂ) p.1 q.1 * (g b).inv q.2 p.2 =
              if p = q then 1 else 0 := by
          have h := congrArg (fun U : Matrix.GeneralLinearGroup (Fin (m ^ 2)) ℂ ↦
            (U : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) (matMulIndexEquiv m p)
              (matMulIndexEquiv m q)) hab
          simpa [sandwichGL, sandwichMatrix, Matrix.one_apply,
            (matMulIndexEquiv m).injective.eq_iff] using h
        simp only [Matrix.mul_apply, Finset.sum_mul]
        calc ∑ y : Fin m, ∑ x : Fin m,
              (g a : Matrix (Fin m) (Fin m) ℂ) i x * X x y * (g b).inv y j
            = ∑ q : Fin m × Fin m,
                ((g a : Matrix (Fin m) (Fin m) ℂ) i q.1 * (g b).inv q.2 j) * X q.1 q.2 := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
          _ = ∑ q : Fin m × Fin m, (if (i, j) = q then 1 else 0) * X q.1 q.2 := by
              exact Finset.sum_congr rfl fun q _ ↦ by rw [hent (i, j) q]
          _ = X i j := by
              rw [Finset.sum_eq_single_of_mem (i, j) (Finset.mem_univ _)]
              · simp
              · intro q _ hq; simp [Ne.symm hq]
      calc (g a : Matrix (Fin m) (Fin m) ℂ) * X
          = (g a : Matrix (Fin m) (Fin m) ℂ) * X *
              ((g b).inv * (g b : Matrix (Fin m) (Fin m) ℂ)) := by
            rw [(g b).inv_val, Matrix.mul_one]
        _ = ((g a : Matrix (Fin m) (Fin m) ℂ) * X * (g b).inv) *
              (g b : Matrix (Fin m) (Fin m) ℂ) := by
            simp only [Matrix.mul_assoc]
        _ = X * (g b : Matrix (Fin m) (Fin m) ℂ) := by rw [hmul]
    have h01 : ∀ X, (g 0 : Matrix (Fin m) (Fin m) ℂ) * X =
        X * (g 1 : Matrix (Fin m) (Fin m) ℂ) :=
      hpair 0 1 (by simpa [sandwichHom] using congrFun hg 0)
    have h12 : ∀ X, (g 1 : Matrix (Fin m) (Fin m) ℂ) * X =
        X * (g 2 : Matrix (Fin m) (Fin m) ℂ) :=
      hpair 1 2 (by simpa [sandwichHom] using congrFun hg 1)
    have heq01 : (g 0 : Matrix (Fin m) (Fin m) ℂ) = (g 1 : Matrix (Fin m) (Fin m) ℂ) := by
      simpa using h01 1
    have heq12 : (g 1 : Matrix (Fin m) (Fin m) ℂ) = (g 2 : Matrix (Fin m) (Fin m) ℂ) := by
      simpa using h12 1
    obtain ⟨c₀, hc₀⟩ := eq_scalar_of_commute_all hm (g 0 : Matrix (Fin m) (Fin m) ℂ)
      fun X ↦ by rw [h01 X, heq01]
    have hc₀_ne : c₀ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hc₀
      have h1 : ((g 0 : Matrix (Fin m) (Fin m) ℂ) * (g 0).inv) ⟨0, hm⟩ ⟨0, hm⟩ = 1 := by
        rw [(g 0).val_inv]; simp
      rw [hc₀, Matrix.zero_mul, Matrix.zero_apply] at h1
      exact zero_ne_one h1
    refine ⟨Units.mk0 c₀ hc₀_ne, fun a ↦ ?_⟩
    match a with
    | 0 => exact hc₀
    | 1 => exact heq01.symm.trans hc₀
    | 2 => exact heq12.symm.trans (heq01.symm.trans hc₀)
  · rintro ⟨c, hc⟩
    funext a; apply Units.ext; ext u v
    obtain ⟨p, rfl⟩ := (matMulIndexEquiv m).surjective u
    obtain ⟨q, rfl⟩ := (matMulIndexEquiv m).surjective v
    have hinv (b : Fin 3) :
        (((g b)⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) =
          (c⁻¹ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      calc (((g b)⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)
          = (g b).inv := rfl
        _ = (1 : Matrix (Fin m) (Fin m) ℂ) * (g b).inv := (Matrix.one_mul _).symm
        _ = (((c⁻¹ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) *
              (g b : Matrix (Fin m) (Fin m) ℂ)) * (g b).inv := by
            rw [hc b, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; simp
        _ = ((c⁻¹ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) *
              ((g b : Matrix (Fin m) (Fin m) ℂ) * (g b).inv) := by rw [Matrix.mul_assoc]
        _ = (c⁻¹ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
            rw [(g b).val_inv, Matrix.mul_one]
    match a with
    | 0 =>
      simp only [sandwichHom_apply_zero, Pi.one_apply, Units.val_one, Matrix.one_apply,
        (matMulIndexEquiv m).injective.eq_iff, hc 0, hinv 1, Matrix.smul_apply, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq; simp
      · by_cases h1 : p.1 = q.1
        · have h2 : q.2 ≠ p.2 := fun h ↦ hpq (Prod.ext h1 h.symm)
          simp [hpq, h1, h2]
        · simp [hpq, h1]
    | 1 =>
      simp only [sandwichHom_apply_one, Pi.one_apply, Units.val_one, Matrix.one_apply,
        (matMulIndexEquiv m).injective.eq_iff, hc 1, hinv 2, Matrix.smul_apply, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq; simp
      · by_cases h1 : p.1 = q.1
        · have h2 : q.2 ≠ p.2 := fun h ↦ hpq (Prod.ext h1 h.symm)
          simp [hpq, h1, h2]
        · simp [hpq, h1]
    | 2 =>
      simp only [sandwichHom_apply_two, Pi.one_apply, Units.val_one, Matrix.one_apply,
        (matMulIndexEquiv m).injective.eq_iff, hc 2, hinv 0, Matrix.smul_apply, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq; simp
      · by_cases h1 : p.1 = q.1
        · have h2 : q.2 ≠ p.2 := fun h ↦ hpq (Prod.ext h1 h.symm)
          simp [hpq, h1, h2]
        · simp [hpq, h1]

private def transposeActionLin {m : ℕ} (G : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) :
    Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ where
  toFun X := Matrix.of fun i j ↦
    ∑ a : Fin m, ∑ b : Fin m,
      G (matMulIndexEquiv m (a, b)) (matMulIndexEquiv m (i, j)) * X a b
  map_add' X Y := by
    ext i j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma transposeActionLin_comp {m : ℕ} (G H : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ)
    (X : Matrix (Fin m) (Fin m) ℂ) :
    transposeActionLin G (transposeActionLin H X) = transposeActionLin (H * G) X := by
  ext i j
  simp only [transposeActionLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        G (matMulIndexEquiv m (a, b)) (matMulIndexEquiv m (i, j)) *
          (H (matMulIndexEquiv m (c, d)) (matMulIndexEquiv m (a, b)) * X c d)
      = ∑ p : Fin m × Fin m, ∑ q : Fin m × Fin m,
          G (matMulIndexEquiv m p) (matMulIndexEquiv m (i, j)) *
            (H (matMulIndexEquiv m q) (matMulIndexEquiv m p) * X q.1 q.2) := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ q : Fin m × Fin m, ∑ p : Fin m × Fin m,
          H (matMulIndexEquiv m q) (matMulIndexEquiv m p) *
            G (matMulIndexEquiv m p) (matMulIndexEquiv m (i, j)) * X q.1 q.2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    _ = ∑ c : Fin m, ∑ d : Fin m, ∑ w : Fin (m ^ 2),
          H (matMulIndexEquiv m (c, d)) w * G w (matMulIndexEquiv m (i, j)) * X c d := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        exact (matMulIndexEquiv m).sum_comp
          fun w ↦ H (matMulIndexEquiv m (c, d)) w * G w (matMulIndexEquiv m (i, j)) * X c d

private lemma transposeActionLin_one {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) :
    transposeActionLin (1 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) X = X := by
  ext i j
  simp only [transposeActionLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.one_apply, (matMulIndexEquiv m).injective.eq_iff, Prod.ext_iff, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp
    · intro b _ hbj; simp [hbj]
  · intro a _ hai; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hai]

private lemma trace_eq_of_trace_mul_eq {m : ℕ} {U V : Matrix (Fin m) (Fin m) ℂ}
    (h : ∀ Z : Matrix (Fin m) (Fin m) ℂ, Matrix.trace (U * Z) = Matrix.trace (V * Z)) :
    U = V := by
  ext i j
  have h1 := h (Matrix.single j i 1)
  have htr (M : Matrix (Fin m) (Fin m) ℂ) : Matrix.trace (M * Matrix.single j i 1) = M i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
    · intro r _ hri; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hri]
  rwa [htr U, htr V] at h1

private lemma trace_triple_eq_sum_matMulTensor {m : ℕ} (X Y Z : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.trace (X * Y * Z) =
      ∑ u : Fin (m ^ 2), ∑ v : Fin (m ^ 2), ∑ w : Fin (m ^ 2),
        tensorCoord (matMulTensor m) u v w *
          X ((matMulIndexEquiv m).symm u).1 ((matMulIndexEquiv m).symm u).2 *
          Y ((matMulIndexEquiv m).symm v).1 ((matMulIndexEquiv m).symm v).2 *
          Z ((matMulIndexEquiv m).symm w).1 ((matMulIndexEquiv m).symm w).2 := by
  let e := matMulIndexEquiv m
  rw [← e.sum_comp]
  have h1 : ∀ p : Fin m × Fin m,
      (∑ v : Fin (m ^ 2), ∑ w : Fin (m ^ 2),
        tensorCoord (matMulTensor m) (e p) v w * X p.1 p.2 *
          Y (e.symm v).1 (e.symm v).2 * Z (e.symm w).1 (e.symm w).2) =
      ∑ k : Fin m, X p.1 p.2 * Y p.2 k * Z k p.1 := by
    intro ⟨i, j⟩
    rw [← e.sum_comp]
    have h2 : ∀ q : Fin m × Fin m,
        (∑ w : Fin (m ^ 2),
          tensorCoord (matMulTensor m) (e (i, j)) (e q) w * X i j * Y q.1 q.2 *
            Z (e.symm w).1 (e.symm w).2) =
        if j = q.1 then X i j * Y j q.2 * Z q.2 i else 0 := by
      intro ⟨q₁, q₂⟩
      rw [← e.sum_comp]
      rw [Finset.sum_eq_single_of_mem (q₂, i) (Finset.mem_univ _)]
      · simp only [e, Equiv.symm_apply_apply, tensorCoord_matMulTensor, and_true]
        split_ifs with hq
        · subst hq; ring
        · simp
      · intro ⟨r₁, r₂⟩ _ hr
        have hne : ¬ (j = q₁ ∧ q₂ = r₁ ∧ r₂ = i) := fun h ↦ hr (Prod.ext h.2.1.symm h.2.2)
        simp [e, hne]
    simp_rw [Equiv.symm_apply_apply, h2]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro q₁ _ hq₁; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hq₁]
  dsimp only [e] at h1 ⊢
  simp_rw [Equiv.symm_apply_apply, h1]
  rw [Fintype.sum_prod_type, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.sum_comm]

private lemma trace_adjoint_linear {m : ℕ}
    (L : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    ∃ L' : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ,
      ∀ U Z : Matrix (Fin m) (Fin m) ℂ, Matrix.trace (L' U * Z) = Matrix.trace (U * L Z) := by
  refine ⟨{
    toFun := fun U ↦ Matrix.of fun i j ↦ Matrix.trace (U * L (Matrix.single j i 1))
    map_add' := fun U V ↦ by ext i j; simp [add_mul]
    map_smul' := fun c U ↦ by ext i j; simp }, fun U Z ↦ ?_⟩
  have hZ : Z = ∑ i : Fin m, ∑ j : Fin m, Z j i • Matrix.single j i (1 : ℂ) := by
    ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
    · rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r)]
      · simp
      · intro j _ hjr; simp [hjr]
    · intro i _ his; exact Finset.sum_eq_zero fun j _ ↦ by simp [his]
  conv_rhs => rw [hZ]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]
  conv_lhs =>
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- De Groote's theorem: for `m > 0`, the stabilizer of `matMulTensor m` is precisely the image of
`sandwichHom m`. -/
theorem range_sandwichHom_eq_stabilizerSubgroup (m : ℕ) (hm : 0 < m)
    (g : TensorGroup (m ^ 2)) :
    g ∈ stabilizerSubgroup (matMulTensor m) ↔ ∃ h : TensorGroup m, sandwichHom m h = g := by
  constructor
  · intro hg
    let e := matMulIndexEquiv m
    let ψ₀ := transposeActionLin (g 0 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ)
    let ψ₁ := transposeActionLin (g 1 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ)
    let ψ₂ := transposeActionLin (g 2 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ)
    let ψ₂inv := transposeActionLin (g 2).inv
    have hψ₂_left (Z : Matrix (Fin m) (Fin m) ℂ) : ψ₂ (ψ₂inv Z) = Z := by
      rw [transposeActionLin_comp, (g 2).inv_val, transposeActionLin_one]
    have hψ₂_right (Z : Matrix (Fin m) (Fin m) ℂ) : ψ₂inv (ψ₂ Z) = Z := by
      rw [transposeActionLin_comp, (g 2).val_inv, transposeActionLin_one]
    have hψ₀_bij : Function.Bijective ψ₀ := by
      let ψ₀inv := transposeActionLin (g 0).inv
      exact ⟨Function.LeftInverse.injective (g := ψ₀inv) fun X ↦ by
          rw [transposeActionLin_comp, (g 0).val_inv, transposeActionLin_one],
        Function.RightInverse.surjective (g := ψ₀inv) fun X ↦ by
          rw [transposeActionLin_comp, (g 0).inv_val, transposeActionLin_one]⟩
    have htr (X Y Z : Matrix (Fin m) (Fin m) ℂ) :
        Matrix.trace (ψ₀ X * ψ₁ Y * ψ₂ Z) = Matrix.trace (X * Y * Z) := by
      rw [trace_triple_eq_sum_matMulTensor (ψ₀ X) (ψ₁ Y) (ψ₂ Z),
        trace_triple_eq_sum_matMulTensor X Y Z]
      conv_rhs =>
        arg 2; ext u; arg 2; ext v; arg 2; ext w
        rw [← mem_stabilizerSubgroup_iff.mp hg, tensorCoord_tensorAction]
      simp only [Finset.sum_mul]
      calc ∑ u : Fin (m ^ 2), ∑ v : Fin (m ^ 2), ∑ w : Fin (m ^ 2),
            tensorCoord (matMulTensor m) u v w *
              (ψ₀ X) (e.symm u).1 (e.symm u).2 *
              (ψ₁ Y) (e.symm v).1 (e.symm v).2 *
              (ψ₂ Z) (e.symm w).1 (e.symm w).2
          = ∑ u : Fin (m ^ 2), ∑ v : Fin (m ^ 2), ∑ w : Fin (m ^ 2),
              ∑ a : Fin (m ^ 2), ∑ b : Fin (m ^ 2), ∑ c : Fin (m ^ 2),
                (g 0 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) a u *
                (g 1 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) b v *
                (g 2 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) c w *
                tensorCoord (matMulTensor m) u v w *
                X (e.symm a).1 (e.symm a).2 *
                Y (e.symm b).1 (e.symm b).2 *
                Z (e.symm c).1 (e.symm c).2 := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
              Finset.sum_congr rfl fun w _ ↦ ?_
            have hlin (G : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ)
                (M : Matrix (Fin m) (Fin m) ℂ) (t : Fin (m ^ 2)) :
                (transposeActionLin G M) (e.symm t).1 (e.symm t).2 =
                  ∑ s : Fin (m ^ 2), G s t * M (e.symm s).1 (e.symm s).2 := by
              simp only [transposeActionLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
                e, Prod.mk.eta, Equiv.apply_symm_apply]
              rw [← (matMulIndexEquiv m).sum_comp, Fintype.sum_prod_type]
              simp only [Equiv.symm_apply_apply]
            rw [hlin _ X u, hlin _ Y v, hlin _ Z w]
            conv_lhs => lhs; lhs; rw [Finset.mul_sum]
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            conv_lhs => lhs; rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ ↦ by ring
        _ = ∑ a : Fin (m ^ 2), ∑ b : Fin (m ^ 2), ∑ c : Fin (m ^ 2),
              ∑ u : Fin (m ^ 2), ∑ v : Fin (m ^ 2), ∑ w : Fin (m ^ 2),
                (g 0 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) a u *
                (g 1 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) b v *
                (g 2 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) c w *
                tensorCoord (matMulTensor m) u v w *
                X (e.symm a).1 (e.symm a).2 *
                Y (e.symm b).1 (e.symm b).2 *
                Z (e.symm c).1 (e.symm c).2 := by
            let F : (Fin (m ^ 2) × Fin (m ^ 2) × Fin (m ^ 2)) →
                (Fin (m ^ 2) × Fin (m ^ 2) × Fin (m ^ 2)) → ℂ :=
              fun ⟨u, v, w⟩ ⟨a, b, c⟩ ↦
                (g 0 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) a u *
                (g 1 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) b v *
                (g 2 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) c w *
                tensorCoord (matMulTensor m) u v w *
                X (e.symm a).1 (e.symm a).2 *
                Y (e.symm b).1 (e.symm b).2 *
                Z (e.symm c).1 (e.symm c).2
            have hswap := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := F)
            simpa only [F, Fintype.sum_prod_type] using hswap
    obtain ⟨α, hα⟩ := trace_adjoint_linear ψ₂inv
    have hmul (X Y : Matrix (Fin m) (Fin m) ℂ) : ψ₀ X * ψ₁ Y = α (X * Y) := by
      apply trace_eq_of_trace_mul_eq; intro Z
      rw [hα, ← htr X Y (ψ₂inv Z), hψ₂_left]
    have hα_surj : Function.Surjective α := by
      obtain ⟨β, hβ⟩ := trace_adjoint_linear ψ₂
      intro W
      refine ⟨β W, ?_⟩
      apply trace_eq_of_trace_mul_eq; intro Z
      rw [hα, hβ, hψ₂_left]
    have hu_unit : IsUnit (ψ₀ 1) := by
      obtain ⟨W, hW⟩ := hα_surj 1
      have h1 : ψ₀ 1 * ψ₁ W = 1 := by rw [hmul 1 W, one_mul, hW]
      exact isUnit_iff_exists.mpr ⟨ψ₁ W, h1, mul_eq_one_comm.mp h1⟩
    have hv_unit : IsUnit (ψ₁ 1) := by
      obtain ⟨W, hW⟩ := hα_surj 1
      have h1 : ψ₀ W * ψ₁ 1 = 1 := by rw [hmul W 1, mul_one, hW]
      exact isUnit_iff_exists.mpr ⟨ψ₀ W, mul_eq_one_comm.mp h1, h1⟩
    let u₀ : Matrix.GeneralLinearGroup (Fin m) ℂ := hu_unit.unit
    let v₀ : Matrix.GeneralLinearGroup (Fin m) ℂ := hv_unit.unit
    have hu₀ : (u₀ : Matrix (Fin m) (Fin m) ℂ) = ψ₀ 1 := rfl
    have hv₀ : (v₀ : Matrix (Fin m) (Fin m) ℂ) = ψ₁ 1 := rfl
    have hψ₁_eq (Y : Matrix (Fin m) (Fin m) ℂ) :
        ψ₁ Y = u₀.inv * ψ₀ Y * v₀ := by
      have h1 : (u₀ : Matrix (Fin m) (Fin m) ℂ) * ψ₁ Y = ψ₀ Y * v₀ := by
        rw [hu₀, hv₀, hmul 1 Y, hmul Y 1, one_mul, mul_one]
      calc ψ₁ Y = (u₀.inv * u₀) * ψ₁ Y := by rw [u₀.inv_val, Matrix.one_mul]
        _ = u₀.inv * (u₀ * ψ₁ Y) := by rw [Matrix.mul_assoc]
        _ = u₀.inv * ψ₀ Y * v₀ := by rw [h1, Matrix.mul_assoc]
    let θ_lin : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
      { toFun := fun X ↦ ψ₀ X * u₀.inv
        map_add' := fun X Y ↦ by rw [map_add, add_mul]
        map_smul' := fun c X ↦ by simp }
    have hθ_one : θ_lin 1 = 1 := by
      change ψ₀ 1 * u₀.inv = 1
      rw [← hu₀, u₀.val_inv]
    have hθ_mul (X Y : Matrix (Fin m) (Fin m) ℂ) : θ_lin (X * Y) = θ_lin X * θ_lin Y := by
      have h1 : θ_lin (X * Y) * (u₀ * v₀) = θ_lin X * θ_lin Y * (u₀ * v₀) := by
        change (ψ₀ (X * Y) * u₀.inv) * (u₀ * v₀) =
          (ψ₀ X * u₀.inv) * (ψ₀ Y * u₀.inv) * (u₀ * v₀)
        have hlhs : (ψ₀ (X * Y) * u₀.inv) * ((u₀ : Matrix (Fin m) (Fin m) ℂ) * v₀) =
            α (X * Y) := by
          calc (ψ₀ (X * Y) * u₀.inv) * ((u₀ : Matrix (Fin m) (Fin m) ℂ) * v₀)
              = ψ₀ (X * Y) * (u₀.inv * u₀) * v₀ := by simp only [Matrix.mul_assoc]
            _ = ψ₀ (X * Y) * ψ₁ 1 := by rw [u₀.inv_val, Matrix.mul_one, hv₀]
            _ = α (X * Y) := by rw [hmul (X * Y) 1, mul_one]
        have hrhs : (ψ₀ X * u₀.inv) * (ψ₀ Y * u₀.inv) * (u₀ * v₀) = ψ₀ X * ψ₁ Y := by
          rw [hψ₁_eq Y]
          simp only [Matrix.mul_assoc]
          congr 1; congr 1
          rw [← Matrix.mul_assoc _ _ (v₀ : Matrix (Fin m) (Fin m) ℂ), u₀.inv_val, Matrix.one_mul]
        rw [hlhs, hrhs, hmul]
      calc θ_lin (X * Y)
          = θ_lin (X * Y) * ((u₀ * v₀ : Matrix.GeneralLinearGroup (Fin m) ℂ) * (u₀ * v₀).inv) := by
            rw [(u₀ * v₀).val_inv, Matrix.mul_one]
        _ = (θ_lin (X * Y) * ((u₀ : Matrix (Fin m) (Fin m) ℂ) * v₀)) * (u₀ * v₀).inv := by
            rw [Units.val_mul, ← Matrix.mul_assoc]
        _ = (θ_lin X * θ_lin Y * ((u₀ : Matrix (Fin m) (Fin m) ℂ) * v₀)) * (u₀ * v₀).inv := by
            rw [h1]
        _ = θ_lin X * θ_lin Y := by
            rw [Matrix.mul_assoc, ← Units.val_mul, (u₀ * v₀).val_inv, Matrix.mul_one]
    have hθ_bij : Function.Bijective θ_lin := by
      have hrmul : Function.Bijective (fun X : Matrix (Fin m) (Fin m) ℂ ↦ X * u₀.inv) :=
        ⟨fun X Y h ↦ by
          have := congrArg (· * (u₀ : Matrix (Fin m) (Fin m) ℂ)) h
          simpa [Matrix.mul_assoc, u₀.inv_val] using this,
         fun Y ↦ ⟨Y * u₀, by simp [Matrix.mul_assoc]⟩⟩
      exact hrmul.comp hψ₀_bij
    let θ : Matrix (Fin m) (Fin m) ℂ ≃ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
      AlgEquiv.ofBijective
        { toFun := θ_lin
          map_one' := hθ_one
          map_mul' := hθ_mul
          map_zero' := map_zero θ_lin
          map_add' := map_add θ_lin
          commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one, hθ_one] }
        hθ_bij
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨P, hP⟩ := TauCeti.exists_unit_conj_of_algEquiv (K := ℂ) θ
    let Q : Matrix.GeneralLinearGroup (Fin m) ℂ := u₀⁻¹ * P
    let R : Matrix.GeneralLinearGroup (Fin m) ℂ := v₀⁻¹ * u₀⁻¹ * P
    have hψ₀_form (X : Matrix (Fin m) (Fin m) ℂ) :
        ψ₀ X = (P : Matrix (Fin m) (Fin m) ℂ) * X * Q.inv := by
      have h1 : ψ₀ X = θ X * u₀ := by
        change ψ₀ X = (ψ₀ X * u₀.inv) * u₀
        rw [Matrix.mul_assoc, u₀.inv_val, Matrix.mul_one]
      rw [h1, hP X]
      change (P : Matrix (Fin m) (Fin m) ℂ) * X * P.inv * u₀ =
        (P : Matrix (Fin m) (Fin m) ℂ) * X * (P.inv * u₀)
      rw [Matrix.mul_assoc]
    have hψ₁_form (Y : Matrix (Fin m) (Fin m) ℂ) :
        ψ₁ Y = (Q : Matrix (Fin m) (Fin m) ℂ) * Y * R.inv := by
      rw [hψ₁_eq Y, hψ₀_form Y]
      change u₀.inv * ((P : Matrix (Fin m) (Fin m) ℂ) * Y * (P.inv * u₀)) * v₀ =
        (u₀.inv * P) * Y * (P.inv * (u₀ * v₀))
      simp only [Matrix.mul_assoc]
    have hψ₂_form (Z : Matrix (Fin m) (Fin m) ℂ) :
        ψ₂ Z = (R : Matrix (Fin m) (Fin m) ℂ) * Z * P.inv := by
      have h1 : R.inv * ψ₂ Z * P = Z := by
        apply trace_eq_of_trace_mul_eq; intro W
        have hW := htr W 1 Z
        rw [mul_one, hψ₀_form W, hψ₁_form 1, Matrix.mul_one] at hW
        have hlhs : (P : Matrix (Fin m) (Fin m) ℂ) * W * Q.inv *
            ((Q : Matrix (Fin m) (Fin m) ℂ) * R.inv) * ψ₂ Z =
            (P : Matrix (Fin m) (Fin m) ℂ) * W * (R.inv * ψ₂ Z) := by
          simp only [Matrix.mul_assoc]
          congr 2
          rw [← Matrix.mul_assoc Q.inv (Q : Matrix (Fin m) (Fin m) ℂ), Q.inv_val, Matrix.one_mul]
        rw [hlhs, Matrix.mul_assoc, Matrix.trace_mul_comm] at hW
        rw [Matrix.trace_mul_comm (R.inv * ψ₂ Z * (P : Matrix (Fin m) (Fin m) ℂ)) W,
          Matrix.trace_mul_comm Z W]
        simpa only [Matrix.mul_assoc] using hW
      calc ψ₂ Z = (R : Matrix (Fin m) (Fin m) ℂ) * (R.inv * ψ₂ Z * P) * P.inv := by
            simp only [Matrix.mul_assoc, P.val_inv, Matrix.mul_one]
            rw [← Matrix.mul_assoc (R : Matrix (Fin m) (Fin m) ℂ), R.val_inv, Matrix.one_mul]
        _ = _ := by rw [h1]
    have hglT_inv (V : Matrix.GeneralLinearGroup (Fin m) ℂ) :
        (((glTranspose V)⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℂ) :
          Matrix (Fin m) (Fin m) ℂ) = V.invᵀ := by
      have hmul :
          ((glTranspose V : Matrix.GeneralLinearGroup (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *
            V.invᵀ = 1 := by
        rw [coe_glTranspose, ← Matrix.transpose_mul, V.inv_val, Matrix.transpose_one]
      calc (((glTranspose V)⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℂ) :
            Matrix (Fin m) (Fin m) ℂ)
          = (glTranspose V).inv * 1 := (Matrix.mul_one _).symm
        _ = (glTranspose V).inv *
              ((glTranspose V : Matrix (Fin m) (Fin m) ℂ) * V.invᵀ) := by rw [hmul]
        _ = ((glTranspose V).inv * (glTranspose V : Matrix (Fin m) (Fin m) ℂ)) * V.invᵀ := by
            rw [Matrix.mul_assoc]
        _ = V.invᵀ := by rw [(glTranspose V).inv_val, Matrix.one_mul]
    have hrecover (G : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ)
        (U V : Matrix.GeneralLinearGroup (Fin m) ℂ)
        (hG : ∀ X : Matrix (Fin m) (Fin m) ℂ,
          transposeActionLin G X = (U : Matrix (Fin m) (Fin m) ℂ) * X * V.inv) :
        G = (sandwichGL (glTranspose U) (glTranspose V) :
          Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) := by
      ext u v
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective u
      obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective v
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j)
        (hG (Matrix.single a b (1 : ℂ)))
      have hlhs : (transposeActionLin G (Matrix.single a b (1 : ℂ))) i j =
          G (e (a, b)) (e (i, j)) := by
        simp only [transposeActionLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
          Matrix.single, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
        · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
          · simp [e]
          · intro y _ hyb; simp [Ne.symm hyb]
        · intro x _ hxa; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hxa]
      have hrhs : ((U : Matrix (Fin m) (Fin m) ℂ) * Matrix.single a b (1 : ℂ) * V.inv) i j =
          (U : Matrix (Fin m) (Fin m) ℂ) i a * V.inv b j := by
        simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_mul]
        rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
        · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
          · simp
          · intro x _ hxa; simp [Ne.symm hxa]
        · intro y _ hyb; exact Finset.sum_eq_zero fun x _ ↦ by simp [Ne.symm hyb]
      rw [hlhs, hrhs] at h
      rw [h]
      simp [sandwichGL, sandwichMatrix, e, coe_glTranspose, hglT_inv]
    refine ⟨![glTranspose P, glTranspose Q, glTranspose R], ?_⟩
    funext a; apply Units.ext
    match a with
    | 0 => exact (hrecover _ P Q hψ₀_form).symm
    | 1 => exact (hrecover _ Q R hψ₁_form).symm
    | 2 => exact (hrecover _ R P hψ₂_form).symm
  · rintro ⟨h, rfl⟩
    exact sandwichHom_mem_stabilizerSubgroup m h

private def sandwichLie {m : ℕ} :
    (Fin 3 → Matrix (Fin m) (Fin m) ℂ) →ₗ[ℂ]
      (Fin 3 → Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) where
  toFun X := ![
    sandwichMatrix (X 0) 1 - sandwichMatrix 1 (X 1),
    sandwichMatrix (X 1) 1 - sandwichMatrix 1 (X 2),
    sandwichMatrix (X 2) 1 - sandwichMatrix 1 (X 0)]
  map_add' X Y := by
    funext a; ext u v
    match a with
    | 0 =>
      simp only [Matrix.cons_val_zero, Pi.add_apply, Matrix.add_apply, Matrix.sub_apply,
        sandwichMatrix, Matrix.of_apply]
      ring
    | 1 =>
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Matrix.add_apply,
        Matrix.sub_apply, sandwichMatrix, Matrix.of_apply]
      ring
    | 2 =>
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply,
        Matrix.add_apply, Matrix.sub_apply, sandwichMatrix, Matrix.of_apply]
      ring
  map_smul' c X := by
    funext a; ext u v
    match a with
    | 0 =>
      simp only [Matrix.cons_val_zero, Pi.smul_apply, Matrix.smul_apply, Matrix.sub_apply,
        sandwichMatrix, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
      ring
    | 1 =>
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, Matrix.smul_apply,
        Matrix.sub_apply, sandwichMatrix, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
      ring
    | 2 =>
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.smul_apply,
        Matrix.smul_apply, Matrix.sub_apply, sandwichMatrix, Matrix.of_apply, smul_eq_mul,
        RingHom.id_apply]
      ring

private lemma transposeActionLin_sandwichDiff {m : ℕ} (A B X : Matrix (Fin m) (Fin m) ℂ) :
    transposeActionLin (sandwichMatrix A 1 - sandwichMatrix 1 B) X = Aᵀ * X - X * Bᵀ := by
  ext i j
  simp only [transposeActionLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, sandwichMatrix,
    Equiv.symm_apply_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · exact Finset.sum_congr rfl fun a _ ↦ by simp
    · intro b _ hbj; exact Finset.sum_eq_zero fun a _ ↦ by simp [Ne.symm hbj]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact Finset.sum_congr rfl fun b _ ↦ by simp [mul_comm]
    · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [hai]

private lemma mem_stabLie_matMulTensor_iff_trace {m : ℕ}
    (D : Fin 3 → Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) :
    D ∈ stabLie (matMulTensor m) ↔
      ∀ X Y Z : Matrix (Fin m) (Fin m) ℂ,
        Matrix.trace (transposeActionLin (D 0) X * Y * Z +
          X * transposeActionLin (D 1) Y * Z +
          X * Y * transposeActionLin (D 2) Z) = 0 := by
  let e := matMulIndexEquiv m
  have hsum (X Y Z : Matrix (Fin m) (Fin m) ℂ) :
      Matrix.trace (transposeActionLin (D 0) X * Y * Z +
        X * transposeActionLin (D 1) Y * Z +
        X * Y * transposeActionLin (D 2) Z) =
      ∑ u : Fin (m ^ 2), ∑ v : Fin (m ^ 2), ∑ w : Fin (m ^ 2),
        tensorCoord (infinitesimalAction D (matMulTensor m)) u v w *
          X (e.symm u).1 (e.symm u).2 *
          Y (e.symm v).1 (e.symm v).2 *
          Z (e.symm w).1 (e.symm w).2 := by
    simp only [Matrix.trace_add, trace_triple_eq_sum_matMulTensor, tensorCoord_infinitesimalAction,
      add_mul, Finset.sum_add_distrib]
    have hlin (G : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ)
        (M : Matrix (Fin m) (Fin m) ℂ) (t : Fin (m ^ 2)) :
        (transposeActionLin G M) ((matMulIndexEquiv m).symm t).1 ((matMulIndexEquiv m).symm t).2 =
          ∑ s : Fin (m ^ 2),
            G s t * M ((matMulIndexEquiv m).symm s).1 ((matMulIndexEquiv m).symm s).2 := by
      simp only [transposeActionLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        Prod.mk.eta, Equiv.apply_symm_apply]
      rw [← (matMulIndexEquiv m).sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
    dsimp only [e]
    congr 1
    · congr 1
      · simp_rw [hlin (D 0) X]
        simp only [Finset.mul_sum, Finset.sum_mul]
        calc ∑ u : Fin (m ^ 2), ∑ v : Fin (m ^ 2), ∑ w : Fin (m ^ 2), ∑ p : Fin (m ^ 2),
              tensorCoord (matMulTensor m) u v w *
                (D 0 p u * X ((matMulIndexEquiv m).symm p).1 ((matMulIndexEquiv m).symm p).2) *
                Y ((matMulIndexEquiv m).symm v).1 ((matMulIndexEquiv m).symm v).2 *
                Z ((matMulIndexEquiv m).symm w).1 ((matMulIndexEquiv m).symm w).2
            = ∑ u : Fin (m ^ 2), ∑ p : Fin (m ^ 2), ∑ v : Fin (m ^ 2), ∑ w : Fin (m ^ 2),
                D 0 p u * tensorCoord (matMulTensor m) u v w *
                  X ((matMulIndexEquiv m).symm p).1 ((matMulIndexEquiv m).symm p).2 *
                  Y ((matMulIndexEquiv m).symm v).1 ((matMulIndexEquiv m).symm v).2 *
                  Z ((matMulIndexEquiv m).symm w).1 ((matMulIndexEquiv m).symm w).2 := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              have hswap : ∀ v : Fin (m ^ 2),
                  (∑ w : Fin (m ^ 2), ∑ p : Fin (m ^ 2),
                    tensorCoord (matMulTensor m) u v w *
                      (D 0 p u *
                        X ((matMulIndexEquiv m).symm p).1 ((matMulIndexEquiv m).symm p).2) *
                      Y ((matMulIndexEquiv m).symm v).1 ((matMulIndexEquiv m).symm v).2 *
                      Z ((matMulIndexEquiv m).symm w).1 ((matMulIndexEquiv m).symm w).2) =
                  ∑ p : Fin (m ^ 2), ∑ w : Fin (m ^ 2),
                    D 0 p u * tensorCoord (matMulTensor m) u v w *
                      X ((matMulIndexEquiv m).symm p).1 ((matMulIndexEquiv m).symm p).2 *
                      Y ((matMulIndexEquiv m).symm v).1 ((matMulIndexEquiv m).symm v).2 *
                      Z ((matMulIndexEquiv m).symm w).1 ((matMulIndexEquiv m).symm w).2 :=
                fun v ↦ by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
              simp_rw [hswap]
              rw [Finset.sum_comm]
          _ = ∑ p : Fin (m ^ 2), ∑ u : Fin (m ^ 2), ∑ v : Fin (m ^ 2), ∑ w : Fin (m ^ 2),
                D 0 p u * tensorCoord (matMulTensor m) u v w *
                  X ((matMulIndexEquiv m).symm p).1 ((matMulIndexEquiv m).symm p).2 *
                  Y ((matMulIndexEquiv m).symm v).1 ((matMulIndexEquiv m).symm v).2 *
                  Z ((matMulIndexEquiv m).symm w).1 ((matMulIndexEquiv m).symm w).2 := by
              rw [Finset.sum_comm]
          _ = _ := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.sum_comm]
      · simp_rw [hlin (D 1) Y]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        calc ∑ v : Fin (m ^ 2), ∑ w : Fin (m ^ 2), ∑ p : Fin (m ^ 2),
              tensorCoord (matMulTensor m) u v w *
                X ((matMulIndexEquiv m).symm u).1 ((matMulIndexEquiv m).symm u).2 *
                (D 1 p v * Y ((matMulIndexEquiv m).symm p).1 ((matMulIndexEquiv m).symm p).2) *
                Z ((matMulIndexEquiv m).symm w).1 ((matMulIndexEquiv m).symm w).2
            = ∑ v : Fin (m ^ 2), ∑ p : Fin (m ^ 2), ∑ w : Fin (m ^ 2),
                D 1 p v * tensorCoord (matMulTensor m) u v w *
                  X ((matMulIndexEquiv m).symm u).1 ((matMulIndexEquiv m).symm u).2 *
                  Y ((matMulIndexEquiv m).symm p).1 ((matMulIndexEquiv m).symm p).2 *
                  Z ((matMulIndexEquiv m).symm w).1 ((matMulIndexEquiv m).symm w).2 := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ∑ p : Fin (m ^ 2), ∑ v : Fin (m ^ 2), ∑ w : Fin (m ^ 2),
                D 1 p v * tensorCoord (matMulTensor m) u v w *
                  X ((matMulIndexEquiv m).symm u).1 ((matMulIndexEquiv m).symm u).2 *
                  Y ((matMulIndexEquiv m).symm p).1 ((matMulIndexEquiv m).symm p).2 *
                  Z ((matMulIndexEquiv m).symm w).1 ((matMulIndexEquiv m).symm w).2 := by
              rw [Finset.sum_comm]
          _ = _ := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.sum_comm]
    · simp_rw [hlin (D 2) Z]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  constructor
  · intro hD X Y Z
    rw [hsum, mem_stabLie_iff.mp hD]
    simp
  · intro h
    rw [mem_stabLie_iff]
    apply tensorCoord_ext; intro u v w
    obtain ⟨⟨i₁, j₁⟩, rfl⟩ := e.surjective u
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := e.surjective v
    obtain ⟨⟨i₃, j₃⟩, rfl⟩ := e.surjective w
    have h0 := h (Matrix.single i₁ j₁ 1) (Matrix.single i₂ j₂ 1) (Matrix.single i₃ j₃ 1)
    rw [hsum] at h0
    rw [Finset.sum_eq_single_of_mem (e (i₁, j₁)) (Finset.mem_univ _)] at h0
    · rw [Finset.sum_eq_single_of_mem (e (i₂, j₂)) (Finset.mem_univ _)] at h0
      · rw [Finset.sum_eq_single_of_mem (e (i₃, j₃)) (Finset.mem_univ _)] at h0
        · simpa [e, Matrix.single] using h0
        · intro w' _ hw'
          have hne : e.symm w' ≠ (i₃, j₃) := fun h' ↦ hw' (by rw [← h', Equiv.apply_symm_apply])
          simp only [Matrix.single, Matrix.of_apply]
          have : ¬ (i₃ = (e.symm w').1 ∧ j₃ = (e.symm w').2) :=
            fun h' ↦ hne (Prod.ext h'.1.symm h'.2.symm)
          simp [this]
      · intro v' _ hv'
        refine Finset.sum_eq_zero fun w' _ ↦ ?_
        have hne : e.symm v' ≠ (i₂, j₂) := fun h' ↦ hv' (by rw [← h', Equiv.apply_symm_apply])
        simp only [Matrix.single, Matrix.of_apply]
        have : ¬ (i₂ = (e.symm v').1 ∧ j₂ = (e.symm v').2) :=
          fun h' ↦ hne (Prod.ext h'.1.symm h'.2.symm)
        simp [this]
    · intro u' _ hu'
      refine Finset.sum_eq_zero fun v' _ ↦ Finset.sum_eq_zero fun w' _ ↦ ?_
      have hne : e.symm u' ≠ (i₁, j₁) := fun h' ↦ hu' (by rw [← h', Equiv.apply_symm_apply])
      simp only [Matrix.single, Matrix.of_apply]
      have : ¬ (i₁ = (e.symm u').1 ∧ j₁ = (e.symm u').2) :=
        fun h' ↦ hne (Prod.ext h'.1.symm h'.2.symm)
      simp [this]

private lemma exists_inner_derivation_matrix {m : ℕ} (hm : 0 < m)
    (δ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (hδ : ∀ X Y : Matrix (Fin m) (Fin m) ℂ, δ (X * Y) = δ X * Y + X * δ Y) :
    ∃ A : Matrix (Fin m) (Fin m) ℂ, ∀ X : Matrix (Fin m) (Fin m) ℂ, δ X = A * X - X * A := by
  let k₀ : Fin m := ⟨0, hm⟩
  let A : Matrix (Fin m) (Fin m) ℂ :=
    ∑ r : Fin m, δ (Matrix.single r k₀ 1) * Matrix.single k₀ r 1
  refine ⟨A, fun X ↦ ?_⟩
  have hbasis (i j : Fin m) : δ (Matrix.single i j 1) =
      A * Matrix.single i j 1 - Matrix.single i j 1 * A := by
    have h1 : A * Matrix.single i j 1 = δ (Matrix.single i k₀ 1) * Matrix.single k₀ j 1 := by
      simp only [A, Matrix.sum_mul, Matrix.mul_assoc]
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [Matrix.single_mul_single_same, mul_one]
      · intro r _ hri
        rw [Matrix.single_mul_single_of_ne (h := hri), Matrix.mul_zero]
    have h2 : Matrix.single i j 1 * A =
        δ (Matrix.single i k₀ 1) * Matrix.single k₀ j 1 - δ (Matrix.single i j 1) := by
      simp only [A, Matrix.mul_sum, ← Matrix.mul_assoc]
      have hterm (r : Fin m) :
          Matrix.single i j 1 * δ (Matrix.single r k₀ 1) * Matrix.single k₀ r 1 =
            δ (Matrix.single i j 1 * Matrix.single r k₀ 1) * Matrix.single k₀ r 1 -
              δ (Matrix.single i j 1) * (Matrix.single r k₀ 1 * Matrix.single k₀ r 1) := by
        have hleib := hδ (Matrix.single i j 1) (Matrix.single r k₀ 1)
        have : Matrix.single i j 1 * δ (Matrix.single r k₀ 1) =
            δ (Matrix.single i j 1 * Matrix.single r k₀ 1) -
              δ (Matrix.single i j 1) * Matrix.single r k₀ 1 := eq_sub_of_add_eq' hleib.symm
        rw [this, sub_mul, Matrix.mul_assoc]
      simp_rw [hterm, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · rw [Matrix.single_mul_single_same, mul_one]
        · intro r _ hrj
          rw [Matrix.single_mul_single_of_ne (h := Ne.symm hrj), map_zero, Matrix.zero_mul]
      · rw [← Matrix.mul_sum]
        have hsum1 : ∑ r : Fin m, Matrix.single r k₀ (1 : ℂ) * Matrix.single k₀ r 1 = 1 := by
          simp_rw [Matrix.single_mul_single_same, mul_one]
          ext a b
          simp only [Matrix.sum_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
          rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
          · simp
          · intro r _ hra; simp [hra]
        rw [hsum1, Matrix.mul_one]
    rw [h1, h2, sub_sub_cancel]
  have hX : X = ∑ i : Fin m, ∑ j : Fin m, X i j • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
      · simp
      · intro j _ hjb; simp [hjb]
    · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
  conv_lhs => rw [hX]
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul, hbasis, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_sub, Finset.sum_sub_distrib]

/-- The stabilizer Lie algebra of `matMulTensor m` (for `m > 0`) has dimension `3 * m ^ 2 - 1`. -/
theorem finrank_stabLie_matMulTensor (m : ℕ) (hm : 0 < m) :
    Module.finrank ℂ (stabLie (matMulTensor m)) = 3 * m ^ 2 - 1 := by
  have hrange : LinearMap.range (sandwichLie (m := m)) = stabLie (matMulTensor m) := by
    apply le_antisymm
    · rintro _ ⟨X, rfl⟩
      rw [mem_stabLie_matMulTensor_iff_trace]
      intro U V W
      simp only [sandwichLie, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        transposeActionLin_sandwichDiff, sub_mul, mul_sub, Matrix.mul_assoc,
        Matrix.trace_add, Matrix.trace_sub]
      have hcyc : Matrix.trace (U * (V * (W * (X 0)ᵀ))) =
          Matrix.trace ((X 0)ᵀ * (U * (V * W))) := by
        rw [← Matrix.mul_assoc V W (X 0)ᵀ, ← Matrix.mul_assoc U (V * W) (X 0)ᵀ,
          Matrix.trace_mul_comm]
      rw [hcyc]; ring
    · intro D hD
      rw [mem_stabLie_matMulTensor_iff_trace] at hD
      let δ₀ := transposeActionLin (D 0)
      let δ₁ := transposeActionLin (D 1)
      let δ₂ := transposeActionLin (D 2)
      obtain ⟨β, hβ⟩ := trace_adjoint_linear (-δ₂)
      have hmul (X Y : Matrix (Fin m) (Fin m) ℂ) : δ₀ X * Y + X * δ₁ Y = β (X * Y) := by
        apply trace_eq_of_trace_mul_eq; intro Z
        have h := hD X Y Z
        simp only [Matrix.trace_add] at h
        have h1 : Matrix.trace ((δ₀ X * Y + X * δ₁ Y) * Z) = -Matrix.trace (X * Y * δ₂ Z) := by
          rw [add_mul, Matrix.trace_add]
          linear_combination h
        rw [h1, hβ, LinearMap.neg_apply, Matrix.mul_neg, Matrix.trace_neg]
      let U : Matrix (Fin m) (Fin m) ℂ := δ₀ 1
      let V : Matrix (Fin m) (Fin m) ℂ := δ₁ 1
      let W : Matrix (Fin m) (Fin m) ℂ := U + V
      have hδ₁ (Y : Matrix (Fin m) (Fin m) ℂ) : δ₁ Y = β Y - U * Y :=
        eq_sub_of_add_eq' (by simpa [U] using hmul 1 Y)
      have hδ₀ (X : Matrix (Fin m) (Fin m) ℂ) : δ₀ X = β X - X * V :=
        eq_sub_of_add_eq (by simpa [V] using hmul X 1)
      let δ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
        { toFun := fun X ↦ β X - X * W
          map_add' := fun X Y ↦ by rw [map_add, add_mul]; abel
          map_smul' := fun c X ↦ by simp [smul_sub] }
      have hδ_leib (X Y : Matrix (Fin m) (Fin m) ℂ) : δ (X * Y) = δ X * Y + X * δ Y := by
        have hβXY : β (X * Y) = β X * Y - X * V * Y + X * β Y - X * U * Y := by
          rw [← hmul X Y, hδ₀ X, hδ₁ Y, sub_mul, mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
          abel
        simp only [δ, LinearMap.coe_mk, AddHom.coe_mk, hβXY, W, mul_add, add_mul, sub_mul,
          mul_sub, Matrix.mul_assoc]
        abel
      obtain ⟨A, hA⟩ := exists_inner_derivation_matrix hm δ hδ_leib
      let B : Matrix (Fin m) (Fin m) ℂ := A - U
      let C : Matrix (Fin m) (Fin m) ℂ := A - W
      have hβ_eq (X : Matrix (Fin m) (Fin m) ℂ) : β X = A * X - X * C := by
        have h := hA X
        simp only [δ, LinearMap.coe_mk, AddHom.coe_mk] at h
        have h1 : β X = A * X - X * A + X * W := eq_add_of_sub_eq h
        rw [h1, show C = A - W from rfl, mul_sub]; abel
      have hδ₀_eq (X : Matrix (Fin m) (Fin m) ℂ) : δ₀ X = A * X - X * B := by
        rw [hδ₀, hβ_eq, show C = A - (U + V) from rfl, show B = A - U from rfl,
          mul_sub, mul_add, mul_sub]; abel
      have hδ₁_eq (Y : Matrix (Fin m) (Fin m) ℂ) : δ₁ Y = B * Y - Y * C := by
        rw [hδ₁, hβ_eq, show B = A - U from rfl, sub_mul]; abel
      have hδ₂_eq (Z : Matrix (Fin m) (Fin m) ℂ) : δ₂ Z = C * Z - Z * A := by
        apply trace_eq_of_trace_mul_eq; intro T
        rw [Matrix.trace_mul_comm]
        have h := hβ T Z
        rw [LinearMap.neg_apply, Matrix.mul_neg, Matrix.trace_neg] at h
        have h1 : Matrix.trace (T * δ₂ Z) = -Matrix.trace (β T * Z) := by linear_combination h
        rw [h1, hβ_eq T, sub_mul, Matrix.trace_sub, sub_mul, Matrix.trace_sub]
        have ht1 : Matrix.trace (T * C * Z) = Matrix.trace (C * Z * T) := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
        have ht2 : Matrix.trace (A * T * Z) = Matrix.trace (Z * A * T) := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        rw [ht1, ht2]
        ring
      have hrec (G : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) (P Q : Matrix (Fin m) (Fin m) ℂ)
          (hG : ∀ X : Matrix (Fin m) (Fin m) ℂ, transposeActionLin G X = P * X - X * Q) :
          G = sandwichMatrix Pᵀ 1 - sandwichMatrix 1 Qᵀ := by
        let e := matMulIndexEquiv m
        ext u v
        obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective u
        obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective v
        have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j) (hG (Matrix.single a b 1))
        have hdiff := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M i j)
          (transposeActionLin_sandwichDiff Pᵀ Qᵀ (Matrix.single a b 1))
        rw [Matrix.transpose_transpose, Matrix.transpose_transpose] at hdiff
        rw [← hdiff] at h
        have heval (H : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) :
            (transposeActionLin H (Matrix.single a b 1)) i j = H (e (a, b)) (e (i, j)) := by
          simp only [transposeActionLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
            Matrix.single, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
          · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
            · simp [e]
            · intro y _ hyb; simp [Ne.symm hyb]
          · intro x _ hxa; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hxa]
        rwa [heval G, heval _] at h
      refine ⟨![Aᵀ, Bᵀ, Cᵀ], ?_⟩
      funext a
      match a with
      | 0 => exact (hrec (D 0) A B hδ₀_eq).symm
      | 1 => exact (hrec (D 1) B C hδ₁_eq).symm
      | 2 => exact (hrec (D 2) C A hδ₂_eq).symm
  have hker : Module.finrank ℂ (LinearMap.ker (sandwichLie (m := m))) = 1 := by
    let eKer : LinearMap.ker (sandwichLie (m := m)) ≃ₗ[ℂ] ℂ :=
      { toFun := fun X ↦ X.1 0 ⟨0, hm⟩ ⟨0, hm⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ ⟨fun _ ↦ c • (1 : Matrix (Fin m) (Fin m) ℂ), by
          rw [LinearMap.mem_ker]
          funext a; ext u v
          match a with
          | 0 =>
            simp only [sandwichLie, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
              Matrix.sub_apply, sandwichMatrix, Matrix.of_apply, Matrix.smul_apply,
              Matrix.one_apply, smul_eq_mul, Pi.zero_apply, Matrix.zero_apply]
            ring
          | 1 =>
            simp only [sandwichLie, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
              Matrix.cons_val_zero, Matrix.sub_apply, sandwichMatrix, Matrix.of_apply,
              Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.zero_apply, Matrix.zero_apply]
            ring
          | 2 =>
            simp only [sandwichLie, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons, Matrix.sub_apply, sandwichMatrix,
              Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.zero_apply,
              Matrix.zero_apply]
            ring⟩
        left_inv := fun ⟨X, hX⟩ ↦ by
          apply Subtype.ext
          rw [LinearMap.mem_ker] at hX
          have h01 (M : Matrix (Fin m) (Fin m) ℂ) : (X 0)ᵀ * M = M * (X 1)ᵀ := by
            have h := congrFun hX 0
            simp only [sandwichLie, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
              Pi.zero_apply] at h
            have h' := transposeActionLin_sandwichDiff (X 0) (X 1) M
            rw [h, show transposeActionLin (0 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) M = 0 by
              ext i j; simp [transposeActionLin]] at h'
            exact sub_eq_zero.mp h'.symm
          have h12 (M : Matrix (Fin m) (Fin m) ℂ) : (X 1)ᵀ * M = M * (X 2)ᵀ := by
            have h := congrFun hX 1
            simp only [sandwichLie, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
              Matrix.cons_val_zero, Pi.zero_apply] at h
            have h' := transposeActionLin_sandwichDiff (X 1) (X 2) M
            rw [h, show transposeActionLin (0 : Matrix (Fin (m ^ 2)) (Fin (m ^ 2)) ℂ) M = 0 by
              ext i j; simp [transposeActionLin]] at h'
            exact sub_eq_zero.mp h'.symm
          have heq01 : (X 0)ᵀ = (X 1)ᵀ := by simpa using h01 1
          have heq12 : (X 1)ᵀ = (X 2)ᵀ := by simpa using h12 1
          obtain ⟨c, hc⟩ := eq_scalar_of_commute_all hm (X 0)ᵀ fun M ↦ by rw [h01 M, heq01]
          have hcval : c = X 0 ⟨0, hm⟩ ⟨0, hm⟩ := by
            have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M ⟨0, hm⟩ ⟨0, hm⟩) hc
            simpa using h.symm
          have hX0 : X 0 = X 0 ⟨0, hm⟩ ⟨0, hm⟩ • (1 : Matrix (Fin m) (Fin m) ℂ) := by
            calc X 0 = (X 0)ᵀᵀ := (Matrix.transpose_transpose (X 0)).symm
              _ = (c • (1 : Matrix (Fin m) (Fin m) ℂ))ᵀ := by rw [hc]
              _ = X 0 ⟨0, hm⟩ ⟨0, hm⟩ • (1 : Matrix (Fin m) (Fin m) ℂ) := by
                rw [hcval, Matrix.transpose_smul, Matrix.transpose_one]
          have hX1 : X 1 = X 0 := by
            rw [← Matrix.transpose_transpose (X 1), ← heq01, Matrix.transpose_transpose]
          have hX2 : X 2 = X 1 := by
            rw [← Matrix.transpose_transpose (X 2), ← heq12, Matrix.transpose_transpose]
          funext a
          match a with
          | 0 => exact hX0.symm
          | 1 => exact (hX1.trans hX0).symm
          | 2 => exact (hX2.trans (hX1.trans hX0)).symm
        right_inv := fun c ↦ by simp }
    rw [eKer.finrank_eq, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker (sandwichLie (m := m))
  rw [hrange, hker, Module.finrank_pi_fintype] at hrn
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, ← sq] at hrn
  omega

end MatMulExample


end Papers.arxiv_2609_17280
