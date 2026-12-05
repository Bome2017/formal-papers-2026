module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Papers.arxiv_2609_40291.WordAlgebra

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Homogeneous Word Projections, Dynkin Operator, and Friedrichs' Criterion

This module formalizes the graded word-algebra projections, Dynkin's Lie-bracketing operator,
and the converse and equivalence directions of Friedrichs' criterion on `FreeAlgebra R A` from
Section 4.1 of `arXiv:2609.40291v1`:

- Homogeneous degree-`n` projection `wordHomog` and word degree operator `degOp`, together with
  multiplicative grading `wordHomog_mul_eq` and coproduct grading `shuffleCoprod_wordHomog`.
- Convolution algebra structure on linear maps `FreeAlgebra R A →ₗ[R] B` (`convHomUnit`,
  `convHomMul`, `convHomMul_counit_left`, `convHomMul_counit_right`, `convHomMul_assoc`).
- Dynkin's convolution identity `(δ ⋆ id)(P) = D(P)` (`convMul_dynkinBracket_id`) and its
  consequence `D(P) = δ(P)` on primitive elements (`degOp_of_isPrimitive`).
- Converse Friedrichs criterion: over a field of characteristic zero, every primitive element
  with zero constant term (`IsPrimitive P` and `ε(P) = 0`), and equivalently every element with
  `ε(P) = 0` orthogonal to all non-empty shuffle products `U ⧢ V`, lies in `lieSpan R A`
  (`mem_lieSpan_of_isPrimitive`, `mem_lieSpan_of_wordPairing_shuffle_eq_zero`,
  `lieSpan_iff_isPrimitive`).

## Main declarations

- `Papers.«arxiv-2609.40291».wordHomog`, `Papers.«arxiv-2609.40291».wordHomog_zero_eq_convUnit`,
  `Papers.«arxiv-2609.40291».wordHomog_mul_eq`, `Papers.«arxiv-2609.40291».shuffleCoprod_wordHomog`.
- `Papers.«arxiv-2609.40291».degOp`, `Papers.«arxiv-2609.40291».degOp_wordHomog`,
  `Papers.«arxiv-2609.40291».convMul_dynkinBracket_id`,
  `Papers.«arxiv-2609.40291».degOp_of_isPrimitive`.
- `Papers.«arxiv-2609.40291».isPrimitive_wordHomog`,
  `Papers.«arxiv-2609.40291».mem_lieSpan_of_isPrimitive`,
  `Papers.«arxiv-2609.40291».isPrimitive_of_wordPairing_shuffle_eq_zero`,
  `Papers.«arxiv-2609.40291».mem_lieSpan_of_wordPairing_shuffle_eq_zero`,
  `Papers.«arxiv-2609.40291».lieSpan_iff_isPrimitive`.

## Source correspondence

- `arXiv:2609.40291v1`, Section `World algebra and the adjoint Section` (`eq:InnerProdWords`,
  `eq:FriedrichsCrit`) and Appendix `sec:Dyson-Magnus-Eulerian`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open TensorProduct
open scoped TensorProduct BigOperators Papers.arxiv_2609_40291

/-! ### Homogeneous word projections and degree operator -/

section Grading

variable (R : Type*) [CommRing R] {A : Type*}

/-- Degree-`n` homogeneous projection on `FreeAlgebra R A`. -/
noncomputable def wordHomog (n : ℕ) : FreeAlgebra R A →ₗ[R] FreeAlgebra R A :=
  (Finsupp.lsum R fun w : FreeMonoid A ↦
    LinearMap.id.smulRight (if w.toList.length = n then wordBasis R w else 0)).comp
    (freeAlgebraFinsupp R (A := A)).toLinearMap

@[simp] lemma wordHomog_wordBasis (n : ℕ) (w : FreeMonoid A) :
    wordHomog R n (wordBasis R w) = if w.toList.length = n then wordBasis R w else 0 := by
  simp [wordHomog]

@[simp] lemma wordHomog_one (n : ℕ) :
    wordHomog R n (1 : FreeAlgebra R A) = if n = 0 then 1 else 0 := by
  rw [← wordBasis_one R, wordHomog_wordBasis]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn.symm, hn]

lemma eq_sum_wordHomog (P : FreeAlgebra R A) :
    P = ∑ n ∈ Finset.range (maxWordLen P + 1), wordHomog R n P := by
  conv_lhs => rw [eq_sum_wordBasis R P]
  conv_rhs =>
    arg 2; ext n
    rw [eq_sum_wordBasis R P, map_sum]
  simp_rw [map_smul, wordHomog_wordBasis, smul_ite, smul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Finset.sum_ite_eq_of_mem]
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (length_le_maxWordLen hw))

lemma wordHomog_zero_eq_convUnit (P : FreeAlgebra R A) :
    wordHomog R 0 P = convUnit R A P := by
  classical
  rw [eq_sum_wordBasis R P, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, map_smul, wordHomog_wordBasis, convUnit_apply, wordEpsilon_wordBasis,
    Algebra.algebraMap_eq_smul_one]
  by_cases h1 : w = 1
  · subst h1; simp
  · have hne : w.toList.length ≠ 0 :=
      fun h ↦ h1 (FreeMonoid.ext (List.length_eq_zero_iff.mp h))
    simp [h1, hne]

lemma wordHomog_mul_eq (n : ℕ) (X Y : FreeAlgebra R A) :
    wordHomog R n (X * Y) =
      ∑ p ∈ Finset.range (n + 1), wordHomog R p X * wordHomog R (n - p) Y := by
  rw [eq_sum_wordBasis R X, eq_sum_wordBasis R Y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    Finset.smul_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext u
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.smul_sum, ← Finset.smul_sum]
  congr 1
  rw [← wordBasis_mul R v u, wordHomog_wordBasis, FreeMonoid.toList_mul, List.length_append]
  congr 1
  by_cases huv : v.toList.length + u.toList.length = n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd huv h]
    symm
    have hmem : v.toList.length ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem (M := FreeAlgebra R A) v.toList.length hmem]
    · have hqu : u.toList.length = n - v.toList.length := by omega
      rw [wordHomog_wordBasis, wordHomog_wordBasis, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_left_iff.mpr fun h ↦ absurd hqu h, wordBasis_mul]
    · intro p _ hpv
      rw [wordHomog_wordBasis, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hpv, zero_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    rw [wordHomog_wordBasis, wordHomog_wordBasis]
    by_cases hpv : v.toList.length = p
    · have hqu : u.toList.length ≠ n - p := fun h ↦ huv (by omega)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqu, mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpv, zero_mul]

lemma shuffleCoprod_wordHomog (n : ℕ) (X : FreeAlgebra R A) :
    shuffleCoprod R A (wordHomog R n X) =
      ∑ p ∈ Finset.range (n + 1),
        (AlgebraTensorModule.map (wordHomog R p) (wordHomog R (n - p)))
          (shuffleCoprod R A X) := by
  rw [eq_sum_wordBasis R X, map_sum, map_sum]
  simp_rw [map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Finset.smul_sum]
  congr 1
  rw [wordHomog_wordBasis]
  rcases shuffleCoprod_wordBasis_length (R := R) w with ⟨L, hL, hlen⟩
  by_cases hw : w.toList.length = n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, hL]
    simp_rw [map_list_sum]
    clear hL
    induction L with
    | nil => simp
    | cons q qs ihL =>
      have hql := hlen q (by simp)
      rw [hw] at hql
      simp only [List.map_cons, List.sum_cons, AlgebraTensorModule.map_tmul,
        wordHomog_wordBasis, Finset.sum_add_distrib]
      rw [ihL (fun z hz ↦ hlen z (by simp [hz]))]
      congr 1
      symm
      have hmem : q.1.toList.length ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single_of_mem (M := FreeAlgebra R A ⊗[R] FreeAlgebra R A)
        q.1.toList.length hmem]
      · have hq2 : q.2.toList.length = n - q.1.toList.length := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_left_iff.mpr fun h ↦ absurd hq2 h]
      · intro p _ hp
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hp, TensorProduct.zero_tmul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, map_zero]
    symm
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    rw [hL, map_list_sum]
    refine List.sum_eq_zero fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
    have hql := hlen q hq
    simp only [AlgebraTensorModule.map_tmul, wordHomog_wordBasis]
    by_cases hp1 : q.1.toList.length = p
    · have hp2 : q.2.toList.length ≠ n - p := fun h ↦ hw (by omega)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp2, TensorProduct.tmul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp1, TensorProduct.zero_tmul]

end Grading

/-- Degree operator `D` multiplying each word of length `n` by `n`. -/
noncomputable def degOp (R A : Type*) [CommRing R] :
    FreeAlgebra R A →ₗ[R] FreeAlgebra R A :=
  (Finsupp.lsum R fun w : FreeMonoid A ↦
    LinearMap.id.smulRight ((w.toList.length : R) • wordBasis R w)).comp
    (freeAlgebraFinsupp R (A := A)).toLinearMap

@[simp] lemma degOp_wordBasis {R A : Type*} [CommRing R] (w : FreeMonoid A) :
    degOp R A (wordBasis R w) = (w.toList.length : R) • wordBasis R w := by
  simp [degOp]

lemma degOp_wordHomog {R A : Type*} [CommRing R] (n : ℕ) (P : FreeAlgebra R A) :
    degOp R A (wordHomog R n P) = (n : R) • wordHomog R n P := by
  rw [eq_sum_wordBasis R P, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_smul, wordHomog_wordBasis]
  by_cases hw : w.toList.length = n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, degOp_wordBasis, hw, smul_comm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, map_zero, smul_zero, smul_zero]

/-! ### General convolution product into an `R`-algebra -/

section ConvHom

/-- Convolution unit `u_B ∘ ε : FreeAlgebra R A →ₗ[R] B`. -/
noncomputable def convHomUnit (R A B : Type*) [CommRing R] [Ring B] [Algebra R B] :
    FreeAlgebra R A →ₗ[R] B :=
  (Algebra.linearMap R B).comp (wordEpsilon R A).toLinearMap

@[simp] lemma convHomUnit_apply (R A B : Type*) [CommRing R] [Ring B] [Algebra R B]
    (P : FreeAlgebra R A) :
    convHomUnit R A B P = algebraMap R B (wordEpsilon R A P) := by
  rfl

/-- Convolution product `(f ⋆ g)(P) = m_B((f ⊗ g)(Δ P))` on linear maps
`FreeAlgebra R A →ₗ[R] B`. -/
noncomputable def convHomMul {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (f g : FreeAlgebra R A →ₗ[R] B) : FreeAlgebra R A →ₗ[R] B :=
  (LinearMap.mul' R B).comp ((AlgebraTensorModule.map f g).comp (shuffleCoprod R A).toLinearMap)

lemma convHomMul_apply {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (f g : FreeAlgebra R A →ₗ[R] B) (P : FreeAlgebra R A) :
    convHomMul f g P =
      LinearMap.mul' R B (AlgebraTensorModule.map f g (shuffleCoprod R A P)) := by
  rfl

lemma shuffleCoprod_cocomm (R A : Type*) [CommRing R] (P : FreeAlgebra R A) :
    (Algebra.TensorProduct.comm R (FreeAlgebra R A) (FreeAlgebra R A)) (shuffleCoprod R A P) =
      shuffleCoprod R A P := by
  change ((Algebra.TensorProduct.comm R (FreeAlgebra R A) (FreeAlgebra R A)).toAlgHom.comp
    (shuffleCoprod R A)) P = shuffleCoprod R A P
  congr 1; refine FreeAlgebra.hom_ext (funext fun a ↦ ?_)
  simp [add_comm]

lemma shuffleCoprod_coassoc (R A : Type*) [CommRing R] (P : FreeAlgebra R A) :
    AlgebraTensorModule.assoc R R R (FreeAlgebra R A) (FreeAlgebra R A) (FreeAlgebra R A)
      ((AlgebraTensorModule.map (shuffleCoprod R A).toLinearMap
        (LinearMap.id : FreeAlgebra R A →ₗ[R] FreeAlgebra R A))
        (shuffleCoprod R A P)) =
    (AlgebraTensorModule.map (LinearMap.id : FreeAlgebra R A →ₗ[R] FreeAlgebra R A)
      (shuffleCoprod R A).toLinearMap)
      (shuffleCoprod R A P) := by
  have hL :
      ((Algebra.TensorProduct.assoc R R R (FreeAlgebra R A) (FreeAlgebra R A)
          (FreeAlgebra R A)).toAlgHom.comp
        ((Algebra.TensorProduct.map (shuffleCoprod R A)
          (AlgHom.id R (FreeAlgebra R A))).comp (shuffleCoprod R A))) =
      ((Algebra.TensorProduct.map (AlgHom.id R (FreeAlgebra R A))
        (shuffleCoprod R A)).comp (shuffleCoprod R A)) := by
    refine FreeAlgebra.hom_ext (funext fun a ↦ ?_)
    simp [Algebra.TensorProduct.one_def, TensorProduct.add_tmul, Algebra.TensorProduct.assoc_tmul,
      TensorProduct.tmul_add, add_assoc]
  exact AlgHom.congr_fun hL P

lemma convHomMul_counit_left {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (f : FreeAlgebra R A →ₗ[R] B) : convHomMul (convHomUnit R A B) f = f := by
  ext1 P
  have h1 :
      ((Algebra.TensorProduct.lid R (FreeAlgebra R A)).toAlgHom.comp
        ((Algebra.TensorProduct.map (wordEpsilon R A)
          (AlgHom.id R (FreeAlgebra R A))).comp (shuffleCoprod R A))) =
      AlgHom.id R (FreeAlgebra R A) := by
    refine FreeAlgebra.hom_ext (funext fun a ↦ ?_); simp
  have hP : (Algebra.TensorProduct.lid R (FreeAlgebra R A))
      ((AlgebraTensorModule.map (wordEpsilon R A).toLinearMap
        (LinearMap.id : FreeAlgebra R A →ₗ[R] FreeAlgebra R A))
        (shuffleCoprod R A P)) = P :=
    AlgHom.congr_fun h1 P
  have hgen : ∀ T : FreeAlgebra R A ⊗[R] FreeAlgebra R A,
      (LinearMap.mul' R B) ((AlgebraTensorModule.map (convHomUnit R A B) f) T) =
      f (Algebra.TensorProduct.lid R (FreeAlgebra R A)
        ((AlgebraTensorModule.map (wordEpsilon R A).toLinearMap
          (LinearMap.id : FreeAlgebra R A →ₗ[R] FreeAlgebra R A)) T)) := by
    intro T
    induction T using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [AlgebraTensorModule.map_tmul, convHomUnit_apply, LinearMap.mul'_apply,
        LinearMap.id_apply, Algebra.TensorProduct.lid_tmul, ← Algebra.smul_def, map_smul]
      rfl
    | add T₁ T₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
  rw [convHomMul_apply, hgen (shuffleCoprod R A P), hP]

lemma convHomMul_counit_right {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (f : FreeAlgebra R A →ₗ[R] B) : convHomMul f (convHomUnit R A B) = f := by
  ext1 P
  have h1 :
      ((Algebra.TensorProduct.rid R R (FreeAlgebra R A)).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id R (FreeAlgebra R A))
          (wordEpsilon R A)).comp (shuffleCoprod R A))) =
      AlgHom.id R (FreeAlgebra R A) := by
    refine FreeAlgebra.hom_ext (funext fun a ↦ ?_); simp
  have hP : (Algebra.TensorProduct.rid R R (FreeAlgebra R A))
      ((AlgebraTensorModule.map (LinearMap.id : FreeAlgebra R A →ₗ[R] FreeAlgebra R A)
        (wordEpsilon R A).toLinearMap)
        (shuffleCoprod R A P)) = P :=
    AlgHom.congr_fun h1 P
  have hgen : ∀ T : FreeAlgebra R A ⊗[R] FreeAlgebra R A,
      (LinearMap.mul' R B) ((AlgebraTensorModule.map f (convHomUnit R A B)) T) =
      f (Algebra.TensorProduct.rid R R (FreeAlgebra R A)
        ((AlgebraTensorModule.map (LinearMap.id : FreeAlgebra R A →ₗ[R] FreeAlgebra R A)
          (wordEpsilon R A).toLinearMap) T)) := by
    intro T
    induction T using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [AlgebraTensorModule.map_tmul, convHomUnit_apply, LinearMap.mul'_apply,
        LinearMap.id_apply, Algebra.TensorProduct.rid_tmul, map_smul]
      rw [← Algebra.commutes, ← Algebra.smul_def]
      rfl
    | add T₁ T₂ ih₁ ih₂ =>
      simp only [map_add, ih₁, ih₂]
  rw [convHomMul_apply, hgen (shuffleCoprod R A P), hP]

private lemma convHomMul_assoc_tensor {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (f g h : FreeAlgebra R A →ₗ[R] B) (U : FreeAlgebra R A ⊗[R] FreeAlgebra R A)
    (z : FreeAlgebra R A) :
    (LinearMap.mul' R B) ((AlgebraTensorModule.map (LinearMap.mul' R B)
      (LinearMap.id : B →ₗ[R] B))
      ((AlgebraTensorModule.map (AlgebraTensorModule.map f g) h) (U ⊗ₜ[R] z))) =
    (LinearMap.mul' R B) ((AlgebraTensorModule.map (LinearMap.id : B →ₗ[R] B)
      (LinearMap.mul' R B))
      ((AlgebraTensorModule.map f (AlgebraTensorModule.map g h))
        ((AlgebraTensorModule.assoc R R R (FreeAlgebra R A) (FreeAlgebra R A)
          (FreeAlgebra R A)) (U ⊗ₜ[R] z)))) := by
  induction U using TensorProduct.inductionOn with
  | tmul x y => simp [mul_assoc]
  | add U₁ U₂ ih₁ ih₂ => simp only [TensorProduct.add_tmul, map_add, ih₁, ih₂]

lemma convHomMul_assoc {R A B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (f g h : FreeAlgebra R A →ₗ[R] B) :
    convHomMul (convHomMul f g) h = convHomMul f (convHomMul g h) := by
  ext1 P
  simp only [convHomMul_apply]
  have hco := shuffleCoprod_coassoc R A P
  have h1 : ∀ W : FreeAlgebra R A ⊗[R] FreeAlgebra R A,
      (LinearMap.mul' R B) ((AlgebraTensorModule.map (convHomMul f g) h) W) =
      (LinearMap.mul' R B) ((AlgebraTensorModule.map (LinearMap.mul' R B)
        (LinearMap.id : B →ₗ[R] B))
        ((AlgebraTensorModule.map (AlgebraTensorModule.map f g) h)
          ((AlgebraTensorModule.map (shuffleCoprod R A).toLinearMap
            (LinearMap.id : FreeAlgebra R A →ₗ[R] FreeAlgebra R A)) W))) := by
    intro W
    induction W using TensorProduct.inductionOn with
    | tmul x y => simp [convHomMul_apply]
    | add W₁ W₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  have h2 : ∀ W : FreeAlgebra R A ⊗[R] FreeAlgebra R A,
      (LinearMap.mul' R B) ((AlgebraTensorModule.map f (convHomMul g h)) W) =
      (LinearMap.mul' R B) ((AlgebraTensorModule.map (LinearMap.id : B →ₗ[R] B)
        (LinearMap.mul' R B))
        ((AlgebraTensorModule.map f (AlgebraTensorModule.map g h))
          ((AlgebraTensorModule.map (LinearMap.id : FreeAlgebra R A →ₗ[R] FreeAlgebra R A)
            (shuffleCoprod R A).toLinearMap) W))) := by
    intro W
    induction W using TensorProduct.inductionOn with
    | tmul x y => simp [convHomMul_apply]
    | add W₁ W₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  rw [h1 (shuffleCoprod R A P), h2 (shuffleCoprod R A P), ← hco]
  induction ((AlgebraTensorModule.map (shuffleCoprod R A).toLinearMap
      (LinearMap.id : FreeAlgebra R A →ₗ[R] FreeAlgebra R A))
      (shuffleCoprod R A P)) using TensorProduct.inductionOn with
  | tmul U z => exact convHomMul_assoc_tensor f g h U z
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

end ConvHom

/-! ### Dynkin's convolution identity and converse Friedrichs criterion -/

section Friedrichs

private lemma dynkin_step_tensor {R A : Type*} [CommRing R] (x : A)
    (T : FreeAlgebra R A ⊗[R] FreeAlgebra R A) :
    LinearMap.mul' R (FreeAlgebra R A)
      (AlgebraTensorModule.map (dynkinBracket R A) LinearMap.id
        ((FreeAlgebra.ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R x) * T)) =
    FreeAlgebra.ι R x * LinearMap.mul' R (FreeAlgebra R A)
      (AlgebraTensorModule.map (dynkinBracket R A) LinearMap.id T) +
    FreeAlgebra.ι R x * LinearMap.mul' R (FreeAlgebra R A)
      (AlgebraTensorModule.map (convUnit R A) LinearMap.id T) := by
  classical
  induction T using TensorProduct.inductionOn with
  | tmul T₁ T₂ =>
    simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
      AlgebraTensorModule.map_tmul, LinearMap.mul'_apply]
    rw [eq_sum_wordBasis R T₁]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← smul_add, ← smul_add]
    congr 1
    have hxu : FreeAlgebra.ι R x * wordBasis R u = wordBasis R (FreeMonoid.of x * u) := by
      rw [← wordBasis_of R x, ← wordBasis_mul]
    rw [hxu, dynkinBracket_wordBasis, dynkinBracket_wordBasis, FreeMonoid.toList_mul,
      FreeMonoid.toList_of, List.singleton_append, convUnit_apply, wordEpsilon_wordBasis,
      Algebra.algebraMap_eq_smul_one]
    rcases hu : u.toList with _ | ⟨b, u'⟩
    · have hu1 : u = 1 := FreeMonoid.ext hu
      subst hu1
      simp
    · have hu1 : u ≠ 1 := fun h ↦ by subst h; simp at hu
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu1, zero_smul, zero_mul, mul_zero, add_zero,
        dynkinList_cons_cons]
      simp only [LinearMap.id_apply, sub_mul, mul_assoc, sub_add_cancel]
  | add T₁ T₂ ih₁ ih₂ =>
    simp only [mul_add, map_add] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
    abel

private lemma convMul_dynkinBracket_id_step {R A : Type*} [CommRing R]
    (x : A) (Q : FreeAlgebra R A) :
    convMul (dynkinBracket R A) LinearMap.id (FreeAlgebra.ι R x * Q) =
      FreeAlgebra.ι R x * convMul (dynkinBracket R A) LinearMap.id Q +
        FreeAlgebra.ι R x * Q := by
  have hunit_eq : convUnit R A = convHomUnit R A (FreeAlgebra R A) := by
    ext1 X; simp
  have hunit : convMul (convUnit R A) LinearMap.id Q = Q := by
    rw [convMul_apply, hunit_eq, ← convHomMul_apply, convHomMul_counit_left, LinearMap.id_apply]
  rw [convMul_apply, map_mul, shuffleCoprod_ι, dynkin_step_tensor]
  have h2 : FreeAlgebra.ι R x * LinearMap.mul' R (FreeAlgebra R A)
      (AlgebraTensorModule.map (convUnit R A) LinearMap.id (shuffleCoprod R A Q)) =
      FreeAlgebra.ι R x * Q := by
    rw [← convMul_apply, hunit]
  rw [h2, ← convMul_apply]

/-- Dynkin's identity `(δ ⋆ id)(P) = D(P)` relating convolution with Dynkin's Lie bracketing map
to the degree operator on `FreeAlgebra R A`. -/
theorem convMul_dynkinBracket_id (R A : Type*) [CommRing R] (P : FreeAlgebra R A) :
    convMul (dynkinBracket R A) LinearMap.id P = degOp R A P := by
  have hone : convMul (dynkinBracket R A) LinearMap.id (1 : FreeAlgebra R A) = 0 := by
    rw [convMul_apply, map_one, Algebra.TensorProduct.one_def, AlgebraTensorModule.map_tmul,
      LinearMap.mul'_apply, LinearMap.id_apply, mul_one, ← wordBasis_one R, dynkinBracket_wordBasis]
    simp
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hone, smul_zero, ← wordBasis_one R,
      degOp_wordBasis]
    simp
  | grade1 a =>
    rw [← mul_one (FreeAlgebra.ι R a), convMul_dynkinBracket_id_step a 1, hone, mul_zero, zero_add,
      mul_one, ← wordBasis_of R a, degOp_wordBasis]
    simp
  | mul P Q _ hQ =>
    have hmul : ∀ (w : FreeMonoid A) (Y : FreeAlgebra R A),
        convMul (dynkinBracket R A) LinearMap.id (wordBasis R w * Y) =
          degOp R A (wordBasis R w * Y) - wordBasis R w * degOp R A Y +
            wordBasis R w * convMul (dynkinBracket R A) LinearMap.id Y := by
      intro w Y
      have hw : w = FreeMonoid.ofList w.toList := (FreeMonoid.ofList_toList w).symm
      rw [hw]
      induction w.toList with
      | nil =>
        have h1 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
        rw [h1, wordBasis_one, one_mul, one_mul, one_mul, sub_self, zero_add]
      | cons x xs ih =>
        have hcons : FreeMonoid.ofList (x :: xs) = FreeMonoid.of x * FreeMonoid.ofList xs := rfl
        rw [hcons, wordBasis_mul, wordBasis_of, mul_assoc, convMul_dynkinBracket_id_step x, ih]
        have hdeg : ∀ Z : FreeAlgebra R A,
            degOp R A (FreeAlgebra.ι R x * Z) = FreeAlgebra.ι R x * Z +
              FreeAlgebra.ι R x * degOp R A Z := by
          intro Z
          rw [eq_sum_wordBasis R Z, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [mul_smul_comm, map_smul, map_smul, ← wordBasis_of R x, ← wordBasis_mul R _ v,
            degOp_wordBasis, degOp_wordBasis, FreeMonoid.toList_mul, FreeMonoid.toList_of,
            List.singleton_append, List.length_cons, Nat.cast_add, Nat.cast_one, add_smul,
            one_smul, smul_add, mul_smul_comm, mul_smul_comm, ← wordBasis_mul, add_comm]
        rw [hdeg (wordBasis R (FreeMonoid.ofList xs) * Y)]
        simp only [mul_add, mul_sub, mul_assoc]
        abel
    rw [eq_sum_wordBasis R P]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hmul w Q, hQ, sub_add_cancel]
  | add P Q hP hQ => simp [map_add, hP, hQ]

lemma degOp_of_isPrimitive {R A : Type*} [CommRing R] {P : FreeAlgebra R A}
    (hP : IsPrimitive P) : degOp R A P = dynkinBracket R A P := by
  rw [← convMul_dynkinBracket_id R A P, convMul_apply, (isPrimitive_iff P).mp hP]
  simp only [map_add, AlgebraTensorModule.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply]
  have h1 : dynkinBracket R A (1 : FreeAlgebra R A) = 0 := by
    rw [← wordBasis_one R, dynkinBracket_wordBasis]
    simp
  rw [h1, mul_one, zero_mul, add_zero]

lemma isPrimitive_wordHomog {R A : Type*} [CommRing R] {P : FreeAlgebra R A}
    (hP : IsPrimitive P) {n : ℕ} (_hn : 1 ≤ n) : IsPrimitive (wordHomog R n P) := by
  rw [isPrimitive_iff, shuffleCoprod_wordHomog, (isPrimitive_iff P).mp hP]
  simp_rw [map_add, AlgebraTensorModule.map_tmul, wordHomog_one]
  rw [Finset.sum_add_distrib]
  have hmem0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  have hmemn : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hL : (∑ x ∈ Finset.range (n + 1),
      wordHomog R x P ⊗ₜ[R] (if n - x = 0 then (1 : FreeAlgebra R A) else 0)) =
      wordHomog R n P ⊗ₜ[R] 1 := by
    rw [Finset.sum_eq_single n _ (fun h ↦ absurd hmemn h)]
    · simp
    · intro x hx hxn
      rw [Finset.mem_range] at hx
      have hne : n - x ≠ 0 := by omega
      simp [hne]
  have hR : (∑ x ∈ Finset.range (n + 1),
      (if x = 0 then (1 : FreeAlgebra R A) else 0) ⊗ₜ[R] wordHomog R (n - x) P) =
      1 ⊗ₜ[R] wordHomog R n P := by
    rw [Finset.sum_eq_single 0 _ (fun h ↦ absurd hmem0 h)]
    · simp
    · intro x _ hx0; simp [hx0]
  rw [hL, hR]

/-- Converse Friedrichs criterion (primitive form): over a field of characteristic zero, every
primitive element `P` with `ε(P) = 0` is a Lie polynomial in `lieSpan R A`. -/
theorem mem_lieSpan_of_isPrimitive {R A : Type*} [Field R] [CharZero R]
    {P : FreeAlgebra R A} (hP : IsPrimitive P) (heps : wordEpsilon R A P = 0) :
    P ∈ lieSpan R A := by
  rw [eq_sum_wordHomog R P]
  refine (lieSpan R A).sum_mem fun n _ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [wordHomog_zero_eq_convUnit, convUnit_apply, heps, map_zero]
    exact (lieSpan R A).zero_mem
  · have hdeg := degOp_of_isPrimitive (isPrimitive_wordHomog hP hn)
    rw [degOp_wordHomog] at hdeg
    have hn_ne : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have heq : wordHomog R n P = (n : R)⁻¹ • dynkinBracket R A (wordHomog R n P) := by
      rw [← hdeg, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
    rw [heq]
    exact (lieSpan R A).smul_mem _ (dynkinBracket_mem_lieSpan _)

private lemma tensorWordPairing_nondegenerate {R A : Type*} [CommRing R]
    {T : FreeAlgebra R A ⊗[R] FreeAlgebra R A}
    (h : ∀ X Y : FreeAlgebra R A, tensorWordPairing T (X ⊗ₜ[R] Y) = 0) : T = 0 := by
  classical
  have hexp : ∀ U : FreeAlgebra R A ⊗[R] FreeAlgebra R A,
      ∃ (S : Finset (FreeMonoid A × FreeMonoid A)) (c : FreeMonoid A × FreeMonoid A → R),
        U = ∑ p ∈ S, c p • (wordBasis R p.1 ⊗ₜ[R] wordBasis R p.2) := by
    intro U
    induction U using TensorProduct.inductionOn with
    | tmul P Q =>
      refine ⟨(freeAlgebraFinsupp R P).support ×ˢ (freeAlgebraFinsupp R Q).support,
        fun p ↦ wordCoeff R p.1 P * wordCoeff R p.2 Q, ?_⟩
      conv_lhs => rw [eq_sum_wordBasis R P, eq_sum_wordBasis R Q]
      rw [TensorProduct.sum_tmul]
      simp_rw [TensorProduct.tmul_sum, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_smul, mul_comm]
    | add T₁ T₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨S₁, c₁, hT₁⟩
      rcases ih₂ with ⟨S₂, c₂, hT₂⟩
      refine ⟨S₁ ∪ S₂, fun p ↦ (if p ∈ S₁ then c₁ p else 0) + (if p ∈ S₂ then c₂ p else 0), ?_⟩
      rw [hT₁, hT₂]
      simp_rw [add_smul, Finset.sum_add_distrib]
      congr 1
      · simp_rw [ite_smul, zero_smul]
        symm; rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_ (fun _ _ ↦ rfl)
        · intro p hp; rw [Finset.mem_filter] at hp; exact hp.2
        · intro p hp; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_union_left S₂ hp, hp⟩, rfl⟩
      · simp_rw [ite_smul, zero_smul]
        symm; rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_ (fun _ _ ↦ rfl)
        · intro p hp; rw [Finset.mem_filter] at hp; exact hp.2
        · intro p hp; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_union_right S₁ hp, hp⟩, rfl⟩
  rcases hexp T with ⟨S, c, rfl⟩
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have h0 := h (wordBasis R p.1) (wordBasis R p.2)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    tensorWordPairing_tmul, wordPairing_wordBasis_left, wordCoeff_wordBasis, smul_eq_mul] at h0
  have hsum : (∑ x ∈ S, c x * ((if p.1 = x.1 then (1 : R) else 0) *
      if p.2 = x.2 then 1 else 0)) =
      c p * ((if p.1 = p.1 then (1 : R) else 0) * if p.2 = p.2 then 1 else 0) := by
    refine Finset.sum_eq_single_of_mem p hp fun q _ hqp ↦ ?_
    by_cases h1 : q.1 = p.1
    · have h2 : q.2 ≠ p.2 := fun h2 ↦ hqp (Prod.ext h1 h2)
      simp [Ne.symm h2]
    · simp [Ne.symm h1]
  simp only [↓reduceIte, mul_one] at hsum
  rw [hsum] at h0
  rw [h0, zero_smul]

/-- Converse Friedrichs criterion (orthogonality form): if `P` has `ε(P) = 0` and is orthogonal to
all shuffle products `U ⧢ V` of non-empty words (`ε(U) = ε(V) = 0`), then `P` is primitive. -/
theorem isPrimitive_of_wordPairing_shuffle_eq_zero {R A : Type*} [CommRing R]
    {P : FreeAlgebra R A} (heps : wordEpsilon R A P = 0)
    (h : ∀ U V : FreeAlgebra R A, wordEpsilon R A U = 0 → wordEpsilon R A V = 0 →
      wordPairing P (shuffleProduct U V) = 0) : IsPrimitive P := by
  classical
  rw [isPrimitive_iff, ← sub_eq_zero]
  refine tensorWordPairing_nondegenerate fun X Y ↦ ?_
  rw [eq_sum_wordBasis R X, eq_sum_wordBasis R Y, TensorProduct.sum_tmul]
  simp_rw [TensorProduct.tmul_sum, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    map_sum, map_smul]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  refine smul_eq_zero_of_right _ (smul_eq_zero_of_right _ ?_)
  rw [map_sub, LinearMap.sub_apply, ← wordPairing_shuffleProduct_eq, map_add, LinearMap.add_apply,
    tensorWordPairing_tmul, tensorWordPairing_tmul]
  rcases eq_or_ne u 1 with rfl | hu <;> rcases eq_or_ne v 1 with rfl | hv
  · simp only [wordBasis_one, shuffleProduct_one_left]
    rw [wordPairing_symm P 1, ← wordEpsilon_eq_wordPairing_one, heps]
    simp
  · simp only [wordBasis_one, shuffleProduct_one_left]
    rw [wordPairing_symm P 1]
    simp_rw [← wordEpsilon_eq_wordPairing_one]
    simp [heps]
  · simp only [wordBasis_one, shuffleProduct_one_right]
    rw [wordPairing_symm P 1]
    simp_rw [← wordEpsilon_eq_wordPairing_one]
    simp [heps]
  · have hu0 : wordEpsilon R A (wordBasis R u) = 0 := by simp [hu]
    have hv0 : wordEpsilon R A (wordBasis R v) = 0 := by simp [hv]
    rw [← wordEpsilon_eq_wordPairing_one, ← wordEpsilon_eq_wordPairing_one, hu0, hv0,
      mul_zero, zero_mul, add_zero, sub_zero, h _ _ hu0 hv0]

/-- Converse Friedrichs criterion: over a field of characteristic zero, any element `P` with
`ε(P) = 0` orthogonal to all shuffle products `U ⧢ V` (`ε(U) = ε(V) = 0`) lies in `lieSpan R A`. -/
theorem mem_lieSpan_of_wordPairing_shuffle_eq_zero {R A : Type*} [Field R] [CharZero R]
    {P : FreeAlgebra R A} (heps : wordEpsilon R A P = 0)
    (h : ∀ U V : FreeAlgebra R A, wordEpsilon R A U = 0 → wordEpsilon R A V = 0 →
      wordPairing P (shuffleProduct U V) = 0) : P ∈ lieSpan R A :=
  mem_lieSpan_of_isPrimitive (isPrimitive_of_wordPairing_shuffle_eq_zero heps h) heps

/-- Friedrichs' criterion (full characterization): over a field of characteristic zero, `P` is a Lie
polynomial iff `P` is primitive and has zero constant term `ε(P) = 0`. -/
theorem lieSpan_iff_isPrimitive {R A : Type*} [Field R] [CharZero R] (P : FreeAlgebra R A) :
    P ∈ lieSpan R A ↔ IsPrimitive P ∧ wordEpsilon R A P = 0 := by
  classical
  constructor
  · intro hP
    refine ⟨isPrimitive_of_mem_lieSpan hP, ?_⟩
    rw [lieSpan_def] at hP
    induction hP using LieSubalgebra.lieSpan_induction with
    | mem x hx => rcases hx with ⟨a, rfl⟩; exact wordEpsilon_ι R A a
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
    | lie x y _ _ hx hy => simp [Ring.lie_def, hx, hy]
  · rintro ⟨hprim, heps⟩; exact mem_lieSpan_of_isPrimitive hprim heps

end Friedrichs

end Papers.arxiv_2609_40291
