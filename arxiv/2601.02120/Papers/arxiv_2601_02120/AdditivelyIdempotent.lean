module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pubali Sengupta, Amartya Goswami, Pronay
   Biswas, Sujit Kumar Sardar, "On the Subtractive Ideal Structure of Commutative Semirings",
   arXiv:2601.02120 (v2), https://arxiv.org/abs/2601.02120. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02120.UniqueFactorization
public import Papers.arxiv_2601_02120.IdempotentCongruences
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.Data.List.TFAE

/-!
# Order-Theoretic Ideal Characterizations in Additively Idempotent Semirings

This module formalizes the order-theoretic ideal structure results from Section 6.1 (`Additively
idempotent semirings`, `paper.tex:927-991`) of Sengupta, Goswami, Biswas, and Sardar, *On the
Subtractive Ideal Structure of Commutative Semirings* (`arXiv:2601.02120` (v2)), over standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2601_02120.IsKCancellationIdeal`: `k`-cancellation ideals (Def. 6.13).
* `Papers.arxiv_2601_02120.isSubtractive_colon_of_isSubtractive`,
  `Papers.arxiv_2601_02120.le_of_mul_le_of_colon_eq`,
  `Papers.arxiv_2601_02120.isKCancellationIdeal_of_mul_le_imp`,
  `Papers.arxiv_2601_02120.isKCancellationIdeal_tfae_of_mul_isSubtractive`,
  `Papers.arxiv_2601_02120.isKCancellationIdeal_top`: unconditional colon-ideal and
  inclusion implications, repaired `k`-cancellation equivalence, and non-vacuity witness
  (Prop. 6.14).
* `Papers.arxiv_2601_02120.exists_idemCommSemiring_mul_not_isSubtractive`,
  `Papers.arxiv_2601_02120.exists_idemCommSemiring_isKCancellationIdeal_colon_ne`: 5-element
  additively idempotent commutative semiring refuting product subtractivity (`paper.tex:931`) and
  unrestricted Proposition 6.14 `(1) → (2)`.
* `Papers.arxiv_2601_02120.isKPrime_iff_of_mul_le_mem`,
  `Papers.arxiv_2601_02120.isKPrime_iff_forall_mul_le_mem_of_ne_top`: order-theoretic
  characterization of `k`-prime ideals (Theorem 6.15).
* `Papers.arxiv_2601_02120.isKSemiprime_iff_forall_sq_le_mem`: order-theoretic characterization
  of `k`-semiprime ideals (Theorem 6.16).
* `Papers.arxiv_2601_02120.exists_idemCommSemiring_ufsd_isKStronglyIrreducible_lcm_le_mem`,
  `Papers.arxiv_2601_02120.isKStronglyIrreducible_iff_forall_lcm_le_mem`,
  `Papers.arxiv_2601_02120.isKStronglyIrreducible_iff_forall_lcm_le_mem_ufm`,
  `Papers.arxiv_2601_02120.isKStronglyIrreducible_iff_forall_lcm_le_mem_ufm_of_isLeftSubtractive`:
  sharpness witness for the subtractivity (`Semiring.IsLeftSubtractive S`) hypothesis and
  order–`lcm` equivalences for `k`-strongly irreducible ideals (Theorem 6.17).

## Source correspondence

* `paper.tex:931, 935-962` (Definition 6.13 & Proposition 6.14): `IsKCancellationIdeal`,
  `isSubtractive_colon_of_isSubtractive`, `le_of_mul_le_of_colon_eq`,
  `isKCancellationIdeal_of_mul_le_imp`, `exists_idemCommSemiring_mul_not_isSubtractive`,
  `exists_idemCommSemiring_isKCancellationIdeal_colon_ne`,
  `isKCancellationIdeal_tfae_of_mul_isSubtractive`,
  `isKCancellationIdeal_tfae_of_mul_isSubtractive_idem`, `isKCancellationIdeal_top`.
* `paper.tex:964-966` (Theorem 6.15):
  `isKPrime_iff_of_mul_le_mem`, `isKPrime_iff_forall_mul_le_mem_of_ne_top`.
* `paper.tex:974-976` (Theorem 6.16):
  `isKSemiprime_iff_forall_sq_le_mem`.
* `paper.tex:984-986` (Theorem 6.17):
  `exists_idemCommSemiring_ufsd_isKStronglyIrreducible_lcm_le_mem`,
  `isKStronglyIrreducible_iff_forall_lcm_le_mem`,
  `isKStronglyIrreducible_iff_forall_lcm_le_mem_ufm`,
  `isKStronglyIrreducible_iff_forall_lcm_le_mem_ufm_of_isLeftSubtractive`.

## Formalization notes

* `paper.tex:931` and the proof of Proposition 6.14 (`paper.tex:955`) invoke
  `\cite[Lemma 3.27]{JunRayTolliver22}` to claim that the product `I * J` of two `k`-ideals in an
  additively idempotent semiring is again a `k`-ideal. In the 5-element additively idempotent
  commutative semiring `CancelCex5`, `I = {0, 3, 4}` is a nonzero `k`-cancellation ideal whose
  square `I * I = {0, 4}` is not subtractive (`3 ≤ 4` while `3 ∉ I * I`), and
  `(I * I).colon (I : Set _) ≠ I`.
-/

public section

namespace Papers.arxiv_2601_02120

open scoped Papers.arxiv_2601_02120

/-! ### Section 6.1.1: `k`-Cancellation Ideals (Definition 6.13 & Proposition 6.14) -/

section KCancellationIdeals

variable {S : Type*} [CommSemiring S]

/-- Definition 6.13 (`paper.tex:935-937`): a nonzero subtractive ideal `I` of a commutative
semiring `S` is a *`k`-cancellation ideal* if `I * J = I * K` implies `J = K` for all
subtractive ideals `J, K` of `S`. -/
def IsKCancellationIdeal (I : Ideal S) : Prop :=
  I ≠ ⊥ ∧ I.IsSubtractive ∧
    ∀ ⦃J K : Ideal S⦄, J.IsSubtractive → K.IsSubtractive → I * J = I * K → J = K

theorem isKCancellationIdeal_def (I : Ideal S) :
    IsKCancellationIdeal I = (I ≠ ⊥ ∧ I.IsSubtractive ∧
      ∀ ⦃J K : Ideal S⦄, J.IsSubtractive → K.IsSubtractive → I * J = I * K → J = K) :=
  (rfl)

@[simp, grind =]
theorem isKCancellationIdeal_iff {I : Ideal S} :
    IsKCancellationIdeal I ↔ I ≠ ⊥ ∧ I.IsSubtractive ∧
      ∀ ⦃J K : Ideal S⦄, J.IsSubtractive → K.IsSubtractive → I * J = I * K → J = K :=
  Iff.rfl

/-- Unconditional helper for Proposition 6.14 (`paper.tex:955`, `\cite[Proposition 2.4]
{GoswamiDube24}`): if `A` is a subtractive ideal of `S`, then `A.colon (I : Set S)` is also
subtractive for every ideal `I` of `S`. -/
theorem isSubtractive_colon_of_isSubtractive {A : Ideal S} (hA : A.IsSubtractive) (I : Ideal S) :
    (A.colon (I : Set S)).IsSubtractive where
  mem_of_add_mem {x y} hxy hy := by
    rw [Submodule.mem_colon] at hxy hy ⊢
    intro i hi
    have h1 := hxy i hi
    have h2 := hy i hi
    simp only [smul_eq_mul, add_mul] at h1 h2 ⊢
    exact hA.mem_of_add_mem h1 h2

/-- Unconditional colon-product identity (`paper.tex:955`): `I * ((I * J).colon (I : Set S)) =
I * J` for all ideals `I, J` of a commutative semiring `S`. -/
theorem mul_colon_mul_eq (I J : Ideal S) :
    I * ((I * J).colon (I : Set S)) = I * J := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.mul_le]
    intro i hi x hx
    rw [Submodule.mem_colon] at hx
    simpa only [smul_eq_mul, mul_comm x i] using hx i hi
  · refine Ideal.mul_mono_right fun j hj ↦ ?_
    rw [Submodule.mem_colon]
    intro i hi
    rw [smul_eq_mul, mul_comm j i]
    exact Submodule.mul_mem_mul hi hj

/-- Unconditional `(2) → (3)` of Proposition 6.14 (`paper.tex:957-958`): if
`(I * J).colon (I : Set S) = J` for every subtractive ideal `J`, then `I * J ≤ I * K` implies
`J ≤ K` for all subtractive ideals `J, K`. -/
theorem le_of_mul_le_of_colon_eq {I : Ideal S}
    (hcol : ∀ J : Ideal S, J.IsSubtractive → (I * J).colon (I : Set S) = J)
    ⦃J K : Ideal S⦄ (hJ : J.IsSubtractive) (hK : K.IsSubtractive) (hJK : I * J ≤ I * K) :
    J ≤ K := by
  rw [← hcol J hJ, ← hcol K hK]
  exact Submodule.colon_mono hJK Set.Subset.rfl

/-- Unconditional `(3) → (1)` of Proposition 6.14 (`paper.tex:960-961`): if `I ≠ ⊥` is
subtractive and `I * J ≤ I * K` implies `J ≤ K` for all subtractive ideals `J, K`, then `I` is
a `k`-cancellation ideal. -/
theorem isKCancellationIdeal_of_mul_le_imp {I : Ideal S} [I.IsSubtractive] (hI0 : I ≠ ⊥)
    (hle : ∀ ⦃J K : Ideal S⦄, J.IsSubtractive → K.IsSubtractive → I * J ≤ I * K → J ≤ K) :
    IsKCancellationIdeal I :=
  isKCancellationIdeal_iff.mpr ⟨hI0, inferInstance, fun _ _ hJ hK hEq ↦
    le_antisymm (hle hJ hK hEq.le) (hle hK hJ hEq.symm.le)⟩

/-- Repaired Proposition 6.14 (`paper.tex:939-962`) for any commutative semiring: assuming `I ≠ ⊥`
is subtractive and `I * J` is subtractive for every subtractive ideal `J`, the three
`k`-cancellation characterizations are equivalent. -/
theorem isKCancellationIdeal_tfae_of_mul_isSubtractive {I : Ideal S} [I.IsSubtractive]
    (hI0 : I ≠ ⊥) (hmul : ∀ J : Ideal S, J.IsSubtractive → (I * J).IsSubtractive) :
    List.TFAE
      [IsKCancellationIdeal I,
       ∀ J : Ideal S, J.IsSubtractive → (I * J).colon (I : Set S) = J,
       ∀ J K : Ideal S, J.IsSubtractive → K.IsSubtractive → I * J ≤ I * K → J ≤ K] := by
  have h12 : IsKCancellationIdeal I →
      ∀ J : Ideal S, J.IsSubtractive → (I * J).colon (I : Set S) = J := by
    intro hI J hJ
    have hsubCol : ((I * J).colon (I : Set S)).IsSubtractive :=
      isSubtractive_colon_of_isSubtractive (hmul J hJ) I
    exact (isKCancellationIdeal_iff.mp hI).2.2 hsubCol hJ (mul_colon_mul_eq I J)
  have h23 : (∀ J : Ideal S, J.IsSubtractive → (I * J).colon (I : Set S) = J) →
      ∀ J K : Ideal S, J.IsSubtractive → K.IsSubtractive → I * J ≤ I * K → J ≤ K :=
    fun hcol _ _ hJ hK hJK ↦ le_of_mul_le_of_colon_eq hcol hJ hK hJK
  have h31 : (∀ J K : Ideal S, J.IsSubtractive → K.IsSubtractive → I * J ≤ I * K → J ≤ K) →
      IsKCancellationIdeal I :=
    fun hle ↦ isKCancellationIdeal_of_mul_le_imp hI0 fun _ _ hJ hK hJK ↦ hle _ _ hJ hK hJK
  apply List.tfae_of_forall
    (b := ∀ J K : Ideal S, J.IsSubtractive → K.IsSubtractive → I * J ≤ I * K → J ≤ K)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨fun h ↦ h23 (h12 h), h31⟩
  · exact ⟨h23, fun h ↦ h12 (h31 h)⟩
  · exact Iff.rfl

/-- Specialization of repaired Proposition 6.14 (`paper.tex:939-962`) to additively idempotent
commutative semirings. -/
theorem isKCancellationIdeal_tfae_of_mul_isSubtractive_idem {T : Type*} [IdemCommSemiring T]
    {I : Ideal T} [I.IsSubtractive] (hI0 : I ≠ ⊥)
    (hmul : ∀ J : Ideal T, J.IsSubtractive → (I * J).IsSubtractive) :
    List.TFAE
      [IsKCancellationIdeal I,
       ∀ J : Ideal T, J.IsSubtractive → (I * J).colon (I : Set T) = J,
       ∀ J K : Ideal T, J.IsSubtractive → K.IsSubtractive → I * J ≤ I * K → J ≤ K] :=
  isKCancellationIdeal_tfae_of_mul_isSubtractive hI0 hmul

/-- In any nontrivial commutative semiring, the top ideal `⊤` is a `k`-cancellation ideal. -/
theorem isKCancellationIdeal_top [Nontrivial S] :
    IsKCancellationIdeal (⊤ : Ideal S) := by
  refine isKCancellationIdeal_iff.mpr ⟨top_ne_bot, inferInstance, fun J K _ _ hJK ↦ ?_⟩
  simpa only [Ideal.top_mul] using hJK

/-- Non-vacuity witness for repaired Proposition 6.14: in `BoundedDistribLatticeSemiring Bool`,
`⊤` is nonzero, subtractive, preserves subtractivity under multiplication, and is a
`k`-cancellation ideal. -/
theorem exists_idemCommSemiring_isKCancellationIdeal_mul_isSubtractive :
    ∃ (S : Type) (_ : IdemCommSemiring S) (I : Ideal S),
      I ≠ ⊥ ∧ I.IsSubtractive ∧ (∀ J : Ideal S, J.IsSubtractive → (I * J).IsSubtractive) ∧
        IsKCancellationIdeal I := by
  have : Nontrivial (BoundedDistribLatticeSemiring Bool) :=
    ⟨⟨0, 1, fun h ↦ by cases congrArg BoundedDistribLatticeSemiring.toLattice h⟩⟩
  refine ⟨BoundedDistribLatticeSemiring Bool, inferInstance, ⊤, top_ne_bot, inferInstance,
    fun J hJ ↦ ?_, isKCancellationIdeal_top⟩
  simpa only [Ideal.top_mul] using hJ

end KCancellationIdeals

/-! ### Section 6.1.2: 5-Element Counterexample to Product Subtractivity and Prop. 6.14 -/

section CounterexampleProposition614

/-- Five-element additively idempotent commutative semiring `{0, 1, 2, 3, 4}` with join order
`0 < 3 < 4 < 2` and `0 < 1 < 2`, `1 * x = x`, `2 * 2 = 2`, and `x * y = 4` for `x ∈ {2, 3, 4}`
and `y ∈ {3, 4}`. -/
private structure CancelCex5 where
  val : Fin 5
  deriving DecidableEq

private def cancelCex5Add (a b : CancelCex5) : CancelCex5 :=
  ⟨if a.val = 0 then b.val
   else if b.val = 0 then a.val
   else if a.val = b.val then a.val
   else if (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) then 4
   else 2⟩

private def cancelCex5Mul (a b : CancelCex5) : CancelCex5 :=
  ⟨if a.val = 0 ∨ b.val = 0 then 0
   else if a.val = 1 then b.val
   else if b.val = 1 then a.val
   else if a.val = 2 ∧ b.val = 2 then 2
   else 4⟩

private instance instZeroCancelCex5 : Zero CancelCex5 := ⟨⟨0⟩⟩
private instance instOneCancelCex5 : One CancelCex5 := ⟨⟨1⟩⟩
private instance instAddCancelCex5 : Add CancelCex5 := ⟨cancelCex5Add⟩
private instance instMulCancelCex5 : Mul CancelCex5 := ⟨cancelCex5Mul⟩

private instance instIdemCommSemiringCancelCex5 : IdemCommSemiring CancelCex5 :=
  let c : CommSemiring CancelCex5 :=
    { add := (· + ·)
      add_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
      zero := 0
      zero_add := by rintro ⟨a⟩; revert a; decide
      add_zero := by rintro ⟨a⟩; revert a; decide
      nsmul := nsmulRec
      add_comm := by rintro ⟨a⟩ ⟨b⟩; revert a b; decide
      mul := (· * ·)
      left_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
      right_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
      zero_mul := by rintro ⟨a⟩; revert a; decide
      mul_zero := by rintro ⟨a⟩; revert a; decide
      mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; revert a b c; decide
      one := 1
      one_mul := by rintro ⟨a⟩; revert a; decide
      mul_one := by rintro ⟨a⟩; revert a; decide
      npow := npowRec
      mul_comm := by rintro ⟨a⟩ ⟨b⟩; revert a b; decide }
  let _ : Semiring CancelCex5 := c.toSemiring
  let idem := IdemSemiring.ofSemiring (by rintro ⟨a⟩; revert a; decide)
  { toCommSemiring := c
    le := idem.le
    le_refl := idem.le_refl
    le_trans := idem.le_trans
    le_antisymm := idem.le_antisymm
    sup := idem.sup
    le_sup_left := idem.le_sup_left
    le_sup_right := idem.le_sup_right
    sup_le := idem.sup_le
    bot := idem.bot
    bot_le := idem.bot_le }

private def cancelCex5I : Ideal CancelCex5 where
  carrier := {x | x = ⟨0⟩ ∨ x = ⟨3⟩ ∨ x = ⟨4⟩}
  add_mem' := by
    rintro ⟨a⟩ ⟨b⟩ ha hb
    change (⟨a⟩ : CancelCex5) + ⟨b⟩ = ⟨0⟩ ∨ (⟨a⟩ : CancelCex5) + ⟨b⟩ = ⟨3⟩ ∨
      (⟨a⟩ : CancelCex5) + ⟨b⟩ = ⟨4⟩
    change (⟨a⟩ : CancelCex5) = ⟨0⟩ ∨ (⟨a⟩ : CancelCex5) = ⟨3⟩ ∨
      (⟨a⟩ : CancelCex5) = ⟨4⟩ at ha
    change (⟨b⟩ : CancelCex5) = ⟨0⟩ ∨ (⟨b⟩ : CancelCex5) = ⟨3⟩ ∨
      (⟨b⟩ : CancelCex5) = ⟨4⟩ at hb
    revert a b ha hb; decide
  zero_mem' := Or.inl rfl
  smul_mem' := by
    rintro ⟨c⟩ ⟨x⟩ hx
    change (⟨c⟩ : CancelCex5) * ⟨x⟩ = ⟨0⟩ ∨ (⟨c⟩ : CancelCex5) * ⟨x⟩ = ⟨3⟩ ∨
      (⟨c⟩ : CancelCex5) * ⟨x⟩ = ⟨4⟩
    change (⟨x⟩ : CancelCex5) = ⟨0⟩ ∨ (⟨x⟩ : CancelCex5) = ⟨3⟩ ∨
      (⟨x⟩ : CancelCex5) = ⟨4⟩ at hx
    revert c x hx; decide

private def cancelCex5ISq : Ideal CancelCex5 where
  carrier := {x | x = ⟨0⟩ ∨ x = ⟨4⟩}
  add_mem' := by
    rintro ⟨a⟩ ⟨b⟩ ha hb
    change (⟨a⟩ : CancelCex5) + ⟨b⟩ = ⟨0⟩ ∨ (⟨a⟩ : CancelCex5) + ⟨b⟩ = ⟨4⟩
    change (⟨a⟩ : CancelCex5) = ⟨0⟩ ∨ (⟨a⟩ : CancelCex5) = ⟨4⟩ at ha
    change (⟨b⟩ : CancelCex5) = ⟨0⟩ ∨ (⟨b⟩ : CancelCex5) = ⟨4⟩ at hb
    revert a b ha hb; decide
  zero_mem' := Or.inl rfl
  smul_mem' := by
    rintro ⟨c⟩ ⟨x⟩ hx
    change (⟨c⟩ : CancelCex5) * ⟨x⟩ = ⟨0⟩ ∨ (⟨c⟩ : CancelCex5) * ⟨x⟩ = ⟨4⟩
    change (⟨x⟩ : CancelCex5) = ⟨0⟩ ∨ (⟨x⟩ : CancelCex5) = ⟨4⟩ at hx
    revert c x hx; decide

private theorem isSubtractive_cancelCex5I : cancelCex5I.IsSubtractive where
  mem_of_add_mem := by
    rintro ⟨x⟩ ⟨y⟩ hxy hy
    change (⟨x⟩ : CancelCex5) = ⟨0⟩ ∨ (⟨x⟩ : CancelCex5) = ⟨3⟩ ∨ (⟨x⟩ : CancelCex5) = ⟨4⟩
    change (⟨x⟩ : CancelCex5) + ⟨y⟩ = ⟨0⟩ ∨ (⟨x⟩ : CancelCex5) + ⟨y⟩ = ⟨3⟩ ∨
      (⟨x⟩ : CancelCex5) + ⟨y⟩ = ⟨4⟩ at hxy
    change (⟨y⟩ : CancelCex5) = ⟨0⟩ ∨ (⟨y⟩ : CancelCex5) = ⟨3⟩ ∨
      (⟨y⟩ : CancelCex5) = ⟨4⟩ at hy
    revert x y hxy hy; decide

private theorem cancelCex5I_mul_self :
    cancelCex5I * cancelCex5I = cancelCex5ISq := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.mul_le]
    rintro ⟨a⟩ ha ⟨b⟩ hb
    change (⟨a⟩ : CancelCex5) * ⟨b⟩ = ⟨0⟩ ∨ (⟨a⟩ : CancelCex5) * ⟨b⟩ = ⟨4⟩
    change (⟨a⟩ : CancelCex5) = ⟨0⟩ ∨ (⟨a⟩ : CancelCex5) = ⟨3⟩ ∨
      (⟨a⟩ : CancelCex5) = ⟨4⟩ at ha
    change (⟨b⟩ : CancelCex5) = ⟨0⟩ ∨ (⟨b⟩ : CancelCex5) = ⟨3⟩ ∨
      (⟨b⟩ : CancelCex5) = ⟨4⟩ at hb
    revert a b ha hb; decide
  · rintro x (rfl | rfl)
    · exact Submodule.zero_mem _
    · have h3 : (⟨3⟩ : CancelCex5) ∈ cancelCex5I := Or.inr (Or.inl rfl)
      have h4 : (⟨3⟩ : CancelCex5) * ⟨3⟩ = ⟨4⟩ := by decide
      exact h4 ▸ Submodule.mul_mem_mul h3 h3

private theorem cancelCex5_eq_bot_or_I_or_top {J : Ideal CancelCex5} (hJ : J.IsSubtractive) :
    J = ⊥ ∨ J = cancelCex5I ∨ J = ⊤ := by
  by_cases h1 : (⟨1⟩ : CancelCex5) ∈ J
  · exact Or.inr (Or.inr ((Ideal.eq_top_iff_one J).mpr h1))
  · by_cases h2 : (⟨2⟩ : CancelCex5) ∈ J
    · have h12 : (⟨1⟩ : CancelCex5) + ⟨2⟩ = ⟨2⟩ := by decide
      exact absurd (hJ.mem_of_add_mem (h12.symm ▸ h2) h2) h1
    · by_cases h3 : (⟨3⟩ : CancelCex5) ∈ J
      · right; left
        have h4 : (⟨4⟩ : CancelCex5) ∈ J := by
          have hmul : (⟨3⟩ : CancelCex5) * ⟨3⟩ = ⟨4⟩ := by decide
          exact hmul ▸ J.mul_mem_left ⟨3⟩ h3
        ext ⟨x⟩
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · fin_cases x
          · exact Or.inl rfl
          · exact (h1 hx).elim
          · exact (h2 hx).elim
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rcases hx with h | h | h <;> rw [h]
          · exact J.zero_mem
          · exact h3
          · exact h4
      · by_cases h4 : (⟨4⟩ : CancelCex5) ∈ J
        · have h34 : (⟨3⟩ : CancelCex5) + ⟨4⟩ = ⟨4⟩ := by decide
          exact absurd (hJ.mem_of_add_mem (h34.symm ▸ h4) h4) h3
        · left
          ext ⟨x⟩
          rw [Submodule.mem_bot]
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ J.zero_mem⟩
          fin_cases x
          · rfl
          · exact (h1 hx).elim
          · exact (h2 hx).elim
          · exact (h3 hx).elim
          · exact (h4 hx).elim

private theorem isKCancellationIdeal_cancelCex5I :
    IsKCancellationIdeal cancelCex5I := by
  refine isKCancellationIdeal_iff.mpr
    ⟨fun hbot ↦ ?_, isSubtractive_cancelCex5I, fun J K hJ hK hJK ↦ ?_⟩
  · have h3 : (⟨3⟩ : CancelCex5) ∈ cancelCex5I := Or.inr (Or.inl rfl)
    rw [hbot, Submodule.mem_bot] at h3
    revert h3; decide
  · have hne1 : (⊥ : Ideal CancelCex5) ≠ cancelCex5ISq := fun h ↦ by
      have h4 : (⟨4⟩ : CancelCex5) ∈ cancelCex5ISq := Or.inr rfl
      rw [← h, Submodule.mem_bot] at h4
      revert h4; decide
    have hne2 : (⊥ : Ideal CancelCex5) ≠ cancelCex5I := fun h ↦ by
      have h3 : (⟨3⟩ : CancelCex5) ∈ cancelCex5I := Or.inr (Or.inl rfl)
      rw [← h, Submodule.mem_bot] at h3
      revert h3; decide
    have hne3 : cancelCex5ISq ≠ cancelCex5I := fun h ↦ by
      have h3 : (⟨3⟩ : CancelCex5) ∈ cancelCex5I := Or.inr (Or.inl rfl)
      rw [← h] at h3
      change (⟨3⟩ : CancelCex5) = ⟨0⟩ ∨ (⟨3⟩ : CancelCex5) = ⟨4⟩ at h3
      revert h3; decide
    rcases cancelCex5_eq_bot_or_I_or_top hJ with rfl | rfl | rfl <;>
      rcases cancelCex5_eq_bot_or_I_or_top hK with rfl | rfl | rfl
    · rfl
    · simp only [Ideal.mul_bot, cancelCex5I_mul_self] at hJK; exact absurd hJK hne1
    · simp only [Ideal.mul_bot, Ideal.mul_top] at hJK; exact absurd hJK hne2
    · simp only [Ideal.mul_bot, cancelCex5I_mul_self] at hJK; exact absurd hJK.symm hne1
    · rfl
    · simp only [cancelCex5I_mul_self, Ideal.mul_top] at hJK; exact absurd hJK hne3
    · simp only [Ideal.mul_bot, Ideal.mul_top] at hJK; exact absurd hJK.symm hne2
    · simp only [cancelCex5I_mul_self, Ideal.mul_top] at hJK; exact absurd hJK.symm hne3
    · rfl

/-- Counterexample refuting `paper.tex:931` and `paper.tex:955` (`\cite[Lemma 3.27]
{JunRayTolliver22}`): in the 5-element additively idempotent commutative semiring `CancelCex5`,
`I = {0, 3, 4}` is subtractive, yet `I * I = {0, 4}` is not subtractive (`3 ≤ 4 ∈ I * I` while
`3 ∉ I * I`). -/
theorem exists_idemCommSemiring_mul_not_isSubtractive :
    ∃ (S : Type) (_ : IdemCommSemiring S) (I J : Ideal S),
      I.IsSubtractive ∧ J.IsSubtractive ∧ ¬ (I * J).IsSubtractive := by
  refine ⟨CancelCex5, instIdemCommSemiringCancelCex5, cancelCex5I, cancelCex5I,
    isSubtractive_cancelCex5I, isSubtractive_cancelCex5I, fun hsub ↦ ?_⟩
  rw [cancelCex5I_mul_self] at hsub
  have h34 : (⟨3⟩ : CancelCex5) + ⟨4⟩ = ⟨4⟩ := by decide
  have h4 : (⟨4⟩ : CancelCex5) ∈ cancelCex5ISq := Or.inr rfl
  have h3 : (⟨3⟩ : CancelCex5) ∈ cancelCex5ISq := hsub.mem_of_add_mem (h34.symm ▸ h4) h4
  change (⟨3⟩ : CancelCex5) = ⟨0⟩ ∨ (⟨3⟩ : CancelCex5) = ⟨4⟩ at h3
  revert h3; decide

/-- Counterexample refuting unrestricted `(1) → (2)` in Proposition 6.14 (`paper.tex:939-955`):
in `CancelCex5`, `I = {0, 3, 4}` is a `k`-cancellation ideal, yet
`2 ∈ (I * I).colon (I : Set CancelCex5)` while `2 ∉ I`, so `(I * I).colon (I : Set _) ≠ I`. -/
theorem exists_idemCommSemiring_isKCancellationIdeal_colon_ne :
    ∃ (S : Type) (_ : IdemCommSemiring S) (I J : Ideal S),
      IsKCancellationIdeal I ∧ J.IsSubtractive ∧ (I * J).colon (I : Set S) ≠ J := by
  refine ⟨CancelCex5, instIdemCommSemiringCancelCex5, cancelCex5I, cancelCex5I,
    isKCancellationIdeal_cancelCex5I, isSubtractive_cancelCex5I, fun hEq ↦ ?_⟩
  have h2 : (⟨2⟩ : CancelCex5) ∈
      (cancelCex5I * cancelCex5I).colon (cancelCex5I : Set CancelCex5) := by
    rw [cancelCex5I_mul_self, Submodule.mem_colon]
    rintro ⟨s⟩ hs
    change (⟨2⟩ : CancelCex5) * ⟨s⟩ = ⟨0⟩ ∨ (⟨2⟩ : CancelCex5) * ⟨s⟩ = ⟨4⟩
    change (⟨s⟩ : CancelCex5) = ⟨0⟩ ∨ (⟨s⟩ : CancelCex5) = ⟨3⟩ ∨
      (⟨s⟩ : CancelCex5) = ⟨4⟩ at hs
    revert s hs; decide
  rw [hEq] at h2
  change (⟨2⟩ : CancelCex5) = ⟨0⟩ ∨ (⟨2⟩ : CancelCex5) = ⟨3⟩ ∨ (⟨2⟩ : CancelCex5) = ⟨4⟩ at h2
  revert h2; decide

end CounterexampleProposition614

/-! ### Section 6.1.3: Order-Theoretic `k`-Prime, `k`-Semiprime, and `k`-Strongly Irreducible
    Characterizations (Theorems 6.15–6.17) -/

section OrderTheoreticIdeals

/-- Theorem 6.15 (`paper.tex:964-966`): in an
additively idempotent commutative semiring `S`, an ideal `I` is `k`-prime if and only if `I ≠ ⊤`
and `z ∈ I`, `x * y ≤ z` imply `x ∈ I ∨ y ∈ I`. Note that subtractivity of `I` follows
automatically from `x * 1 ≤ x + y`. -/
theorem isKPrime_iff_of_mul_le_mem {S : Type*} [IdemCommSemiring S] {I : Ideal S} :
    IsKPrime I ↔ I ≠ ⊤ ∧ ∀ ⦃x y z : S⦄, z ∈ I → x * y ≤ z → x ∈ I ∨ y ∈ I := by
  rw [isKPrime_iff]
  constructor
  · rintro ⟨hsub, hprime⟩
    refine ⟨hprime.ne_top, fun x y z hz hle ↦ ?_⟩
    exact hprime.mem_or_mem (isSubtractive_iff_le_mem.mp hsub hz hle)
  · rintro ⟨hne, h⟩
    have hsub : I.IsSubtractive := isSubtractive_iff_le_mem.mpr fun z x hz hxz ↦ by
      have hle : x * 1 ≤ z := by rwa [mul_one]
      rcases h hz hle with hx | h1
      · exact hx
      · simpa only [mul_one] using I.mul_mem_left x h1
    refine ⟨hsub, Ideal.isPrime_iff.mpr ⟨hne, fun {x y} hxy ↦ h hxy le_rfl⟩⟩

/-- Proper-ideal form of Theorem 6.15 (`paper.tex:964-966`): when `I ≠ ⊤`, `IsKPrime I` holds if
and only if `z ∈ I` and `x * y ≤ z` imply
`x ∈ I ∨ y ∈ I`. -/
theorem isKPrime_iff_forall_mul_le_mem_of_ne_top {S : Type*} [IdemCommSemiring S] {I : Ideal S}
    (hIne : I ≠ ⊤) :
    IsKPrime I ↔ ∀ ⦃x y z : S⦄, z ∈ I → x * y ≤ z → x ∈ I ∨ y ∈ I :=
  isKPrime_iff_of_mul_le_mem.trans (and_iff_right hIne)

/-- Theorem 6.16 (`paper.tex:974-976`): in an
additively idempotent commutative semiring `S`, a subtractive ideal `I` is `k`-semiprime if and
only if `z ∈ I` and `x ^ 2 ≤ z` imply `x ∈ I`. -/
theorem isKSemiprime_iff_forall_sq_le_mem {S : Type*} [IdemCommSemiring S] {I : Ideal S}
    [I.IsSubtractive] :
    IsKSemiprime I ↔ ∀ ⦃x z : S⦄, z ∈ I → x ^ 2 ≤ z → x ∈ I := by
  constructor
  · intro hI x z hz hle
    have hx2 : x ^ 2 ∈ I := isSubtractive_iff_le_mem.mp inferInstance hz hle
    rw [← isKSemiprime_iff_kRadical_eq_self.mp hI, mem_kRadical_iff]
    intro P hP hIP
    have hx2P : x * x ∈ P := by simpa only [sq] using hIP hx2
    rcases (isKPrime_iff.mp hP).2.mem_or_mem hx2P with hx | hx <;> exact hx
  · intro h
    rw [isKSemiprime_def]
    refine ⟨inferInstance, fun A _ hA2 x hx ↦ ?_⟩
    have hx2 : x ^ 2 ∈ I := hA2 (by simpa only [sq] using Submodule.mul_mem_mul hx hx)
    exact h hx2 le_rfl

/-- Sharpness witness for Theorem 6.17 (`paper.tex:984-986`), proving that the `subtractive`
(`Semiring.IsLeftSubtractive S`) hypothesis added in `v2`
is necessary: there exist an additively idempotent UFSD `S` (with `GCDMonoid S`), a `k`-strongly
irreducible ideal `I`, and elements `x, y, z : S` with `z ∈ I` and `GCDMonoid.lcm x y ≤ z` while
`x ∉ I` and `y ∉ I`. -/
theorem exists_idemCommSemiring_ufsd_isKStronglyIrreducible_lcm_le_mem :
    ∃ (S : Type) (_ : IdemCommSemiring S) (_ : UniqueFactorizationMonoid S) (_ : GCDMonoid S)
      (I : Ideal S) (x y z : S),
      IsKStronglyIrreducible I ∧ z ∈ I ∧ GCDMonoid.lcm x y ≤ z ∧ x ∉ I ∧ y ∉ I := by
  obtain ⟨S, _, _, _, I, x, y, hI, hlcm, hx, hy⟩ :=
    exists_idemCommSemiring_ufsd_isKStronglyIrreducible_lcm_mem
  exact ⟨S, inferInstance, inferInstance, inferInstance, I, x, y, GCDMonoid.lcm x y,
    hI, hlcm, le_rfl, hx, hy⟩

/-- Generalization of Theorem 6.17 (`paper.tex:984-986`):
when every principal ideal of an additively idempotent GCD semiring `S` is subtractive, a proper
subtractive ideal `I` is `k`-strongly irreducible if and only if `z ∈ I` and
`GCDMonoid.lcm x y ≤ z` imply `x ∈ I ∨ y ∈ I`. -/
theorem isKStronglyIrreducible_iff_forall_lcm_le_mem {S : Type*} [IdemCommSemiring S]
    [GCDMonoid S] (hprin : ∀ a : S, (Ideal.span ({a} : Set S)).IsSubtractive)
    {I : Ideal S} [I.IsSubtractive] (hIne : I ≠ ⊤) :
    IsKStronglyIrreducible I ↔
      ∀ ⦃x y z : S⦄, z ∈ I → GCDMonoid.lcm x y ≤ z → x ∈ I ∨ y ∈ I := by
  rw [isKStronglyIrreducible_iff_mem_or_mem_of_lcm_mem hprin hIne]
  exact ⟨fun h x y z hz hle ↦ h x y (isSubtractive_iff_le_mem.mp inferInstance hz hle),
    fun h x y hlcm ↦ h hlcm le_rfl⟩

/-- UFSD specialization of Theorem 6.17 (`paper.tex:984-986`) using
`UniqueFactorizationMonoid.toGCDMonoid S` under
subtractivity of principal ideals. -/
theorem isKStronglyIrreducible_iff_forall_lcm_le_mem_ufm {S : Type*} [IdemCommSemiring S]
    [UniqueFactorizationMonoid S] (hprin : ∀ a : S, (Ideal.span ({a} : Set S)).IsSubtractive)
    {I : Ideal S} [I.IsSubtractive] (hIne : I ≠ ⊤) :
    IsKStronglyIrreducible I ↔
      ∀ ⦃x y z : S⦄, z ∈ I →
        @GCDMonoid.lcm S _ (UniqueFactorizationMonoid.toGCDMonoid S) x y ≤ z →
        x ∈ I ∨ y ∈ I := by
  let _ := UniqueFactorizationMonoid.toGCDMonoid S
  exact isKStronglyIrreducible_iff_forall_lcm_le_mem hprin hIne

/-- Theorem 6.17 (`paper.tex:984-986`): in an additively
idempotent subtractive UFSD `S` (`Semiring.IsLeftSubtractive S`), a proper ideal `I` is
`k`-strongly irreducible if and only if `z ∈ I` and `GCDMonoid.lcm x y ≤ z` imply
`x ∈ I ∨ y ∈ I`. -/
theorem isKStronglyIrreducible_iff_forall_lcm_le_mem_ufm_of_isLeftSubtractive
    {S : Type*} [IdemCommSemiring S] [UniqueFactorizationMonoid S] [Semiring.IsLeftSubtractive S]
    {I : Ideal S} (hIne : I ≠ ⊤) :
    IsKStronglyIrreducible I ↔
      ∀ ⦃x y z : S⦄, z ∈ I →
        @GCDMonoid.lcm S _ (UniqueFactorizationMonoid.toGCDMonoid S) x y ≤ z →
        x ∈ I ∨ y ∈ I :=
  isKStronglyIrreducible_iff_forall_lcm_le_mem_ufm (fun _ ↦ inferInstance) hIne

end OrderTheoreticIdeals

end Papers.arxiv_2601_02120
