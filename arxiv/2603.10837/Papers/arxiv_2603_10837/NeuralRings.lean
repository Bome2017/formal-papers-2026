module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliann Geraci, Alexander B. Kunin,
   Alexandra Seceleanu, "Adjoints of Morphisms of Neural Codes", arXiv:2603.10837,
   https://arxiv.org/abs/2603.10837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10837.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.TFAE

/-!
# Matrix Representations, Neural Rings, and Neuron Characterizations

Basic binary matrix existence theorems, divisibility and separator API for pseudomonomials,
the neural ring `ZMod 2`-algebra isomorphism `R_C ≃ₐ[ZMod 2] (C → ZMod 2)`, TFAE
characterizations of trivial and redundant neurons, and the running canonical-form example
from Section 2 of `arXiv:2603.10837v1`, proved under standard Lean axioms.

## Main declarations

* `exists_representsCode`, `exists_f2MatrixRepresentsCode`: matrix existence for finite codes.
* `pseudoMonomial_dvd_iff`, `mem_separator_pseudoMonomial_iff`: pseudomonomial divisibility and
  squarefree separator characterization.
* `evalCodeAlgHom`, `ker_evalCodeAlgHom_eq_vanishingIdeal`, `neuralRingAlgEquiv`: neural ring
  algebra isomorphism with `C → ZMod 2`.
* `isTrivialNeuron_tfae`, `isRedundantTo_tfae`: equivalences between trunk, matrix column, ideal,
  and coordinate-function characterizations of trivial and redundant neurons.
* `exampleCode1`, `vanishingIdeal_exampleCode1`, `canonicalForm_exampleCode1`: verification of
  the running 4-neuron code example and its neural ideal and canonical form.

## Source correspondence

Corresponds to Section 2.1, Example 2.1 (`ex:standard1`), Section 2.3 (`lem:characterizeredundant`),
and separator divisibility for Section 3.2 of `arXiv:2603.10837v1`.
-/

public section

namespace Papers.arxiv_2603_10837

private theorem exists_binaryMatrix {R : Type*} {n : ℕ} (C : NeuralCode n)
    (supp : (Fin n → R) → Finset (Fin n)) (vec : Finset (Fin n) → Fin n → R)
    (hsv : ∀ σ, supp (vec σ) = σ) :
    ∃ M : Matrix (Fin C.card) (Fin n) R, Finset.univ.image (fun i ↦ supp (M i)) = C := by
  classical
  let e : C ≃ Fin C.card := C.equivFin
  refine ⟨fun i ↦ vec (e.symm i).1, ?_⟩; ext c; rw [Finset.mem_image]
  exact ⟨fun ⟨i, _, h⟩ ↦ h ▸ (hsv _ ▸ (e.symm i).2),
    fun hc ↦ ⟨e ⟨c, hc⟩, Finset.mem_univ _, by simp [hsv]⟩⟩

/-- Every code `C` is represented by a `BoolSemifield` matrix with `C.card` rows. -/
theorem exists_representsCode {n : ℕ} (C : NeuralCode n) :
    ∃ M : Matrix (Fin C.card) (Fin n) BoolSemifield, RepresentsCode M C := by
  simp only [representsCode_iff, matrixCode_def]
  exact exists_binaryMatrix C boolVecSupport codewordBoolVec boolVecSupport_codewordBoolVec

/-- Every code `C` is represented by a `ZMod 2` matrix with `C.card` rows. -/
theorem exists_f2MatrixRepresentsCode {n : ℕ} (C : NeuralCode n) :
    ∃ M : Matrix (Fin C.card) (Fin n) (ZMod 2), f2MatrixRepresentsCode M C := by
  simp only [f2MatrixRepresentsCode_iff]
  exact exists_binaryMatrix C vecSupport codewordVec vecSupport_codewordVec

/-! ### Pseudomonomial divisibility and separators -/

theorem monomialOfSet_dvd_monomialOfSet {n : ℕ} {σ₁ σ₂ : Finset (Fin n)} (h : σ₁ ⊆ σ₂) :
    monomialOfSet σ₁ ∣ monomialOfSet σ₂ := by
  classical
  refine ⟨monomialOfSet (σ₂ \ σ₁), ?_⟩
  rw [monomialOfSet_def, monomialOfSet_def, monomialOfSet_def,
    ← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset h]

theorem complMonomialOfSet_dvd_complMonomialOfSet {n : ℕ} {τ₁ τ₂ : Finset (Fin n)}
    (h : τ₁ ⊆ τ₂) : complMonomialOfSet τ₁ ∣ complMonomialOfSet τ₂ := by
  classical
  refine ⟨complMonomialOfSet (τ₂ \ τ₁), ?_⟩
  rw [complMonomialOfSet_def, complMonomialOfSet_def, complMonomialOfSet_def,
    ← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset h]

theorem pseudoMonomial_dvd_iff {n : ℕ} {σ₁ τ₁ σ₂ τ₂ : Finset (Fin n)} (h₂ : Disjoint σ₂ τ₂) :
    pseudoMonomial σ₁ τ₁ ∣ pseudoMonomial σ₂ τ₂ ↔ σ₁ ⊆ σ₂ ∧ τ₁ ⊆ τ₂ := by
  refine ⟨?_, fun ⟨hσ, hτ⟩ ↦ ?_⟩
  · rintro ⟨q, hq⟩
    have hEval : ∀ c, MvPolynomial.eval (codewordVec c) (pseudoMonomial σ₂ τ₂) = 1 →
        σ₁ ⊆ c ∧ Disjoint c τ₁ := fun c hc ↦ by
      have hm : MvPolynomial.eval (codewordVec c) (pseudoMonomial σ₁ τ₁) *
          MvPolynomial.eval (codewordVec c) q = 1 := by rw [← map_mul, ← hq, hc]
      by_contra hnot
      have h0 : MvPolynomial.eval (codewordVec c) (pseudoMonomial σ₁ τ₁) = 0 := by simp [hnot]
      simp [h0] at hm
    have h1 := hEval σ₂ (by simp [h₂])
    have h2 := hEval (Finset.univ \ τ₂) (by
      have hsub : σ₂ ⊆ Finset.univ \ τ₂ := fun x hx ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp h₂ hx⟩
      simp [hsub, disjoint_sdiff_self_left])
    exact ⟨h1.1, fun x hx ↦ by_contra fun hxn ↦
      Finset.disjoint_right.mp h2.2 hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxn⟩)⟩
  · rw [pseudoMonomial_def, pseudoMonomial_def]
    exact mul_dvd_mul (monomialOfSet_dvd_monomialOfSet hσ)
      (complMonomialOfSet_dvd_complMonomialOfSet hτ)

theorem pseudoMonomial_eq_pseudoMonomial_iff {n : ℕ} {σ₁ τ₁ σ₂ τ₂ : Finset (Fin n)}
    (h₁ : Disjoint σ₁ τ₁) (h₂ : Disjoint σ₂ τ₂) :
    pseudoMonomial σ₁ τ₁ = pseudoMonomial σ₂ τ₂ ↔ σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h12 := (pseudoMonomial_dvd_iff h₂).mp (dvd_of_eq heq)
  have h21 := (pseudoMonomial_dvd_iff h₁).mp (dvd_of_eq heq.symm)
  exact ⟨Finset.Subset.antisymm h12.1 h21.1, Finset.Subset.antisymm h12.2 h21.2⟩

theorem eq_of_dvd_of_dvd_of_isSquarefreePseudoMonomial {n : ℕ}
    {p q : MvPolynomial (Fin n) (ZMod 2)} (hp : IsSquarefreePseudoMonomial p)
    (hq : IsSquarefreePseudoMonomial q) (hpq : p ∣ q) (hqp : q ∣ p) : p = q := by
  rcases isSquarefreePseudoMonomial_iff.mp hp with ⟨σ₁, τ₁, h₁, rfl⟩
  rcases isSquarefreePseudoMonomial_iff.mp hq with ⟨σ₂, τ₂, h₂, rfl⟩
  have h12 := (pseudoMonomial_dvd_iff h₂).mp hpq; have h21 := (pseudoMonomial_dvd_iff h₁).mp hqp
  rw [Finset.Subset.antisymm h12.1 h21.1, Finset.Subset.antisymm h12.2 h21.2]

private noncomputable def evalSingleVar {n : ℕ} (i : Fin n) (a : ZMod 2) :
    MvPolynomial (Fin n) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin n) (ZMod 2) := by
  classical
  exact MvPolynomial.aeval (fun j ↦ if j = i then MvPolynomial.C a else MvPolynomial.X j)

private theorem evalSingleVar_X {n : ℕ} (i j : Fin n) (a : ZMod 2) :
    evalSingleVar i a (MvPolynomial.X j) =
      if j = i then MvPolynomial.C a else MvPolynomial.X j := by
  simp [evalSingleVar]

private theorem X_ne_zero_mv {n : ℕ} (j : Fin n) :
    (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ ↦ (1 : ZMod 2))) h
  simp at this

private theorem one_sub_X_ne_zero_mv {n : ℕ} (j : Fin n) :
    (1 - MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ ↦ (0 : ZMod 2))) h
  simp at this

private theorem evalSingleVar_zero_pseudoMonomial_ne_zero {n : ℕ} {i : Fin n}
    {σ τ : Finset (Fin n)} (hi : i ∉ σ) :
    evalSingleVar i 0 (pseudoMonomial σ τ) ≠ 0 := by
  classical
  intro h0
  rw [pseudoMonomial_def, monomialOfSet_def, complMonomialOfSet_def, map_mul, map_prod,
    map_prod] at h0
  rcases mul_eq_zero.mp h0 with h1 | h2
  · rw [Finset.prod_eq_zero_iff] at h1; obtain ⟨j, hj, hj0⟩ := h1
    have hne : j ≠ i := fun hje ↦ hi (hje ▸ hj)
    simp only [evalSingleVar_X, hne, ↓reduceIte] at hj0
    exact X_ne_zero_mv j hj0
  · rw [Finset.prod_eq_zero_iff] at h2; obtain ⟨j, _, hj0⟩ := h2
    by_cases hji : j = i
    · simp [evalSingleVar_X, hji] at hj0
    · simp only [map_sub, map_one, evalSingleVar_X, hji, ↓reduceIte] at hj0
      exact one_sub_X_ne_zero_mv j hj0

private theorem evalSingleVar_one_pseudoMonomial_ne_zero {n : ℕ} {i : Fin n}
    {σ τ : Finset (Fin n)} (hi : i ∉ τ) :
    evalSingleVar i 1 (pseudoMonomial σ τ) ≠ 0 := by
  classical
  intro h0
  rw [pseudoMonomial_def, monomialOfSet_def, complMonomialOfSet_def, map_mul, map_prod,
    map_prod] at h0
  rcases mul_eq_zero.mp h0 with h1 | h2
  · rw [Finset.prod_eq_zero_iff] at h1; obtain ⟨j, _, hj0⟩ := h1
    by_cases hji : j = i
    · simp [evalSingleVar_X, hji] at hj0
    · simp only [evalSingleVar_X, hji, ↓reduceIte] at hj0
      exact X_ne_zero_mv j hj0
  · rw [Finset.prod_eq_zero_iff] at h2; obtain ⟨j, hj, hj0⟩ := h2
    have hne : j ≠ i := fun hje ↦ hi (hje ▸ hj)
    simp only [map_sub, map_one, evalSingleVar_X, hne, ↓reduceIte] at hj0
    exact one_sub_X_ne_zero_mv j hj0

theorem X_dvd_pseudoMonomial_iff {n : ℕ} (i : Fin n) (σ τ : Finset (Fin n)) :
    MvPolynomial.X i ∣ pseudoMonomial σ τ ↔ i ∈ σ := by
  constructor
  · rintro ⟨q, hq⟩; by_contra hi
    have h0 : evalSingleVar i 0 (pseudoMonomial σ τ) = 0 := by
      simpa [evalSingleVar_X] using congrArg (evalSingleVar i 0) hq
    exact evalSingleVar_zero_pseudoMonomial_ne_zero hi h0
  · intro hi; rw [pseudoMonomial_def, monomialOfSet_def]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hi) _

theorem one_sub_X_dvd_pseudoMonomial_iff {n : ℕ} (i : Fin n) (σ τ : Finset (Fin n)) :
    (1 - MvPolynomial.X i) ∣ pseudoMonomial σ τ ↔ i ∈ τ := by
  constructor
  · rintro ⟨q, hq⟩; by_contra hi
    have h0 : evalSingleVar i 1 (pseudoMonomial σ τ) = 0 := by
      simpa [evalSingleVar_X] using congrArg (evalSingleVar i 1) hq
    exact evalSingleVar_one_pseudoMonomial_ne_zero hi h0
  · intro hi; rw [pseudoMonomial_def, complMonomialOfSet_def]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _

/-- Characterization of `separator` for two squarefree pseudomonomials. -/
theorem mem_separator_pseudoMonomial_iff {n : ℕ} {σ₁ τ₁ σ₂ τ₂ : Finset (Fin n)}
    (h₁ : Disjoint σ₁ τ₁) (h₂ : Disjoint σ₂ τ₂) (i : Fin n) :
    i ∈ separator (pseudoMonomial σ₁ τ₁) (pseudoMonomial σ₂ τ₂) ↔
      (i ∈ σ₁ ∧ i ∈ τ₂) ∨ (i ∈ σ₂ ∧ i ∈ τ₁) := by
  rw [mem_separator_iff]; constructor
  · rintro ⟨q, hq⟩
    have h0 : evalSingleVar i 0 (pseudoMonomial σ₁ τ₁ * pseudoMonomial σ₂ τ₂) = 0 := by
      simpa [evalSingleVar_X] using congrArg (evalSingleVar i 0) hq
    have h1 : evalSingleVar i 1 (pseudoMonomial σ₁ τ₁ * pseudoMonomial σ₂ τ₂) = 0 := by
      simpa [evalSingleVar_X] using congrArg (evalSingleVar i 1) hq
    rw [map_mul, mul_eq_zero] at h0 h1
    have hiσ : i ∈ σ₁ ∨ i ∈ σ₂ := h0.imp
      (fun hm ↦ by_contra fun hn ↦ evalSingleVar_zero_pseudoMonomial_ne_zero hn hm)
      (fun hm ↦ by_contra fun hn ↦ evalSingleVar_zero_pseudoMonomial_ne_zero hn hm)
    have hiτ : i ∈ τ₁ ∨ i ∈ τ₂ := h1.imp
      (fun hm ↦ by_contra fun hn ↦ evalSingleVar_one_pseudoMonomial_ne_zero hn hm)
      (fun hm ↦ by_contra fun hn ↦ evalSingleVar_one_pseudoMonomial_ne_zero hn hm)
    rcases hiσ with ha | ha <;> rcases hiτ with hb | hb
    · exact absurd hb (Finset.disjoint_left.mp h₁ ha)
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd hb (Finset.disjoint_left.mp h₂ ha)
  · rintro (⟨hσ, hτ⟩ | ⟨hσ, hτ⟩)
    · exact mul_dvd_mul ((X_dvd_pseudoMonomial_iff i σ₁ τ₁).mpr hσ)
        ((one_sub_X_dvd_pseudoMonomial_iff i σ₂ τ₂).mpr hτ)
    · rw [mul_comm (MvPolynomial.X i)]
      exact mul_dvd_mul ((one_sub_X_dvd_pseudoMonomial_iff i σ₁ τ₁).mpr hτ)
        ((X_dvd_pseudoMonomial_iff i σ₂ τ₂).mpr hσ)

/-! ### Neural ring isomorphism -/

/-- Evaluation algebra homomorphism from `ZMod 2[x₁, …, xₙ]` to `C → ZMod 2`. -/
noncomputable def evalCodeAlgHom {n : ℕ} (C : NeuralCode n) :
    MvPolynomial (Fin n) (ZMod 2) →ₐ[ZMod 2] (C → ZMod 2) :=
  MvPolynomial.aeval (fun i c ↦ codewordVec c.1 i)

theorem evalCodeAlgHom_apply {n : ℕ} (C : NeuralCode n) (f : MvPolynomial (Fin n) (ZMod 2))
    (c : C) : evalCodeAlgHom C f c = MvPolynomial.eval (codewordVec c.1) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evalCodeAlgHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Pi.mul_apply, hp, evalCodeAlgHom, MvPolynomial.aeval_X]
    simp

theorem ker_evalCodeAlgHom_eq_vanishingIdeal {n : ℕ} (C : NeuralCode n) :
    RingHom.ker (evalCodeAlgHom C).toRingHom = vanishingIdeal C := by
  ext f; simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, funext_iff,
    Pi.zero_apply, evalCodeAlgHom_apply, Subtype.forall, mem_vanishingIdeal_iff]

theorem evalCodeAlgHom_surjective {n : ℕ} (C : NeuralCode n) :
    Function.Surjective (evalCodeAlgHom C) := fun g ↦ by
  refine ⟨∑ c ∈ C.attach, MvPolynomial.C (g c) * pseudoMonomial c.1 (Finset.univ \ c.1), ?_⟩
  ext c'; rw [evalCodeAlgHom_apply]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_pseudoMonomial]
  rw [Finset.sum_eq_single c']
  · simp [disjoint_sdiff_self_right]
  · intro c _ hne
    have hnot : ¬ (c.1 ⊆ c'.1 ∧ Disjoint c'.1 (Finset.univ \ c.1)) := fun ⟨h1, h2⟩ ↦ hne <| by
      ext i; exact ⟨fun hi ↦ h1 hi, fun hi ↦ by_contra fun hni ↦
        Finset.disjoint_left.mp h2 hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩)⟩
    split_ifs with hc
    · exact absurd hc hnot
    · simp
  · intro hnot; exact absurd (Finset.mem_attach C c') hnot

/-- `ZMod 2`-algebra isomorphism between the neural ring `R_C` and `C → ZMod 2`. -/
noncomputable def neuralRingAlgEquiv {n : ℕ} (C : NeuralCode n) :
    NeuralRing C ≃ₐ[ZMod 2] (C → ZMod 2) :=
  AlgEquiv.ofRingEquiv
    (f := (Ideal.quotEquivOfEq (ker_evalCodeAlgHom_eq_vanishingIdeal C).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (evalCodeAlgHom_surjective C)).toRingEquiv)
    (fun r ↦ by rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp)

/-- Ring isomorphism between the neural ring `R_C` and `C → ZMod 2`. -/
noncomputable def neuralRingRingEquiv {n : ℕ} (C : NeuralCode n) :
    NeuralRing C ≃+* (C → ZMod 2) := (neuralRingAlgEquiv C).toRingEquiv

@[simp] theorem neuralRingAlgEquiv_coordFunc {n : ℕ} (C : NeuralCode n) (i : Fin n) (c : C) :
    neuralRingAlgEquiv C (coordFunc C i) c = if i ∈ c.1 then 1 else 0 := by
  rw [coordFunc_def, neuralRingMk_def, neuralRingAlgEquiv]
  change (Ideal.quotientKerAlgEquivOfSurjective (evalCodeAlgHom_surjective C))
    (Ideal.quotEquivOfEq (ker_evalCodeAlgHom_eq_vanishingIdeal C).symm
      (Ideal.Quotient.mk (vanishingIdeal C) (MvPolynomial.X i))) c = _
  rw [Ideal.quotEquivOfEq_mk]
  have hmk : (Ideal.quotientKerAlgEquivOfSurjective (evalCodeAlgHom_surjective C))
      (Ideal.Quotient.mk (RingHom.ker (evalCodeAlgHom C).toRingHom) (MvPolynomial.X i)) =
      evalCodeAlgHom C (MvPolynomial.X i) :=
    Ideal.quotientKerAlgEquivOfSurjective_mk (evalCodeAlgHom_surjective C) (MvPolynomial.X i)
  rw [hmk, evalCodeAlgHom_apply, MvPolynomial.eval_X, codewordVec_apply]

/-! ### Characterizations of trivial and redundant neurons -/

theorem isTrivialNeuron_iff_forall_not_mem {n : ℕ} (C : NeuralCode n) (i : Fin n) :
    IsTrivialNeuron C i ↔ ∀ c ∈ C, i ∉ c := by
  rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem]
  simp [mem_simpleTrunk_iff]

theorem isTrivialNeuron_iff_X_mem_vanishingIdeal {n : ℕ} (C : NeuralCode n) (i : Fin n) :
    IsTrivialNeuron C i ↔ MvPolynomial.X i ∈ vanishingIdeal C := by
  rw [isTrivialNeuron_iff_forall_not_mem, mem_vanishingIdeal_iff]
  refine forall₂_congr fun c _ ↦ ?_; simp only [MvPolynomial.eval_X, codewordVec_apply]
  by_cases hi : i ∈ c <;> simp [hi]

theorem isTrivialNeuron_iff_coordFunc_eq_zero {n : ℕ} (C : NeuralCode n) (i : Fin n) :
    IsTrivialNeuron C i ↔ coordFunc C i = 0 := by
  rw [coordFunc_def, neuralRingMk_def]
  exact (isTrivialNeuron_iff_X_mem_vanishingIdeal C i).trans (Ideal.Quotient.eq_zero_iff_mem).symm

private theorem binary_col_zero_iff {R : Type*} [Zero R] [One R] {m n : ℕ} {C : NeuralCode n}
    (M : Matrix (Fin m) (Fin n) R) (supp : (Fin n → R) → Finset (Fin n))
    (hsupp : ∀ v i, i ∈ supp v ↔ v i = 1) (hM : Finset.univ.image (fun r ↦ supp (M r)) = C)
    (h01 : ∀ a : R, a = 0 ∨ a = 1) (hne : (0 : R) ≠ 1) (i : Fin n) :
    IsTrivialNeuron C i ↔ ∀ row : Fin m, M row i = 0 := by
  rw [isTrivialNeuron_iff_forall_not_mem]; refine ⟨fun h row ↦ ?_, fun h c hc ↦ ?_⟩
  · rcases h01 (M row i) with h0 | h1
    · exact h0
    · exact absurd ((hsupp _ _).mpr h1) (h _ (hM ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · rw [← hM, Finset.mem_image] at hc; obtain ⟨row, _, rfl⟩ := hc; rw [hsupp, h row]; exact hne

theorem isTrivialNeuron_iff_matrix_col_zero {m n : ℕ} {C : NeuralCode n}
    {M : Matrix (Fin m) (Fin n) BoolSemifield} (hM : RepresentsCode M C) (i : Fin n) :
    IsTrivialNeuron C i ↔ ∀ row : Fin m, M row i = 0 := by
  rw [representsCode_def, matrixCode_def] at hM
  exact binary_col_zero_iff M boolVecSupport mem_boolVecSupport_iff hM
    BoolSemifield.eq_zero_or_eq_one boolSemifield_zero_ne_one i

theorem isTrivialNeuron_iff_f2Matrix_col_zero {m n : ℕ} {C : NeuralCode n}
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} (hM : f2MatrixRepresentsCode M C) (i : Fin n) :
    IsTrivialNeuron C i ↔ ∀ row : Fin m, M row i = 0 := by
  rw [f2MatrixRepresentsCode_iff] at hM
  exact binary_col_zero_iff M vecSupport mem_vecSupport_iff hM zmod2_eq_zero_or_one (by decide) i

/-- Four equivalent characterizations of a trivial neuron. -/
theorem isTrivialNeuron_tfae {m n : ℕ} {C : NeuralCode n}
    {M : Matrix (Fin m) (Fin n) BoolSemifield} (hM : RepresentsCode M C) (i : Fin n) :
    List.TFAE [IsTrivialNeuron C i, ∀ row : Fin m, M row i = 0,
      MvPolynomial.X i ∈ vanishingIdeal C, coordFunc C i = 0] := by
  tfae_have 1 ↔ 2 := isTrivialNeuron_iff_matrix_col_zero hM i
  tfae_have 1 ↔ 3 := isTrivialNeuron_iff_X_mem_vanishingIdeal C i
  tfae_have 1 ↔ 4 := isTrivialNeuron_iff_coordFunc_eq_zero C i; tfae_finish

theorem isRedundantTo_iff_forall_mem {n : ℕ} (C : NeuralCode n) {i : Fin n}
    {σ : Finset (Fin n)} (hi : i ∉ σ) : IsRedundantTo C i σ ↔ ∀ c ∈ C, (i ∈ c ↔ σ ⊆ c) := by
  rw [isRedundantTo_iff]
  simp only [hi, not_false_eq_true, true_and, Finset.ext_iff, mem_simpleTrunk_iff, mem_trunk_iff]
  refine ⟨fun h c hc ↦ by simpa [hc] using h c, fun h c ↦ ?_⟩
  by_cases hc : c ∈ C
  · simpa [hc] using h c hc
  · simp [hc]

theorem isRedundantTo_iff_sub_vanishingIdeal {n : ℕ} (C : NeuralCode n) {i : Fin n}
    {σ : Finset (Fin n)} (hi : i ∉ σ) :
    IsRedundantTo C i σ ↔ MvPolynomial.X i - monomialOfSet σ ∈ vanishingIdeal C := by
  rw [isRedundantTo_iff_forall_mem C hi, mem_vanishingIdeal_iff]
  refine forall₂_congr fun c _ ↦ ?_; simp only [map_sub, MvPolynomial.eval_X, codewordVec_apply,
    eval_monomialOfSet, vecProd_codewordVec, sub_eq_zero]
  by_cases h1 : i ∈ c <;> by_cases h2 : σ ⊆ c <;> simp [h1, h2]

theorem isRedundantTo_iff_coordFunc_eq {n : ℕ} (C : NeuralCode n) {i : Fin n}
    {σ : Finset (Fin n)} (hi : i ∉ σ) :
    IsRedundantTo C i σ ↔ coordFunc C i = ∏ j ∈ σ, coordFunc C j := by
  rw [isRedundantTo_iff_sub_vanishingIdeal C hi, ← sub_eq_zero]
  have hprod : ∏ j ∈ σ, coordFunc C j = neuralRingMk C (monomialOfSet σ) := by
    simp [coordFunc_def, neuralRingMk_def, monomialOfSet_def, map_prod]
  rw [hprod, coordFunc_def, neuralRingMk_def, ← map_sub]
  exact (Ideal.Quotient.eq_zero_iff_mem).symm

private theorem binary_col_eq_prod_iff {R : Type*} [CommMonoidWithZero R] {m n : ℕ}
    {C : NeuralCode n} (M : Matrix (Fin m) (Fin n) R) (supp : (Fin n → R) → Finset (Fin n))
    (hsupp : ∀ v i, i ∈ supp v ↔ v i = 1) (hM : Finset.univ.image (fun r ↦ supp (M r)) = C)
    (h01 : ∀ a : R, a = 0 ∨ a = 1) (hne : (0 : R) ≠ 1)
    (hprod : ∀ (v : Fin n → R) (s : Finset (Fin n)), (∏ j ∈ s, v j = 1) ↔ ∀ j ∈ s, v j = 1)
    {i : Fin n} {σ : Finset (Fin n)} (hi : i ∉ σ) :
    IsRedundantTo C i σ ↔ ∀ row : Fin m, M row i = ∏ j ∈ σ, M row j := by
  rw [isRedundantTo_iff_forall_mem C hi]; constructor
  · intro h row; have hiff := h _ (hM ▸ Finset.mem_image_of_mem _ (Finset.mem_univ row))
    simp only [hsupp, Finset.subset_iff] at hiff
    rcases h01 (M row i) with ha | ha <;> rcases h01 (∏ j ∈ σ, M row j) with hb | hb
    · rw [ha, hb]
    · exact absurd (hiff.mpr ((hprod (M row) σ).mp hb)) (by simp [ha, hne])
    · exact absurd ((hprod (M row) σ).mpr (hiff.mp ha)) (by simp [hb, hne])
    · rw [ha, hb]
  · intro h c hc; rw [← hM, Finset.mem_image] at hc; obtain ⟨row, _, rfl⟩ := hc
    simp only [hsupp, Finset.subset_iff, h row, hprod]

private theorem f2_prod_eq_one_iff {n : ℕ} (v : Fin n → ZMod 2) (s : Finset (Fin n)) :
    (∏ j ∈ s, v j = 1) ↔ ∀ j ∈ s, v j = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.forall_mem_insert, ← ih]
    rcases zmod2_eq_zero_or_one (v x) with h | h <;>
      rcases zmod2_eq_zero_or_one (∏ j ∈ s, v j) with p | p <;> simp [h, p]

theorem isRedundantTo_iff_matrix_col_eq {m n : ℕ} {C : NeuralCode n}
    {M : Matrix (Fin m) (Fin n) BoolSemifield} (hM : RepresentsCode M C)
    {i : Fin n} {σ : Finset (Fin n)} (hi : i ∉ σ) :
    IsRedundantTo C i σ ↔ ∀ row : Fin m, M row i = ∏ j ∈ σ, M row j := by
  rw [representsCode_def, matrixCode_def] at hM
  exact binary_col_eq_prod_iff M boolVecSupport mem_boolVecSupport_iff hM
    BoolSemifield.eq_zero_or_eq_one boolSemifield_zero_ne_one
    (fun _ _ ↦ boolSemifield_prod_eq_one_iff) hi

theorem isRedundantTo_iff_f2Matrix_col_eq {m n : ℕ} {C : NeuralCode n}
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} (hM : f2MatrixRepresentsCode M C)
    {i : Fin n} {σ : Finset (Fin n)} (hi : i ∉ σ) :
    IsRedundantTo C i σ ↔ ∀ row : Fin m, M row i = ∏ j ∈ σ, M row j := by
  rw [f2MatrixRepresentsCode_iff] at hM
  exact binary_col_eq_prod_iff M vecSupport mem_vecSupport_iff hM zmod2_eq_zero_or_one
    (by decide) f2_prod_eq_one_iff hi

/-- Four equivalent characterizations of redundancy `IsRedundantTo C i σ`. -/
theorem isRedundantTo_tfae {m n : ℕ} {C : NeuralCode n}
    {M : Matrix (Fin m) (Fin n) BoolSemifield} (hM : RepresentsCode M C)
    {i : Fin n} {σ : Finset (Fin n)} (hi : i ∉ σ) :
    List.TFAE [IsRedundantTo C i σ, ∀ row : Fin m, M row i = ∏ j ∈ σ, M row j,
      MvPolynomial.X i - monomialOfSet σ ∈ vanishingIdeal C,
      coordFunc C i = ∏ j ∈ σ, coordFunc C j] := by
  tfae_have 1 ↔ 2 := isRedundantTo_iff_matrix_col_eq hM hi
  tfae_have 1 ↔ 3 := isRedundantTo_iff_sub_vanishingIdeal C hi
  tfae_have 1 ↔ 4 := isRedundantTo_iff_coordFunc_eq C hi; tfae_finish

/-! ### Running example from Section 2 (`ex:standard1`) -/

private theorem indicator_sum_eq_one {n : ℕ} (J : Ideal (MvPolynomial (Fin n) (ZMod 2)))
    (_hJ : ∀ i : Fin n, MvPolynomial.X i * (1 - MvPolynomial.X i) ∈ J) :
    ∀ s : Finset (Fin n),
      Ideal.Quotient.mk J (∑ c ∈ s.powerset, pseudoMonomial c (s \ c)) = 1 := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp [pseudoMonomial_def, monomialOfSet_def, complMonomialOfSet_def]
  | @insert x s hx ih =>
    have hsplit : (insert x s).powerset = s.powerset ∪ s.powerset.image (insert x) :=
      Finset.powerset_insert s x
    have hdisj : Disjoint s.powerset (s.powerset.image (insert x)) :=
      Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
        obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hc2
        exact hx (Finset.mem_powerset.mp hc1 (Finset.mem_insert_self x c'))
    rw [hsplit, Finset.sum_union hdisj, map_add, Finset.sum_image (fun a ha b hb hab ↦ by
      have ha' : x ∉ a := fun hx' ↦ hx (Finset.mem_powerset.mp ha hx')
      have hb' : x ∉ b := fun hx' ↦ hx (Finset.mem_powerset.mp hb hx')
      exact (Finset.erase_insert ha').symm.trans (congrArg (·.erase x) hab |>.trans
        (Finset.erase_insert hb')))]
    have h1 : ∀ c ∈ s.powerset,
        pseudoMonomial c (insert x s \ c) = (1 - MvPolynomial.X x) * pseudoMonomial c (s \ c) := by
      intro c hc
      have hxc : x ∉ c := fun hx' ↦ hx (Finset.mem_powerset.mp hc hx')
      have hxs : insert x s \ c = insert x (s \ c) := Finset.insert_sdiff_of_notMem _ hxc
      have hxsc : x ∉ s \ c := fun hx' ↦ hx (Finset.mem_sdiff.mp hx').1
      simp only [pseudoMonomial_def, monomialOfSet_def, complMonomialOfSet_def, hxs,
        Finset.prod_insert hxsc]; ring
    have h2 : ∀ c ∈ s.powerset,
        pseudoMonomial (insert x c) (insert x s \ insert x c) =
          MvPolynomial.X x * pseudoMonomial c (s \ c) := by
      intro c hc
      have hxc : x ∉ c := fun hx' ↦ hx (Finset.mem_powerset.mp hc hx')
      have hsdiff : insert x s \ insert x c = s \ c := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨hy, hny⟩ ↦ ⟨hy.resolve_left (fun h ↦ hny (Or.inl h)), fun h ↦ hny (Or.inr h)⟩,
          fun ⟨hy, hny⟩ ↦ ⟨Or.inr hy, fun h ↦ h.elim (fun h' ↦ hx (h' ▸ hy)) hny⟩⟩
      rw [hsdiff, pseudoMonomial_def, monomialOfSet_def, complMonomialOfSet_def,
        Finset.prod_insert hxc]
      simp only [pseudoMonomial_def, monomialOfSet_def, complMonomialOfSet_def]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.mul_sum,
      ← map_add, ← add_mul, sub_add_cancel, one_mul, ih]

/-- Reduction of any polynomial modulo the Boolean relations `xᵢ(1 - xᵢ)`. -/
theorem sub_indicator_sum_mem_booleanIdeal {n : ℕ}
    (J : Ideal (MvPolynomial (Fin n) (ZMod 2)))
    (hJ : ∀ i : Fin n, MvPolynomial.X i * (1 - MvPolynomial.X i) ∈ J)
    (f : MvPolynomial (Fin n) (ZMod 2)) :
    f - ∑ c : Finset (Fin n),
      MvPolynomial.C (MvPolynomial.eval (codewordVec c) f) *
        pseudoMonomial c (Finset.univ \ c) ∈ J := by
  classical
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  induction f using MvPolynomial.induction_on with
  | C a =>
    have hsum : (∑ c : Finset (Fin n), MvPolynomial.C (MvPolynomial.eval (codewordVec c)
        (MvPolynomial.C a)) * pseudoMonomial c (Finset.univ \ c)) =
        MvPolynomial.C a * ∑ c ∈ Finset.univ.powerset, pseudoMonomial c (Finset.univ \ c) := by
      rw [Finset.mul_sum, Finset.powerset_univ]; refine Finset.sum_congr rfl fun c _ ↦ by simp
    rw [hsum, map_mul, indicator_sum_eq_one J hJ Finset.univ, mul_one]
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    rw [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, hp, ← map_mul, Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [map_mul, MvPolynomial.eval_X, codewordVec_apply]
    by_cases hic : i ∈ c
    · simp only [hic, ↓reduceIte, mul_assoc]
      congr 1
      have hidem : Ideal.Quotient.mk J (pseudoMonomial c (Finset.univ \ c) * MvPolynomial.X i) =
          Ideal.Quotient.mk J (pseudoMonomial c (Finset.univ \ c)) := by
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        obtain ⟨q, hq⟩ := (X_dvd_pseudoMonomial_iff i c (Finset.univ \ c)).mpr hic
        have hsq : pseudoMonomial c (Finset.univ \ c) * MvPolynomial.X i -
            pseudoMonomial c (Finset.univ \ c) =
            (-q) * (MvPolynomial.X i * (1 - MvPolynomial.X i)) := by
          rw [hq]; ring
        rw [hsq]; exact Ideal.mul_mem_left _ _ (hJ i)
      rw [← map_mul, hidem]; simp
    · simp only [hic, ↓reduceIte]
      have hkill0 : Ideal.Quotient.mk J (pseudoMonomial c (Finset.univ \ c) * MvPolynomial.X i) =
          0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        obtain ⟨q, hq⟩ := (one_sub_X_dvd_pseudoMonomial_iff i c (Finset.univ \ c)).mpr
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hic⟩)
        have hkill : pseudoMonomial c (Finset.univ \ c) * MvPolynomial.X i =
            q * (MvPolynomial.X i * (1 - MvPolynomial.X i)) := by rw [hq]; ring
        rw [hkill]; exact Ideal.mul_mem_left _ _ (hJ i)
      rw [mul_assoc, ← map_mul, hkill0, mul_zero]; simp

/-- The running 4-neuron code `{∅, {0,1}, {1,2}, {2,3}, {0,1,2}, {1,2,3}, {0,1,2,3}}`. -/
def exampleCode1 : NeuralCode 4 :=
  {∅, {0, 1}, {1, 2}, {2, 3}, {0, 1, 2}, {1, 2, 3}, Finset.univ}

theorem exampleCode1_def :
    exampleCode1 = {∅, {0, 1}, {1, 2}, {2, 3}, {0, 1, 2}, {1, 2, 3}, Finset.univ} := by
  rw [exampleCode1]

theorem mem_exampleCode1_iff {c : Finset (Fin 4)} :
    c ∈ exampleCode1 ↔
      c = ∅ ∨ c = {0, 1} ∨ c = {1, 2} ∨ c = {2, 3} ∨
        c = {0, 1, 2} ∨ c = {1, 2, 3} ∨ c = Finset.univ := by
  simp [exampleCode1]

/-- The 7 × 4 binary matrix representing `exampleCode1`. -/
def exampleMat1 : Matrix (Fin 7) (Fin 4) BoolSemifield :=
  Matrix.of ![
    ![0, 0, 0, 0],
    ![1, 1, 0, 0],
    ![0, 1, 1, 0],
    ![0, 0, 1, 1],
    ![1, 1, 1, 0],
    ![0, 1, 1, 1],
    ![1, 1, 1, 1]
  ]

theorem exampleMat1_def :
    exampleMat1 = Matrix.of ![
      ![0, 0, 0, 0],
      ![1, 1, 0, 0],
      ![0, 1, 1, 0],
      ![0, 0, 1, 1],
      ![1, 1, 1, 0],
      ![0, 1, 1, 1],
      ![1, 1, 1, 1]
    ] := by
  rw [exampleMat1]

@[simp] theorem exampleMat1_apply (i : Fin 7) (j : Fin 4) :
    exampleMat1 i j =
      (![![0, 0, 0, 0], ![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 1],
        ![1, 1, 1, 0], ![0, 1, 1, 1], ![1, 1, 1, 1]] : Fin 7 → Fin 4 → BoolSemifield) i j := by
  rw [exampleMat1]; rfl

theorem representsCode_exampleMat1 : RepresentsCode exampleMat1 exampleCode1 := by
  rw [representsCode_iff, matrixCode_def, exampleCode1, exampleMat1]
  ext c; rw [Finset.mem_image]
  have hrow : ∀ r : Fin 7, boolVecSupport (Matrix.of ![
      ![(0 : BoolSemifield), 0, 0, 0], ![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 1],
      ![1, 1, 1, 0], ![0, 1, 1, 1], ![1, 1, 1, 1]] r) =
      ![∅, {0, 1}, {1, 2}, {2, 3}, {0, 1, 2}, {1, 2, 3}, Finset.univ] r := by
    intro r; ext i; rw [mem_boolVecSupport_iff]
    fin_cases r <;> fin_cases i <;> simp
  simp only [Finset.mem_univ, true_and, hrow, Fin.exists_fin_succ, Fin.isValue,
    IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- Canonical form generators of `exampleCode1`. -/
noncomputable def exampleCode1CFSet : Finset (MvPolynomial (Fin 4) (ZMod 2)) :=
  {pseudoMonomial {3} {2}, pseudoMonomial {0} {1},
    pseudoMonomial {1} {0, 2}, pseudoMonomial {2} {1, 3}}

theorem exampleCode1CFSet_def :
    exampleCode1CFSet =
      {pseudoMonomial {3} {2}, pseudoMonomial {0} {1},
        pseudoMonomial {1} {0, 2}, pseudoMonomial {2} {1, 3}} := by
  rw [exampleCode1CFSet]

/-- Generating set of `vanishingIdeal exampleCode1` consisting of Boolean relations and
canonical-form pseudomonomials. -/
noncomputable def exampleCode1IdealGens : Set (MvPolynomial (Fin 4) (ZMod 2)) :=
  (Set.range fun i : Fin 4 ↦ MvPolynomial.X i * (1 - MvPolynomial.X i)) ∪
    (exampleCode1CFSet : Set (MvPolynomial (Fin 4) (ZMod 2)))

theorem vanishingIdeal_exampleCode1 :
    vanishingIdeal exampleCode1 = Ideal.span exampleCode1IdealGens := by
  apply le_antisymm
  · intro f hf
    have hsub := sub_indicator_sum_mem_booleanIdeal (Ideal.span exampleCode1IdealGens)
      (fun i ↦ Ideal.subset_span (Or.inl ⟨i, rfl⟩)) f
    suffices hsum : ∑ c : Finset (Fin 4), MvPolynomial.C (MvPolynomial.eval (codewordVec c) f) *
        pseudoMonomial c (Finset.univ \ c) ∈ Ideal.span exampleCode1IdealGens by
      have hadd := Ideal.add_mem _ hsub hsum
      simpa using hadd
    refine Ideal.sum_mem _ fun c _ ↦ ?_
    by_cases hc : c ∈ exampleCode1
    · rw [mem_vanishingIdeal_iff.mp hf c hc]; simp
    · refine Ideal.mul_mem_left _ _ ?_
      have hdvd : ∃ p ∈ exampleCode1CFSet, p ∣ pseudoMonomial c (Finset.univ \ c) := by
        have hdisj : Disjoint c (Finset.univ \ c) := disjoint_sdiff_self_right
        by_cases h32 : (3 : Fin 4) ∈ c ∧ (2 : Fin 4) ∉ c
        · exact ⟨pseudoMonomial {3} {2}, by simp [exampleCode1CFSet],
            (pseudoMonomial_dvd_iff hdisj).mpr (by simp [Finset.subset_iff, h32.1, h32.2])⟩
        · by_cases h01 : (0 : Fin 4) ∈ c ∧ (1 : Fin 4) ∉ c
          · exact ⟨pseudoMonomial {0} {1}, by simp [exampleCode1CFSet],
              (pseudoMonomial_dvd_iff hdisj).mpr (by simp [Finset.subset_iff, h01.1, h01.2])⟩
          · by_cases h102 : (1 : Fin 4) ∈ c ∧ (0 : Fin 4) ∉ c ∧ (2 : Fin 4) ∉ c
            · exact ⟨pseudoMonomial {1} {0, 2}, by simp [exampleCode1CFSet],
                (pseudoMonomial_dvd_iff hdisj).mpr
                  (by simp [Finset.subset_iff, h102.1, h102.2.1, h102.2.2])⟩
            · by_cases h213 : (2 : Fin 4) ∈ c ∧ (1 : Fin 4) ∉ c ∧ (3 : Fin 4) ∉ c
              · exact ⟨pseudoMonomial {2} {1, 3}, by simp [exampleCode1CFSet],
                  (pseudoMonomial_dvd_iff hdisj).mpr
                    (by simp [Finset.subset_iff, h213.1, h213.2.1, h213.2.2])⟩
              · exfalso; apply hc
                have ok : ∀ s : Finset (Fin 4),
                    (∀ i, i ∈ c ↔ i ∈ s) → s ∈ exampleCode1 → c ∈ exampleCode1 :=
                  fun _ hs h ↦ (Finset.ext hs).symm ▸ h
                by_cases h0 : (0 : Fin 4) ∈ c <;> by_cases h1 : (1 : Fin 4) ∈ c <;>
                  by_cases h2 : (2 : Fin 4) ∈ c <;> by_cases h3 : (3 : Fin 4) ∈ c
                · exact ok Finset.univ (fun i ↦ by fin_cases i <;> simp [h0, h1, h2, h3])
                    (by simp [exampleCode1])
                · exact ok {0, 1, 2} (fun i ↦ by fin_cases i <;> simp [h0, h1, h2, h3])
                    (by simp [exampleCode1])
                · exact absurd ⟨h3, h2⟩ h32
                · exact ok {0, 1} (fun i ↦ by fin_cases i <;> simp [h0, h1, h2, h3])
                    (by simp [exampleCode1])
                · exact absurd ⟨h0, h1⟩ h01
                · exact absurd ⟨h0, h1⟩ h01
                · exact absurd ⟨h0, h1⟩ h01
                · exact absurd ⟨h0, h1⟩ h01
                · exact ok {1, 2, 3} (fun i ↦ by fin_cases i <;> simp [h0, h1, h2, h3])
                    (by simp [exampleCode1])
                · exact ok {1, 2} (fun i ↦ by fin_cases i <;> simp [h0, h1, h2, h3])
                    (by simp [exampleCode1])
                · exact absurd ⟨h3, h2⟩ h32
                · exact absurd ⟨h1, h0, h2⟩ h102
                · exact ok {2, 3} (fun i ↦ by fin_cases i <;> simp [h0, h1, h2, h3])
                    (by simp [exampleCode1])
                · exact absurd ⟨h2, h1, h3⟩ h213
                · exact absurd ⟨h3, h2⟩ h32
                · exact ok ∅ (fun i ↦ by fin_cases i <;> simp [h0, h1, h2, h3])
                    (by simp [exampleCode1])
      obtain ⟨p, hp, q, hq⟩ := hdvd
      rw [hq]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr hp))
  · rw [Ideal.span_le]
    rintro p (⟨i, rfl⟩ | hp)
    · rw [SetLike.mem_coe, mem_vanishingIdeal_iff]; intro c _; simp only [map_mul, map_sub,
        map_one, MvPolynomial.eval_X, codewordVec_apply]; split_ifs <;> decide
    · rw [SetLike.mem_coe, mem_vanishingIdeal_iff]; intro c hc
      simp only [Finset.mem_coe, exampleCode1CFSet, Finset.mem_insert,
        Finset.mem_singleton] at hp
      simp only [exampleCode1, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hp with rfl | rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [eval_pseudoMonomial]

private theorem exampleCode1_cf_contains {σ τ : Finset (Fin 4)}
    (hd : Disjoint σ τ) (hv : pseudoMonomial σ τ ∈ vanishingIdeal exampleCode1) :
    ∃ p ∈ exampleCode1CFSet, p ∣ pseudoMonomial σ τ := by
  have hvan := mem_vanishingIdeal_iff.mp hv
  have hit : ∀ w ∈ exampleCode1, σ ⊆ w → ∃ j ∈ w, j ∉ σ ∧ j ∈ τ := fun w hw hsub ↦ by
    have hz := hvan w hw
    by_contra hnone
    have hdisj : Disjoint w τ := Finset.disjoint_left.mpr fun j hjw hjτ ↦ by
      by_cases hjs : j ∈ σ
      · exact Finset.disjoint_left.mp hd hjs hjτ
      · exact hnone ⟨j, hjw, hjs, hjτ⟩
    simp [eval_pseudoMonomial, hsub, hdisj] at hz
  have dvd_of_sub {σ₀ τ₀ : Finset (Fin 4)} (hmem : pseudoMonomial σ₀ τ₀ ∈ exampleCode1CFSet)
      (hσ : σ₀ ⊆ σ) (hτ : τ₀ ⊆ τ) : ∃ p ∈ exampleCode1CFSet, p ∣ pseudoMonomial σ τ :=
    ⟨pseudoMonomial σ₀ τ₀, hmem, (pseudoMonomial_dvd_iff hd).mpr ⟨hσ, hτ⟩⟩
  have hmemCF : pseudoMonomial {3} {2} ∈ exampleCode1CFSet ∧
      pseudoMonomial {0} {1} ∈ exampleCode1CFSet ∧
      pseudoMonomial {1} {0, 2} ∈ exampleCode1CFSet ∧
      pseudoMonomial {2} {1, 3} ∈ exampleCode1CFSet := by simp [exampleCode1CFSet]
  by_cases h0 : (0 : Fin 4) ∈ σ <;> by_cases h1 : (1 : Fin 4) ∈ σ <;>
      by_cases h2 : (2 : Fin 4) ∈ σ <;> by_cases h3 : (3 : Fin 4) ∈ σ
  · obtain ⟨j, _, hjn, _⟩ := hit Finset.univ (by simp [exampleCode1]) (Finset.subset_univ _)
    exfalso; apply hjn; fin_cases j <;> assumption
  · obtain ⟨j, _, hjn, _⟩ := hit {0, 1, 2} (by simp [exampleCode1])
      (fun x hx ↦ by fin_cases x <;> simp_all); exfalso; apply hjn; fin_cases j <;> simp_all
  · obtain ⟨j, hjw, hjn, hjτ⟩ := hit Finset.univ (by simp [exampleCode1]) (Finset.subset_univ _)
    have hj2 : j = 2 := by fin_cases hjw <;> simp_all
    exact dvd_of_sub hmemCF.1 (by simp [h3]) (by simp [hj2 ▸ hjτ])
  · obtain ⟨j, _, hjn, _⟩ := hit {0, 1} (by simp [exampleCode1])
      (fun x hx ↦ by fin_cases x <;> simp_all); exfalso; apply hjn; fin_cases j <;> simp_all
  · obtain ⟨j, hjw, hjn, hjτ⟩ := hit Finset.univ (by simp [exampleCode1]) (Finset.subset_univ _)
    have hj1 : j = 1 := by fin_cases hjw <;> simp_all
    exact dvd_of_sub hmemCF.2.1 (by simp [h0]) (by simp [hj1 ▸ hjτ])
  · obtain ⟨j, hjw, hjn, hjτ⟩ := hit {0, 1, 2} (by simp [exampleCode1])
      (fun x hx ↦ by fin_cases x <;> simp_all)
    have hj1 : j = 1 := by fin_cases hjw <;> simp_all
    exact dvd_of_sub hmemCF.2.1 (by simp [h0]) (by simp [hj1 ▸ hjτ])
  · obtain ⟨j, hjw, hjn, hjτ⟩ := hit Finset.univ (by simp [exampleCode1]) (Finset.subset_univ _)
    have h12 : j = 1 ∨ j = 2 := by fin_cases hjw <;> simp_all
    rcases h12 with rfl | rfl
    · exact dvd_of_sub hmemCF.2.1 (by simp [h0]) (by simp [hjτ])
    · exact dvd_of_sub hmemCF.1 (by simp [h3]) (by simp [hjτ])
  · obtain ⟨j, hjw, hjn, hjτ⟩ := hit {0, 1} (by simp [exampleCode1])
      (fun x hx ↦ by fin_cases x <;> simp_all)
    have hj1 : j = 1 := by fin_cases hjw <;> simp_all
    exact dvd_of_sub hmemCF.2.1 (by simp [h0]) (by simp [hj1 ▸ hjτ])
  · obtain ⟨j, _, hjn, _⟩ := hit {1, 2, 3} (by simp [exampleCode1])
      (fun x hx ↦ by fin_cases x <;> simp_all); exfalso; apply hjn; fin_cases j <;> simp_all
  · obtain ⟨j, _, hjn, _⟩ := hit {1, 2} (by simp [exampleCode1])
      (fun x hx ↦ by fin_cases x <;> simp_all); exfalso; apply hjn; fin_cases j <;> simp_all
  · obtain ⟨j, hjw, hjn, hjτ⟩ := hit {1, 2, 3} (by simp [exampleCode1])
      (fun x hx ↦ by fin_cases x <;> simp_all)
    have hj2 : j = 2 := by fin_cases hjw <;> simp_all
    exact dvd_of_sub hmemCF.1 (by simp [h3]) (by simp [hj2 ▸ hjτ])
  · obtain ⟨j₀, hjw₀, hjn₀, hjτ₀⟩ := hit {0, 1} (by simp [exampleCode1])
      (fun x hx ↦ by fin_cases x <;> simp_all)
    obtain ⟨j₂, hjw₂, hjn₂, hjτ₂⟩ := hit {1, 2} (by simp [exampleCode1])
      (fun x hx ↦ by fin_cases x <;> simp_all)
    have hj0 : j₀ = 0 := by fin_cases hjw₀ <;> simp_all
    have hj2 : j₂ = 2 := by fin_cases hjw₂ <;> simp_all
    exact dvd_of_sub hmemCF.2.2.1 (by simp [h1]) (by simp [Finset.insert_subset_iff,
      hj0 ▸ hjτ₀, hj2 ▸ hjτ₂])
  · obtain ⟨j, _, hjn, _⟩ := hit {2, 3} (by simp [exampleCode1])
      (fun x hx ↦ by fin_cases x <;> simp_all); exfalso; apply hjn; fin_cases j <;> simp_all
  · obtain ⟨j₁, hjw₁, hjn₁, hjτ₁⟩ := hit {1, 2} (by simp [exampleCode1])
      (fun x hx ↦ by fin_cases x <;> simp_all)
    obtain ⟨j₃, hjw₃, hjn₃, hjτ₃⟩ := hit {2, 3} (by simp [exampleCode1])
      (fun x hx ↦ by fin_cases x <;> simp_all)
    have hj1 : j₁ = 1 := by fin_cases hjw₁ <;> simp_all
    have hj3 : j₃ = 3 := by fin_cases hjw₃ <;> simp_all
    exact dvd_of_sub hmemCF.2.2.2 (by simp [h2]) (by simp [Finset.insert_subset_iff,
      hj1 ▸ hjτ₁, hj3 ▸ hjτ₃])
  · obtain ⟨j, hjw, hjn, hjτ⟩ := hit {2, 3} (by simp [exampleCode1])
      (fun x hx ↦ by fin_cases x <;> simp_all)
    have hj2 : j = 2 := by fin_cases hjw <;> simp_all
    exact dvd_of_sub hmemCF.1 (by simp [h3]) (by simp [hj2 ▸ hjτ])
  · obtain ⟨j, hjw, _, _⟩ := hit ∅ (by simp [exampleCode1])
      (fun x hx ↦ by exfalso; fin_cases x <;> contradiction)
    exact absurd hjw (Finset.notMem_empty j)

/-- Canonical form of the running four-neuron code `exampleCode1`. -/
theorem canonicalForm_exampleCode1 : canonicalForm exampleCode1 = exampleCode1CFSet := by
  have hvanCF : ∀ p ∈ exampleCode1CFSet, p ∈ vanishingIdeal exampleCode1 := fun p hp ↦ by
    rw [vanishingIdeal_exampleCode1]
    exact Ideal.subset_span (Or.inr hp)
  have hmin : ∀ p ∈ exampleCode1CFSet, ∀ q ∈ exampleCode1CFSet, q ∣ p → p ∣ q := by
    intro p hp q hq hdvd
    simp only [exampleCode1CFSet, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    all_goals first
      | exact dvd_rfl
      | (exfalso; rw [pseudoMonomial_dvd_iff (by decide)] at hdvd; revert hdvd; decide)
  ext p; rw [mem_canonicalForm_iff]; constructor
  · rintro ⟨hsq, hv, hminp⟩
    rcases isSquarefreePseudoMonomial_iff.mp hsq with ⟨σ, τ, hd, rfl⟩
    obtain ⟨q, hq, hdvd⟩ := exampleCode1_cf_contains hd hv
    have hqsq : IsSquarefreePseudoMonomial q := by
      simp only [exampleCode1CFSet, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        exact isSquarefreePseudoMonomial_pseudoMonomial (by decide)
    have hrev := hminp q hqsq (hvanCF q hq) hdvd
    rwa [eq_of_dvd_of_dvd_of_isSquarefreePseudoMonomial
      (isSquarefreePseudoMonomial_pseudoMonomial hd) hqsq hrev hdvd]
  · intro hp
    have hsq : IsSquarefreePseudoMonomial p := by
      simp only [exampleCode1CFSet, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        exact isSquarefreePseudoMonomial_pseudoMonomial (by decide)
    refine ⟨hsq, hvanCF p hp, fun q hqsq hqv hdvd ↦ ?_⟩
    rcases isSquarefreePseudoMonomial_iff.mp hqsq with ⟨σ', τ', hd', rfl⟩
    obtain ⟨r, hr, hrdvd⟩ := exampleCode1_cf_contains hd' hqv
    exact (hmin p hp r hr (hrdvd.trans hdvd)).trans hrdvd

end Papers.arxiv_2603_10837
