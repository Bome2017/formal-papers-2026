module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunho Cha, Jungwoo Lee, "Disjoint Bell
   measurements enable near-projective GHZ certification", arXiv:2606.09947,
   https://arxiv.org/abs/2606.09947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.Algebra.Involution
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Data.Finset.NoncommProd
public import Papers.arxiv_2606_09947.Matching
public import Papers.arxiv_2606_09947.Preliminaries
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.NoncommProd

/-!
# Pauli Operators, GHZ State, Bell Measurements, and One-Test Pass Effect

This module formalizes Sections 2.2–2.3, Section 3.1 (Bell states and Bell-basis measurements),
and Section 4 (operator form of one Bell-matching test and perfect completeness) of Hyunho Cha and
Jungwoo Lee, *Disjoint Bell measurements enable near-projective GHZ certification*
(`arXiv:2606.09947`), reusing `Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow`,
`Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.signProj`, `Cslib.Quantum.bell`,
`Cslib.Quantum.ket`, and `Cslib.Quantum.POVM`.

## Main definitions

* `Papers.arxiv_2606_09947.pauliXAll`, `Papers.arxiv_2606_09947.pauliZZ`,
  `Papers.arxiv_2606_09947.pauliXX`, `Papers.arxiv_2606_09947.pauliXOn`,
  `Papers.arxiv_2606_09947.pauliZOn`: multi-qubit Pauli `X` and `Z` observables (Section 2.2).
* `Papers.arxiv_2606_09947.ghzState`: the `n`-qubit GHZ state `|G_n⟩ = (|0^n⟩ + |1^n⟩) / √2`
  (Section 2.3, Definition 2).
* `Papers.arxiv_2606_09947.bellState`: the four two-qubit Bell states `|Φ±⟩, |Ψ±⟩` (Section 3.1).
* `Papers.arxiv_2606_09947.projZ`, `Papers.arxiv_2606_09947.projX`,
  `Papers.arxiv_2606_09947.piQ`: stabilizers and pass projector `Π_Q` (Section 4).
* `Papers.arxiv_2606_09947.BellMatchingOutcome`, `Papers.arxiv_2606_09947.bellMatchingPOVM`,
  `Papers.arxiv_2606_09947.bmCertAccept`, `Papers.arxiv_2606_09947.bmCertPassEffect`,
  `Papers.arxiv_2606_09947.omegaBM`: the Bell-matching measurement, BM-Cert acceptance rule,
  single-test pass effect, and uniform verification operator `Ω_BM` (Sections 3–4).

## Main results

* `Papers.arxiv_2606_09947.norm_ghzState`, `Papers.arxiv_2606_09947.pauliXAll_mulVec_ghzState`,
  `Papers.arxiv_2606_09947.pauliZZ_mulVec_ghzState`: GHZ normalization and stabilizers.
* `Papers.arxiv_2606_09947.orthonormal_bellState`, `Papers.arxiv_2606_09947.bellState_zz_eigen`,
  `Papers.arxiv_2606_09947.bellState_xx_eigen`: Bell basis and joint `Z⊗Z`, `X⊗X` eigenvalues.
* `Papers.arxiv_2606_09947.bmCertPassEffect_eq_piQ`: Lemma `lem:pass-effect`.
* `Papers.arxiv_2606_09947.piQ_mulVec_ghzState`,
  `Papers.arxiv_2606_09947.hasPerfectCompleteness_omegaBM`: Lemma `lem:perfect-completeness`.
-/

public section

namespace Papers.arxiv_2606_09947

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder InnerProductSpace

section PauliOperators

private theorem bool_zero_eq_false : (0 : Bool) = false := rfl

private theorem bool_false_add (b : Bool) : false + b = b := zero_add b

private theorem bool_true_add (b : Bool) : true + b = !b := by cases b <;> rfl

/-- Indicator bit string `1_S : Fin n → Bool` of a subset `S ⊆ Fin n`. -/
def indicatorBit {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i ↦ decide (i ∈ S)

/-- Coordinate evaluation of `indicatorBit`. -/
theorem indicatorBit_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    indicatorBit S i = decide (i ∈ S) := by rfl

/-- The all-zero bit string `0^n : Fin n → Bool`. -/
def allZero (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Every coordinate of `allZero n` is `false`. -/
@[simp]
theorem allZero_apply (n : ℕ) (i : Fin n) : allZero n i = false := by rfl

/-- The all-one bit string `1^n : Fin n → Bool`. -/
def allOne (n : ℕ) : Fin n → Bool := fun _ ↦ true

/-- Every coordinate of `allOne n` is `true`. -/
@[simp]
theorem allOne_apply (n : ℕ) (i : Fin n) : allOne n i = true := by rfl

/-- Multi-qubit `X` tensor product on a subset `S ⊆ Fin n` (Section 2.2). -/
def pauliXOn {n : ℕ} (S : Finset (Fin n)) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliXPow (indicatorBit S)

/-- Multi-qubit `Z` tensor product on a subset `S ⊆ Fin n` (Section 2.2). -/
noncomputable def pauliZOn {n : ℕ} (S : Finset (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliZPow (indicatorBit S)

/-- Global bit-flip observable `X^{⊗ n} = X_1 X_2 ⋯ X_n` (Section 2.2). -/
def pauliXAll (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliXPow (allOne n)

/-- Two-qubit `Z_i Z_j` observable on `n` qubits (Section 2.2). -/
noncomputable def pauliZZ {n : ℕ} (i j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliZPow (Pi.single i true + Pi.single j true)

/-- Two-qubit `X_i X_j` observable on `n` qubits (Section 3.1). -/
def pauliXX {n : ℕ} (i j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliXPow (Pi.single i true + Pi.single j true)

/-- Single-qubit `X_i` observable on `n` qubits (Section 2.2). -/
def pauliXSingle {n : ℕ} (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliXPow (Pi.single i true)

/-- Action of `pauliXPow a` on a computational basis state `|x⟩`. -/
theorem pauliXPow_mulVec_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (a x : ι → Bool) :
    pauliXPow a *ᵥ (ket x).ofLp = (ket (x + a)).ofLp := by
  ext y
  simp only [Matrix.mulVec, dotProduct, pauliXPow_apply, ket_apply]
  rw [Finset.sum_eq_single x]
  · have hiff : (x = y + a) ↔ (y = x + a) := by
      have hcancel : ∀ u : ι → Bool, u + a + a = u := fun u ↦ by
        ext i; change (u i ^^ a i ^^ a i) = u i; cases u i <;> cases a i <;> rfl
      constructor <;> rintro rfl <;> exact (hcancel _).symm
    simp [hiff]
  · intro z _ hzx
    simp [hzx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Action of `pauliXOn S` on a computational basis state `|x⟩`. -/
theorem pauliXOn_mulVec_ket {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    pauliXOn S *ᵥ (ket x).ofLp = (ket (x + indicatorBit S)).ofLp :=
  pauliXPow_mulVec_ket (indicatorBit S) x

/-- `pauliXOn ∅ = 1`. -/
theorem pauliXOn_empty (n : ℕ) : pauliXOn (∅ : Finset (Fin n)) = 1 := by
  unfold pauliXOn
  have h0 : indicatorBit (∅ : Finset (Fin n)) = 0 := by
    ext i; simp [indicatorBit, bool_zero_eq_false]
  rw [h0, pauliXPow_zero]

/-- `pauliXOn Finset.univ = X^{⊗ n}`. -/
theorem pauliXOn_univ (n : ℕ) : pauliXOn (Finset.univ : Finset (Fin n)) = pauliXAll n := by
  unfold pauliXOn pauliXAll
  congr 1; ext i; simp [indicatorBit]

/-- `pauliXOn S` is Hermitian. -/
theorem isHermitian_pauliXOn {n : ℕ} (S : Finset (Fin n)) : (pauliXOn S).IsHermitian :=
  pauliXPow_isHermitian _

/-- `pauliZOn S` is Hermitian. -/
theorem isHermitian_pauliZOn {n : ℕ} (S : Finset (Fin n)) : (pauliZOn S).IsHermitian :=
  pauliZPow_isHermitian _

/-- Action of `pauliXAll n` on a computational basis state `|x⟩`: flips every bit. -/
theorem pauliXAll_mulVec_ket {n : ℕ} (x : Fin n → Bool) :
    pauliXAll n *ᵥ (ket x).ofLp = (ket (x + allOne n)).ofLp :=
  pauliXPow_mulVec_ket (allOne n) x

/-- Action of `pauliZPow b` on a computational basis state `|x⟩`. -/
theorem pauliZPow_mulVec_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (b x : ι → Bool) :
    pauliZPow b *ᵥ (ket x).ofLp = (signVal (b ⬝ᵥ x) : ℂ) • (ket x).ofLp := by
  ext y
  simp only [Matrix.mulVec, dotProduct, pauliZPow_apply, ket_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x]
  · by_cases h : y = x <;> simp [h]
  · intro z _ hzx
    simp [hzx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- `pauliZOn` on a two-element set `{i, j}` equals `pauliZZ i j`. -/
theorem pauliZOn_pair_eq_pauliZZ {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    pauliZOn ({i, j} : Finset (Fin n)) = pauliZZ i j := by
  unfold pauliZOn pauliZZ
  congr 1
  ext k
  simp only [indicatorBit, Pi.add_apply, Pi.single_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj, bool_zero_eq_false]

/-- `pauliXOn` on a two-element set `{i, j}` equals `pauliXX i j`. -/
theorem pauliXOn_pair_eq_pauliXX {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    pauliXOn ({i, j} : Finset (Fin n)) = pauliXX i j := by
  unfold pauliXOn pauliXX
  congr 1
  ext k
  simp only [indicatorBit, Pi.add_apply, Pi.single_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj, bool_zero_eq_false]

/-- `pauliXOn` on a singleton `{i}` equals `pauliXSingle i`. -/
theorem pauliXOn_singleton {n : ℕ} (i : Fin n) :
    pauliXOn ({i} : Finset (Fin n)) = pauliXSingle i := by
  unfold pauliXOn pauliXSingle
  congr 1
  ext k
  simp only [indicatorBit, Pi.single_apply, Finset.mem_singleton]
  by_cases hk : k = i <;> simp [hk, bool_zero_eq_false]

/-- Dot product `(Pi.single i true + Pi.single j true) ⬝ᵥ x = (x i ^^ x j)`. -/
theorem pair_dotProduct {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    (Pi.single i true + Pi.single j true) ⬝ᵥ x = (x i ^^ x j) := by
  let ei : Fin n → Bool := Pi.single i true
  let ej : Fin n → Bool := Pi.single j true
  change (ei + ej) ⬝ᵥ x = (x i ^^ x j)
  simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin n, ei k * x k = x i := by
    rw [Finset.sum_eq_single i]
    · simp only [ei, Pi.single_eq_same]; cases x i <;> rfl
    · intro k _ hki; simp [ei, hki]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2 : ∑ k : Fin n, ej k * x k = x j := by
    rw [Finset.sum_eq_single j]
    · simp only [ej, Pi.single_eq_same]; cases x j <;> rfl
    · intro k _ hkj; simp [ej, hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h1, h2]
  rfl

/-- Action of `pauliZZ i j` on a computational basis state `|x⟩`: `(-1)^{x_i ⊕ x_j} |x⟩`. -/
theorem pauliZZ_mulVec_ket {n : ℕ} (i j : Fin n) (x : Fin n → Bool) :
    pauliZZ i j *ᵥ (ket x).ofLp = (signVal (x i ^^ x j) : ℂ) • (ket x).ofLp := by
  rw [pauliZZ, pauliZPow_mulVec_ket, pair_dotProduct]

private theorem sum_bool_eq_decide_odd {α : Type*} (s : Finset α) (p : α → Bool) :
    (∑ a ∈ s, p a) = decide (Odd (s.filter fun a ↦ p a = true).card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bool_zero_eq_false]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.filter_insert]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact bool_false_add _
    · have hna : a ∉ s.filter (fun x ↦ p x = true) := fun h ↦ ha (Finset.mem_filter.mp h).1
      simp only [↓reduceIte]
      rw [Finset.card_insert_of_notMem hna, bool_true_add]
      cases Nat.even_or_odd (s.filter fun x ↦ p x = true).card with
      | inl he =>
        have h1 : ¬Odd (s.filter fun x ↦ p x = true).card := Nat.not_odd_iff_even.mpr he
        have h2 : Odd ((s.filter fun x ↦ p x = true).card + 1) := he.add_one
        simp [h1, h2]
      | inr ho =>
        have h2 : ¬Odd ((s.filter fun x ↦ p x = true).card + 1) :=
          Nat.not_odd_iff_even.mpr (ho.add_odd odd_one)
        simp [ho, h2]

/-- Dot product of two indicator bit strings is `true` iff the intersection has odd cardinality. -/
theorem indicatorBit_dotProduct {n : ℕ} (S T : Finset (Fin n)) :
    indicatorBit S ⬝ᵥ indicatorBit T = decide (Odd (S ∩ T).card) := by
  unfold dotProduct
  rw [sum_bool_eq_decide_odd]
  have hset : (Finset.univ.filter fun i : Fin n ↦ indicatorBit S i * indicatorBit T i = true) =
      S ∩ T := by
    ext i
    rw [Finset.mem_filter, Finset.mem_inter]
    simp only [Finset.mem_univ, true_and, indicatorBit]
    change (decide (i ∈ S) && decide (i ∈ T)) = true ↔ i ∈ S ∧ i ∈ T
    simp
  rw [hset]

/-- `pauliZOn S` and `pauliXOn T` commute whenever `|S ∩ T|` is even. -/
theorem commute_pauliZOn_pauliXOn_of_even_inter {n : ℕ} {S T : Finset (Fin n)}
    (heven : Even (S ∩ T).card) : Commute (pauliZOn S) (pauliXOn T) := by
  unfold Commute SemiconjBy pauliZOn pauliXOn
  rw [pauliZPow_mul_pauliXPow, indicatorBit_dotProduct, Finset.inter_comm]
  have hnot : ¬Odd (S ∩ T).card := Nat.not_odd_iff_even.mpr heven
  simp [hnot]

/-- `pauliXOn` is multiplicative on disjoint subsets. -/
theorem pauliXOn_union_of_disjoint {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) :
    pauliXOn (S ∪ T) = pauliXOn S * pauliXOn T := by
  unfold pauliXOn
  rw [pauliXPow_mul]
  congr 1
  ext i
  simp only [indicatorBit, Pi.add_apply, Finset.mem_union]
  by_cases hS : i ∈ S
  · have hT : i ∉ T := Finset.disjoint_left.mp h hS
    simp [hS, hT, bool_zero_eq_false]
  · by_cases hT : i ∈ T <;> simp [hS, hT, bool_zero_eq_false]

/-- All `pauliXOn S` matrices pairwise commute. -/
theorem commute_pauliXOn {n : ℕ} (S T : Finset (Fin n)) :
    Commute (pauliXOn S) (pauliXOn T) := by
  unfold Commute SemiconjBy pauliXOn
  rw [pauliXPow_mul, pauliXPow_mul, add_comm]

/-- Pairwise commutation of `pauliXOn` over any family of subsets. -/
theorem pairwise_commute_pauliXOn {n : ℕ} (F : Finset (Finset (Fin n))) :
    (F : Set (Finset (Fin n))).Pairwise (Function.onFun Commute pauliXOn) :=
  fun x _ y _ _ ↦ commute_pauliXOn x y

/-- All `pauliZOn S` matrices pairwise commute. -/
theorem commute_pauliZOn {n : ℕ} (S T : Finset (Fin n)) :
    Commute (pauliZOn S) (pauliZOn T) := by
  unfold Commute SemiconjBy pauliZOn
  rw [pauliZPow_mul, pauliZPow_mul, add_comm]

/-- Pairwise commutation of `pauliZOn` over any family of subsets. -/
theorem pairwise_commute_pauliZOn {n : ℕ} (F : Finset (Finset (Fin n))) :
    (F : Set (Finset (Fin n))).Pairwise (Function.onFun Commute pauliZOn) :=
  fun x _ y _ _ ↦ commute_pauliZOn x y

/-- Product of `pauliXOn b` over a pairwise-disjoint collection of sets equals `pauliXOn` of
their union. -/
theorem noncommProd_pauliXOn_of_pairwiseDisjoint {n : ℕ} (F : Finset (Finset (Fin n)))
    (hdisj : (F : Set (Finset (Fin n))).PairwiseDisjoint id) :
    F.noncommProd pauliXOn (pairwise_commute_pauliXOn F) =
      pauliXOn (F.biUnion id) := by
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, Finset.biUnion_empty]
    unfold pauliXOn
    have h0 : indicatorBit (∅ : Finset (Fin n)) = 0 := by
      ext i; simp [indicatorBit, bool_zero_eq_false]
    rw [h0, pauliXPow_zero]
  | @insert b F hb ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hb,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert b F))),
      Finset.biUnion_insert, id_eq]
    have hd : Disjoint b (F.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro c hc
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self b F))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hc))
        (fun heq ↦ hb (heq ▸ hc))
    exact (pauliXOn_union_of_disjoint hd).symm

/-- For any quasi-perfect matching `Q`, the product of `X_b` over all blocks `b ∈ Q.blocks`
equals `X^{⊗ n}` (Section 4, proof of Lemma `lem:pass-effect`). -/
theorem noncommProd_pauliXOn_blocks {n : ℕ} (Q : QuasiPerfectMatching (Fin n)) :
    Q.blocks.noncommProd pauliXOn (pairwise_commute_pauliXOn Q.blocks) = pauliXAll n := by
  rw [noncommProd_pauliXOn_of_pairwiseDisjoint Q.blocks Q.pairwiseDisjoint_blocks,
    Q.biUnion_blocks]
  unfold pauliXOn pauliXAll
  congr 1
  ext i
  simp [indicatorBit, allOne]

/-- Every pair `Z_e` (`e ∈ Q.pairs`) commutes with every block `X_b` (`b ∈ Q.blocks`). -/
theorem commute_pauliZOn_pauliXOn_of_mem_pairs_blocks {n : ℕ}
    (Q : QuasiPerfectMatching (Fin n)) {e b : Finset (Fin n)}
    (he : e ∈ Q.pairs) (hb : b ∈ Q.blocks) :
    Commute (pauliZOn e) (pauliXOn b) := by
  apply commute_pauliZOn_pauliXOn_of_even_inter
  by_cases heb : e = b
  · subst heb
    rw [Finset.inter_self, Q.card_eq_two_of_mem_pairs he]
    exact ⟨1, rfl⟩
  · have hd : Disjoint e b := Q.pairwiseDisjoint_blocks
      (Finset.mem_coe.mpr (Q.pairs_subset_blocks he)) (Finset.mem_coe.mpr hb) heb
    rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty]
    exact Even.zero

/-- Every pair `Z_e` (`e ∈ Q.pairs`) commutes with `X^{⊗ n}`. -/
theorem commute_pauliZOn_pauliXAll {n : ℕ} {e : Finset (Fin n)} (he : e.card = 2) :
    Commute (pauliZOn e) (pauliXAll n) := by
  have hall : pauliXAll n = pauliXOn Finset.univ := by
    unfold pauliXAll pauliXOn
    congr 1; ext i; simp [indicatorBit, allOne]
  rw [hall]
  apply commute_pauliZOn_pauliXOn_of_even_inter
  rw [Finset.inter_univ, he]
  exact ⟨1, rfl⟩

end PauliOperators

section GHZAndBellStates

/-- The `n`-qubit GHZ target state `|G_n⟩ = (|0^n⟩ + |1^n⟩) / √2` (Section 2.3, Definition 2). -/
noncomputable def ghzState (n : ℕ) : EuclideanSpace ℂ (Fin n → Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (allZero n) + ket (allOne n))

/-- Coordinate formula for `|G_n⟩`. -/
theorem ghzState_apply (n : ℕ) (x : Fin n → Bool) :
    (ghzState n).ofLp x =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((if x = allZero n then 1 else 0) +
        (if x = allOne n then 1 else 0)) := by
  simp [ghzState, ket_apply, mul_add]

/-- For `n ≥ 1`, `0^n ≠ 1^n`. -/
theorem allZero_ne_allOne {n : ℕ} (hn : 1 ≤ n) : allZero n ≠ allOne n := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  simp [allZero, allOne] at h0

/-- For `n ≥ 1` (in particular `n ≥ 2`), `|G_n⟩` is a unit vector. -/
theorem norm_ghzState {n : ℕ} (hn : 1 ≤ n) : ‖ghzState n‖ = 1 := by
  have hne : allZero n ≠ allOne n := allZero_ne_allOne hn
  have horth : ⟪ket (allZero n), ket (allOne n)⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, ket_apply, Pi.star_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases h1 : x = allOne n
    · subst h1; simp [hne.symm]
    · simp [h1]
  have hsq : ‖ghzState n‖ ^ 2 = 1 := by
    rw [ghzState, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_ket, norm_ket]
    norm_num
  nlinarith [norm_nonneg (ghzState n)]

/-- Stabilizer equation `X^{⊗ n} |G_n⟩ = |G_n⟩` (Section 2.3). -/
theorem pauliXAll_mulVec_ghzState (n : ℕ) :
    pauliXAll n *ᵥ (ghzState n).ofLp = (ghzState n).ofLp := by
  have h0 : allZero n + allOne n = allOne n := by ext i; rfl
  have h1 : allOne n + allOne n = allZero n := by ext i; rfl
  simp only [ghzState, pauliXAll, WithLp.ofLp_smul, WithLp.ofLp_add, Matrix.mulVec_smul,
    Matrix.mulVec_add, pauliXPow_mulVec_ket, h0, h1, add_comm]

/-- Stabilizer equation `Z_i Z_j |G_n⟩ = |G_n⟩` (Section 2.3). -/
theorem pauliZZ_mulVec_ghzState {n : ℕ} (i j : Fin n) :
    pauliZZ i j *ᵥ (ghzState n).ofLp = (ghzState n).ofLp := by
  simp only [ghzState, WithLp.ofLp_smul, WithLp.ofLp_add, Matrix.mulVec_smul, Matrix.mulVec_add,
    pauliZZ_mulVec_ket, allZero, allOne, Bool.xor_self, signVal_false, Complex.ofReal_one, one_smul]

/-- For any pair `e` of size `2`, `Z_e |G_n⟩ = |G_n⟩`. -/
theorem pauliZOn_pair_mulVec_ghzState {n : ℕ} {e : Finset (Fin n)} (he : e.card = 2) :
    pauliZOn e *ᵥ (ghzState n).ofLp = (ghzState n).ofLp := by
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp he
  rw [pauliZOn_pair_eq_pauliZZ hij]
  exact pauliZZ_mulVec_ghzState i j

/-- The four two-qubit Bell states `|Φ⁺⟩, |Φ⁻⟩, |Ψ⁺⟩, |Ψ⁻⟩` indexed by `(z, x) ∈ Bool × Bool`,
where `false ↔ +1` and `true ↔ -1` (Section 3.1). -/
noncomputable def bellState (zx : Bool × Bool) : EuclideanSpace ℂ (Bool × Bool) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (ket (false, zx.1) + (signVal zx.2 : ℂ) • ket (true, !zx.1))

/-- `|Φ⁺⟩ = bellState (false, false)` coincides with `Cslib.Quantum.bell`. -/
theorem bellState_false_false : bellState (false, false) = Cslib.Quantum.bell := by
  apply WithLp.ofLp_injective 2
  ext ⟨b, c⟩
  cases b <;> cases c <;>
    simp [bellState, Cslib.Quantum.bell_apply, ket_apply, signVal_false]

/-- The four two-qubit Bell states form an orthonormal family in `ℂ^{Bool × Bool}` (Section 3.1). -/
theorem orthonormal_bellState : Orthonormal ℂ bellState := by
  rw [orthonormal_iff_ite]
  rintro ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  simp only [dotProduct, bellState, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
    Pi.add_apply, ket_apply, Pi.star_apply, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]
  cases z₁ <;> cases x₁ <;> cases z₂ <;> cases x₂ <;>
    simp [signVal_false, signVal_true, Complex.conj_ofReal] <;>
    ring_nf <;>
    simp [hsq2]

/-- Each Bell state `|Bell(z, x)⟩` is an eigenstate of `Z ⊗ Z` with eigenvalue `signVal z`
(Section 3.1). -/
theorem bellState_zz_eigen (zx : Bool × Bool) :
    (pauliZ ⊗ₖ pauliZ) *ᵥ (bellState zx).ofLp = (signVal zx.1 : ℂ) • (bellState zx).ofLp := by
  ext ⟨b, c⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, pauliZ_apply, bellState,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rcases zx with ⟨z, x⟩
  cases z <;> cases x <;> cases b <;> cases c <;>
    simp [signVal_false, signVal_true]

/-- Each Bell state `|Bell(z, x)⟩` is an eigenstate of `X ⊗ X` with eigenvalue `signVal x`
(Section 3.1). -/
theorem bellState_xx_eigen (zx : Bool × Bool) :
    (pauliX ⊗ₖ pauliX) *ᵥ (bellState zx).ofLp = (signVal zx.2 : ℂ) • (bellState zx).ofLp := by
  ext ⟨b, c⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, pauliX_apply, bellState,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, ket_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rcases zx with ⟨z, x⟩
  cases z <;> cases x <;> cases b <;> cases c <;>
    simp [signVal_false, signVal_true]

end GHZAndBellStates

section ProjectorsAndPOVM

/-- Commuting matrices have commuting sign projectors. -/
theorem commute_signProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : Commute A B) (a b : Bool) :
    Commute (signProj A a) (signProj B b) := by
  have h1 : Commute (signProj A a) B := h.signProj_left a
  exact (h1.symm.signProj_left b).symm

/-- The sign projector of a Hermitian matrix is Hermitian. -/
theorem isHermitian_signProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix ι ι ℂ} (hO : O.IsHermitian) (b : Bool) :
    (signProj O b).IsHermitian := by
  rw [signProj, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hO.eq, Complex.star_def,
    Complex.conj_ofReal]
  have h2 : (starRingEnd ℂ) (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
    rw [map_inv₀, map_ofNat]
  rw [h2]

private theorem isTestEffect_of_hermitian_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hsq : P * P = P) : IsTestEffect P := by
  rw [isTestEffect_iff]
  refine ⟨Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
  · rw [sub_zero]
    have hP : P = Pᴴ * P := by rw [hH.eq, hsq]
    rw [hP]
    exact Matrix.posSemidef_conjTranspose_mul_self P
  · have hH' : (1 - P).IsHermitian := isHermitian_one.sub hH
    have hsq' : (1 - P) * (1 - P) = 1 - P := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsq]
      abel
    have h1P : 1 - P = (1 - P)ᴴ * (1 - P) := by rw [hH'.eq, hsq']
    rw [h1P]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)

/-- A `noncommProd` of pairwise commuting Hermitian matrices is Hermitian. -/
theorem isHermitian_noncommProd {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hcomm : (s : Set α).Pairwise (Function.onFun Commute f))
    (hH : ∀ a ∈ s, (f a).IsHermitian) :
    (s.noncommProd f hcomm).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    exact isHermitian_one
  | @insert a s ha ih =>
    have hcomm' : (s : Set α).Pairwise (Function.onFun Commute f) :=
      hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    have hcomm_a : Commute (f a) (s.noncommProd f hcomm') :=
      Finset.noncommProd_commute s f hcomm' (f a) fun b hb ↦
        hcomm (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb))
          (fun heq ↦ ha (heq ▸ hb))
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      (hH a (Finset.mem_insert_self a s)).eq,
      (ih hcomm' (fun b hb ↦ hH b (Finset.mem_insert_of_mem hb))).eq,
      ← hcomm_a.eq]

private theorem mul_self_noncommProd {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hcomm : (s : Set α).Pairwise (Function.onFun Commute f))
    (hsq : ∀ a ∈ s, f a * f a = f a) :
    s.noncommProd f hcomm * s.noncommProd f hcomm = s.noncommProd f hcomm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Finset.noncommProd_empty]
  | @insert a s ha ih =>
    have hcomm' : (s : Set α).Pairwise (Function.onFun Commute f) :=
      hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    set P := s.noncommProd f hcomm'
    have hcomm_a : Commute (f a) P :=
      Finset.noncommProd_commute s f hcomm' (f a) fun b hb ↦
        hcomm (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb))
          (fun heq ↦ ha (heq ▸ hb))
    have hPsq : P * P = P := ih hcomm' (fun b hb ↦ hsq b (Finset.mem_insert_of_mem hb))
    calc (f a * P) * (f a * P)
        = f a * (P * f a) * P := by simp only [Matrix.mul_assoc]
      _ = f a * (f a * P) * P := by rw [hcomm_a.eq]
      _ = (f a * f a) * (P * P) := by simp only [Matrix.mul_assoc]
      _ = f a * P := by rw [hsq a (Finset.mem_insert_self a s), hPsq]

/-- Pairwise commutation of attached `signProj` matrices. -/
theorem pairwise_commute_attach_signProj {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (A : α → Matrix ι ι ℂ)
    (hcomm : (s : Set α).Pairwise (Function.onFun Commute A)) (x : {a // a ∈ s} → Bool) :
    (s.attach : Set {a // a ∈ s}).Pairwise
      (Function.onFun Commute fun a ↦ signProj (A a.1) (x a)) :=
  fun a _ b _ hab ↦ commute_signProj (hcomm a.2 b.2 (Subtype.coe_ne_coe.mpr hab)) _ _

private theorem sum_noncommProd_signProj {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (s : Finset α) (A : α → Matrix ι ι ℂ)
    (hcomm : (s : Set α).Pairwise (Function.onFun Commute A)) :
    ∑ x : {a // a ∈ s} → Bool,
      s.attach.noncommProd (fun a ↦ signProj (A a.1) (x a))
        (pairwise_commute_attach_signProj s A hcomm x) = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_eq_single (fun a ↦ False.elim (Finset.notMem_empty a.1 a.2))]
    · simp [Finset.noncommProd_empty]
    · intro x _ hx
      exfalso
      apply hx
      ext ⟨a, ha⟩
      exact False.elim (Finset.notMem_empty a ha)
    · intro h; exact absurd (Finset.mem_univ _) h
  | @insert a s ha ih =>
    let e : ({b // b ∈ insert a s} → Bool) ≃ Bool × ({b // b ∈ s} → Bool) :=
      { toFun := fun x ↦ (x ⟨a, Finset.mem_insert_self a s⟩,
          fun b ↦ x ⟨b.1, Finset.mem_insert_of_mem b.2⟩)
        invFun := fun p b ↦ if hb : b.1 = a then p.1
          else p.2 ⟨b.1, (Finset.mem_insert.mp b.2).resolve_left hb⟩
        left_inv := fun x ↦ by
          ext ⟨b, hb⟩
          by_cases hba : b = a
          · subst hba; simp
          · simp [hba]
        right_inv := fun ⟨ba, xs⟩ ↦ by
          apply Prod.ext
          · simp
          · ext ⟨b, hb⟩
            have hba : b ≠ a := fun heq ↦ ha (heq ▸ hb)
            simp [hba] }
    have hcomm' : (s : Set α).Pairwise (Function.onFun Commute A) :=
      hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    rw [Fintype.sum_equiv e _ (fun p ↦ signProj (A a) p.1 *
        s.attach.noncommProd (fun b ↦ signProj (A b.1) (p.2 b))
          (pairwise_commute_attach_signProj s A hcomm' p.2))]
    · rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ih hcomm', mul_one, sum_signProj]
    · intro x
      let emb : {b // b ∈ s} ↪ {b // b ∈ insert a s} :=
        ⟨fun b ↦ ⟨b.1, Finset.mem_insert_of_mem b.2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {x // x ∈ insert a s} → α) h)⟩
      have hatt : (insert a s).attach =
          insert ⟨a, Finset.mem_insert_self a s⟩ (s.attach.map emb) := by
        ext ⟨b, hb⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_map, true_iff]
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨b, hbs⟩, trivial, rfl⟩
      have hnot : (⟨a, Finset.mem_insert_self a s⟩ : {b // b ∈ insert a s}) ∉
          s.attach.map emb := by
        simp only [Finset.mem_map, Finset.mem_attach, true_and, not_exists]
        intro b hba
        have hv : b.1 = a := congrArg Subtype.val hba
        exact ha (hv ▸ b.2)
      let f : {b // b ∈ insert a s} → Matrix ι ι ℂ := fun b ↦ signProj (A b.1) (x b)
      have hf_comm : ((insert ⟨a, Finset.mem_insert_self a s⟩ (s.attach.map emb) :
          Finset {b // b ∈ insert a s}) : Set {b // b ∈ insert a s}).Pairwise
          (Function.onFun Commute f) :=
        fun b₁ _ b₂ _ hne ↦ commute_signProj (hcomm b₁.2 b₂.2 (Subtype.coe_ne_coe.mpr hne)) _ _
      calc (insert a s).attach.noncommProd f
              (pairwise_commute_attach_signProj (insert a s) A hcomm x)
          = (insert ⟨a, Finset.mem_insert_self a s⟩ (s.attach.map emb)).noncommProd f hf_comm :=
            Finset.noncommProd_congr hatt (fun _ _ ↦ rfl) _
        _ = f ⟨a, Finset.mem_insert_self a s⟩ *
              (s.attach.map emb).noncommProd f
                (hf_comm.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))) :=
            Finset.noncommProd_insert_of_notMem _ _ _ hf_comm hnot
        _ = signProj (A a) (e x).1 *
              s.attach.noncommProd (fun b ↦ signProj (A b.1) ((e x).2 b))
                (pairwise_commute_attach_signProj s A hcomm' (e x).2) := by
            congr 1
            exact Finset.noncommProd_map s.attach emb f _

private theorem sum_noncommProd_signProj_parity {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (s : Finset α) (A : α → Matrix ι ι ℂ)
    (hcomm : (s : Set α).Pairwise (Function.onFun Commute A)) (target : Bool) :
    (∑ x : {a // a ∈ s} → Bool with (∑ a : {a // a ∈ s}, x a) = target,
      s.attach.noncommProd (fun a ↦ signProj (A a.1) (x a))
        (pairwise_commute_attach_signProj s A hcomm x)) =
      signProj (s.noncommProd A hcomm) target := by
  induction s using Finset.induction_on generalizing target with
  | empty =>
    rw [Finset.noncommProd_empty]
    cases target
    · have huniq : (Finset.univ.filter fun x : {a // a ∈ (∅ : Finset α)} → Bool ↦
          (∑ a : {a // a ∈ (∅ : Finset α)}, x a) = false) =
          {fun a ↦ False.elim (Finset.notMem_empty a.1 a.2)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; ext ⟨a, ha⟩; exact False.elim (Finset.notMem_empty a ha)
        · rintro rfl; simp [bool_zero_eq_false]
      have hprod1 : (∅ : Finset α).attach.noncommProd
          (fun a ↦ signProj (A a.1) (False.elim (Finset.notMem_empty a.1 a.2)))
          (pairwise_commute_attach_signProj ∅ A hcomm _) = 1 := by
        rw [Finset.noncommProd_congr Finset.attach_empty (fun _ _ ↦ rfl) _]
        exact Finset.noncommProd_empty _ _
      rw [huniq, Finset.sum_singleton, hprod1]
      simp only [signProj, signVal_false, Complex.ofReal_one, one_smul, ← two_smul ℂ, smul_smul]
      norm_num
    · have hempty : (Finset.univ.filter fun x : {a // a ∈ (∅ : Finset α)} → Bool ↦
          (∑ a : {a // a ∈ (∅ : Finset α)}, x a) = true) = ∅ := by
        ext x
        simp [bool_zero_eq_false]
      rw [hempty, Finset.sum_empty]
      simp only [signProj, signVal_true, Complex.ofReal_neg, Complex.ofReal_one, neg_smul,
        one_smul, add_neg_cancel, smul_zero]
  | @insert a s ha ih =>
    have hcomm' : (s : Set α).Pairwise (Function.onFun Commute A) :=
      hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    let e : ({b // b ∈ insert a s} → Bool) ≃ Bool × ({b // b ∈ s} → Bool) :=
      { toFun := fun x ↦ (x ⟨a, Finset.mem_insert_self a s⟩,
          fun b ↦ x ⟨b.1, Finset.mem_insert_of_mem b.2⟩)
        invFun := fun p b ↦ if hb : b.1 = a then p.1
          else p.2 ⟨b.1, (Finset.mem_insert.mp b.2).resolve_left hb⟩
        left_inv := fun x ↦ by
          ext ⟨b, hb⟩
          by_cases hba : b = a
          · subst hba; simp
          · simp [hba]
        right_inv := fun ⟨ba, xs⟩ ↦ by
          apply Prod.ext
          · simp
          · ext ⟨b, hb⟩
            have hba : b ≠ a := fun heq ↦ ha (heq ▸ hb)
            simp [hba] }
    let emb : {b // b ∈ s} ↪ {b // b ∈ insert a s} :=
      ⟨fun b ↦ ⟨b.1, Finset.mem_insert_of_mem b.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {x // x ∈ insert a s} → α) h)⟩
    have hsum_split : ∀ x : {b // b ∈ insert a s} → Bool,
        (∑ b : {b // b ∈ insert a s}, x b) = (e x).1 + ∑ b : {b // b ∈ s}, (e x).2 b := by
      intro x
      have hcard_u : (Finset.univ : Finset {b // b ∈ insert a s}) =
          insert ⟨a, Finset.mem_insert_self a s⟩ (Finset.univ.map emb) := by
        ext ⟨b, hb⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨b, hbs⟩, rfl⟩
      have hnot : (⟨a, Finset.mem_insert_self a s⟩ : {b // b ∈ insert a s}) ∉
          Finset.univ.map emb := by
        simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
        intro b hba
        have hv : b.1 = a := congrArg Subtype.val hba
        exact ha (hv ▸ b.2)
      rw [hcard_u, Finset.sum_insert hnot, Finset.sum_map]
      rfl
    have hprod_split : ∀ x : {b // b ∈ insert a s} → Bool,
        (insert a s).attach.noncommProd (fun b ↦ signProj (A b.1) (x b))
          (pairwise_commute_attach_signProj (insert a s) A hcomm x) =
        signProj (A a) (e x).1 * s.attach.noncommProd (fun b ↦ signProj (A b.1) ((e x).2 b))
          (pairwise_commute_attach_signProj s A hcomm' (e x).2) := by
      intro x
      have hatt : (insert a s).attach =
          insert ⟨a, Finset.mem_insert_self a s⟩ (s.attach.map emb) := by
        ext ⟨b, hb⟩
        simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_map, true_iff]
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨b, hbs⟩, trivial, rfl⟩
      have hnot : (⟨a, Finset.mem_insert_self a s⟩ : {b // b ∈ insert a s}) ∉
          s.attach.map emb := by
        simp only [Finset.mem_map, Finset.mem_attach, true_and, not_exists]
        intro b hba
        have hv : b.1 = a := congrArg Subtype.val hba
        exact ha (hv ▸ b.2)
      let f : {b // b ∈ insert a s} → Matrix ι ι ℂ := fun b ↦ signProj (A b.1) (x b)
      have hf_comm : ((insert ⟨a, Finset.mem_insert_self a s⟩ (s.attach.map emb) :
          Finset {b // b ∈ insert a s}) : Set {b // b ∈ insert a s}).Pairwise
          (Function.onFun Commute f) :=
        fun b₁ _ b₂ _ hne ↦ commute_signProj (hcomm b₁.2 b₂.2 (Subtype.coe_ne_coe.mpr hne)) _ _
      calc (insert a s).attach.noncommProd f
              (pairwise_commute_attach_signProj (insert a s) A hcomm x)
          = (insert ⟨a, Finset.mem_insert_self a s⟩ (s.attach.map emb)).noncommProd f hf_comm :=
            Finset.noncommProd_congr hatt (fun _ _ ↦ rfl) _
        _ = f ⟨a, Finset.mem_insert_self a s⟩ *
              (s.attach.map emb).noncommProd f
                (hf_comm.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))) :=
            Finset.noncommProd_insert_of_notMem _ _ _ hf_comm hnot
        _ = signProj (A a) (e x).1 *
              s.attach.noncommProd (fun b ↦ signProj (A b.1) ((e x).2 b))
                (pairwise_commute_attach_signProj s A hcomm' (e x).2) := by
            congr 1
            exact Finset.noncommProd_map s.attach emb f _
    have hbij :
        (∑ x : {b // b ∈ insert a s} → Bool with (∑ b : {b // b ∈ insert a s}, x b) = target,
          (insert a s).attach.noncommProd (fun b ↦ signProj (A b.1) (x b))
            (pairwise_commute_attach_signProj (insert a s) A hcomm x)) =
        ∑ p : Bool × ({b // b ∈ s} → Bool) with p.1 + (∑ b : {b // b ∈ s}, p.2 b) = target,
          signProj (A a) p.1 * s.attach.noncommProd (fun b ↦ signProj (A b.1) (p.2 b))
            (pairwise_commute_attach_signProj s A hcomm' p.2) := by
      refine Finset.sum_bij (fun x _ ↦ e x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [← hsum_split x]
        exact hx
      · intro x₁ _ x₂ _ h; exact e.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hsum_split (e.symm p), e.apply_symm_apply]
        exact hp
      · intro x _; exact hprod_split x
    rw [hbij, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue : (∑ xs : {b // b ∈ s} → Bool,
        if true + ∑ b : {b // b ∈ s}, xs b = target then
          signProj (A a) true * s.attach.noncommProd (fun b ↦ signProj (A b.1) (xs b))
            (pairwise_commute_attach_signProj s A hcomm' xs)
        else 0) =
        signProj (A a) true * signProj (s.noncommProd A hcomm') (!target) := by
      rw [← ih hcomm' (!target), Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun xs _ ↦ ?_
      have hiff : (true + ∑ b : {b // b ∈ s}, xs b = target) ↔
          ((∑ b : {b // b ∈ s}, xs b) = !target) := by
        cases h : ∑ b : {b // b ∈ s}, xs b <;> cases target <;> decide
      simp only [hiff]
    have hfalse : (∑ xs : {b // b ∈ s} → Bool,
        if false + ∑ b : {b // b ∈ s}, xs b = target then
          signProj (A a) false * s.attach.noncommProd (fun b ↦ signProj (A b.1) (xs b))
            (pairwise_commute_attach_signProj s A hcomm' xs)
        else 0) =
        signProj (A a) false * signProj (s.noncommProd A hcomm') target := by
      rw [← ih hcomm' target, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun xs _ ↦ ?_
      have hiff : (false + ∑ b : {b // b ∈ s}, xs b = target) ↔
          ((∑ b : {b // b ∈ s}, xs b) = target) := by
        cases h : ∑ b : {b // b ∈ s}, xs b <;> cases target <;> decide
      simp only [hiff]
    rw [htrue, hfalse, Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
    set B := s.noncommProd A hcomm'
    simp only [signProj, signVal_true, signVal_false, signVal_not, Complex.ofReal_neg,
      Complex.ofReal_one, neg_smul, one_smul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm,
      smul_mul_assoc, neg_mul, mul_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring

/-- Projector `P^Z_e = (I + Z_i Z_j) / 2` onto the `+1` eigenspace of `Z_e` (Section 4). -/
noncomputable def projZ {n : ℕ} (e : Finset (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  signProj (pauliZOn e) false

/-- Action of `P^Z_e` on a vector `v`. -/
theorem projZ_mulVec {n : ℕ} (e : Finset (Fin n)) (v : (Fin n → Bool) → ℂ) :
    projZ e *ᵥ v = (2⁻¹ : ℂ) • (v + pauliZOn e *ᵥ v) := by
  rw [projZ, signProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, signVal_false, Complex.ofReal_one, one_smul]

/-- Projector `P_X = (I + X^{⊗ n}) / 2` onto the `+1` eigenspace of `X^{⊗ n}` (Section 4). -/
noncomputable def projX (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  signProj (pauliXAll n) false

/-- Action of `P_X` on a vector `v`. -/
theorem projX_mulVec (n : ℕ) (v : (Fin n → Bool) → ℂ) :
    projX n *ᵥ v = (2⁻¹ : ℂ) • (v + pauliXAll n *ᵥ v) := by
  rw [projX, signProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, signVal_false, Complex.ofReal_one, one_smul]

/-- Pairwise commutation of `projZ` factors. -/
theorem commute_projZ {n : ℕ} (e₁ e₂ : Finset (Fin n)) :
    Commute (projZ e₁) (projZ e₂) :=
  commute_signProj (commute_pauliZOn e₁ e₂) false false

/-- Pairwise commutation of `projZ` over any family of subsets. -/
theorem pairwise_commute_projZ {n : ℕ} (F : Finset (Finset (Fin n))) :
    (F : Set (Finset (Fin n))).Pairwise (Function.onFun Commute projZ) :=
  fun e₁ _ e₂ _ _ ↦ commute_projZ e₁ e₂

/-- The BM-Cert projector `Π_Q = P_X ∏_{e ∈ M(Q)} P^Z_e` (Section 4). -/
noncomputable def piQ {n : ℕ} (Q : QuasiPerfectMatching (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  projX n * Q.pairs.noncommProd projZ (pairwise_commute_projZ Q.pairs)

/-- Action of `Π_Q` on a vector `v`. -/
theorem piQ_mulVec {n : ℕ} (Q : QuasiPerfectMatching (Fin n)) (v : (Fin n → Bool) → ℂ) :
    piQ Q *ᵥ v = projX n *ᵥ (Q.pairs.noncommProd projZ (pairwise_commute_projZ Q.pairs) *ᵥ v) := by
  rw [piQ, Matrix.mulVec_mulVec]

/-- `Π_Q` is a test effect (`0 ≤ Π_Q ≤ I`). -/
theorem isTestEffect_piQ {n : ℕ} (Q : QuasiPerfectMatching (Fin n)) :
    IsTestEffect (piQ Q) := by
  have hX_herm : (projX n).IsHermitian := isHermitian_signProj (pauliXPow_isHermitian _) _
  have hX_sq : projX n * projX n = projX n := signProj_mul_self (pauliXPow_mul_self _) _
  have hZ_herm : (Q.pairs.noncommProd projZ (pairwise_commute_projZ Q.pairs)).IsHermitian :=
    isHermitian_noncommProd Q.pairs projZ (pairwise_commute_projZ Q.pairs) fun e _ ↦
      isHermitian_signProj (pauliZPow_isHermitian _) _
  have hZ_sq : Q.pairs.noncommProd projZ (pairwise_commute_projZ Q.pairs) *
      Q.pairs.noncommProd projZ (pairwise_commute_projZ Q.pairs) =
      Q.pairs.noncommProd projZ (pairwise_commute_projZ Q.pairs) :=
    mul_self_noncommProd Q.pairs projZ (pairwise_commute_projZ Q.pairs) fun e _ ↦
      signProj_mul_self (pauliZPow_mul_self _) _
  have hcomm : Commute (projX n) (Q.pairs.noncommProd projZ (pairwise_commute_projZ Q.pairs)) := by
    refine Finset.noncommProd_commute Q.pairs projZ _ (projX n) fun e he ↦ ?_
    exact commute_signProj (commute_pauliZOn_pauliXAll (Q.card_eq_two_of_mem_pairs he)).symm
      false false
  have hH : (piQ Q).IsHermitian := by
    rw [piQ, Matrix.IsHermitian, Matrix.conjTranspose_mul, hX_herm.eq, hZ_herm.eq, ← hcomm.eq]
  have hsq : piQ Q * piQ Q = piQ Q := by
    set PZ := Q.pairs.noncommProd projZ (pairwise_commute_projZ Q.pairs)
    calc (projX n * PZ) * (projX n * PZ)
        = projX n * (PZ * projX n) * PZ := by simp only [Matrix.mul_assoc]
      _ = projX n * (projX n * PZ) * PZ := by rw [hcomm.eq]
      _ = (projX n * projX n) * (PZ * PZ) := by simp only [Matrix.mul_assoc]
      _ = projX n * PZ := by rw [hX_sq, hZ_sq]
  exact isTestEffect_of_hermitian_idempotent hH hsq

/-- Outcome space of the disjoint Bell-basis (plus optional singleton `X`-basis) measurement for
a quasi-perfect matching `Q`: pairwise `Z`-parities `z_e` on `e ∈ M(Q)` and block `X`-parities
`x_b` on all blocks `b ∈ Q.blocks` (`false` encodes `+1`, `true` encodes `-1`) (Section 3.1). -/
abbrev BellMatchingOutcome {n : ℕ} (Q : QuasiPerfectMatching (Fin n)) : Type :=
  ({e // e ∈ Q.pairs} → Bool) × ({b // b ∈ Q.blocks} → Bool)

/-- Effect matrix for outcome `(z, x)` of the Bell-matching measurement associated with `Q`:
`(∏_{e ∈ M(Q)} signProj Z_e z_e) * (∏_{b ∈ blocks(Q)} signProj X_b x_b)`. -/
noncomputable def bellMatchingEffect {n : ℕ} (Q : QuasiPerfectMatching (Fin n))
    (o : BellMatchingOutcome Q) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Q.pairs.attach.noncommProd (fun e ↦ signProj (pauliZOn e.1) (o.1 e))
    (pairwise_commute_attach_signProj Q.pairs pauliZOn (pairwise_commute_pauliZOn Q.pairs) o.1) *
  Q.blocks.attach.noncommProd (fun b ↦ signProj (pauliXOn b.1) (o.2 b))
    (pairwise_commute_attach_signProj Q.blocks pauliXOn (pairwise_commute_pauliXOn Q.blocks) o.2)

/-- Action of `bellMatchingEffect Q o` on a vector `v`. -/
theorem bellMatchingEffect_mulVec {n : ℕ} (Q : QuasiPerfectMatching (Fin n))
    (o : BellMatchingOutcome Q) (v : (Fin n → Bool) → ℂ) :
    bellMatchingEffect Q o *ᵥ v =
      Q.pairs.attach.noncommProd (fun e ↦ signProj (pauliZOn e.1) (o.1 e))
        (pairwise_commute_attach_signProj Q.pairs pauliZOn
          (pairwise_commute_pauliZOn Q.pairs) o.1) *ᵥ
      (Q.blocks.attach.noncommProd (fun b ↦ signProj (pauliXOn b.1) (o.2 b))
        (pairwise_commute_attach_signProj Q.blocks pauliXOn
          (pairwise_commute_pauliXOn Q.blocks) o.2) *ᵥ v) := by
  rw [bellMatchingEffect, Matrix.mulVec_mulVec]

/-- Every Bell-matching measurement outcome effect is positive semidefinite (a projector). -/
theorem posSemidef_bellMatchingEffect {n : ℕ} (Q : QuasiPerfectMatching (Fin n))
    (o : BellMatchingOutcome Q) : (bellMatchingEffect Q o).PosSemidef := by
  let hZ := pairwise_commute_attach_signProj Q.pairs pauliZOn
    (pairwise_commute_pauliZOn Q.pairs) o.1
  let hX := pairwise_commute_attach_signProj Q.blocks pauliXOn
    (pairwise_commute_pauliXOn Q.blocks) o.2
  have hZ_h :
      (Q.pairs.attach.noncommProd (fun e ↦ signProj (pauliZOn e.1) (o.1 e)) hZ).IsHermitian :=
    isHermitian_noncommProd _ _ hZ fun e _ ↦ isHermitian_signProj (pauliZPow_isHermitian _) _
  have hZ_sq : Q.pairs.attach.noncommProd (fun e ↦ signProj (pauliZOn e.1) (o.1 e)) hZ *
      Q.pairs.attach.noncommProd (fun e ↦ signProj (pauliZOn e.1) (o.1 e)) hZ =
      Q.pairs.attach.noncommProd (fun e ↦ signProj (pauliZOn e.1) (o.1 e)) hZ :=
    mul_self_noncommProd _ _ hZ fun e _ ↦ signProj_mul_self (pauliZPow_mul_self _) _
  have hX_h :
      (Q.blocks.attach.noncommProd (fun b ↦ signProj (pauliXOn b.1) (o.2 b)) hX).IsHermitian :=
    isHermitian_noncommProd _ _ hX fun b _ ↦ isHermitian_signProj (pauliXPow_isHermitian _) _
  have hX_sq : Q.blocks.attach.noncommProd (fun b ↦ signProj (pauliXOn b.1) (o.2 b)) hX *
      Q.blocks.attach.noncommProd (fun b ↦ signProj (pauliXOn b.1) (o.2 b)) hX =
      Q.blocks.attach.noncommProd (fun b ↦ signProj (pauliXOn b.1) (o.2 b)) hX :=
    mul_self_noncommProd _ _ hX fun b _ ↦ signProj_mul_self (pauliXPow_mul_self _) _
  have hcomm : Commute
      (Q.pairs.attach.noncommProd (fun e ↦ signProj (pauliZOn e.1) (o.1 e)) hZ)
      (Q.blocks.attach.noncommProd (fun b ↦ signProj (pauliXOn b.1) (o.2 b)) hX) := by
    refine Finset.noncommProd_commute _ _ hX _ fun b _ ↦ ?_
    refine (Finset.noncommProd_commute _ _ hZ _ fun e _ ↦ ?_).symm
    exact commute_signProj (commute_pauliZOn_pauliXOn_of_mem_pairs_blocks Q e.2 b.2).symm _ _
  have hH : (bellMatchingEffect Q o).IsHermitian := by
    rw [bellMatchingEffect, Matrix.IsHermitian, Matrix.conjTranspose_mul, hZ_h.eq, hX_h.eq,
      ← hcomm.eq]
  have hsq : bellMatchingEffect Q o * bellMatchingEffect Q o = bellMatchingEffect Q o := by
    unfold bellMatchingEffect
    set PZ := Q.pairs.attach.noncommProd (fun e ↦ signProj (pauliZOn e.1) (o.1 e)) hZ
    set PX := Q.blocks.attach.noncommProd (fun b ↦ signProj (pauliXOn b.1) (o.2 b)) hX
    calc (PZ * PX) * (PZ * PX) = PZ * (PX * PZ) * PX := by simp only [Matrix.mul_assoc]
      _ = PZ * (PZ * PX) * PX := by rw [hcomm.eq]
      _ = (PZ * PZ) * (PX * PX) := by simp only [Matrix.mul_assoc]
      _ = PZ * PX := by rw [hZ_sq, hX_sq]
  exact (isTestEffect_of_hermitian_idempotent hH hsq).posSemidef

/-- The Bell-matching outcome effects sum to the identity matrix. -/
theorem sum_bellMatchingEffect {n : ℕ} (Q : QuasiPerfectMatching (Fin n)) :
    ∑ o : BellMatchingOutcome Q, bellMatchingEffect Q o = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [bellMatchingEffect]
  have hmul : ∀ z : {e // e ∈ Q.pairs} → Bool,
      (∑ x : {b // b ∈ Q.blocks} → Bool,
        Q.pairs.attach.noncommProd (fun e ↦ signProj (pauliZOn e.1) (z e))
          (pairwise_commute_attach_signProj Q.pairs pauliZOn
            (pairwise_commute_pauliZOn Q.pairs) z) *
        Q.blocks.attach.noncommProd (fun b ↦ signProj (pauliXOn b.1) (x b))
          (pairwise_commute_attach_signProj Q.blocks pauliXOn
            (pairwise_commute_pauliXOn Q.blocks) x)) =
      Q.pairs.attach.noncommProd (fun e ↦ signProj (pauliZOn e.1) (z e))
        (pairwise_commute_attach_signProj Q.pairs pauliZOn
          (pairwise_commute_pauliZOn Q.pairs) z) *
      ∑ x : {b // b ∈ Q.blocks} → Bool,
        Q.blocks.attach.noncommProd (fun b ↦ signProj (pauliXOn b.1) (x b))
          (pairwise_commute_attach_signProj Q.blocks pauliXOn
            (pairwise_commute_pauliXOn Q.blocks) x) :=
    fun _ ↦ (Finset.mul_sum _ _ _).symm
  simp_rw [hmul, sum_noncommProd_signProj Q.blocks pauliXOn (pairwise_commute_pauliXOn Q.blocks),
    mul_one]
  exact sum_noncommProd_signProj Q.pairs pauliZOn (pairwise_commute_pauliZOn Q.pairs)

/-- The projective POVM associated with a quasi-perfect matching `Q` (Section 3.1). -/
noncomputable def bellMatchingPOVM {n : ℕ} (Q : QuasiPerfectMatching (Fin n)) :
    POVM (BellMatchingOutcome Q) (Fin n → Bool) where
  effect := bellMatchingEffect Q
  posSemidef := posSemidef_bellMatchingEffect Q
  sum_effect := sum_bellMatchingEffect Q

/-- Outcome probability of `bellMatchingPOVM Q` on a pure state `|ψ⟩` equals `passProb` of
`bellMatchingEffect Q o` on `|ψ⟩⟨ψ|`. -/
theorem bellMatchingPOVM_prob {n : ℕ} (Q : QuasiPerfectMatching (Fin n))
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) (o : BellMatchingOutcome Q) :
    (bellMatchingPOVM Q).prob ψ o = passProb (bellMatchingEffect Q o) (pureState ψ) := by
  have h1 : ((bellMatchingPOVM Q).prob ψ o : ℂ) =
      star ψ.ofLp ⬝ᵥ (bellMatchingEffect Q o *ᵥ ψ.ofLp) :=
    POVM.ofReal_prob (bellMatchingPOVM Q) ψ o
  have h2 : ⟪ψ, WithLp.toLp 2 (bellMatchingEffect Q o *ᵥ ψ.ofLp)⟫_ℂ =
      star ψ.ofLp ⬝ᵥ (bellMatchingEffect Q o *ᵥ ψ.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [passProb_pureState, h2, ← h1, Complex.ofReal_re]

/-- BM-Cert classical acceptance predicate for matching `Q` (Algorithm 1, lines 337–348):
accept iff `z_e = +1` (`false`) for all pairs `e ∈ M(Q)` and the global `X`-parity
`∏_{b ∈ blocks(Q)} x_b = +1` (XOR sum `= false`). -/
def bmCertAccept {n : ℕ} (Q : QuasiPerfectMatching (Fin n))
    (o : BellMatchingOutcome Q) : Bool :=
  decide ((∀ e, o.1 e = false) ∧ (∑ b : {b // b ∈ Q.blocks}, o.2 b) = false)

/-- Characterization of when BM-Cert accepts an outcome `o`. -/
theorem bmCertAccept_eq_true_iff {n : ℕ} (Q : QuasiPerfectMatching (Fin n))
    (o : BellMatchingOutcome Q) :
    bmCertAccept Q o = true ↔
      (∀ e, o.1 e = false) ∧ (∑ b : {b // b ∈ Q.blocks}, o.2 b) = false := by
  simp [bmCertAccept]

/-- Single-round BM-Cert pass effect obtained by postprocessing `bellMatchingPOVM Q` via
`bmCertAccept Q` (Section 4). -/
noncomputable def bmCertPassEffect {n : ℕ} (Q : QuasiPerfectMatching (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((bellMatchingPOVM Q).map (bmCertAccept Q)).effect true

/-- **Lemma 3 (`lem:pass-effect`)**:
For every quasi-perfect matching `Q`, the pass effect of the BM-Cert measurement with matching `Q`
equals `Π_Q = P_X ∏_{e ∈ M(Q)} P^Z_e`. -/
theorem bmCertPassEffect_eq_piQ {n : ℕ} (Q : QuasiPerfectMatching (Fin n)) :
    bmCertPassEffect Q = piQ Q := by
  rw [bmCertPassEffect, POVM.map_effect]
  change (∑ o : BellMatchingOutcome Q with bmCertAccept Q o = true, bellMatchingEffect Q o) =
    piQ Q
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hsum_z :
      (∑ z : {e // e ∈ Q.pairs} → Bool, ∑ x : {b // b ∈ Q.blocks} → Bool,
        if bmCertAccept Q (z, x) = true then bellMatchingEffect Q (z, x) else 0) =
      ∑ x : {b // b ∈ Q.blocks} → Bool,
        if (∑ b : {b // b ∈ Q.blocks}, x b) = false then
          bellMatchingEffect Q (fun _ ↦ false, x)
        else 0 := by
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hacc : (bmCertAccept Q (fun _ ↦ false, x) = true) ↔
          (∑ b : {b // b ∈ Q.blocks}, x b) = false := by
        simp [bmCertAccept]
      simp only [hacc]
    · intro z _ hz
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hnot : ¬(bmCertAccept Q (z, x) = true) := by
        simp only [bmCertAccept, decide_eq_true_eq]
        rintro ⟨hall, _⟩
        exact hz (funext hall)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum_z]
  simp only [bellMatchingEffect]
  have hfactor :
      (∑ x : {b // b ∈ Q.blocks} → Bool,
        if (∑ b : {b // b ∈ Q.blocks}, x b) = false then
          Q.pairs.attach.noncommProd (fun e ↦ signProj (pauliZOn e.1) false)
            (pairwise_commute_attach_signProj Q.pairs pauliZOn
              (pairwise_commute_pauliZOn Q.pairs) (fun _ ↦ false)) *
          Q.blocks.attach.noncommProd (fun b ↦ signProj (pauliXOn b.1) (x b))
            (pairwise_commute_attach_signProj Q.blocks pauliXOn
              (pairwise_commute_pauliXOn Q.blocks) x)
        else 0) =
      Q.pairs.attach.noncommProd (fun e ↦ signProj (pauliZOn e.1) false)
        (pairwise_commute_attach_signProj Q.pairs pauliZOn
          (pairwise_commute_pauliZOn Q.pairs) (fun _ ↦ false)) *
        ∑ x : {b // b ∈ Q.blocks} → Bool with (∑ b : {b // b ∈ Q.blocks}, x b) = false,
          Q.blocks.attach.noncommProd (fun b ↦ signProj (pauliXOn b.1) (x b))
            (pairwise_commute_attach_signProj Q.blocks pauliXOn
              (pairwise_commute_pauliXOn Q.blocks) x) := by
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hfactor,
    sum_noncommProd_signProj_parity Q.blocks pauliXOn (pairwise_commute_pauliXOn Q.blocks) false,
    noncommProd_pauliXOn_blocks Q]
  have hZeq :
      Q.pairs.attach.noncommProd (fun e ↦ signProj (pauliZOn e.1) false)
        (pairwise_commute_attach_signProj Q.pairs pauliZOn
          (pairwise_commute_pauliZOn Q.pairs) (fun _ ↦ false)) =
      Q.pairs.noncommProd projZ (pairwise_commute_projZ Q.pairs) := by
    refine Finset.noncommProd_bij _ _ _ _ (fun (e : {e // e ∈ Q.pairs}) _ ↦ e.1) ?_ ?_ ?_ ?_
    · intro e _; exact e.2
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he; exact ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩
    · intro e _; rfl
  rw [hZeq]
  change Q.pairs.noncommProd projZ (pairwise_commute_projZ Q.pairs) * projX n =
    projX n * Q.pairs.noncommProd projZ (pairwise_commute_projZ Q.pairs)
  have hcomm : Commute (projX n) (Q.pairs.noncommProd projZ (pairwise_commute_projZ Q.pairs)) := by
    refine Finset.noncommProd_commute Q.pairs projZ _ (projX n) fun e he ↦ ?_
    exact commute_signProj (commute_pauliZOn_pauliXAll (Q.card_eq_two_of_mem_pairs he)).symm
      false false
  exact hcomm.eq.symm

/-- `Π_Q` equals the sum of outcome projectors accepted by `bmCertAccept Q`. -/
theorem piQ_eq_sum_bellMatchingEffect {n : ℕ} (Q : QuasiPerfectMatching (Fin n)) :
    piQ Q = ∑ o : BellMatchingOutcome Q with bmCertAccept Q o = true, bellMatchingEffect Q o := by
  rw [← bmCertPassEffect_eq_piQ, bmCertPassEffect, POVM.map_effect]
  rfl

/-- **Lemma 4 (`lem:perfect-completeness`, part 1)**:
For every quasi-perfect matching `Q`, `Π_Q |G_n⟩ = |G_n⟩`. -/
theorem piQ_mulVec_ghzState {n : ℕ} (Q : QuasiPerfectMatching (Fin n)) :
    piQ Q *ᵥ (ghzState n).ofLp = (ghzState n).ofLp := by
  rw [piQ, ← Matrix.mulVec_mulVec]
  have hZ : Q.pairs.noncommProd projZ (pairwise_commute_projZ Q.pairs) *ᵥ (ghzState n).ofLp =
      (ghzState n).ofLp := by
    refine Finset.noncommProd_induction Q.pairs projZ _
      (fun M ↦ M *ᵥ (ghzState n).ofLp = (ghzState n).ofLp) ?_ (by simp) ?_
    · intro A B hA hB
      rw [← Matrix.mulVec_mulVec, hB, hA]
    · intro e he
      rw [projZ, signProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, pauliZOn_pair_mulVec_ghzState (Q.card_eq_two_of_mem_pairs he)]
      simp only [signVal_false, Complex.ofReal_one, one_smul, ← two_smul ℂ, smul_smul]
      norm_num
  rw [hZ, projX, signProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, pauliXAll_mulVec_ghzState]
  simp only [signVal_false, Complex.ofReal_one, one_smul, ← two_smul ℂ, smul_smul]
  norm_num

/-- **Uniformity of permutation-based sampling (Section 3.2)**:
Sampling a uniformly random permutation `σ` of `Fin n` and pairing consecutive entries produces
the exact uniform distribution over quasi-perfect matchings of `Fin n`. -/
theorem uniformOfFintype_map_ofPerm (n : ℕ) :
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
        QuasiPerfectMatching.ofPerm =
      Cslib.Probability.PMF.uniformOfFintype (QuasiPerfectMatching (Fin n)) := by
  ext Q
  rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _)]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply]
  have hsum_eq :
      (∑ σ : Equiv.Perm (Fin n),
        if Q = QuasiPerfectMatching.ofPerm σ then
          (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)⁻¹
        else 0) =
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          QuasiPerfectMatching.ofPerm σ = Q).card : ENNReal) *
        (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)⁻¹ := by
    have hfilt :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ Q = QuasiPerfectMatching.ofPerm σ) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ QuasiPerfectMatching.ofPerm σ = Q := by
      ext σ; simp [eq_comm]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  have htot :
      Fintype.card (QuasiPerfectMatching (Fin n)) *
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          QuasiPerfectMatching.ofPerm σ = Q).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
    have hpart : ∑ Q' : QuasiPerfectMatching (Fin n),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          QuasiPerfectMatching.ofPerm σ = Q').card =
        Fintype.card (Equiv.Perm (Fin n)) := by
      rw [← Finset.card_biUnion]
      · have hu : Finset.univ.biUnion (fun Q' : QuasiPerfectMatching (Fin n) ↦
            Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
              QuasiPerfectMatching.ofPerm σ = Q') = Finset.univ := by
          ext σ; simp
        rw [hu, Finset.card_univ]
      · intro Q₁ _ Q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    have hconst : ∑ Q' : QuasiPerfectMatching (Fin n),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          QuasiPerfectMatching.ofPerm σ = Q').card =
        Fintype.card (QuasiPerfectMatching (Fin n)) *
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            QuasiPerfectMatching.ofPerm σ = Q).card := by
      have heq : ∀ Q' ∈ (Finset.univ : Finset (QuasiPerfectMatching (Fin n))),
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            QuasiPerfectMatching.ofPerm σ = Q').card =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
            QuasiPerfectMatching.ofPerm σ = Q).card := fun Q' _ ↦
        QuasiPerfectMatching.card_fiber_ofPerm_eq Q' Q
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← hconst, hpart]
  have hfib_pos : 0 < (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      QuasiPerfectMatching.ofPerm σ = Q).card := by
    have hperm_pos : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    by_contra h0
    have hzero : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        QuasiPerfectMatching.ofPerm σ = Q).card = 0 := by omega
    rw [hzero, mul_zero] at htot
    omega
  have hfib_ne0 : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      QuasiPerfectMatching.ofPerm σ = Q).card : ENNReal) ≠ 0 := by
    exact_mod_cast hfib_pos.ne'
  have hfib_top : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
      QuasiPerfectMatching.ofPerm σ = Q).card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← htot, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by
    exact_mod_cast (QuasiPerfectMatching.card_quasiPerfectMatching_pos n).ne'))
    (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, mul_comm ((Finset.univ.filter _).card : ENNReal), mul_assoc,
    ENNReal.mul_inv_cancel hfib_ne0 hfib_top, mul_one]

/-- The uniform BM-Cert verification operator `Ω_BM = E_Q Π_Q` (Section 4). -/
noncomputable def omegaBM (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  verificationMixture (Cslib.Probability.PMF.uniformOfFintype (QuasiPerfectMatching (Fin n))) piQ

/-- Explicit uniform-average formula for `Ω_BM`. -/
theorem omegaBM_eq_avg (n : ℕ) :
    omegaBM n = ((Fintype.card (QuasiPerfectMatching (Fin n)) : ℂ)⁻¹) •
      ∑ Q : QuasiPerfectMatching (Fin n), piQ Q :=
  verificationMixture_uniformOfFintype piQ

/-- `Ω_BM` is a valid test effect (`0 ≤ Ω_BM ≤ I`). -/
theorem isTestEffect_omegaBM (n : ℕ) : IsTestEffect (omegaBM n) :=
  isTestEffect_verificationMixture _ _ fun Q ↦ isTestEffect_piQ Q

/-- **Lemma 4 (`lem:perfect-completeness`, part 2)**:
BM-Cert has perfect completeness for `|G_n⟩`: `Ω_BM |G_n⟩ = |G_n⟩`. -/
theorem hasPerfectCompleteness_omegaBM (n : ℕ) :
    HasPerfectCompleteness (omegaBM n) (ghzState n) :=
  hasPerfectCompleteness_verificationMixture _ _ _ fun Q ↦
    hasPerfectCompleteness_of_mulVec (piQ_mulVec_ghzState Q)

end ProjectorsAndPOVM

end Papers.arxiv_2606_09947
