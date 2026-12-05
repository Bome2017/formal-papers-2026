module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouzhen Gu, Lily Wang, Aleksander Kubica,
   "A polynomial-time approximation scheme for minimum-weight decoding of topological codes",
   arXiv:2606.18145, https://arxiv.org/abs/2606.18145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import PaperLib.InformationTheory.Coding.CSSCode.ToricCode
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2D Topological Translationally Invariant (TTI) Stabilizer Codes

This file formalizes the stabilizer code framework from Section 2 (`sec:prelim`) of
Gu–Wang–Kubica (`arXiv:2606.18145`), building directly on
`PaperLib.InformationTheory.Coding.StabilizerCode` (`PauliOp`, `StabilizerCode`) and
`PaperLib.InformationTheory.Coding.CSSCode.toricCode2D`.

## Main definitions

* `Site L`, `Plaquette L`, `plaquetteVertices`, `IsAdjPlaquette`: vertices, plaquettes, and dual
  adjacency on the periodic `L × L` square torus `ZMod L × ZMod L`.
* `PauliError L q`, `errorSupport`, `errorWeight`, `restrictError`: binary symplectic Pauli errors
  `Qubit L q → ZMod 2 × ZMod 2`, their qubit support, Pauli weight, and spatial restriction.
* `Code2DTTI L q p₀`: a coarse-grained 2D TTI stabilizer code on `ZMod L × ZMod L` with `q` qubits
  per site and `p₀` stabilizer generators per plaquette, built on a genuine `StabilizerCode` with
  translation invariance, plaquette locality, local excitation transport, and single-plaquette
  neutral-syndrome annihilation.
* `toricCode2DTTI L`: Kitaev's 2D toric code in the plaquette-local 2D TTI representation
  (`q = 2`, `p₀ = 2`, `w = 4`).

## Main results

* `errorWeight_eq_pauliOp_weight`: `errorWeight e = (PauliOp.ofLocalFactors 0 e).weight` and
  `errorWeight e = hammingNorm e`.
* `card_syndrome_le_mul_weight`: `|syndrome e| ≤ w * |e|` when each qubit lies in the support of
  at most `w` stabilizer generators.
* `exists_equiv_supported_on_region`: any valid syndrome supported on a dual-connected region `J`
  of plaquettes is realized by an error supported on the vertices of `J`.
* `toricCode2DTTI_syndrome_eq_toricCode2D`: exact bridge between `toricCode2DTTI L` and
  `QuantumCoding.CSSCode.toricCode2D L`.
-/

public section

namespace Papers.arxiv_2606_18145

open InformationTheory.Coding

/-! ### 1. Periodic square lattice geometry -/

/-- A vertex (site) on the periodic `L × L` square lattice `ZMod L × ZMod L`. -/
abbrev Site (L : ℕ) := ZMod L × ZMod L

/-- A plaquette (face) on the periodic `L × L` square lattice `ZMod L × ZMod L`.
Plaquette `(x, y)` has corners `(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)`. -/
abbrev Plaquette (L : ℕ) := ZMod L × ZMod L

/-- A qubit index `(v, j)` consisting of a lattice site `v` and an on-site index `j : Fin q`. -/
abbrev Qubit (L q : ℕ) := Site L × Fin q

/-- A stabilizer generator index `(p, k)` consisting of a plaquette `p` and generator type `k`. -/
abbrev StabIdx (L p₀ : ℕ) := Plaquette L × Fin p₀

/-- The four corner vertices of plaquette `(x, y)`. -/
def plaquetteVertices {L : ℕ} (p : Plaquette L) : Finset (Site L) :=
  {(p.1, p.2), (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)}

/-- Membership characterization for `plaquetteVertices`. -/
theorem mem_plaquetteVertices {L : ℕ} {p : Plaquette L} {v : Site L} :
    v ∈ plaquetteVertices p ↔
      (v.1 = p.1 ∨ v.1 = p.1 + 1) ∧ (v.2 = p.2 ∨ v.2 = p.2 + 1) := by
  simp only [plaquetteVertices, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  tauto

/-- Every plaquette has at most `4` corner vertices. -/
theorem card_plaquetteVertices_le {L : ℕ} (p : Plaquette L) :
    (plaquetteVertices p).card ≤ 4 := by
  unfold plaquetteVertices
  calc ({(p.1, p.2), (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)} : Finset (Site L)).card
      ≤ ({(p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)} : Finset (Site L)).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ ({(p.1, p.2 + 1), (p.1 + 1, p.2 + 1)} : Finset (Site L)).card + 1 + 1 := by
        gcongr; exact Finset.card_insert_le _ _
    _ ≤ ({(p.1 + 1, p.2 + 1)} : Finset (Site L)).card + 1 + 1 + 1 := by
        gcongr; exact Finset.card_insert_le _ _
    _ = 4 := by simp

/-- Two plaquettes are adjacent on the dual square lattice if they differ by `±1` in one
coordinate and agree in the other. -/
@[expose] def IsAdjPlaquette {L : ℕ} (p₁ p₂ : Plaquette L) : Prop :=
  ((p₂.1 = p₁.1 + 1 ∨ p₂.1 = p₁.1 - 1) ∧ p₂.2 = p₁.2) ∨
    (p₂.1 = p₁.1 ∧ (p₂.2 = p₁.2 + 1 ∨ p₂.2 = p₁.2 - 1))

/-- Symmetry of plaquette adjacency. -/
theorem IsAdjPlaquette.symm {L : ℕ} {p₁ p₂ : Plaquette L} (h : IsAdjPlaquette p₁ p₂) :
    IsAdjPlaquette p₂ p₁ := by
  rcases h with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
  · left; refine ⟨Or.inr ?_, h2.symm⟩; rw [h1]; ring
  · left; refine ⟨Or.inl ?_, h2.symm⟩; rw [h1]; ring
  · right; refine ⟨h1.symm, Or.inr ?_⟩; rw [h2]; ring
  · right; refine ⟨h1.symm, Or.inl ?_⟩; rw [h2]; ring

/-- Plaquette `(x + 1, y)` is adjacent to `(x, y)`. -/
theorem isAdjPlaquette_add_one_fst {L : ℕ} (x y : ZMod L) :
    IsAdjPlaquette (x, y) (x + 1, y) := Or.inl ⟨Or.inl rfl, rfl⟩

/-- Plaquette `(x - 1, y)` is adjacent to `(x, y)`. -/
theorem isAdjPlaquette_sub_one_fst {L : ℕ} (x y : ZMod L) :
    IsAdjPlaquette (x, y) (x - 1, y) := Or.inl ⟨Or.inr rfl, rfl⟩

/-- Plaquette `(x, y + 1)` is adjacent to `(x, y)`. -/
theorem isAdjPlaquette_add_one_snd {L : ℕ} (x y : ZMod L) :
    IsAdjPlaquette (x, y) (x, y + 1) := Or.inr ⟨rfl, Or.inl rfl⟩

/-- Plaquette `(x, y - 1)` is adjacent to `(x, y)`. -/
theorem isAdjPlaquette_sub_one_snd {L : ℕ} (x y : ZMod L) :
    IsAdjPlaquette (x, y) (x, y - 1) := Or.inr ⟨rfl, Or.inr rfl⟩

/-- Adjacent plaquettes together touch at most `6` vertices. -/
theorem card_union_plaquetteVertices_of_adj {L : ℕ} {p₁ p₂ : Plaquette L}
    (h : IsAdjPlaquette p₁ p₂) :
    (plaquetteVertices p₁ ∪ plaquetteVertices p₂).card ≤ 6 := by
  have h6 : ∀ a b c d e f : Site L, ({a, b, c, d, e, f} : Finset (Site L)).card ≤ 6 :=
    fun _ _ _ _ _ _ ↦
    (Finset.card_insert_le ..).trans <| Nat.add_le_add_right ((Finset.card_insert_le ..).trans <|
      Nat.add_le_add_right ((Finset.card_insert_le ..).trans <| Nat.add_le_add_right
        ((Finset.card_insert_le ..).trans <| Nat.add_le_add_right
          ((Finset.card_insert_le ..).trans (by simp)) 1) 1) 1) 1
  rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
  dsimp only [IsAdjPlaquette] at h
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · subst y₂; rcases hx with rfl | rfl
    · refine (Finset.card_le_card (t := {(x₁, y₁), (x₁ + 1, y₁), (x₁, y₁ + 1), (x₁ + 1, y₁ + 1),
        (x₁ + 1 + 1, y₁), (x₁ + 1 + 1, y₁ + 1)}) fun v hv ↦ ?_).trans (h6 ..)
      simp only [Finset.mem_union, plaquetteVertices, Finset.mem_insert, Finset.mem_singleton]
        at hv ⊢
      tauto
    · refine (Finset.card_le_card (t := {(x₁, y₁), (x₁ + 1, y₁), (x₁, y₁ + 1), (x₁ + 1, y₁ + 1),
        (x₁ - 1, y₁), (x₁ - 1, y₁ + 1)}) fun v hv ↦ ?_).trans (h6 ..)
      simp only [Finset.mem_union, plaquetteVertices, Finset.mem_insert, Finset.mem_singleton,
        sub_add_cancel] at hv ⊢
      tauto
  · subst x₂; rcases hy with rfl | rfl
    · refine (Finset.card_le_card (t := {(x₁, y₁), (x₁ + 1, y₁), (x₁, y₁ + 1), (x₁ + 1, y₁ + 1),
        (x₁, y₁ + 1 + 1), (x₁ + 1, y₁ + 1 + 1)}) fun v hv ↦ ?_).trans (h6 ..)
      simp only [Finset.mem_union, plaquetteVertices, Finset.mem_insert, Finset.mem_singleton]
        at hv ⊢
      tauto
    · refine (Finset.card_le_card (t := {(x₁, y₁), (x₁ + 1, y₁), (x₁, y₁ + 1), (x₁ + 1, y₁ + 1),
        (x₁, y₁ - 1), (x₁ + 1, y₁ - 1)}) fun v hv ↦ ?_).trans (h6 ..)
      simp only [Finset.mem_union, plaquetteVertices, Finset.mem_insert, Finset.mem_singleton,
        sub_add_cancel] at hv ⊢
      tauto

/-- All qubits situated on a finite set of lattice sites `S`. -/
def siteQubits {L : ℕ} (q : ℕ) (S : Finset (Site L)) : Finset (Qubit L q) :=
  S ×ˢ (Finset.univ : Finset (Fin q))

/-- Membership in `siteQubits`. -/
@[simp]
theorem mem_siteQubits {L q : ℕ} {S : Finset (Site L)} {i : Qubit L q} :
    i ∈ siteQubits q S ↔ i.1 ∈ S := by
  simp [siteQubits]

/-- Cardinality of `siteQubits`. -/
@[simp]
theorem card_siteQubits {L q : ℕ} (S : Finset (Site L)) :
    (siteQubits q S).card = S.card * q := by
  simp [siteQubits]

/-- All vertices belonging to any plaquette in a set `J`. -/
def regionVertices {L : ℕ} (J : Finset (Plaquette L)) : Finset (Site L) :=
  J.biUnion plaquetteVertices

/-- Membership in `regionVertices`. -/
@[simp]
theorem mem_regionVertices {L : ℕ} {J : Finset (Plaquette L)} {v : Site L} :
    v ∈ regionVertices J ↔ ∃ p ∈ J, v ∈ plaquetteVertices p := by
  simp [regionVertices]

/-! ### 2. Symplectic Pauli errors, support, weight, and restriction -/

/-- A binary symplectic Pauli error `i ↦ (x_i, z_i)` on the `L × L` lattice with `q` qubits per
site, matching `PauliOp.symplecticVec` in `PaperLib.InformationTheory.Coding.StabilizerCode`. -/
abbrev PauliError (L q : ℕ) := Qubit L q → ZMod 2 × ZMod 2

/-- A binary syndrome vector on the `L × L` lattice with `p₀` stabilizer generators per
plaquette. -/
abbrev Syndrome (L p₀ : ℕ) := StabIdx L p₀ → ZMod 2

/-- The qubit support of a Pauli error `e`: all qubits with nontrivial `X` or `Z` component. -/
def errorSupport {L q : ℕ} [NeZero L] (e : PauliError L q) : Finset (Qubit L q) :=
  Finset.univ.filter fun i ↦ e i ≠ 0

/-- Membership in `errorSupport`. -/
@[simp]
theorem mem_errorSupport {L q : ℕ} [NeZero L] {e : PauliError L q} {i : Qubit L q} :
    i ∈ errorSupport e ↔ e i ≠ 0 := by
  simp [errorSupport]

/-- The Pauli weight `|e|` of an error `e`, i.e., the cardinality of its qubit support. -/
def errorWeight {L q : ℕ} [NeZero L] (e : PauliError L q) : ℕ :=
  (errorSupport e).card

/-- Cardinality of `errorSupport e` equals `errorWeight e`. -/
@[simp]
theorem card_errorSupport {L q : ℕ} [NeZero L] (e : PauliError L q) :
    (errorSupport e).card = errorWeight e := by
  unfold errorWeight; rfl

/-- `errorWeight` agrees with `PauliOp.weight` of `PauliOp.ofLocalFactors 0 e` and with
`hammingNorm e`. -/
theorem errorWeight_eq_pauliOp_weight {L q : ℕ} [NeZero L] (e : PauliError L q) :
    errorWeight e = (PauliOp.ofLocalFactors 0 e).weight ∧ errorWeight e = hammingNorm e := by
  have h1 : errorWeight e = hammingNorm e := by
    rw [errorWeight, hammingNorm]; congr 1
  have h2 : (PauliOp.ofLocalFactors 0 e).weight = hammingNorm e := by
    rw [PauliOp.weight_eq_hammingNorm, PauliOp.symplecticVec_ofLocalFactors]
  exact ⟨h1.trans h2.symm, h1⟩

/-- The support of the zero error is empty. -/
@[simp]
theorem errorSupport_zero {L q : ℕ} [NeZero L] :
    errorSupport (0 : PauliError L q) = ∅ := by
  ext i; simp

/-- The weight of the zero error is `0`. -/
@[simp]
theorem errorWeight_zero {L q : ℕ} [NeZero L] :
    errorWeight (0 : PauliError L q) = 0 := by
  simp [errorWeight]

/-- An error has weight `0` iff it is `0`. -/
theorem errorWeight_eq_zero_iff {L q : ℕ} [NeZero L] {e : PauliError L q} :
    errorWeight e = 0 ↔ e = 0 := by
  rw [(errorWeight_eq_pauliOp_weight e).2, hammingNorm_eq_zero]

/-- Every binary symplectic vector satisfies `e + e = 0`. -/
theorem pauliError_add_self {L q : ℕ} (e : PauliError L q) : e + e = 0 := by
  funext i
  exact Prod.ext (CharTwo.add_self_eq_zero (e i).1) (CharTwo.add_self_eq_zero (e i).2)

/-- Every syndrome vector satisfies `σ + σ = 0`. -/
theorem syndrome_add_self {L p₀ : ℕ} (σ : Syndrome L p₀) : σ + σ = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (σ i)

/-- Support of a sum is contained in the union of supports. -/
theorem errorSupport_add_subset {L q : ℕ} [NeZero L] (e₁ e₂ : PauliError L q) :
    errorSupport (e₁ + e₂) ⊆ errorSupport e₁ ∪ errorSupport e₂ := by
  intro i hi
  simp only [mem_errorSupport, Finset.mem_union, Pi.add_apply] at hi ⊢
  by_contra h
  push Not at h
  exact hi (by simp [h.1, h.2])

/-- Triangle inequality for Pauli weight: `|e₁ + e₂| ≤ |e₁| + |e₂|`. -/
theorem errorWeight_add_le {L q : ℕ} [NeZero L] (e₁ e₂ : PauliError L q) :
    errorWeight (e₁ + e₂) ≤ errorWeight e₁ + errorWeight e₂ :=
  (Finset.card_le_card (errorSupport_add_subset e₁ e₂)).trans (Finset.card_union_le _ _)

/-- Support of a finite sum is contained in the union of supports. -/
theorem errorSupport_sum_subset {α : Type*} {L q : ℕ} [NeZero L]
    (s : Finset α) (f : α → PauliError L q) :
    errorSupport (∑ a ∈ s, f a) ⊆ s.biUnion fun a ↦ errorSupport (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    exact (errorSupport_add_subset _ _).trans (Finset.union_subset_union_right ih)

/-- Subadditivity of Pauli weight over finite sums. -/
theorem errorWeight_sum_le {α : Type*} {L q : ℕ} [NeZero L]
    (s : Finset α) (f : α → PauliError L q) :
    errorWeight (∑ a ∈ s, f a) ≤ ∑ a ∈ s, errorWeight (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (errorWeight_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- If two errors have disjoint supports, their sum has support equal to the union of supports. -/
theorem errorSupport_add_of_disjoint {L q : ℕ} [NeZero L] {e₁ e₂ : PauliError L q}
    (h : Disjoint (errorSupport e₁) (errorSupport e₂)) :
    errorSupport (e₁ + e₂) = errorSupport e₁ ∪ errorSupport e₂ := by
  apply Finset.Subset.antisymm (errorSupport_add_subset e₁ e₂)
  intro i hi
  simp only [Finset.mem_union, mem_errorSupport, Pi.add_apply] at hi ⊢
  rcases hi with h1 | h2
  · have h20 : e₂ i = 0 := by
      have := Finset.disjoint_left.mp h (mem_errorSupport.mpr h1)
      simpa using this
    simpa [h20] using h1
  · have h10 : e₁ i = 0 := by
      have := Finset.disjoint_right.mp h (mem_errorSupport.mpr h2)
      simpa using this
    simpa [h10] using h2

/-- If two errors have disjoint supports, the weight of their sum is the sum of their weights. -/
theorem errorWeight_add_of_disjoint {L q : ℕ} [NeZero L] {e₁ e₂ : PauliError L q}
    (h : Disjoint (errorSupport e₁) (errorSupport e₂)) :
    errorWeight (e₁ + e₂) = errorWeight e₁ + errorWeight e₂ := by
  rw [errorWeight, errorSupport_add_of_disjoint h, Finset.card_union_of_disjoint h]
  rfl

/-- Restriction of a Pauli error to a subset `A` of qubits. -/
@[expose] def restrictError {L q : ℕ} (A : Finset (Qubit L q)) (e : PauliError L q) :
    PauliError L q :=
  fun i ↦ if i ∈ A then e i else 0

/-- Evaluation of `restrictError` on a qubit inside `A`. -/
@[simp]
theorem restrictError_apply_of_mem {L q : ℕ} {A : Finset (Qubit L q)} {e : PauliError L q}
    {i : Qubit L q} (hi : i ∈ A) : restrictError A e i = e i := by simp [restrictError, hi]

/-- Evaluation of `restrictError` on a qubit outside `A`. -/
@[simp]
theorem restrictError_apply_of_notMem {L q : ℕ} {A : Finset (Qubit L q)} {e : PauliError L q}
    {i : Qubit L q} (hi : i ∉ A) : restrictError A e i = 0 := by simp [restrictError, hi]

/-- Restriction is additive. -/
theorem restrictError_add {L q : ℕ} (A : Finset (Qubit L q)) (e₁ e₂ : PauliError L q) :
    restrictError A (e₁ + e₂) = restrictError A e₁ + restrictError A e₂ := by
  funext i
  simp only [restrictError, Pi.add_apply]
  split_ifs <;> simp

/-- Support of a restricted error is the intersection with `A`. -/
@[simp]
theorem errorSupport_restrictError {L q : ℕ} [NeZero L]
    (A : Finset (Qubit L q)) (e : PauliError L q) :
    errorSupport (restrictError A e) = errorSupport e ∩ A := by
  ext i
  simp only [mem_errorSupport, Finset.mem_inter, restrictError]
  by_cases hi : i ∈ A <;> simp [hi]

/-- Restriction to `A` has support contained in `A`. -/
theorem errorSupport_restrictError_subset {L q : ℕ} [NeZero L]
    (A : Finset (Qubit L q)) (e : PauliError L q) :
    errorSupport (restrictError A e) ⊆ A := by
  rw [errorSupport_restrictError]; exact Finset.inter_subset_right

/-- Restricting to a superset of the support leaves the error unchanged. -/
theorem restrictError_eq_self {L q : ℕ} [NeZero L] {A : Finset (Qubit L q)} {e : PauliError L q}
    (h : errorSupport e ⊆ A) : restrictError A e = e := by
  funext i
  simp only [restrictError]
  split_ifs with hi
  · rfl
  · by_contra hne
    exact hi (h (mem_errorSupport.mpr (Ne.symm hne)))

/-- Decomposing an error into its restriction to `A` and its restriction to `Aᶜ`. -/
theorem restrictError_add_compl {L q : ℕ} [NeZero L] (A : Finset (Qubit L q))
    (e : PauliError L q) :
    restrictError A e + restrictError Aᶜ e = e := by
  funext i
  simp only [restrictError, Pi.add_apply, Finset.mem_compl]
  by_cases hi : i ∈ A <;> simp [hi]

/-- Weight splits additively across a subset `A` and its complement `Aᶜ`. -/
theorem errorWeight_eq_restrict_add_compl {L q : ℕ} [NeZero L]
    (A : Finset (Qubit L q)) (e : PauliError L q) :
    errorWeight e = errorWeight (restrictError A e) + errorWeight (restrictError Aᶜ e) := by
  have hdisj : Disjoint (errorSupport (restrictError A e)) (errorSupport (restrictError Aᶜ e)) := by
    rw [errorSupport_restrictError, errorSupport_restrictError]
    exact Finset.disjoint_left.mpr fun i h1 h2 ↦
      (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
  conv_lhs => rw [← restrictError_add_compl A e]
  exact errorWeight_add_of_disjoint hdisj

/-- Replacing `e|_A` by `e'` changes the weight by at most `|e'| - |e|_A|` (in `ℕ` form:
`|e + e|_A + e'| + |e|_A| ≤ |e| + |e'|`). -/
theorem errorWeight_replace_le {L q : ℕ} [NeZero L] (A : Finset (Qubit L q))
    (e e' : PauliError L q) :
    errorWeight (e + restrictError A e + e') + errorWeight (restrictError A e) ≤
      errorWeight e + errorWeight e' := by
  have hcompl : e + restrictError A e = restrictError Aᶜ e := by
    calc e + restrictError A e
        = (restrictError A e + restrictError Aᶜ e) + restrictError A e := by
            rw [restrictError_add_compl A e]
      _ = (restrictError A e + restrictError A e) + restrictError Aᶜ e := by abel
      _ = restrictError Aᶜ e := by rw [pauliError_add_self, zero_add]
  rw [hcompl, errorWeight_eq_restrict_add_compl A e]
  have hle := errorWeight_add_le (restrictError Aᶜ e) e'
  omega

/-- The support of a syndrome `σ`: all flipped stabilizer generators. -/
def syndromeSupport {L p₀ : ℕ} [NeZero L] (σ : Syndrome L p₀) : Finset (StabIdx L p₀) :=
  Finset.univ.filter fun g ↦ σ g ≠ 0

/-- Membership in `syndromeSupport`. -/
@[simp]
theorem mem_syndromeSupport {L p₀ : ℕ} [NeZero L] {σ : Syndrome L p₀} {g : StabIdx L p₀} :
    g ∈ syndromeSupport σ ↔ σ g ≠ 0 := by
  simp [syndromeSupport]

/-- The number of excitations `|σ|` in a syndrome `σ`. -/
@[expose] def syndromeWeight {L p₀ : ℕ} [NeZero L] (σ : Syndrome L p₀) : ℕ :=
  (syndromeSupport σ).card

/-- Restriction of a syndrome to a set of plaquettes `P`. -/
def restrictSyndrome {L p₀ : ℕ} (P : Finset (Plaquette L)) (σ : Syndrome L p₀) :
    Syndrome L p₀ :=
  fun g ↦ if g.1 ∈ P then σ g else 0

/-! ### 3. 2D TTI stabilizer codes -/

/-- A 2D topological translationally invariant (TTI) stabilizer code on the periodic `L × L` square
lattice with `q` qubits per site and `p₀` stabilizer generators per plaquette, in the coarse-grained
plaquette-local framework of Section 2 (`sec:prelim`) of `arXiv:2606.18145`.

It bundles a genuine `PaperLib.InformationTheory.Coding.StabilizerCode (Qubit L q)` generated by
the translation-invariant plaquette-local family `gen : StabIdx L p₀ → PauliOp (Qubit L q)`,
together with the qubit-check degree bound `w = maxStabDeg`, single-step local excitation transport,
and single-plaquette neutral-syndrome annihilation derived from local Clifford equivalence to
copies of the toric code and product qubits. -/
@[ext]
structure Code2DTTI (L q p₀ : ℕ) [NeZero L] where
  /-- The underlying quantum stabilizer code on `Qubit L q`. -/
  stabCode : StabilizerCode (Qubit L q)
  /-- The indexed family of plaquette-associated stabilizer generators. -/
  gen : StabIdx L p₀ → PauliOp (Qubit L q)
  /-- The stabilizer group is generated by `gen`. -/
  stabilizer_eq : stabCode.stabilizer = Subgroup.closure (Set.range gen)
  /-- Upper bound `w` on the number of stabilizer generators acting on any single qubit. -/
  maxStabDeg : ℕ
  /-- Each qubit lies in the support of at most `maxStabDeg` stabilizer generators. -/
  stabDeg_le : ∀ i : Qubit L q,
    (Finset.univ.filter fun g : StabIdx L p₀ ↦ i ∈ (gen g).support).card ≤ maxStabDeg
  /-- Translation invariance of the stabilizer generators' binary symplectic vectors. -/
  trans_gen : ∀ (t p v : ZMod L × ZMod L) (k : Fin p₀) (j : Fin q),
    (gen ((p.1 + t.1, p.2 + t.2), k)).symplecticVec ((v.1 + t.1, v.2 + t.2), j) =
      (gen (p, k)).symplecticVec (v, j)
  /-- Plaquette locality: generator `(p, k)` acts only on qubits at the four vertices of `p`. -/
  local_gen : ∀ (p : Plaquette L) (k : Fin p₀) (v : Site L) (j : Fin q),
    v ∉ plaquetteVertices p → (v, j) ∉ (gen (p, k)).support
  /-- Single-step local excitation transport: any single excitation `(p, k)` can be moved to any
  adjacent plaquette `p'` by a Pauli operator supported on `plaquetteVertices p ∪
  plaquetteVertices p'`, cancelling `(p, k)` and leaving zero excitations outside `{p, p'}`. -/
  localTransport : ∀ (p p' : Plaquette L) (_ : IsAdjPlaquette p p') (k : Fin p₀),
    ∃ e : PauliError L q,
      errorSupport e ⊆ siteQubits q (plaquetteVertices p ∪ plaquetteVertices p') ∧
      (∀ k' : Fin p₀, PauliOp.symplecticInner (gen (p, k')).symplecticVec e =
        if k' = k then 1 else 0) ∧
      (∀ r : Plaquette L, r ≠ p → r ≠ p' → ∀ k' : Fin p₀,
        PauliOp.symplecticInner (gen (r, k')).symplecticVec e = 0)
  /-- Single-plaquette neutral-syndrome annihilation: if a valid syndrome (image of a global error)
  is supported on a single plaquette `{pStar}`, it can be realized by an error supported on the
  vertices of `pStar`. -/
  localAnnihilate : ∀ (pStar : Plaquette L) (e : PauliError L q),
    (∀ r : Plaquette L, r ≠ pStar → ∀ k : Fin p₀,
      PauliOp.symplecticInner (gen (r, k)).symplecticVec e = 0) →
    ∃ eLoc : PauliError L q,
      errorSupport eLoc ⊆ siteQubits q (plaquetteVertices pStar) ∧
      ∀ g : StabIdx L p₀,
        PauliOp.symplecticInner (gen g).symplecticVec eLoc =
          PauliOp.symplecticInner (gen g).symplecticVec e

namespace Code2DTTI

variable {L q p₀ : ℕ} [NeZero L]

/-- The binary syndrome map of a 2D TTI code: `syndrome e g = 1` iff `e` anticommutes with
stabilizer generator `gen g`. -/
def syndrome (C : Code2DTTI L q p₀) (e : PauliError L q) : Syndrome L p₀ :=
  fun g ↦ PauliOp.symplecticInner (C.gen g).symplecticVec e

/-- Linearity of `syndrome`. -/
@[simp]
theorem syndrome_add (C : Code2DTTI L q p₀) (e₁ e₂ : PauliError L q) :
    C.syndrome (e₁ + e₂) = C.syndrome e₁ + C.syndrome e₂ := by
  funext g
  simp only [syndrome, Pi.add_apply, ← PauliOp.symplecticBilin_apply]
  exact map_add (PauliOp.symplecticBilin (C.gen g).symplecticVec) e₁ e₂

/-- Zero error has zero syndrome. -/
@[simp]
theorem syndrome_zero (C : Code2DTTI L q p₀) :
    C.syndrome 0 = 0 := by
  funext g
  simp only [syndrome, Pi.zero_apply, ← PauliOp.symplecticBilin_apply]
  exact map_zero (PauliOp.symplecticBilin (C.gen g).symplecticVec)

/-- Linearity of `syndrome` over finite sums. -/
theorem syndrome_sum {α : Type*} (C : Code2DTTI L q p₀) (s : Finset α)
    (f : α → PauliError L q) :
    C.syndrome (∑ a ∈ s, f a) = ∑ a ∈ s, C.syndrome (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, C.syndrome_add, ih, Finset.sum_insert ha]

/-- An error has zero syndrome iff `PauliOp.ofLocalFactors 0 e` lies in `C.stabCode.centralizer`. -/
theorem syndrome_eq_zero_iff_mem_centralizer (C : Code2DTTI L q p₀) (e : PauliError L q) :
    C.syndrome e = 0 ↔ PauliOp.ofLocalFactors 0 e ∈ C.stabCode.centralizer := by
  rw [C.stabCode.centralizer_def, Subgroup.mem_centralizer_iff, C.stabilizer_eq]
  constructor
  · intro h0 P hP
    refine Subgroup.closure_induction (p := fun Q _ ↦ Q * PauliOp.ofLocalFactors 0 e =
        PauliOp.ofLocalFactors 0 e * Q) ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨g, rfl⟩
      have hcomm : Commute (C.gen g) (PauliOp.ofLocalFactors 0 e) := by
        rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticVec_ofLocalFactors]
        exact congrFun h0 g
      exact hcomm.eq
    · simp
    · intro x y _ _ hx hy
      rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
    · intro x _ hx
      exact (Commute.inv_left hx).eq
  · intro hcent
    funext g
    have hmem : C.gen g ∈ Subgroup.closure (Set.range C.gen) :=
      Subgroup.subset_closure ⟨g, rfl⟩
    have hcomm : Commute (C.gen g) (PauliOp.ofLocalFactors 0 e) := hcent (C.gen g) hmem
    have hsym := (PauliOp.commute_iff_symplecticInner_eq_zero _ _).mp hcomm
    simpa [syndrome] using hsym

/-- A syndrome `σ` is valid if it lies in the range of `C.syndrome`. -/
@[expose] def IsValidSyndrome (C : Code2DTTI L q p₀) (σ : Syndrome L p₀) : Prop :=
  ∃ e : PauliError L q, C.syndrome e = σ

/-- Two errors are equivalent if they produce the same syndrome. -/
@[expose] def EquivError (C : Code2DTTI L q p₀) (e₁ e₂ : PauliError L q) : Prop :=
  C.syndrome e₁ = C.syndrome e₂

/-- A minimum-weight error for syndrome `σ`: achieves `σ` and has minimal Pauli weight. -/
@[expose] def IsMinWeight (C : Code2DTTI L q p₀) (σ : Syndrome L p₀) (e₀ : PauliError L q) : Prop :=
  C.syndrome e₀ = σ ∧ ∀ e : PauliError L q, C.syndrome e = σ → errorWeight e₀ ≤ errorWeight e

/-- A `(1 + ε)`-approximate minimum-weight error for syndrome `σ`. -/
@[expose] def IsApproxSolution (C : Code2DTTI L q p₀) (ε : ℝ) (σ : Syndrome L p₀)
    (e : PauliError L q) : Prop :=
  C.syndrome e = σ ∧ ∀ e₀ : PauliError L q, C.syndrome e₀ = σ →
    (errorWeight e : ℝ) ≤ (1 + ε) * (errorWeight e₀ : ℝ)

/-- Every valid syndrome admits a minimum-weight error. -/
theorem exists_minWeight (C : Code2DTTI L q p₀) {σ : Syndrome L p₀}
    (hσ : C.IsValidSyndrome σ) : ∃ e₀, C.IsMinWeight σ e₀ := by
  classical
  let S : Finset (PauliError L q) := Finset.univ.filter fun e ↦ C.syndrome e = σ
  have hSne : S.Nonempty := by
    obtain ⟨e, he⟩ := hσ
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
  obtain ⟨e₀, he₀, hmin⟩ := S.exists_min_image errorWeight hSne
  refine ⟨e₀, (Finset.mem_filter.mp he₀).2, fun e he ↦ ?_⟩
  exact hmin e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)

/-- Plaquette locality of syndrome evaluation: `(C.syndrome e) (p, k)` depends only on qubits at the
vertices of `p`. -/
theorem syndrome_eq_of_eq_on_plaquette (C : Code2DTTI L q p₀) {e₁ e₂ : PauliError L q}
    {p : Plaquette L}
    (h : ∀ v ∈ plaquetteVertices p, ∀ j : Fin q, e₁ (v, j) = e₂ (v, j))
    (k : Fin p₀) :
    C.syndrome e₁ (p, k) = C.syndrome e₂ (p, k) := by
  simp only [syndrome, PauliOp.symplecticInner_def]
  refine Finset.sum_congr rfl fun ⟨v, j⟩ _ ↦ ?_
  by_cases hv : v ∈ plaquetteVertices p
  · rw [h v hv j]
  · have hnot : (v, j) ∉ (C.gen (p, k)).support := C.local_gen p k v j hv
    rw [PauliOp.mem_support_iff, not_or, not_not, not_not] at hnot
    simp [PauliOp.symplecticVec_apply, hnot.1, hnot.2]

/-- If an error has no support on the vertices of plaquette `p`, its syndrome at `(p, k)` is `0`. -/
theorem syndrome_eq_zero_of_disjoint_plaquette (C : Code2DTTI L q p₀) {e : PauliError L q}
    {p : Plaquette L}
    (h : ∀ v ∈ plaquetteVertices p, ∀ j : Fin q, (v, j) ∉ errorSupport e)
    (k : Fin p₀) :
    C.syndrome e (p, k) = 0 := by
  have h0 : C.syndrome 0 (p, k) = 0 := congrFun C.syndrome_zero (p, k)
  rw [← h0]
  refine C.syndrome_eq_of_eq_on_plaquette (fun v hv j ↦ ?_) k
  have hmem := h v hv j
  simpa using hmem

/-- Restriction preserves syndrome on any plaquette whose four vertices all lie inside `S`. -/
theorem syndrome_restrict_eq_of_plaquette_subset (C : Code2DTTI L q p₀)
    {S : Finset (Site L)} {e : PauliError L q} {p : Plaquette L}
    (hp : plaquetteVertices p ⊆ S) (k : Fin p₀) :
    C.syndrome (restrictError (siteQubits q S) e) (p, k) = C.syndrome e (p, k) := by
  refine C.syndrome_eq_of_eq_on_plaquette (fun v hv j ↦ ?_) k
  have hmem : (v, j) ∈ siteQubits q S := mem_siteQubits.mpr (hp hv)
  simp [restrictError, hmem]

/-- Every syndrome entry `(C.syndrome e) g ≠ 0` requires at least one qubit in `errorSupport e`
in the support of generator `g`. -/
theorem exists_qubit_of_syndrome_ne_zero (C : Code2DTTI L q p₀) {e : PauliError L q}
    {g : StabIdx L p₀} (hg : C.syndrome e g ≠ 0) :
    ∃ i ∈ errorSupport e, i ∈ (C.gen g).support := by
  by_contra h
  push Not at h
  apply hg
  simp only [syndrome, PauliOp.symplecticInner_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ errorSupport e
  · have hnot := h i hi
    rw [PauliOp.mem_support_iff, not_or, not_not, not_not] at hnot
    simp [PauliOp.symplecticVec_apply, hnot.1, hnot.2]
  · simp only [mem_errorSupport, not_not] at hi
    simp [hi]

/-- Syndrome weight is bounded by `maxStabDeg * errorWeight e`: `|σ| ≤ w |e|` (Eq. `eq_1` of
`arXiv:2606.18145`). -/
theorem card_syndrome_le_mul_weight (C : Code2DTTI L q p₀) (e : PauliError L q) :
    syndromeWeight (C.syndrome e) ≤ C.maxStabDeg * errorWeight e := by
  classical
  have hsub : syndromeSupport (C.syndrome e) ⊆
      (errorSupport e).biUnion fun i ↦
        Finset.univ.filter fun g : StabIdx L p₀ ↦ i ∈ (C.gen g).support := by
    intro g hg
    obtain ⟨i, hi, hgi⟩ := C.exists_qubit_of_syndrome_ne_zero (mem_syndromeSupport.mp hg)
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgi⟩⟩
  calc syndromeWeight (C.syndrome e)
      ≤ ((errorSupport e).biUnion fun i ↦
          Finset.univ.filter fun g : StabIdx L p₀ ↦ i ∈ (C.gen g).support).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ errorSupport e,
          (Finset.univ.filter fun g : StabIdx L p₀ ↦ i ∈ (C.gen g).support).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ errorSupport e, C.maxStabDeg :=
        Finset.sum_le_sum fun i _ ↦ C.stabDeg_le i
    _ = C.maxStabDeg * errorWeight e := by
        simp [mul_comm]

/-- Single-step transport of an arbitrary syndrome pattern at plaquette `p` to an adjacent plaquette
`p'`, supported on `plaquetteVertices p ∪ plaquetteVertices p'` (hence of weight `≤ 6q`). -/
theorem localTransportPattern (C : Code2DTTI L q p₀) {p p' : Plaquette L}
    (hadj : IsAdjPlaquette p p') (pat : Fin p₀ → ZMod 2) :
    ∃ e : PauliError L q,
      errorSupport e ⊆ siteQubits q (plaquetteVertices p ∪ plaquetteVertices p') ∧
      (∀ k : Fin p₀, C.syndrome e (p, k) = pat k) ∧
      (∀ r : Plaquette L, r ≠ p → r ≠ p' → ∀ k : Fin p₀, C.syndrome e (r, k) = 0) := by
  classical
  choose op hop_supp hop_p hop_out using fun k : Fin p₀ ↦ C.localTransport p p' hadj k
  let active : Finset (Fin p₀) := Finset.univ.filter fun k ↦ pat k ≠ 0
  refine ⟨∑ k ∈ active, op k, ?_, ?_, ?_⟩
  · refine (errorSupport_sum_subset active op).trans ?_
    exact Finset.biUnion_subset.mpr fun k _ ↦ hop_supp k
  · intro k'
    rw [C.syndrome_sum, Finset.sum_apply]
    have hsum : (∑ k ∈ active, C.syndrome (op k) (p, k')) =
        ∑ k ∈ active, if k' = k then (1 : ZMod 2) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ hop_p k k'
    rw [hsum]
    by_cases hk : pat k' = 0
    · have hnot : k' ∉ active := by simp [active, hk]
      rw [hk]
      refine Finset.sum_eq_zero fun k hkmem ↦ ?_
      have hne : k' ≠ k := fun h ↦ hnot (h ▸ hkmem)
      simp [hne]
    · have hmem : k' ∈ active := by simp [active, hk]
      have h1 : pat k' = 1 := by
        have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact (hcases (pat k')).resolve_left hk
      rw [h1, Finset.sum_eq_single k']
      · simp
      · intro k _ hne; simp [hne.symm]
      · intro hnot; exact (hnot hmem).elim
  · intro r hrp hrp' k'
    rw [C.syndrome_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun k _ ↦ hop_out k r hrp hrp' k'

/-- A finite path of adjacent plaquettes inside a region `J` from `p` to `target`. -/
@[expose] def IsPlaquettePath (J : Finset (Plaquette L)) : Plaquette L → Plaquette L →
    List (Plaquette L) → Prop
  | p, target, [] => p = target ∧ p ∈ J
  | p, target, q :: qs =>
      p ∈ J ∧ IsAdjPlaquette p q ∧ IsPlaquettePath J q target qs

/-- Transporting an arbitrary syndrome pattern from `p` along a plaquette path inside `J` to
`target`, producing an error supported on the vertices of `J`. -/
theorem transportAlongPath (C : Code2DTTI L q p₀) {J : Finset (Plaquette L)}
    {p target : Plaquette L} {path : List (Plaquette L)}
    (hpath : IsPlaquettePath J p target path) (pat : Fin p₀ → ZMod 2) :
    ∃ e : PauliError L q,
      errorSupport e ⊆ siteQubits q (regionVertices J) ∧
      (∀ k : Fin p₀, C.syndrome e (p, k) = if p = target then 0 else pat k) ∧
      (∀ r : Plaquette L, r ≠ p → r ≠ target → ∀ k : Fin p₀, C.syndrome e (r, k) = 0) := by
  induction path generalizing p pat with
  | nil =>
    rcases hpath with ⟨rfl, _⟩
    refine ⟨0, by simp, fun k ↦ by simp, fun r _ _ k ↦ by simp⟩
  | cons next rest ih =>
    rcases hpath with ⟨hpJ, hadj, hrest⟩
    have hnextJ : next ∈ J := by
      cases rest with
      | nil => exact hrest.2
      | cons _ _ => exact hrest.1
    by_cases hpt : p = target
    · subst hpt
      exact ⟨0, by simp, fun k ↦ by simp, fun r _ _ k ↦ by simp⟩
    · obtain ⟨e₁, he₁_supp, he₁_p, he₁_out⟩ := C.localTransportPattern hadj pat
      let patNext : Fin p₀ → ZMod 2 := fun k ↦ C.syndrome e₁ (next, k)
      obtain ⟨e₂, he₂_supp, he₂_next, he₂_out⟩ := ih hrest patNext
      refine ⟨e₁ + e₂, ?_, ?_, ?_⟩
      · refine (errorSupport_add_subset e₁ e₂).trans (Finset.union_subset ?_ he₂_supp)
        refine he₁_supp.trans ?_
        intro ⟨v, j⟩ hv
        simp only [mem_siteQubits, Finset.mem_union, mem_regionVertices] at hv ⊢
        rcases hv with hv1 | hv2
        · exact ⟨p, hpJ, hv1⟩
        · exact ⟨next, hnextJ, hv2⟩
      · intro k
        simp only [syndrome_add, Pi.add_apply, hpt, ↓reduceIte, he₁_p k]
        have he₂_p : C.syndrome e₂ (p, k) = 0 := by
          by_cases hpn : p = next
          · exfalso
            have hone : (1 : ZMod L) = 0 := by
              rcases hadj with ⟨h1 | h1, _⟩ | ⟨_, h2 | h2⟩
              · have h0 := congrArg Prod.fst hpn
                exact add_left_cancel (a := p.1) (by simpa using h1.symm.trans h0.symm)
              · have h0 := congrArg Prod.fst hpn
                have h' : p.1 - 1 = p.1 := h1.symm.trans h0.symm
                exact add_left_cancel (a := p.1) (by linear_combination -h')
              · have h0 := congrArg Prod.snd hpn
                exact add_left_cancel (a := p.2) (by simpa using h2.symm.trans h0.symm)
              · have h0 := congrArg Prod.snd hpn
                have h' : p.2 - 1 = p.2 := h2.symm.trans h0.symm
                exact add_left_cancel (a := p.2) (by linear_combination -h')
            have hL : L = 1 := ZMod.one_eq_zero_iff.mp hone
            subst hL
            exact hpt (Subsingleton.elim p target)
          · exact he₂_out p hpn hpt k
        rw [he₂_p, add_zero]
      · intro r hrp hrt k
        simp only [syndrome_add, Pi.add_apply]
        by_cases hrn : r = next
        · subst hrn
          rw [he₂_next k]
          simp only [hrt, ↓reduceIte]
          exact CharTwo.add_self_eq_zero _
        · rw [he₁_out r hrp hrn k, he₂_out r hrn hrt k, add_zero]

/-- **Connected-Region Syndrome Annihilation**: if `e` is any global error whose syndrome is
supported on a region `J` of plaquettes in which every plaquette connects by a dual-lattice path in
`J` to a base plaquette `target ∈ J`, then there exists an equivalent error `e'` supported on
`siteQubits q (regionVertices J)`. -/
theorem exists_equiv_supported_on_region (C : Code2DTTI L q p₀) {J : Finset (Plaquette L)}
    {target : Plaquette L} (htarget : target ∈ J)
    (hconn : ∀ p ∈ J, ∃ path, IsPlaquettePath J p target path)
    {e : PauliError L q}
    (hsupp : ∀ r : Plaquette L, r ∉ J → ∀ k : Fin p₀, C.syndrome e (r, k) = 0) :
    ∃ e' : PauliError L q,
      errorSupport e' ⊆ siteQubits q (regionVertices J) ∧
      C.syndrome e' = C.syndrome e := by
  classical
  have hmove : ∀ p : Plaquette L, p ∈ J →
      ∃ ep : PauliError L q,
        errorSupport ep ⊆ siteQubits q (regionVertices J) ∧
        (∀ k : Fin p₀, C.syndrome ep (p, k) = if p = target then 0 else C.syndrome e (p, k)) ∧
        (∀ r : Plaquette L, r ≠ p → r ≠ target → ∀ k : Fin p₀, C.syndrome ep (r, k) = 0) := by
    intro p hp
    obtain ⟨path, hpath⟩ := hconn p hp
    exact C.transportAlongPath hpath (fun k ↦ C.syndrome e (p, k))
  let moveOp : Plaquette L → PauliError L q := fun p ↦
    if hp : p ∈ J then (hmove p hp).choose else 0
  let eMove : PauliError L q := ∑ p ∈ J, moveOp p
  have heMove_supp : errorSupport eMove ⊆ siteQubits q (regionVertices J) := by
    refine (errorSupport_sum_subset J moveOp).trans ?_
    refine Finset.biUnion_subset.mpr fun p hp ↦ ?_
    simp only [moveOp, hp, ↓reduceDIte]
    exact (hmove p hp).choose_spec.1
  have hrem_supp : ∀ r : Plaquette L, r ≠ target → ∀ k : Fin p₀,
      C.syndrome (e + eMove) (r, k) = 0 := by
    intro r hrt k
    rw [C.syndrome_add, Pi.add_apply, C.syndrome_sum, Finset.sum_apply]
    by_cases hrJ : r ∈ J
    · have hsum : (∑ p ∈ J, C.syndrome (moveOp p) (r, k)) = C.syndrome (moveOp r) (r, k) := by
        refine Finset.sum_eq_single r (fun p hp hne ↦ ?_) (fun hnot ↦ (hnot hrJ).elim)
        simp only [moveOp, hp, ↓reduceDIte]
        exact (hmove p hp).choose_spec.2.2 r (Ne.symm hne) hrt k
      rw [hsum]
      simp only [moveOp, hrJ, ↓reduceDIte]
      rw [(hmove r hrJ).choose_spec.2.1 k]
      simp only [hrt, ↓reduceIte]
      exact CharTwo.add_self_eq_zero _
    · rw [hsupp r hrJ k, zero_add]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [moveOp, hp, ↓reduceDIte]
      have hne : r ≠ p := fun h ↦ hrJ (h ▸ hp)
      exact (hmove p hp).choose_spec.2.2 r hne hrt k
  obtain ⟨eLoc, heLoc_supp, heLoc_syn⟩ := C.localAnnihilate target (e + eMove) hrem_supp
  refine ⟨eMove + eLoc, ?_, ?_⟩
  · refine (errorSupport_add_subset eMove eLoc).trans (Finset.union_subset heMove_supp ?_)
    refine heLoc_supp.trans ?_
    intro ⟨v, j⟩ hv
    simp only [mem_siteQubits, mem_regionVertices] at hv ⊢
    exact ⟨target, htarget, hv⟩
  · rw [C.syndrome_add]
    funext g
    simp only [Pi.add_apply]
    have hloc : C.syndrome eLoc g = C.syndrome (e + eMove) g := heLoc_syn g
    rw [hloc, C.syndrome_add, Pi.add_apply]
    calc C.syndrome eMove g + (C.syndrome e g + C.syndrome eMove g)
        = (C.syndrome eMove g + C.syndrome eMove g) + C.syndrome e g := by ring
      _ = C.syndrome e g := by rw [CharTwo.add_self_eq_zero, zero_add]

end Code2DTTI

/-! ### 4. Kitaev's 2D Toric Code in 2D TTI Plaquette Form -/

section ToricCode2DTTI

/-- Equivalence identifying `Qubit L 2` with the qubit type `(ZMod L × ZMod L) ⊕ (ZMod L × ZMod L)`
of `PaperLib.InformationTheory.Coding.CSSCode.toricCode2D L`. -/
def toricQubitEquiv (L : ℕ) : Qubit L 2 ≃ (ZMod L × ZMod L) ⊕ (ZMod L × ZMod L) where
  toFun
    | (v, ⟨0, _⟩) => Sum.inl v
    | (v, ⟨1, _⟩) => Sum.inr v
  invFun
    | Sum.inl v => (v, 0)
    | Sum.inr v => (v, 1)
  left_inv
    | (_, ⟨0, _⟩) => rfl
    | (_, ⟨1, _⟩) => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

/-- `X`-vector of the shifted vertex `X`-stabilizer at plaquette `(fx, fy)`. -/
@[expose] def toricXVec (L : ℕ) (p : Plaquette L) : Qubit L 2 → ZMod 2 :=
  fun ⟨⟨ex, ey⟩, b⟩ ↦
    if b = 0 then
      (if ex = p.1 + 1 ∧ ey = p.2 + 1 then 1 else 0) +
      (if ex = p.1 ∧ ey = p.2 + 1 then 1 else 0)
    else
      (if ex = p.1 + 1 ∧ ey = p.2 + 1 then 1 else 0) +
      (if ex = p.1 + 1 ∧ ey = p.2 then 1 else 0)

/-- `Z`-vector of the plaquette `Z`-stabilizer at plaquette `(fx, fy)`. -/
@[expose] def toricZVec (L : ℕ) (p : Plaquette L) : Qubit L 2 → ZMod 2 :=
  fun ⟨⟨ex, ey⟩, b⟩ ↦
    if b = 0 then
      (if ex = p.1 ∧ ey = p.2 then 1 else 0) +
      (if ex = p.1 ∧ ey = p.2 + 1 then 1 else 0)
    else
      (if ex = p.1 ∧ ey = p.2 then 1 else 0) +
      (if ex = p.1 + 1 ∧ ey = p.2 then 1 else 0)

/-- Evaluation of `toricXVec` on qubit index `0`. -/
@[simp]
theorem toricXVec_apply_zero (L : ℕ) (p : Plaquette L) (ex ey : ZMod L) :
    toricXVec L p ((ex, ey), 0) =
      (if ex = p.1 + 1 ∧ ey = p.2 + 1 then 1 else 0) +
      (if ex = p.1 ∧ ey = p.2 + 1 then 1 else 0) := by rfl

/-- Evaluation of `toricXVec` on qubit index `1`. -/
@[simp]
theorem toricXVec_apply_one (L : ℕ) (p : Plaquette L) (ex ey : ZMod L) :
    toricXVec L p ((ex, ey), 1) =
      (if ex = p.1 + 1 ∧ ey = p.2 + 1 then 1 else 0) +
      (if ex = p.1 + 1 ∧ ey = p.2 then 1 else 0) := by rfl

/-- Evaluation of `toricZVec` on qubit index `0`. -/
@[simp]
theorem toricZVec_apply_zero (L : ℕ) (p : Plaquette L) (ex ey : ZMod L) :
    toricZVec L p ((ex, ey), 0) =
      (if ex = p.1 ∧ ey = p.2 then 1 else 0) +
      (if ex = p.1 ∧ ey = p.2 + 1 then 1 else 0) := by rfl

/-- Evaluation of `toricZVec` on qubit index `1`. -/
@[simp]
theorem toricZVec_apply_one (L : ℕ) (p : Plaquette L) (ex ey : ZMod L) :
    toricZVec L p ((ex, ey), 1) =
      (if ex = p.1 ∧ ey = p.2 then 1 else 0) +
      (if ex = p.1 + 1 ∧ ey = p.2 then 1 else 0) := by rfl

/-- Stabilizer generator `(p, k)` of the 2D toric code in plaquette form:
`(p, 0)` is the pure-`Z` plaquette stabilizer, `(p, 1)` is the shifted pure-`X` vertex
stabilizer. -/
def toricGen (L : ℕ) : StabIdx L 2 → PauliOp (Qubit L 2)
  | (p, ⟨0, _⟩) => PauliOp.pauliZ (toricZVec L p)
  | (p, ⟨1, _⟩) => PauliOp.pauliX (toricXVec L p)

/-- Exact entrywise agreement between `toricXVec L` and
`(QuantumCoding.CSSCode.toricCode2D L).hX`. -/
theorem toricXVec_eq_toricCode2D_hX (L : ℕ) (fx fy ex ey : ZMod L) (b : Fin 2) :
    toricXVec L (fx, fy) ((ex, ey), b) =
      (QuantumCoding.CSSCode.toricCode2D L).hX (fx + 1, fy + 1)
        (toricQubitEquiv L ((ex, ey), b)) := by
  match b with
  | ⟨0, _⟩ =>
    simp only [toricXVec, toricQubitEquiv, Equiv.coe_fn_mk,
      QuantumCoding.CSSCode.toricCode2D_hX_apply_inl]
    have h1 : (ex + 1 = fx + 1) ↔ (ex = fx) := add_right_cancel_iff
    simp [h1]
  | ⟨1, _⟩ =>
    simp only [toricXVec, toricQubitEquiv, Equiv.coe_fn_mk,
      QuantumCoding.CSSCode.toricCode2D_hX_apply_inr]
    have h1 : (ey + 1 = fy + 1) ↔ (ey = fy) := add_right_cancel_iff
    simp [h1]

/-- Exact entrywise agreement between `toricZVec L` and
`(QuantumCoding.CSSCode.toricCode2D L).hZ`. -/
theorem toricZVec_eq_toricCode2D_hZ (L : ℕ) (fx fy ex ey : ZMod L) (b : Fin 2) :
    toricZVec L (fx, fy) ((ex, ey), b) =
      (QuantumCoding.CSSCode.toricCode2D L).hZ (fx, fy)
        (toricQubitEquiv L ((ex, ey), b)) := by
  match b with
  | ⟨0, _⟩ => simp [toricZVec, toricQubitEquiv, QuantumCoding.CSSCode.toricCode2D_hZ_apply_inl]
  | ⟨1, _⟩ => simp [toricZVec, toricQubitEquiv, QuantumCoding.CSSCode.toricCode2D_hZ_apply_inr]

private theorem toric_xVec_dot_zVec (L : ℕ) [NeZero L] (p₁ p₂ : Plaquette L) :
    (∑ i : Qubit L 2, toricZVec L p₂ i * toricXVec L p₁ i) = 0 := by
  have hcomm := QuantumCoding.CSSCode.commutes_toricCode2D L
  rw [QuantumCoding.CSSCode.commutes_iff_dotProduct] at hcomm
  have h := hcomm (p₁.1 + 1, p₁.2 + 1) p₂
  rw [← h]
  simp only [dotProduct, Matrix.row_apply]
  refine Fintype.sum_equiv (toricQubitEquiv L) _ _ fun ⟨⟨ex, ey⟩, b⟩ ↦ ?_
  rw [toricXVec_eq_toricCode2D_hX, toricZVec_eq_toricCode2D_hZ, mul_comm]

private theorem toric_gen_commute (L : ℕ) [NeZero L] (g₁ g₂ : StabIdx L 2) :
    Commute (toricGen L g₁) (toricGen L g₂) := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
  rcases g₁ with ⟨p₁, ⟨k₁, hk₁⟩⟩
  rcases g₂ with ⟨p₂, ⟨k₂, hk₂⟩⟩
  interval_cases k₁ <;> interval_cases k₂
  · simp [toricGen]
  · simpa [toricGen] using toric_xVec_dot_zVec L p₂ p₁
  · have h := toric_xVec_dot_zVec L p₁ p₂
    simpa [toricGen, mul_comm] using h
  · simp [toricGen]

/-- Underlying `PaperLib.InformationTheory.Coding.StabilizerCode` of the 2D toric code in
plaquette form. -/
def toricStabilizerCode (L : ℕ) [NeZero L] : StabilizerCode (Qubit L 2) where
  stabilizer := Subgroup.closure (Set.range (toricGen L))
  comm_stabilizer := by
    intro P Q hP hQ
    refine Subgroup.closure_induction (p := fun A _ ↦ Commute A Q) ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨g₁, rfl⟩
      refine Subgroup.closure_induction (p := fun B _ ↦ Commute (toricGen L g₁) B) ?_ ?_ ?_ ?_ hQ
      · rintro _ ⟨g₂, rfl⟩; exact toric_gen_commute L g₁ g₂
      · exact Commute.one_right _
      · intro x y _ _ hx hy; exact hx.mul_right hy
      · intro x _ hx; exact hx.inv_right
    · exact Commute.one_left _
    · intro x y _ _ hx hy; exact hx.mul_left hy
    · intro x _ hx; exact hx.inv_left
  negOne_notMem := by
    let Xspan : Submodule (ZMod 2) (Qubit L 2 → ZMod 2) :=
      Submodule.span (ZMod 2) (Set.range (toricXVec L))
    let Zspan : Submodule (ZMod 2) (Qubit L 2 → ZMod 2) :=
      Submodule.span (ZMod 2) (Set.range (toricZVec L))
    have horth : ∀ x ∈ Xspan, ∀ z ∈ Zspan, (∑ i : Qubit L 2, z i * x i) = 0 := by
      intro x hx z hz
      refine Submodule.span_induction (p := fun a _ ↦ (∑ i : Qubit L 2, z i * a i) = 0)
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨p₁, rfl⟩
        refine Submodule.span_induction
          (p := fun b _ ↦ (∑ i : Qubit L 2, b i * toricXVec L p₁ i) = 0) ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨p₂, rfl⟩; exact toric_xVec_dot_zVec L p₁ p₂
        · simp
        · intro a b _ _ ha hb
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
        · intro c a _ ha
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha, mul_zero]
      · simp
      · intro a b _ _ ha hb
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, hb, add_zero]
      · intro c a _ ha
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, ha, mul_zero]
    have hphase0 : ∀ P ∈ Subgroup.closure (Set.range (toricGen L)),
        P.phase = 0 ∧ P.xVec ∈ Xspan ∧ P.zVec ∈ Zspan := by
      intro P hP
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hP
      · rintro _ ⟨⟨p, ⟨k, hk⟩⟩, rfl⟩
        interval_cases k
        · refine ⟨PauliOp.phase_pauliZ _, ?_, ?_⟩
          · rw [toricGen, PauliOp.xVec_pauliZ]; exact Xspan.zero_mem
          · rw [toricGen, PauliOp.zVec_pauliZ]; exact Submodule.subset_span ⟨p, rfl⟩
        · refine ⟨PauliOp.phase_pauliX _, ?_, ?_⟩
          · rw [toricGen, PauliOp.xVec_pauliX]; exact Submodule.subset_span ⟨p, rfl⟩
          · rw [toricGen, PauliOp.zVec_pauliX]; exact Zspan.zero_mem
      · exact ⟨PauliOp.phase_one, by rw [PauliOp.xVec_one]; exact Xspan.zero_mem,
          by rw [PauliOp.zVec_one]; exact Zspan.zero_mem⟩
      · rintro A B _ _ ⟨hAp, hAx, hAz⟩ ⟨hBp, hBx, hBz⟩
        refine ⟨?_, Xspan.add_mem hAx hBx, Zspan.add_mem hAz hBz⟩
        simp only [PauliOp.phase_mul, hAp, hBp, horth B.xVec hBx A.zVec hAz, ZMod.val_zero,
          Nat.cast_zero, mul_zero, add_zero]
      · rintro A _ ⟨hAp, hAx, hAz⟩
        refine ⟨?_, hAx, hAz⟩
        simp only [PauliOp.phase_inv, hAp, horth A.xVec hAx A.zVec hAz, neg_zero, ZMod.val_zero,
          Nat.cast_zero, mul_zero, add_zero]
    intro hneg
    have h0 := (hphase0 PauliOp.negOne hneg).1
    rw [PauliOp.phase_negOne] at h0
    revert h0
    decide

private theorem toric_symp_zero_coord (L : ℕ) [NeZero L] (e : PauliError L 2) (fx fy : ZMod L) :
    PauliOp.symplecticInner (toricGen L ((fx, fy), 0)).symplecticVec e =
      (e ((fx, fy), 0)).1 + (e ((fx, fy + 1), 0)).1 +
      (e ((fx, fy), 1)).1 + (e ((fx + 1, fy), 1)).1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [PauliOp.symplecticInner_def, toricGen, PauliOp.symplecticVec_apply,
    PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply, zero_mul, zero_add,
    Fintype.sum_prod_type, Fin.sum_univ_two, toricZVec, ↓reduceIte, h10]
  have hsum : ∀ (a b : ZMod L) (f : ZMod L × ZMod L → ZMod 2),
      (∑ x : ZMod L, ∑ y : ZMod L, (if x = a ∧ y = b then (1 : ZMod 2) else 0) * f (x, y)) =
        f (a, b) := by
    intro a b f
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsum fx fy (fun v ↦ (e (v, 0)).1), hsum fx (fy + 1) (fun v ↦ (e (v, 0)).1),
    hsum fx fy (fun v ↦ (e (v, 1)).1), hsum (fx + 1) fy (fun v ↦ (e (v, 1)).1)]
  ring

private theorem toric_symp_one_coord (L : ℕ) [NeZero L] (e : PauliError L 2) (fx fy : ZMod L) :
    PauliOp.symplecticInner (toricGen L ((fx, fy), 1)).symplecticVec e =
      (e ((fx + 1, fy + 1), 0)).2 + (e ((fx, fy + 1), 0)).2 +
      (e ((fx + 1, fy + 1), 1)).2 + (e ((fx + 1, fy), 1)).2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [PauliOp.symplecticInner_def, toricGen, PauliOp.symplecticVec_apply,
    PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, Pi.zero_apply, zero_mul, add_zero,
    Fintype.sum_prod_type, Fin.sum_univ_two, toricXVec, ↓reduceIte, h10]
  have hsum : ∀ (a b : ZMod L) (f : ZMod L × ZMod L → ZMod 2),
      (∑ x : ZMod L, ∑ y : ZMod L, (if x = a ∧ y = b then (1 : ZMod 2) else 0) * f (x, y)) =
        f (a, b) := by
    intro a b f
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsum (fx + 1) (fy + 1) (fun v ↦ (e (v, 0)).2), hsum fx (fy + 1) (fun v ↦ (e (v, 0)).2),
    hsum (fx + 1) (fy + 1) (fun v ↦ (e (v, 1)).2), hsum (fx + 1) fy (fun v ↦ (e (v, 1)).2)]
  ring

/-- Single-qubit pure `X` error at `(v, b)`. -/
@[expose] def singleXError {L q : ℕ} (v : Site L) (b : Fin q) : PauliError L q :=
  fun i ↦ if i = (v, b) then (1, 0) else 0

/-- Single-qubit pure `Z` error at `(v, b)`. -/
@[expose] def singleZError {L q : ℕ} (v : Site L) (b : Fin q) : PauliError L q :=
  fun i ↦ if i = (v, b) then (0, 1) else 0

/-- Evaluation of `singleXError` at its own qubit. -/
@[simp]
theorem singleXError_apply_self {L q : ℕ} (v : Site L) (b : Fin q) :
    singleXError v b (v, b) = (1, 0) := by simp [singleXError]

/-- Evaluation of `singleXError` away from its qubit. -/
@[simp]
theorem singleXError_apply_ne {L q : ℕ} {v : Site L} {b : Fin q} {i : Qubit L q}
    (hi : i ≠ (v, b)) : singleXError v b i = 0 := by simp [singleXError, hi]

/-- Evaluation of `singleZError` at its own qubit. -/
@[simp]
theorem singleZError_apply_self {L q : ℕ} (v : Site L) (b : Fin q) :
    singleZError v b (v, b) = (0, 1) := by simp [singleZError]

/-- Evaluation of `singleZError` away from its qubit. -/
@[simp]
theorem singleZError_apply_ne {L q : ℕ} {v : Site L} {b : Fin q} {i : Qubit L q}
    (hi : i ≠ (v, b)) : singleZError v b i = 0 := by simp [singleZError, hi]

/-- Second component of `singleXError` is always `0`. -/
@[simp]
theorem singleXError_snd {L q : ℕ} (v : Site L) (b : Fin q) (i : Qubit L q) :
    (singleXError v b i).2 = 0 := by
  unfold singleXError; split_ifs <;> rfl

/-- First component of `singleZError` is always `0`. -/
@[simp]
theorem singleZError_fst {L q : ℕ} (v : Site L) (b : Fin q) (i : Qubit L q) :
    (singleZError v b i).1 = 0 := by
  unfold singleZError; split_ifs <;> rfl

/-- Support of `singleXError`. -/
@[simp]
theorem errorSupport_singleXError {L q : ℕ} [NeZero L] (v : Site L) (b : Fin q) :
    errorSupport (singleXError v b) = {(v, b)} := by
  ext i; simp [singleXError]

/-- Support of `singleZError`. -/
@[simp]
theorem errorSupport_singleZError {L q : ℕ} [NeZero L] (v : Site L) (b : Fin q) :
    errorSupport (singleZError v b) = {(v, b)} := by
  ext i; simp [singleZError]

/-- Weight of `singleXError` is `1`. -/
@[simp]
theorem errorWeight_singleXError {L q : ℕ} [NeZero L] (v : Site L) (b : Fin q) :
    errorWeight (singleXError v b) = 1 := by
  simp [errorWeight]

/-- Weight of `singleZError` is `1`. -/
@[simp]
theorem errorWeight_singleZError {L q : ℕ} [NeZero L] (v : Site L) (b : Fin q) :
    errorWeight (singleZError v b) = 1 := by
  simp [errorWeight]

/-- Total `Z`-excitation parity of any error in the 2D toric code is `0` mod `2`. -/
theorem toric_sum_syndrome_zero (L : ℕ) [NeZero L] (e : PauliError L 2) :
    (∑ p : Plaquette L, PauliOp.symplecticInner (toricGen L (p, 0)).symplecticVec e) = 0 := by
  simp_rw [Fintype.sum_prod_type, toric_symp_zero_coord, Finset.sum_add_distrib]
  have hshY : ∀ f : ZMod L × ZMod L → ZMod 2,
      (∑ x : ZMod L, ∑ y : ZMod L, f (x, y + 1)) = ∑ x : ZMod L, ∑ y : ZMod L, f (x, y) := by
    intro f
    refine Finset.sum_congr rfl fun x _ ↦
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ fun y ↦ rfl
  have hshX : ∀ f : ZMod L × ZMod L → ZMod 2,
      (∑ x : ZMod L, ∑ y : ZMod L, f (x + 1, y)) = ∑ x : ZMod L, ∑ y : ZMod L, f (x, y) := by
    intro f
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ fun x ↦ rfl
  rw [hshY (fun v ↦ (e (v, 0)).1), hshX (fun v ↦ (e (v, 1)).1)]
  have h1 := CharTwo.add_self_eq_zero (∑ x : ZMod L, ∑ y : ZMod L, (e ((x, y), 0)).1)
  have h2 := CharTwo.add_self_eq_zero (∑ x : ZMod L, ∑ y : ZMod L, (e ((x, y), 1)).1)
  calc _ = ((∑ x : ZMod L, ∑ y : ZMod L, (e ((x, y), 0)).1) +
            (∑ x : ZMod L, ∑ y : ZMod L, (e ((x, y), 0)).1)) +
           ((∑ x : ZMod L, ∑ y : ZMod L, (e ((x, y), 1)).1) +
            (∑ x : ZMod L, ∑ y : ZMod L, (e ((x, y), 1)).1)) := by ring
    _ = 0 := by rw [h1, h2, add_zero]

/-- Total `X`-excitation parity of any error in the 2D toric code is `0` mod `2`. -/
theorem toric_sum_syndrome_one (L : ℕ) [NeZero L] (e : PauliError L 2) :
    (∑ p : Plaquette L, PauliOp.symplecticInner (toricGen L (p, 1)).symplecticVec e) = 0 := by
  simp_rw [Fintype.sum_prod_type, toric_symp_one_coord, Finset.sum_add_distrib]
  have hshX : ∀ f : ZMod L × ZMod L → ZMod 2,
      (∑ x : ZMod L, ∑ y : ZMod L, f (x + 1, y)) = ∑ x : ZMod L, ∑ y : ZMod L, f (x, y) := by
    intro f
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ fun x ↦ rfl
  have hshY : ∀ f : ZMod L × ZMod L → ZMod 2,
      (∑ x : ZMod L, ∑ y : ZMod L, f (x, y + 1)) = ∑ x : ZMod L, ∑ y : ZMod L, f (x, y) := by
    intro f
    refine Finset.sum_congr rfl fun x _ ↦
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ fun y ↦ rfl
  rw [hshX (fun v ↦ (e ((v.1, v.2 + 1), 0)).2), hshY (fun v ↦ (e ((v.1 + 1, v.2), 1)).2)]
  have h1 := CharTwo.add_self_eq_zero (∑ x : ZMod L, ∑ y : ZMod L, (e ((x, y + 1), 0)).2)
  have h2 := CharTwo.add_self_eq_zero (∑ x : ZMod L, ∑ y : ZMod L, (e ((x + 1, y), 1)).2)
  calc _ = ((∑ x : ZMod L, ∑ y : ZMod L, (e ((x, y + 1), 0)).2) +
            (∑ x : ZMod L, ∑ y : ZMod L, (e ((x, y + 1), 0)).2)) +
           ((∑ x : ZMod L, ∑ y : ZMod L, (e ((x + 1, y), 1)).2) +
            (∑ x : ZMod L, ∑ y : ZMod L, (e ((x + 1, y), 1)).2)) := by ring
    _ = 0 := by rw [h1, h2, add_zero]

private theorem toric_stabDeg_le (L : ℕ) [NeZero L] (i : Qubit L 2) :
    (Finset.univ.filter fun g : StabIdx L 2 ↦ i ∈ (toricGen L g).support).card ≤ 4 := by
  rcases i with ⟨⟨ex, ey⟩, b⟩
  have hcard4 : ∀ a₁ a₂ a₃ a₄ : StabIdx L 2,
      ({a₁, a₂, a₃, a₄} : Finset (StabIdx L 2)).card ≤ 4 := by
    intro a₁ a₂ a₃ a₄
    calc ({a₁, a₂, a₃, a₄} : Finset (StabIdx L 2)).card
        ≤ ({a₂, a₃, a₄} : Finset (StabIdx L 2)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({a₃, a₄} : Finset (StabIdx L 2)).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({a₄} : Finset (StabIdx L 2)).card + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  match b with
  | ⟨0, _⟩ =>
    refine (Finset.card_le_card (t := {((ex, ey), 0), ((ex, ey - 1), 0),
        ((ex - 1, ey - 1), 1), ((ex, ey - 1), 1)}) ?_).trans (hcard4 _ _ _ _)
    intro ⟨⟨fx, fy⟩, ⟨k, hk⟩⟩ hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PauliOp.mem_support_iff] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    interval_cases k
    · simp only [toricGen, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply, ne_eq,
        not_true_eq_false, false_or, toricZVec] at hg
      by_contra h
      push Not at h
      have h1 : ¬ (ex = fx ∧ ey = fy) := fun ⟨h1, h2⟩ ↦ h.1 ⟨h1.symm, h2.symm⟩ rfl
      have h2 : ¬ (ex = fx ∧ ey = fy + 1) := fun ⟨h1, h2⟩ ↦
        h.2.1 ⟨h1.symm, by rw [h2]; ring⟩ rfl
      simp [h1, h2] at hg
    · simp only [toricGen, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, Pi.zero_apply, ne_eq,
        not_true_eq_false, or_false, toricXVec] at hg
      by_contra h
      push Not at h
      have h1 : ¬ (ex = fx + 1 ∧ ey = fy + 1) := fun ⟨h1, h2⟩ ↦
        h.2.2.1 ⟨by rw [h1]; ring, by rw [h2]; ring⟩ rfl
      have h2 : ¬ (ex = fx ∧ ey = fy + 1) := fun ⟨h1, h2⟩ ↦
        h.2.2.2 ⟨h1.symm, by rw [h2]; ring⟩ rfl
      simp [h1, h2] at hg
  | ⟨1, _⟩ =>
    refine (Finset.card_le_card (t := {((ex, ey), 0), ((ex - 1, ey), 0),
        ((ex - 1, ey - 1), 1), ((ex - 1, ey), 1)}) ?_).trans (hcard4 _ _ _ _)
    intro ⟨⟨fx, fy⟩, ⟨k, hk⟩⟩ hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, PauliOp.mem_support_iff] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    interval_cases k
    · simp only [toricGen, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply, ne_eq,
        not_true_eq_false, false_or, toricZVec] at hg
      by_contra h
      push Not at h
      have h1 : ¬ (ex = fx ∧ ey = fy) := fun ⟨h1, h2⟩ ↦ h.1 ⟨h1.symm, h2.symm⟩ rfl
      have h2 : ¬ (ex = fx + 1 ∧ ey = fy) := fun ⟨h1, h2⟩ ↦
        h.2.1 ⟨by rw [h1]; ring, h2.symm⟩ rfl
      simp [h1, h2] at hg
    · simp only [toricGen, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, Pi.zero_apply, ne_eq,
        not_true_eq_false, or_false, toricXVec] at hg
      by_contra h
      push Not at h
      have h1 : ¬ (ex = fx + 1 ∧ ey = fy + 1) := fun ⟨h1, h2⟩ ↦
        h.2.2.1 ⟨by rw [h1]; ring, by rw [h2]; ring⟩ rfl
      have h2 : ¬ (ex = fx + 1 ∧ ey = fy) := fun ⟨h1, h2⟩ ↦
        h.2.2.2 ⟨by rw [h1]; ring, h2.symm⟩ rfl
      simp [h1, h2] at hg

private theorem toric_localTransport (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (p p' : Plaquette L) (hadj : IsAdjPlaquette p p') (k : Fin 2) :
    ∃ e : PauliError L 2,
      errorSupport e ⊆ siteQubits 2 (plaquetteVertices p ∪ plaquetteVertices p') ∧
      (∀ k' : Fin 2, PauliOp.symplecticInner (toricGen L (p, k')).symplecticVec e =
        if k' = k then 1 else 0) ∧
      (∀ r : Plaquette L, r ≠ p → r ≠ p' → ∀ k' : Fin 2,
        PauliOp.symplecticInner (toricGen L (r, k')).symplecticVec e = 0) := by
  have h1ne0 : (1 : ZMod L) ≠ 0 := fun h ↦ by have := ZMod.one_eq_zero_iff.mp h; omega
  have hne_add : ∀ a : ZMod L, a + 1 ≠ a := fun a h ↦
    h1ne0 (add_left_cancel (a := a) (by simpa using h))
  let Goal (p p' : Plaquette L) (k : Fin 2) (e : PauliError L 2) : Prop :=
    errorSupport e ⊆ siteQubits 2 (plaquetteVertices p ∪ plaquetteVertices p') ∧
    (∀ k' : Fin 2, PauliOp.symplecticInner (toricGen L (p, k')).symplecticVec e =
      if k' = k then 1 else 0) ∧
    (∀ r : Plaquette L, r ≠ p → r ≠ p' → ∀ k' : Fin 2,
      PauliOp.symplecticInner (toricGen L (r, k')).symplecticVec e = 0)
  have mkX : ∀ {p p' : Plaquette L} (v : Site L) (b : Fin 2), v ∈ plaquetteVertices p →
      ((singleXError v b ((p.1, p.2), 0)).1 + (singleXError v b ((p.1, p.2 + 1), 0)).1 +
        (singleXError v b ((p.1, p.2), 1)).1 + (singleXError v b ((p.1 + 1, p.2), 1)).1 = 1) →
      (∀ r : Plaquette L, r ≠ p → r ≠ p' →
        (singleXError v b ((r.1, r.2), 0)).1 + (singleXError v b ((r.1, r.2 + 1), 0)).1 +
        (singleXError v b ((r.1, r.2), 1)).1 + (singleXError v b ((r.1 + 1, r.2), 1)).1 = 0) →
      ∃ e, Goal p p' 0 e := by
    intro p p' v b hv hp hr
    refine ⟨singleXError v b, by
        rw [errorSupport_singleXError, Finset.singleton_subset_iff, mem_siteQubits,
          Finset.mem_union]
        exact Or.inl hv,
      fun ⟨k', hk'⟩ ↦ by
        interval_cases k'
        · exact (toric_symp_zero_coord L _ p.1 p.2).trans hp
        · exact (toric_symp_one_coord L _ p.1 p.2).trans (by simp),
      fun r hrp hrp' ⟨k', hk'⟩ ↦ by
        interval_cases k'
        · exact (toric_symp_zero_coord L _ r.1 r.2).trans (hr r hrp hrp')
        · exact (toric_symp_one_coord L _ r.1 r.2).trans (by simp)⟩
  have mkZ : ∀ {p p' : Plaquette L} (v : Site L) (b : Fin 2), v ∈ plaquetteVertices p →
      ((singleZError v b ((p.1 + 1, p.2 + 1), 0)).2 + (singleZError v b ((p.1, p.2 + 1), 0)).2 +
        (singleZError v b ((p.1 + 1, p.2 + 1), 1)).2 + (singleZError v b ((p.1 + 1, p.2), 1)).2 =
          1) →
      (∀ r : Plaquette L, r ≠ p → r ≠ p' →
        (singleZError v b ((r.1 + 1, r.2 + 1), 0)).2 + (singleZError v b ((r.1, r.2 + 1), 0)).2 +
        (singleZError v b ((r.1 + 1, r.2 + 1), 1)).2 + (singleZError v b ((r.1 + 1, r.2), 1)).2 =
          0) →
      ∃ e, Goal p p' 1 e := by
    intro p p' v b hv hp hr
    refine ⟨singleZError v b, by
        rw [errorSupport_singleZError, Finset.singleton_subset_iff, mem_siteQubits,
          Finset.mem_union]
        exact Or.inl hv,
      fun ⟨k', hk'⟩ ↦ by
        interval_cases k'
        · exact (toric_symp_zero_coord L _ p.1 p.2).trans (by simp)
        · exact (toric_symp_one_coord L _ p.1 p.2).trans hp,
      fun r hrp hrp' ⟨k', hk'⟩ ↦ by
        interval_cases k'
        · exact (toric_symp_zero_coord L _ r.1 r.2).trans (by simp)
        · exact (toric_symp_one_coord L _ r.1 r.2).trans (hr r hrp hrp')⟩
  rcases p with ⟨x, y⟩; rcases p' with ⟨x', y'⟩; dsimp only [IsAdjPlaquette] at hadj
  fin_cases k
  · rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · subst y'; rcases hx with rfl | rfl
      · refine mkX (x + 1, y) 1 ((mem_plaquetteVertices).mpr ⟨Or.inr rfl, Or.inl rfl⟩)
          (by simp [singleXError, (hne_add x).symm]) fun ⟨rx, ry⟩ hrp hrp' ↦ ?_
        have h2 : (rx + 1, ry) ≠ (x + 1, y) := fun h ↦
          hrp (Prod.ext (add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2)
        simp [singleXError, hrp', h2]
      · refine mkX (x, y) 1 ((mem_plaquetteVertices).mpr ⟨Or.inl rfl, Or.inl rfl⟩)
          (by simp [singleXError, hne_add x]) fun ⟨rx, ry⟩ hrp hrp' ↦ ?_
        have h2 : (rx + 1, ry) ≠ (x, y) := fun h ↦
          hrp' (Prod.ext (eq_sub_of_add_eq (Prod.mk.inj h).1) (Prod.mk.inj h).2)
        simp [singleXError, hrp, h2]
    · subst x'; rcases hy with rfl | rfl
      · refine mkX (x, y + 1) 0 ((mem_plaquetteVertices).mpr ⟨Or.inl rfl, Or.inr rfl⟩)
          (by simp [singleXError, (hne_add y).symm]) fun ⟨rx, ry⟩ hrp hrp' ↦ ?_
        have h2 : (rx, ry + 1) ≠ (x, y + 1) := fun h ↦
          hrp (Prod.ext (Prod.mk.inj h).1 (add_right_cancel (Prod.mk.inj h).2))
        simp [singleXError, hrp', h2]
      · refine mkX (x, y) 0 ((mem_plaquetteVertices).mpr ⟨Or.inl rfl, Or.inl rfl⟩)
          (by simp [singleXError, hne_add y]) fun ⟨rx, ry⟩ hrp hrp' ↦ ?_
        have h2 : (rx, ry + 1) ≠ (x, y) := fun h ↦
          hrp' (Prod.ext (Prod.mk.inj h).1 (eq_sub_of_add_eq (Prod.mk.inj h).2))
        simp [singleXError, hrp, h2]
  · rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · subst y'; rcases hx with rfl | rfl
      · refine mkZ (x + 1, y + 1) 0 ((mem_plaquetteVertices).mpr ⟨Or.inr rfl, Or.inr rfl⟩)
          (by simp [singleZError, (hne_add x).symm]) fun ⟨rx, ry⟩ hrp hrp' ↦ ?_
        have h1 : (rx + 1, ry + 1) ≠ (x + 1, y + 1) := fun h ↦
          hrp (Prod.ext (add_right_cancel (Prod.mk.inj h).1) (add_right_cancel (Prod.mk.inj h).2))
        have h2 : (rx, ry + 1) ≠ (x + 1, y + 1) := fun h ↦
          hrp' (Prod.ext (Prod.mk.inj h).1 (add_right_cancel (Prod.mk.inj h).2))
        simp [singleZError, h1, h2]
      · refine mkZ (x, y + 1) 0 ((mem_plaquetteVertices).mpr ⟨Or.inl rfl, Or.inr rfl⟩)
          (by simp [singleZError, hne_add x]) fun ⟨rx, ry⟩ hrp hrp' ↦ ?_
        have h1 : (rx + 1, ry + 1) ≠ (x, y + 1) := fun h ↦
          hrp' (Prod.ext (eq_sub_of_add_eq (Prod.mk.inj h).1) (add_right_cancel (Prod.mk.inj h).2))
        have h2 : (rx, ry + 1) ≠ (x, y + 1) := fun h ↦
          hrp (Prod.ext (Prod.mk.inj h).1 (add_right_cancel (Prod.mk.inj h).2))
        simp [singleZError, h1, h2]
    · subst x'; rcases hy with rfl | rfl
      · refine mkZ (x + 1, y + 1) 1 ((mem_plaquetteVertices).mpr ⟨Or.inr rfl, Or.inr rfl⟩)
          (by simp [singleZError, (hne_add y).symm]) fun ⟨rx, ry⟩ hrp hrp' ↦ ?_
        have h1 : (rx + 1, ry + 1) ≠ (x + 1, y + 1) := fun h ↦
          hrp (Prod.ext (add_right_cancel (Prod.mk.inj h).1) (add_right_cancel (Prod.mk.inj h).2))
        have h2 : (rx + 1, ry) ≠ (x + 1, y + 1) := fun h ↦
          hrp' (Prod.ext (add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2)
        simp [singleZError, h1, h2]
      · refine mkZ (x + 1, y) 1 ((mem_plaquetteVertices).mpr ⟨Or.inr rfl, Or.inl rfl⟩)
          (by simp [singleZError, hne_add y]) fun ⟨rx, ry⟩ hrp hrp' ↦ ?_
        have h1 : (rx + 1, ry + 1) ≠ (x + 1, y) := fun h ↦
          hrp' (Prod.ext (add_right_cancel (Prod.mk.inj h).1) (eq_sub_of_add_eq (Prod.mk.inj h).2))
        have h2 : (rx + 1, ry) ≠ (x + 1, y) := fun h ↦
          hrp (Prod.ext (add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2)
        simp [singleZError, h1, h2]

/-- Kitaev's 2D toric code as a `Code2DTTI L 2 2` instance (`q = 2`, `p₀ = 2`, `w = 4`) for
`L ≥ 2`. -/
def toricCode2DTTI (L : ℕ) [NeZero L] (hL : 2 ≤ L) : Code2DTTI L 2 2 where
  stabCode := toricStabilizerCode L
  gen := toricGen L
  stabilizer_eq := rfl
  maxStabDeg := 4
  stabDeg_le := toric_stabDeg_le L
  trans_gen := by
    intro ⟨tx, ty⟩ ⟨px, py⟩ ⟨vx, vy⟩ k j
    have h1 : (vx + tx = px + tx + 1) ↔ (vx = px + 1) := by
      constructor <;> intro h <;> linear_combination h
    have h2 : (vy + ty = py + ty + 1) ↔ (vy = py + 1) := by
      constructor <;> intro h <;> linear_combination h
    have h3 : (vx + tx = px + tx) ↔ (vx = px) := add_right_cancel_iff
    have h4 : (vy + ty = py + ty) ↔ (vy = py) := add_right_cancel_iff
    fin_cases k <;> fin_cases j <;>
      simp [toricGen, PauliOp.symplecticVec_apply, toricXVec, toricZVec, h1, h2, h3, h4]
  local_gen := by
    intro ⟨px, py⟩ ⟨k, hk⟩ ⟨vx, vy⟩ ⟨j, hj⟩ hv
    rw [mem_plaquetteVertices] at hv
    rw [PauliOp.mem_support_iff]
    interval_cases k <;> interval_cases j <;>
      simp only [toricGen, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, PauliOp.xVec_pauliX,
        PauliOp.zVec_pauliX, Pi.zero_apply, ne_eq, not_true_eq_false, false_or, or_false,
        toricXVec, toricZVec, not_not] <;>
      (split_ifs <;> simp_all)
  localTransport := toric_localTransport L hL
  localAnnihilate := by
    intro pStar e hout
    refine ⟨0, by simp, fun ⟨r, k⟩ ↦ ?_⟩
    have h0 : PauliOp.symplecticInner (toricGen L (r, k)).symplecticVec 0 = 0 := by
      simp [PauliOp.symplecticInner_def]
    rw [h0]
    by_cases hr : r = pStar
    · subst r
      rcases k with ⟨k, hk⟩
      interval_cases k
      · have htot := toric_sum_syndrome_zero L e
        rw [Finset.sum_eq_single pStar] at htot
        · exact htot.symm
        · intro r _ hne; exact hout r hne 0
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have htot := toric_sum_syndrome_one L e
        rw [Finset.sum_eq_single pStar] at htot
        · exact htot.symm
        · intro r _ hne; exact hout r hne 1
        · intro h; exact (h (Finset.mem_univ _)).elim
    · exact (hout r hr k).symm

/-- Each qubit in `toricCode2DTTI` belongs to at most `4` stabilizer generators (`w = 4`). -/
@[simp]
theorem toricCode2DTTI_maxStabDeg {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    (toricCode2DTTI L hL).maxStabDeg = 4 := by rfl

/-- Explicit formula for the `Z`-plaquette syndrome (`k = 0`) of `toricCode2DTTI`. -/
theorem toricCode2DTTI_syndrome_zero {L : ℕ} [NeZero L] (hL : 2 ≤ L) (e : PauliError L 2)
    (fx fy : ZMod L) :
    (toricCode2DTTI L hL).syndrome e ((fx, fy), 0) =
      (e ((fx, fy), 0)).1 + (e ((fx, fy + 1), 0)).1 +
      (e ((fx, fy), 1)).1 + (e ((fx + 1, fy), 1)).1 :=
  toric_symp_zero_coord L e fx fy

/-- Explicit formula for the shifted vertex `X`-syndrome (`k = 1`) of `toricCode2DTTI`. -/
theorem toricCode2DTTI_syndrome_one {L : ℕ} [NeZero L] (hL : 2 ≤ L) (e : PauliError L 2)
    (fx fy : ZMod L) :
    (toricCode2DTTI L hL).syndrome e ((fx, fy), 1) =
      (e ((fx + 1, fy + 1), 0)).2 + (e ((fx, fy + 1), 0)).2 +
      (e ((fx + 1, fy + 1), 1)).2 + (e ((fx + 1, fy), 1)).2 :=
  toric_symp_one_coord L e fx fy

/-- Exact syndrome bridge between `toricCode2DTTI L` and upstream
`PaperLib.InformationTheory.Coding.CSSCode.toricCode2D L`. -/
theorem toricCode2DTTI_syndrome_eq_toricCode2D {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (e : PauliError L 2) (fx fy : ZMod L) :
    (toricCode2DTTI L hL).syndrome e ((fx, fy), 0) =
      (QuantumCoding.CSSCode.toricCode2D L).xSyndrome
        (fun q ↦ (e ((toricQubitEquiv L).symm q)).1) (fx, fy) ∧
    (toricCode2DTTI L hL).syndrome e ((fx, fy), 1) =
      (QuantumCoding.CSSCode.toricCode2D L).zSyndrome
        (fun q ↦ (e ((toricQubitEquiv L).symm q)).2) (fx + 1, fy + 1) := by
  constructor
  · change PauliOp.symplecticInner (toricGen L ((fx, fy), 0)).symplecticVec e = _
    rw [PauliOp.symplecticInner_def, QuantumCoding.CSSCode.xSyndrome_def]
    simp only [toricGen, PauliOp.symplecticVec_apply, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
      Pi.zero_apply, zero_mul, zero_add, Matrix.mulVec, dotProduct]
    refine Fintype.sum_equiv (toricQubitEquiv L) _ _ fun ⟨⟨ex, ey⟩, b⟩ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    exact congrArg (· * (e ((ex, ey), b)).1) (toricZVec_eq_toricCode2D_hZ L fx fy ex ey b)
  · change PauliOp.symplecticInner (toricGen L ((fx, fy), 1)).symplecticVec e = _
    rw [PauliOp.symplecticInner_def, QuantumCoding.CSSCode.zSyndrome_def]
    simp only [toricGen, PauliOp.symplecticVec_apply, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
      Pi.zero_apply, zero_mul, add_zero, Matrix.mulVec, dotProduct]
    refine Fintype.sum_equiv (toricQubitEquiv L) _ _ fun ⟨⟨ex, ey⟩, b⟩ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    exact congrArg (· * (e ((ex, ey), b)).2) (toricXVec_eq_toricCode2D_hX L fx fy ex ey b)

/-- Diagonal transpose symmetry on `PauliError L 2`: swaps `(x, y)` and qubit index `0 ↔ 1`. -/
@[expose] def toricTranspose {L : ℕ} (e : PauliError L 2) : PauliError L 2 :=
  fun ⟨⟨x, y⟩, b⟩ ↦ e ((y, x), 1 - b)

/-- Support membership under `toricTranspose`. -/
theorem mem_errorSupport_toricTranspose {L : ℕ} [NeZero L] (e : PauliError L 2)
    (x y : ZMod L) (b : Fin 2) :
    ((x, y), b) ∈ errorSupport (toricTranspose e) ↔ ((y, x), 1 - b) ∈ errorSupport e := by
  rw [mem_errorSupport, mem_errorSupport]; rfl

/-- `toricTranspose` is an involution. -/
@[simp]
theorem toricTranspose_invol {L : ℕ} (e : PauliError L 2) :
    toricTranspose (toricTranspose e) = e := by
  funext ⟨⟨x, y⟩, b⟩; fin_cases b <;> rfl

/-- `toricTranspose` preserves syndrome up to swapping plaquette coordinates
`(fx, fy) ↦ (fy, fx)`. -/
theorem toricCode2DTTI_syndrome_transpose {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (e : PauliError L 2) (fx fy : ZMod L) (k : Fin 2) :
    (toricCode2DTTI L hL).syndrome (toricTranspose e) ((fx, fy), k) =
      (toricCode2DTTI L hL).syndrome e ((fy, fx), k) := by
  have h0 : (1 : Fin 2) - 0 = 1 := rfl
  have h1 : (1 : Fin 2) - 1 = 0 := rfl
  fin_cases k
  · simp only [Fin.zero_eta, toricCode2DTTI_syndrome_zero, toricTranspose, h0, h1]; ring
  · simp only [Fin.mk_one, toricCode2DTTI_syndrome_one, toricTranspose, h0, h1]; ring

/-- `toricTranspose` preserves Pauli error weight. -/
theorem errorWeight_toricTranspose {L : ℕ} [NeZero L] (e : PauliError L 2) :
    errorWeight (toricTranspose e) = errorWeight e := by
  let equiv : Qubit L 2 ≃ Qubit L 2 :=
    { toFun := fun ⟨⟨x, y⟩, b⟩ ↦ ((y, x), 1 - b)
      invFun := fun ⟨⟨x, y⟩, b⟩ ↦ ((y, x), 1 - b)
      left_inv := fun ⟨⟨_, _⟩, b⟩ ↦ by fin_cases b <;> rfl
      right_inv := fun ⟨⟨_, _⟩, b⟩ ↦ by fin_cases b <;> rfl }
  refine Finset.card_bij (fun i _ ↦ equiv i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ equiv.injective h)
    (fun j hj ↦ ⟨equiv j, ?_, equiv.left_inv j⟩)
  · rcases i with ⟨⟨x, y⟩, b⟩
    rw [mem_errorSupport] at hi ⊢
    exact hi
  · rcases j with ⟨⟨x, y⟩, b⟩
    rw [mem_errorSupport] at hj ⊢
    have hsub : (1 : Fin 2) - (1 - b) = b := by fin_cases b <;> rfl
    simpa [toricTranspose, equiv, hsub] using hj

end ToricCode2DTTI

end Papers.arxiv_2606_18145
