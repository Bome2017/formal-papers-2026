module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lydia Gösmann, "A nilpotent version of the
   first Kac conjecture", arXiv:2610.37207, https://arxiv.org/abs/2610.37207v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.SimpleDimVector
public import Papers.arxiv_2610_37207.Defs

import Mathlib.Tactic.NormNum

/-!
# Dimension Vectors of Simple Representations

This module formalizes Section 5 (Dimension vectors for simple representations) of Lydia Gösmann,
*"A nilpotent version of the first Kac conjecture"* (`arXiv:2610.37207v1`, lines 338–368):

1. **Le Bruyn–Procesi characterization of simple dimension vectors** (Theorem 5.1):
   Over an algebraically closed field `K`, a dimension vector `d : Q → ℕ` on a finite quiver `Q`
   is realized by a simple representation in `TauCeti.dimensionRepSpace K Q d`
   (`theorem_5_1_simple_dimVector_iff`), equivalently by a finite-dimensional simple object of
   `TauCeti.QuiverRep K Q` (`theorem_5_1_simple_quiverRep_iff`), if and only if
   `Quiver.IsSimpleDimVector Q d` holds, i.e., one of the three combinatorial branches of
   `theorem_5_1_explicit_branches` holds.
2. **Combinatorial and edge-case remarks** (Remark 5.2):
   Characterization of non-cyclicity on strongly connected supports via strict arrow-count
   inequality (`remark_5_2_noncyclic_card_arrows_gt`), path-level characterization of strong
   connectivity on a subset (`remark_5_2_stronglyConnected_iff_paths`), and a concrete witness
   on the one-vertex loopless quiver `[0]` showing that the first branch of Theorem 5.1 is
   essential (`remark_5_2_loopless_single_essential`).
3. **Real and imaginary simple dimension vectors** (Definition 5.3):
   Partition of `Quiver.IsSimpleDimVector Q d` into real simple dimension vectors
   `IsRealSimpleDimVector Q d` (coordinate vectors at loopless vertices) and imaginary simple
   dimension vectors `IsImaginarySimpleDimVector Q d` (`isImaginarySimpleDimVector_iff`),
   accompanied by concrete non-vacuity witnesses (`isRealSimpleDimVector_punit_zeroLoop`,
   `isImaginarySimpleDimVector_oneLoop_one`, `isImaginarySimpleDimVector_twoVertexNeg_ones`).
4. **Generators of $\mathfrak{g}_Q^{\mathrm{nil}}$ via simple dimension vectors** (Lemma 5.4):
   Proof that `NilpotentKacGen Q d` holds if and only if `d` is either a real simple dimension
   vector or a positive integer multiple `k • d₀` (`1 ≤ k`) of an imaginary simple dimension
   vector (`lemma_5_4_nilpotentKacGen_iff`).

## Source correspondence

- `main.tex` (`arXiv:2610.37207v1`):
  - Theorem 5.1 (lines 341–349): `theorem_5_1_simple_dimVector_iff`,
    `theorem_5_1_simple_quiverRep_iff`, `theorem_5_1_explicit_branches`.
  - Remark 5.2 (lines 351–356): `remark_5_2_noncyclic_card_arrows_gt`,
    `remark_5_2_stronglyConnected_iff_paths`, `remark_5_2_loopless_single_essential`.
  - Definition 5.3 (lines 358–360): `IsRealSimpleDimVector`, `isRealSimpleDimVector_def`,
    `IsImaginarySimpleDimVector`, `isImaginarySimpleDimVector_def`,
    `isImaginarySimpleDimVector_iff`, `isRealSimpleDimVector_punit_zeroLoop`,
    `isImaginarySimpleDimVector_oneLoop_one`, `isImaginarySimpleDimVector_twoVertexNeg_ones`.
  - Lemma 5.4 (lines 362–368): `lemma_5_4_nilpotentKacGen_iff`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2610_37207

/-! ### Section 5: Theorem 5.1 (Le Bruyn–Procesi characterization of simple dimension vectors) -/

section Theorem51

/-- **Theorem 5.1 (Le Bruyn–Procesi, representation-space form)**: over an algebraically closed
field `K`, a dimension vector `d : Q → ℕ` on a finite quiver `Q` is the dimension vector of a
simple representation in `TauCeti.dimensionRepSpace K Q d` if and only if
`Quiver.IsSimpleDimVector Q d`. -/
theorem theorem_5_1_simple_dimVector_iff (K : Type*) [Field K] [IsAlgClosed K]
    {Q : Type*} [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    (∃ x : TauCeti.dimensionRepSpace K Q d, CategoryTheory.Simple x.toQuiverRep) ↔
      Quiver.IsSimpleDimVector Q d :=
  (Quiver.isSimpleDimVector_iff_exists_simpleRep K d).symm

/-- **Theorem 5.1 (Le Bruyn–Procesi, categorical `TauCeti.QuiverRep` form)**: over an algebraically
closed field `K`, a dimension vector `d : Q → ℕ` on a finite quiver `Q` is the dimension vector of
a finite-dimensional simple quiver representation `M : TauCeti.QuiverRep K Q` if and only if
`Quiver.IsSimpleDimVector Q d`. -/
theorem theorem_5_1_simple_quiverRep_iff.{u, v, w, t} (K : Type u) [Field K] [IsAlgClosed K]
    {Q : Type v} [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    (∃ M : TauCeti.QuiverRep.{u, v, w, max u t} K Q,
        TauCeti.IsFinDim K Q M ∧ TauCeti.dimVector M = d ∧ CategoryTheory.Simple M) ↔
      Quiver.IsSimpleDimVector Q d :=
  (Quiver.isSimpleDimVector_iff_exists_simple_quiverRep.{u, v, w, t} K d).symm

/-- **Theorem 5.1 (explicit 3-branch combinatorial characterization)**:
`Quiver.IsSimpleDimVector Q d` holds if and only if either:
1. `d = Pi.single i 1` for a loopless vertex `i`;
2. `Quiver.dimSupport d` is an oriented cycle and `d i = 1` for all `i ∈ Quiver.dimSupport d`; or
3. `Quiver.dimSupport d` is nonempty, strongly connected, and not an oriented cycle, with
   `⟨d, s_i⟩ ≤ 0` and `⟨s_i, d⟩ ≤ 0` for every vertex `i : Q`. -/
theorem theorem_5_1_explicit_branches {Q : Type*} [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    Quiver.IsSimpleDimVector Q d ↔
      (∃ i : Q, d = Pi.single i 1 ∧ IsEmpty (i ⟶ i)) ∨
      (Quiver.IsOrientedCycleOn Q (Quiver.dimSupport d) ∧
        ∀ i ∈ Quiver.dimSupport d, d i = 1) ∨
      ((Quiver.dimSupport d).Nonempty ∧
        Quiver.IsStronglyConnectedOn Q (Quiver.dimSupport d) ∧
        ¬ Quiver.IsOrientedCycleOn Q (Quiver.dimSupport d) ∧
        ∀ i : Q,
          TauCeti.eulerForm Q (Nat.cast ∘ d) (Nat.cast ∘ Pi.single i 1) ≤ 0 ∧
          TauCeti.eulerForm Q (Nat.cast ∘ Pi.single i 1) (Nat.cast ∘ d) ≤ 0) :=
  Quiver.isSimpleDimVector_iff d

end Theorem51

/-! ### Remark 5.2: Non-cyclicity arrow count, strong connectivity, and loopless singles -/

section Remark52

/-- **Remark 5.2(1) (non-cyclicity arrow count)**: on a strongly connected support `S` with at
least two vertices or at least one loop, `S` is not an oriented cycle if and only if the induced
subquiver on `S` has strictly more arrows than vertices (`|S| < ∑_{i,j ∈ S} |i ⟶ j|`). -/
theorem remark_5_2_noncyclic_card_arrows_gt {Q : Type*} [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {S : Set Q} [DecidablePred (· ∈ S)]
    (hsc : Quiver.IsStronglyConnectedOn Q S)
    (hsize : 2 ≤ (Finset.univ.filter (· ∈ S)).card ∨ ∃ i ∈ S, Nonempty (i ⟶ i)) :
    ¬ Quiver.IsOrientedCycleOn Q S ↔
      (Finset.univ.filter (· ∈ S)).card <
        ∑ i ∈ Finset.univ.filter (· ∈ S), ∑ j ∈ Finset.univ.filter (· ∈ S),
          Fintype.card (i ⟶ j) := by
  have hne : S.Nonempty := by
    rcases hsize with hcard | ⟨i, hi, _⟩
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by omega : 0 < 2) hcard)
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    · exact ⟨i, hi⟩
  exact Quiver.not_isOrientedCycleOn_iff_card_arrows_gt hne hsc hsize

/-- **Remark 5.2(1) (path characterization of strong connectivity)**: `S` is strongly connected in
`Q` if and only if for every `i, j ∈ S` there is a directed path in `Q` from `i` to `j` all of
whose vertices lie in `S`. -/
theorem remark_5_2_stronglyConnected_iff_paths {Q : Type*} [Quiver Q] (S : Set Q) :
    Quiver.IsStronglyConnectedOn Q S ↔
      ∀ i ∈ S, ∀ j ∈ S, ∃ p : Quiver.Path i j, ∀ u ∈ p.vertices, u ∈ S :=
  Quiver.isStronglyConnectedOn_iff_exists_path Q S

/-- **Remark 5.2(2) (necessity of the loopless-single branch)**: on the one-vertex quiver with
no arrows (`PUnit` with `Empty` arrows), the dimension vector `d = fun _ ↦ 1` is a simple
dimension vector and admits a simple representation over every algebraically closed field, even
though `⟨d, d⟩ = 1 > 0` (so the Euler-form nonpositivity condition of the third branch fails). -/
theorem remark_5_2_loopless_single_essential.{u} :
    let _ : Quiver.{0} PUnit.{1} := ⟨fun _ _ ↦ Empty⟩
    let _ : ∀ a b : PUnit.{1}, Fintype (a ⟶ b) := fun _ _ ↦ inferInstanceAs (Fintype Empty)
    Quiver.IsSimpleDimVector PUnit.{1} (fun _ ↦ 1) ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K],
        ∃ x : TauCeti.dimensionRepSpace K PUnit.{1} (fun _ ↦ 1),
          CategoryTheory.Simple x.toQuiverRep) ∧
      TauCeti.eulerForm PUnit.{1} (Nat.cast ∘ fun _ : PUnit.{1} ↦ (1 : ℕ))
        (Nat.cast ∘ fun _ : PUnit.{1} ↦ (1 : ℕ)) = 1 := by
  let _ : Quiver.{0} PUnit.{1} := ⟨fun _ _ ↦ Empty⟩
  let _ : ∀ a b : PUnit.{1}, Fintype (a ⟶ b) := fun _ _ ↦ inferInstanceAs (Fintype Empty)
  suffices Quiver.IsSimpleDimVector PUnit.{1} (fun _ ↦ 1) ∧
      (∀ (K : Type u) [Field K] [IsAlgClosed K],
        ∃ x : TauCeti.dimensionRepSpace K PUnit.{1} (fun _ ↦ 1),
          CategoryTheory.Simple x.toQuiverRep) ∧
      TauCeti.eulerForm PUnit.{1} (Nat.cast ∘ fun _ : PUnit.{1} ↦ (1 : ℕ))
        (Nat.cast ∘ fun _ : PUnit.{1} ↦ (1 : ℕ)) = 1 from this
  have hsimple : Quiver.IsSimpleDimVector PUnit.{1} (fun _ ↦ 1) := by
    rw [Quiver.isSimpleDimVector_iff]
    refine Or.inl ⟨PUnit.unit, ?_, inferInstanceAs (IsEmpty Empty)⟩
    funext x
    cases x
    simp
  refine ⟨hsimple, fun K _ _ ↦ (theorem_5_1_simple_dimVector_iff K _).mpr hsimple, ?_⟩
  rw [TauCeti.eulerForm_eq_sum_card]
  change (1 : ℤ) * 1 - (Fintype.card Empty : ℤ) * (1 * 1) = 1
  simp

end Remark52

/-! ### Definition 5.3: Real and imaginary simple dimension vectors -/

section Definition53

/-- **Definition 5.3 (real simple dimension vector)**: a dimension vector `d : Q → ℕ` is a
*real simple* dimension vector if `d = Pi.single i 1` for some loopless vertex `i : Q`. -/
def IsRealSimpleDimVector (Q : Type*) [Quiver Q] [DecidableEq Q] (d : Q → ℕ) : Prop :=
  ∃ i : Q, d = Pi.single i 1 ∧ IsEmpty (i ⟶ i)

/-- Definitional unfolding of `IsRealSimpleDimVector`. -/
@[simp]
theorem isRealSimpleDimVector_def {Q : Type*} [Quiver Q] [DecidableEq Q] (d : Q → ℕ) :
    IsRealSimpleDimVector Q d ↔ ∃ i : Q, d = Pi.single i 1 ∧ IsEmpty (i ⟶ i) :=
  Iff.rfl

/-- Every real simple dimension vector is a simple dimension vector. -/
theorem IsRealSimpleDimVector.isSimpleDimVector {Q : Type*} [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {d : Q → ℕ} (h : IsRealSimpleDimVector Q d) :
    Quiver.IsSimpleDimVector Q d :=
  (Quiver.isSimpleDimVector_iff d).mpr (Or.inl h)

/-- **Definition 5.3 (imaginary simple dimension vector)**: a dimension vector `d : Q → ℕ` is an
*imaginary simple* dimension vector if it is a simple dimension vector that is not a real simple
dimension vector. -/
def IsImaginarySimpleDimVector (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) : Prop :=
  let _ := Classical.decEq Q
  Quiver.IsSimpleDimVector Q d ∧ ¬ IsRealSimpleDimVector Q d

/-- Definitional unfolding of `IsImaginarySimpleDimVector`. -/
@[simp]
theorem isImaginarySimpleDimVector_def {Q : Type*} [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    IsImaginarySimpleDimVector Q d ↔
      Quiver.IsSimpleDimVector Q d ∧ ¬ IsRealSimpleDimVector Q d := by
  dsimp only [IsImaginarySimpleDimVector]
  have hdec : Classical.decEq Q = ‹DecidableEq Q› := Subsingleton.elim _ _
  rw [hdec]

/-- **Explicit 2-branch characterization of `IsImaginarySimpleDimVector`**: `d` is an imaginary
simple dimension vector if and only if either `Quiver.dimSupport d` is an oriented cycle with
`d = 1` on its support, or `Quiver.dimSupport d` is nonempty, strongly connected, and not an
oriented cycle with `⟨d, s_i⟩ ≤ 0` and `⟨s_i, d⟩ ≤ 0` for all `i : Q`. -/
theorem isImaginarySimpleDimVector_iff {Q : Type*} [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    IsImaginarySimpleDimVector Q d ↔
      (Quiver.IsOrientedCycleOn Q (Quiver.dimSupport d) ∧
        ∀ i ∈ Quiver.dimSupport d, d i = 1) ∨
      ((Quiver.dimSupport d).Nonempty ∧
        Quiver.IsStronglyConnectedOn Q (Quiver.dimSupport d) ∧
        ¬ Quiver.IsOrientedCycleOn Q (Quiver.dimSupport d) ∧
        ∀ i : Q,
          TauCeti.eulerForm Q (Nat.cast ∘ d) (Nat.cast ∘ Pi.single i 1) ≤ 0 ∧
          TauCeti.eulerForm Q (Nat.cast ∘ Pi.single i 1) (Nat.cast ∘ d) ≤ 0) := by
  rw [isImaginarySimpleDimVector_def, Quiver.isSimpleDimVector_iff, isRealSimpleDimVector_def]
  constructor
  · rintro ⟨h1 | h2 | h3, hnot1⟩
    · exact False.elim (hnot1 h1)
    · exact Or.inl h2
    · exact Or.inr h3
  · rintro (h2 | h3)
    · refine ⟨Or.inr (Or.inl h2), ?_⟩
      rintro ⟨i, rfl, hemp⟩
      have hsupp : Quiver.dimSupport (Pi.single i 1 : Q → ℕ) = {i} :=
        Quiver.dimSupport_single i Nat.one_pos
      have hcyc_single : Quiver.IsOrientedCycleOn Q {i} := hsupp ▸ h2.1
      obtain ⟨f⟩ := Quiver.exists_loop_of_isOrientedCycleOn_singleton hcyc_single
      exact hemp.false f
    · refine ⟨Or.inr (Or.inr h3), ?_⟩
      rintro ⟨i, rfl, hemp⟩
      have heuler := (h3.2.2.2 i).1
      rw [Quiver.eulerForm_single_right_le_zero_iff] at heuler
      have hsum0 : (∑ a : Q, Fintype.card (a ⟶ i) * (Pi.single i 1 : Q → ℕ) a) = 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro a _ hai
          simp [Pi.single_eq_of_ne hai]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      rw [Pi.single_eq_same, hsum0] at heuler
      omega

/-- Non-vacuity witness for `IsRealSimpleDimVector`: on the one-vertex quiver with empty arrows,
`d = fun _ ↦ 1` is a real simple dimension vector. -/
theorem isRealSimpleDimVector_punit_zeroLoop :
    let _ : Quiver.{0} PUnit.{1} := ⟨fun _ _ ↦ Empty⟩
    IsRealSimpleDimVector PUnit.{1} (fun _ ↦ 1) := by
  let _ : Quiver.{0} PUnit.{1} := ⟨fun _ _ ↦ Empty⟩
  suffices IsRealSimpleDimVector PUnit.{1} (fun _ ↦ 1) from this
  refine ⟨PUnit.unit, ?_, inferInstanceAs (IsEmpty Empty)⟩
  funext x
  cases x
  simp

/-- Non-vacuity witness for the oriented-cycle branch of `IsImaginarySimpleDimVector`: on the
one-loop quiver `TauCeti.Quiver.OneLoop`, `d = fun _ ↦ 1` is an imaginary simple dimension
vector. -/
theorem isImaginarySimpleDimVector_oneLoop_one :
    let _ : ∀ a b : TauCeti.Quiver.OneLoop, Fintype (a ⟶ b) :=
      fun _ _ ↦ inferInstanceAs (Fintype PUnit)
    IsImaginarySimpleDimVector TauCeti.Quiver.OneLoop (fun _ ↦ 1) := by
  let _ : ∀ a b : TauCeti.Quiver.OneLoop, Fintype (a ⟶ b) :=
    fun _ _ ↦ inferInstanceAs (Fintype PUnit)
  suffices IsImaginarySimpleDimVector TauCeti.Quiver.OneLoop (fun _ ↦ 1) from this
  rw [isImaginarySimpleDimVector_def]
  refine ⟨(Quiver.oneLoop_isSimpleDimVector_iff (fun _ ↦ 1)).mpr rfl, ?_⟩
  rintro ⟨i, _, hemp⟩
  cases i
  exact hemp.false TauCeti.Quiver.OneLoop.loop

/-- Non-vacuity witness for the non-cyclic strongly connected branch of
`IsImaginarySimpleDimVector`: on `TwoVertexNegQuiver`, `d = fun _ ↦ 1` is an imaginary simple
dimension vector. -/
theorem isImaginarySimpleDimVector_twoVertexNeg_ones :
    IsImaginarySimpleDimVector TwoVertexNegQuiver (fun _ ↦ 1) := by
  rw [isImaginarySimpleDimVector_iff]
  have hsupp : Quiver.dimSupport (fun _ : TwoVertexNegQuiver ↦ 1) = Set.univ := by
    ext x
    simp [Quiver.mem_dimSupport_iff]
  have hnc : ¬ Quiver.IsOrientedCycleOn TwoVertexNegQuiver
      (Quiver.dimSupport (fun _ : TwoVertexNegQuiver ↦ 1)) := by
    rw [hsupp, Quiver.isOrientedCycleOn_univ_iff]
    rintro ⟨_, _, hdeg⟩
    have h1 := (hdeg .v0).1
    have hsum : (∑ j : TwoVertexNegQuiver, Fintype.card (TwoVertexNegQuiver.v0 ⟶ j)) = 3 := by
      change (∑ j ∈ ({.v0, .v1} : Finset TwoVertexNegQuiver),
        Fintype.card (TwoVertexNegQuiver.v0 ⟶ j)) = 3
      rw [Finset.sum_pair (by decide)]
      rfl
    omega
  refine Or.inr ⟨⟨.v0, by simp [Quiver.mem_dimSupport_iff]⟩, ?_, hnc, fun i ↦ ?_⟩
  · rw [hsupp, Quiver.isStronglyConnectedOn_univ_iff]
    intro a b
    cases a <;> cases b
    · exact ⟨Quiver.Path.nil⟩
    · exact ⟨Quiver.Hom.toPath (⟨0, by decide⟩ : TwoVertexNegQuiver.v0 ⟶ .v1)⟩
    · exact ⟨Quiver.Hom.toPath (⟨0, by decide⟩ : TwoVertexNegQuiver.v1 ⟶ .v0)⟩
    · exact ⟨Quiver.Path.nil⟩
  · exact ⟨(IsNegativeEnoughEulerForm.eulerForm_nonpos _ _).1,
      (IsNegativeEnoughEulerForm.eulerForm_nonpos _ _).1⟩

end Definition53

/-! ### Lemma 5.4: Characterization of `NilpotentKacGen` via real and imaginary simples -/

section Lemma54

private lemma dimSupport_smul_of_one_le {Q : Type*} {k : ℕ} (hk : 1 ≤ k) (d₀ : Q → ℕ) :
    Quiver.dimSupport (k • d₀) = Quiver.dimSupport d₀ := by
  ext i
  simp only [Quiver.mem_dimSupport_iff, Pi.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> nlinarith

private lemma eulerForm_single_left_smul_iff {Q : Type*} [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {k : ℕ} (hk : 1 ≤ k) (d₀ : Q → ℕ) (i : Q) :
    TauCeti.eulerForm Q (Nat.cast ∘ Pi.single i 1) (Nat.cast ∘ (k • d₀)) ≤ 0 ↔
      TauCeti.eulerForm Q (Nat.cast ∘ Pi.single i 1) (Nat.cast ∘ d₀) ≤ 0 := by
  rw [Quiver.eulerForm_single_left_le_zero_iff, Quiver.eulerForm_single_left_le_zero_iff]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ b : Q, Fintype.card (i ⟶ b) * (k * d₀ b)) =
      k * ∑ b : Q, Fintype.card (i ⟶ b) * d₀ b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hsum]
  exact Nat.mul_le_mul_left_iff (by omega)

private lemma eulerForm_single_right_smul_iff {Q : Type*} [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {k : ℕ} (hk : 1 ≤ k) (d₀ : Q → ℕ) (i : Q) :
    TauCeti.eulerForm Q (Nat.cast ∘ (k • d₀)) (Nat.cast ∘ Pi.single i 1) ≤ 0 ↔
      TauCeti.eulerForm Q (Nat.cast ∘ d₀) (Nat.cast ∘ Pi.single i 1) ≤ 0 := by
  rw [Quiver.eulerForm_single_right_le_zero_iff, Quiver.eulerForm_single_right_le_zero_iff]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ a : Q, Fintype.card (a ⟶ i) * (k * d₀ a)) =
      k * ∑ a : Q, Fintype.card (a ⟶ i) * d₀ a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hsum]
  exact Nat.mul_le_mul_left_iff (by omega)

private lemma eulerForm_nonpos_of_isOrientedCycleOn {Q : Type*} [Quiver Q] [Fintype Q]
    [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] {d₀ : Q → ℕ}
    (hcyc : Quiver.IsOrientedCycleOn Q (Quiver.dimSupport d₀))
    (hd1 : ∀ i ∈ Quiver.dimSupport d₀, d₀ i = 1) (i : Q) :
    TauCeti.eulerForm Q (Nat.cast ∘ d₀) (Nat.cast ∘ Pi.single i 1) ≤ 0 ∧
      TauCeti.eulerForm Q (Nat.cast ∘ Pi.single i 1) (Nat.cast ∘ d₀) ≤ 0 := by
  classical
  rw [Quiver.eulerForm_single_right_le_zero_iff, Quiver.eulerForm_single_left_le_zero_iff]
  by_cases hi : i ∈ Quiver.dimSupport d₀
  · obtain ⟨_, _, hdeg⟩ := (Quiver.isOrientedCycleOn_iff (Quiver.dimSupport d₀)).mp hcyc
    obtain ⟨hout1, hin1⟩ := hdeg i hi
    have hdi1 : d₀ i = 1 := hd1 i hi
    have hin_le : 1 ≤ ∑ a : Q, Fintype.card (a ⟶ i) * d₀ a := by
      calc
        1 = ∑ a ∈ Finset.univ.filter (· ∈ Quiver.dimSupport d₀), Fintype.card (a ⟶ i) := hin1.symm
        _ = ∑ a ∈ Finset.univ.filter (· ∈ Quiver.dimSupport d₀), Fintype.card (a ⟶ i) * d₀ a := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [hd1 a (Finset.mem_filter.mp ha).2, mul_one]
        _ ≤ ∑ a : Q, Fintype.card (a ⟶ i) * d₀ a :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hout_le : 1 ≤ ∑ b : Q, Fintype.card (i ⟶ b) * d₀ b := by
      calc
        1 = ∑ b ∈ Finset.univ.filter (· ∈ Quiver.dimSupport d₀), Fintype.card (i ⟶ b) := hout1.symm
        _ = ∑ b ∈ Finset.univ.filter (· ∈ Quiver.dimSupport d₀), Fintype.card (i ⟶ b) * d₀ b := by
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            rw [hd1 b (Finset.mem_filter.mp hb).2, mul_one]
        _ ≤ ∑ b : Q, Fintype.card (i ⟶ b) * d₀ b :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    exact ⟨by omega, by omega⟩
  · have hdi0 : d₀ i = 0 := by
      by_contra hne0
      exact hi (Quiver.mem_dimSupport_iff.mpr (Nat.pos_of_ne_zero hne0))
    rw [hdi0]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- **Lemma 5.4**: the generator dimension vectors `NilpotentKacGen Q d` of the nilpotent
Kac–Moody Lie algebra $\mathfrak{g}_Q^{\mathrm{nil}}$ are precisely the real simple dimension
vectors and all positive integer multiples `k • d₀` (`1 ≤ k`) of the imaginary simple dimension
vectors. -/
theorem lemma_5_4_nilpotentKacGen_iff {Q : Type*} [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    NilpotentKacGen Q d ↔
      IsRealSimpleDimVector Q d ∨
        ∃ (k : ℕ) (d₀ : Q → ℕ), 1 ≤ k ∧ IsImaginarySimpleDimVector Q d₀ ∧ d = k • d₀ := by
  classical
  rw [nilpotentKacGen_iff]
  constructor
  · rintro (hreal | ⟨hne, hsc, heuler⟩)
    · exact Or.inl hreal
    · by_cases hcyc : Quiver.IsOrientedCycleOn Q (Quiver.dimSupport d)
      · obtain ⟨i₀, hi₀⟩ := hne
        have hk : 1 ≤ d i₀ := Quiver.mem_dimSupport_iff.mp hi₀
        have hconst : ∀ j ∈ Quiver.dimSupport d, d j = d i₀ := by
          refine fun j hj ↦ hcyc.eq_const_of_le_sum_out (fun i _ ↦ ?_) hj hi₀
          have hle := (Quiver.eulerForm_single_left_le_zero_iff d i).mp (heuler i).2
          have hsum_eq : (∑ b : Q, Fintype.card (i ⟶ b) * d b) =
              ∑ b ∈ Finset.univ.filter (· ∈ Quiver.dimSupport d), Fintype.card (i ⟶ b) * d b := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb ↦ ?_
            have hb_not : b ∉ Quiver.dimSupport d := fun hb' ↦
              hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb'⟩)
            have hdb0 : d b = 0 := by
              by_contra hne0
              exact hb_not (Quiver.mem_dimSupport_iff.mpr (Nat.pos_of_ne_zero hne0))
            simp [hdb0]
          rwa [← hsum_eq]
        let d₀ : Q → ℕ := fun j ↦ if j ∈ Quiver.dimSupport d then 1 else 0
        have hsupp0 : Quiver.dimSupport d₀ = Quiver.dimSupport d := by
          ext j
          simp only [d₀, Quiver.mem_dimSupport_iff]
          split_ifs with hj <;> simp [hj]
        have hd0_imag : IsImaginarySimpleDimVector Q d₀ := by
          rw [isImaginarySimpleDimVector_iff]
          refine Or.inl ⟨hsupp0.symm ▸ hcyc, fun j hj ↦ ?_⟩
          have hj' : j ∈ Quiver.dimSupport d := hsupp0 ▸ hj
          exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hj')
        refine Or.inr ⟨d i₀, d₀, hk, hd0_imag, ?_⟩
        funext j
        simp only [d₀, Pi.smul_apply, smul_eq_mul]
        split_ifs with hj
        · rw [hconst j hj, mul_one]
        · have hdj0 : d j = 0 := by
            by_contra hne0
            exact hj (Quiver.mem_dimSupport_iff.mpr (Nat.pos_of_ne_zero hne0))
          rw [hdj0, mul_zero]
      · refine Or.inr ⟨1, d, le_rfl, ?_, (one_smul ℕ d).symm⟩
        rw [isImaginarySimpleDimVector_iff]
        exact Or.inr ⟨hne, hsc, hcyc, heuler⟩
  · rintro (hreal | ⟨k, d₀, hk, hd0_imag, rfl⟩)
    · exact Or.inl hreal
    · rw [isImaginarySimpleDimVector_iff] at hd0_imag
      refine Or.inr ⟨?_, ?_, fun i ↦ ?_⟩
      · rw [dimSupport_smul_of_one_le hk]
        rcases hd0_imag with ⟨hcyc, _⟩ | ⟨hne, _⟩
        · exact ((Quiver.isOrientedCycleOn_iff (Quiver.dimSupport d₀)).mp hcyc).1
        · exact hne
      · rw [dimSupport_smul_of_one_le hk]
        rcases hd0_imag with ⟨hcyc, _⟩ | ⟨_, hsc, _⟩
        · exact ((Quiver.isOrientedCycleOn_iff (Quiver.dimSupport d₀)).mp hcyc).2.1
        · exact hsc
      · rw [eulerForm_single_right_smul_iff hk, eulerForm_single_left_smul_iff hk]
        rcases hd0_imag with ⟨hcyc, hd1⟩ | ⟨_, _, _, heuler⟩
        · exact eulerForm_nonpos_of_isOrientedCycleOn hcyc hd1 i
        · exact heuler i

end Lemma54

end Papers.arxiv_2610_37207
