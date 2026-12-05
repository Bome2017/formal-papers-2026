module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Tight-Binding Spectra of
   Finite Incidence Geometries: From Spatial Localization to $SU(6)$ Flavor Symmetry",
   arXiv:2606.08753 (v1), https://arxiv.org/abs/2606.08753. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Surface.DelPezzo.DoubleSix
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_08753.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Spectral Analysis of the Schläfli Double Six Configuration

Formalization of Part II (Sections 4–5 and Figure 2) and Part III (Sections 8–9) of
`arXiv:2606.08753v1` (P. Nurowski, *Tight-Binding Spectra of Finite Incidence Geometries:
From Spatial Localization to $SU(6)$ Flavor Symmetry*).

## Main definitions

- `Papers.«arxiv-2606.08753».SchlafliPoint`, `Papers.«arxiv-2606.08753».SchlafliLine`: the 30
  intersection points `p_{ij}` (`i ≠ j`) and 12 lines (`l_i` in family A, `L_j` in family B) of
  the Schläfli double six `(12_5, 30_2)` configuration.
- `Papers.«arxiv-2606.08753».schlafliReducedLineMatrix`: the `12 × 12` reduced block matrix
  `[[5 I_6, J_6 - I_6], [J_6 - I_6, 5 I_6]]`.
- `Papers.«arxiv-2606.08753».schlafliIsotropicState`, `Papers.«arxiv-2606.08753».schlafliTensorMap`,
  `Papers.«arxiv-2606.08753».schlafliVectorMap`: explicit eigenstates for the non-zero multiplets
  `±√10 t`, `±2t`, and `±√6 t`.
- `Papers.«arxiv-2606.08753».schlafliLineZeroMode`,
  `Papers.«arxiv-2606.08753».schlafliFourCycleMode`: the line-localized antisymmetric zero mode
  and the 4-cycle (rectangle) point-localized flat-band modes.

## Main theorems

- `Papers.«arxiv-2606.08753».schlafli_no_hamiltonian_cycle`: the 42-vertex Levi graph admits no
  Hamiltonian cycle.
- `Papers.«arxiv-2606.08753».schlafliLeviAutEquiv`: the Levi graph automorphism group is
  isomorphic to `Equiv.Perm (Fin 6) × Multiplicative (ZMod 2)` (order `1440`).
- `Papers.«arxiv-2606.08753».schlafli_incidence_transpose_mul_incidence`: `Bᵀ * B` equals the
  reduced block matrix.
- `Papers.«arxiv-2606.08753».schlafli_flatBand_lineAmplitudes_not_all_zero` and
  `Papers.«arxiv-2606.08753».schlafli_fourCycle_span_finrank_eq_nineteen`: erratum disproofs
  showing that the `20`-dimensional flat band splits as `19` point-localized 4-cycle modes plus
  `1` line-localized antisymmetric zero mode.
- `Papers.«arxiv-2606.08753».schlafli_spectrum_complete`: exact spectral decomposition of the
  42-dimensional tight-binding Hamiltonian into the 7 eigenvalues
  `{-√10 t, -√6 t, -2t, 0, 2t, √6 t, √10 t}` with multiplicities `(1, 5, 5, 20, 5, 5, 1)`.
- `Papers.«arxiv-2606.08753».schlafli_flatBand_finrank_eq_choose`,
  `Papers.«arxiv-2606.08753».schlafli_nonHermitian_flatBand_shift`, and
  `Papers.«arxiv-2606.08753».schlafli_delPezzo_incidence`: Part III correspondences and link to
  the cubic surface double six intersection form.
-/

namespace Papers.arxiv_2606_08753

public section

open scoped Matrix

/-! ### Section 1: The Schläfli Double Six Configuration `(12_5, 30_2)` -/

section Configuration

/-- The 30 intersection points `p_{ij}` (`i ≠ j`) of the Schläfli double six. -/
abbrev SchlafliPoint : Type := {p : Fin 6 × Fin 6 // p.1 ≠ p.2}

/-- The 12 lines of the Schläfli double six: six lines `l_i` in family A and six lines `L_j` in
family B. -/
inductive SchlafliLine : Type
  | lineA (i : Fin 6)
  | lineB (j : Fin 6)
  deriving DecidableEq

/-- Explicit equivalence between `SchlafliLine` and `Fin 6 ⊕ Fin 6`. -/
def schlafliLineEquiv : SchlafliLine ≃ Fin 6 ⊕ Fin 6 where
  toFun
    | .lineA i => Sum.inl i
    | .lineB j => Sum.inr j
  invFun
    | Sum.inl i => .lineA i
    | Sum.inr j => .lineB j
  left_inv l := by cases l <;> rfl
  right_inv x := by cases x <;> rfl

instance instFintypeSchlafliLine : Fintype SchlafliLine :=
  Fintype.ofEquiv (Fin 6 ⊕ Fin 6) schlafliLineEquiv.symm

/-- Incidence relation of the Schläfli double six: `p_{ij} ∈ l_i` and `p_{ij} ∈ L_j`. -/
instance instMembershipSchlafli : Membership SchlafliPoint SchlafliLine where
  mem l p := match l with
    | .lineA i => p.1.1 = i
    | .lineB j => p.1.2 = j

@[simp]
lemma mem_lineA_iff (p : SchlafliPoint) (i : Fin 6) :
    p ∈ SchlafliLine.lineA i ↔ p.1.1 = i := by rfl

@[simp]
lemma mem_lineB_iff (p : SchlafliPoint) (j : Fin 6) :
    p ∈ SchlafliLine.lineB j ↔ p.1.2 = j := by rfl

instance instDecidableMemSchlafli (p : SchlafliPoint) (l : SchlafliLine) : Decidable (p ∈ l) := by
  cases l with
  | lineA i => exact inferInstanceAs (Decidable (p.1.1 = i))
  | lineB j => exact inferInstanceAs (Decidable (p.1.2 = j))

/-- There are 30 intersection points in the Schläfli double six. -/
theorem card_schlafliPoint : Fintype.card SchlafliPoint = 30 := by decide

/-- There are 12 lines in the Schläfli double six. -/
theorem card_schlafliLine : Fintype.card SchlafliLine = 12 := by
  rw [Fintype.card_congr schlafliLineEquiv]; decide

/-- The Levi graph of the Schläfli double six has 42 vertices. -/
theorem card_schlafliLevi : Fintype.card (SchlafliPoint ⊕ SchlafliLine) = 42 := by
  rw [Fintype.card_sum, card_schlafliPoint, card_schlafliLine]

/-- The Schläfli double six is a partial linear space: two distinct lines meet in at most one
point. -/
instance instPartialLinearSchlafli : Configuration.PartialLinear SchlafliPoint SchlafliLine where
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    cases l₁ <;> cases l₂
    · exact Or.inr (congrArg SchlafliLine.lineA (h₁₁.symm.trans h₁₂))
    · exact Or.inl (Subtype.ext (Prod.ext (h₁₁.trans h₂₁.symm) (h₁₂.trans h₂₂.symm)))
    · exact Or.inl (Subtype.ext (Prod.ext (h₁₂.trans h₂₂.symm) (h₁₁.trans h₂₁.symm)))
    · exact Or.inr (congrArg SchlafliLine.lineB (h₁₁.symm.trans h₁₂))

/-- Every Schläfli point lies on exactly 2 lines. -/
theorem card_linesThrough_schlafli (p : SchlafliPoint) :
    Fintype.card {l : SchlafliLine // p ∈ l} = 2 := by
  have heq : {l : SchlafliLine // p ∈ l} ≃ Bool :=
    { toFun := fun l ↦ match l.1 with | .lineA _ => false | .lineB _ => true
      invFun := fun b ↦ if b then ⟨.lineB p.1.2, rfl⟩ else ⟨.lineA p.1.1, rfl⟩
      left_inv := fun ⟨l, hl⟩ ↦ by
        cases l with
        | lineA i => exact Subtype.ext (congrArg SchlafliLine.lineA hl)
        | lineB j => exact Subtype.ext (congrArg SchlafliLine.lineB hl)
      right_inv := fun b ↦ by cases b <;> rfl }
  rw [Fintype.card_congr heq]; decide

/-- Every Schläfli line contains exactly 5 points. -/
theorem card_pointsOn_schlafli (l : SchlafliLine) :
    Fintype.card {p : SchlafliPoint // p ∈ l} = 5 := by
  cases l with
  | lineA i =>
    have heq : {p : SchlafliPoint // p ∈ SchlafliLine.lineA i} ≃ {j : Fin 6 // j ≠ i} :=
      { toFun := fun p ↦ ⟨p.1.1.2, fun h ↦ p.1.2 (p.2.trans h.symm)⟩
        invFun := fun j ↦ ⟨⟨(i, j.1), j.2.symm⟩, rfl⟩
        left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, h⟩ ↦ by
          have ha : a = i := h; subst ha; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq]
  | lineB j =>
    have heq : {p : SchlafliPoint // p ∈ SchlafliLine.lineB j} ≃ {i : Fin 6 // i ≠ j} :=
      { toFun := fun p ↦ ⟨p.1.1.1, fun h ↦ p.1.2 (h.trans p.2.symm)⟩
        invFun := fun i ↦ ⟨⟨(i.1, j), i.2⟩, rfl⟩
        left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, h⟩ ↦ by
          have hb : b = j := h; subst hb; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq]

/-- The Schläfli double six is a tactical `(12_5, 30_2)` configuration. -/
instance instIsTacticalSchlafli : Configuration.IsTactical SchlafliPoint SchlafliLine 2 5 where
  finite_linesThrough _ := inferInstance
  lineCount_eq p := by
    rw [Configuration.lineCount, Nat.card_eq_fintype_card, card_linesThrough_schlafli]
  finite_pointsOn _ := inferInstance
  pointCount_eq l := by
    rw [Configuration.pointCount, Nat.card_eq_fintype_card, card_pointsOn_schlafli]

/-- Degree of a point vertex in the Schläfli Levi graph is 2. -/
theorem degree_schlafliLevi_inl (p : SchlafliPoint) :
    (Configuration.leviGraph SchlafliPoint SchlafliLine).degree (Sum.inl p) = 2 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr (Configuration.leviGraphNeighborInlEquiv (P := SchlafliPoint)
      (L := SchlafliLine) p), card_linesThrough_schlafli]

/-- Degree of a line vertex in the Schläfli Levi graph is 5. -/
theorem degree_schlafliLevi_inr (l : SchlafliLine) :
    (Configuration.leviGraph SchlafliPoint SchlafliLine).degree (Sum.inr l) = 5 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr (Configuration.leviGraphNeighborInrEquiv (P := SchlafliPoint)
      (L := SchlafliLine) l), card_pointsOn_schlafli]

/-- The Levi graph of the Schläfli double six has 60 edges. -/
theorem card_schlafliLevi_edges :
    (Configuration.leviGraph SchlafliPoint SchlafliLine).edgeFinset.card = 60 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges
    (Configuration.leviGraph SchlafliPoint SchlafliLine)
  rw [Fintype.sum_sum_type] at hsum
  simp only [degree_schlafliLevi_inl, degree_schlafliLevi_inr, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, card_schlafliPoint, card_schlafliLine] at hsum
  omega

/-- Figure 2 caption: the Schläfli Levi graph admits no Hamiltonian cycle since `30 ≠ 12`. -/
theorem schlafli_no_hamiltonian_cycle :
    ¬ ∃ (u : SchlafliPoint ⊕ SchlafliLine)
      (w : (Configuration.leviGraph SchlafliPoint SchlafliLine).Walk u u),
      w.IsCycle ∧ w.support.tail.toFinset = Finset.univ :=
  not_exists_hamiltonian_cycle_leviGraph (by rw [card_schlafliPoint, card_schlafliLine]; decide)

end Configuration

/-! ### Section 2: Automorphism Group `S_6 × ℤ_2` -/

section AutomorphismGroup

private def schlafliPairPoint (π : Equiv.Perm (Fin 6)) (ε : Multiplicative (ZMod 2))
    (p : SchlafliPoint) : SchlafliPoint :=
  if Multiplicative.toAdd ε = 0 then ⟨(π p.1.1, π p.1.2), π.injective.ne p.2⟩
  else ⟨(π p.1.2, π p.1.1), π.injective.ne p.2.symm⟩

private def schlafliPairLine (π : Equiv.Perm (Fin 6)) (ε : Multiplicative (ZMod 2)) :
    SchlafliLine → SchlafliLine
  | .lineA i => if Multiplicative.toAdd ε = 0 then .lineA (π i) else .lineB (π i)
  | .lineB j => if Multiplicative.toAdd ε = 0 then .lineB (π j) else .lineA (π j)

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ (a = 0 ↔ b = 0) := by
  revert a b; decide

private lemma schlafliPairPoint_mul (π₁ π₂ : Equiv.Perm (Fin 6))
    (ε₁ ε₂ : Multiplicative (ZMod 2)) (p : SchlafliPoint) :
    schlafliPairPoint (π₁ * π₂) (ε₁ * ε₂) p =
      schlafliPairPoint π₁ ε₁ (schlafliPairPoint π₂ ε₂ p) := by
  unfold schlafliPairPoint
  change (if Multiplicative.toAdd ε₁ + Multiplicative.toAdd ε₂ = 0 then _ else _) = _
  rcases eq_or_ne (Multiplicative.toAdd ε₁) 0 with h₁ | h₁ <;>
    rcases eq_or_ne (Multiplicative.toAdd ε₂) 0 with h₂ | h₂ <;>
    simp [h₁, h₂, zmod2_add_eq_zero_iff, Equiv.Perm.mul_apply]

private lemma schlafliPairLine_mul (π₁ π₂ : Equiv.Perm (Fin 6))
    (ε₁ ε₂ : Multiplicative (ZMod 2)) (l : SchlafliLine) :
    schlafliPairLine (π₁ * π₂) (ε₁ * ε₂) l =
      schlafliPairLine π₁ ε₁ (schlafliPairLine π₂ ε₂ l) := by
  cases l <;>
  · unfold schlafliPairLine
    change (if Multiplicative.toAdd ε₁ + Multiplicative.toAdd ε₂ = 0 then _ else _) = _
    rcases eq_or_ne (Multiplicative.toAdd ε₁) 0 with h₁ | h₁ <;>
      rcases eq_or_ne (Multiplicative.toAdd ε₂) 0 with h₂ | h₂ <;>
      simp [h₁, h₂, zmod2_add_eq_zero_iff, Equiv.Perm.mul_apply]

private lemma schlafliPairPoint_one (p : SchlafliPoint) : schlafliPairPoint 1 1 p = p := by
  simp [schlafliPairPoint]

private lemma schlafliPairLine_one (l : SchlafliLine) : schlafliPairLine 1 1 l = l := by
  cases l <;> simp [schlafliPairLine]

private lemma schlafliPair_mem_iff (π : Equiv.Perm (Fin 6)) (ε : Multiplicative (ZMod 2))
    (p : SchlafliPoint) (l : SchlafliLine) :
    schlafliPairPoint π ε p ∈ schlafliPairLine π ε l ↔ p ∈ l := by
  cases l <;> unfold schlafliPairPoint schlafliPairLine <;> split_ifs <;> simp

private def schlafliPairToAut (g : Equiv.Perm (Fin 6) × Multiplicative (ZMod 2)) :
    Configuration.leviGraph SchlafliPoint SchlafliLine ≃g
      Configuration.leviGraph SchlafliPoint SchlafliLine where
  toFun := Sum.map (schlafliPairPoint g.1 g.2) (schlafliPairLine g.1 g.2)
  invFun := Sum.map (schlafliPairPoint g.1⁻¹ g.2⁻¹) (schlafliPairLine g.1⁻¹ g.2⁻¹)
  left_inv u := by
    cases u with
    | inl p =>
      simp only [Sum.map_inl, ← schlafliPairPoint_mul, inv_mul_cancel, schlafliPairPoint_one]
    | inr l =>
      simp only [Sum.map_inr, ← schlafliPairLine_mul, inv_mul_cancel, schlafliPairLine_one]
  right_inv u := by
    cases u with
    | inl p =>
      simp only [Sum.map_inl, ← schlafliPairPoint_mul, mul_inv_cancel, schlafliPairPoint_one]
    | inr l =>
      simp only [Sum.map_inr, ← schlafliPairLine_mul, mul_inv_cancel, schlafliPairLine_one]
  map_rel_iff' {u v} := by
    cases u <;> cases v <;>
      simp [Configuration.not_leviGraph_adj_inl_inl, Configuration.not_leviGraph_adj_inr_inr,
        Configuration.leviGraph_adj_inl_inr, Configuration.leviGraph_adj_inr_inl,
        schlafliPair_mem_iff]

private def schlafliAutHom :
    Equiv.Perm (Fin 6) × Multiplicative (ZMod 2) →*
      (Configuration.leviGraph SchlafliPoint SchlafliLine ≃g
        Configuration.leviGraph SchlafliPoint SchlafliLine) where
  toFun := schlafliPairToAut
  map_one' := by
    ext u
    cases u with
    | inl p => exact congrArg Sum.inl (schlafliPairPoint_one p)
    | inr l => exact congrArg Sum.inr (schlafliPairLine_one l)
  map_mul' g₁ g₂ := by
    ext u
    cases u with
    | inl p => exact congrArg Sum.inl (schlafliPairPoint_mul g₁.1 g₂.1 g₁.2 g₂.2 p)
    | inr l => exact congrArg Sum.inr (schlafliPairLine_mul g₁.1 g₂.1 g₁.2 g₂.2 l)

private lemma schlafliAutHom_injective : Function.Injective schlafliAutHom := by
  intro ⟨π₁, ε₁⟩ ⟨π₂, ε₂⟩ h
  have hL : ∀ i : Fin 6, schlafliPairLine π₁ ε₁ (.lineA i) = schlafliPairLine π₂ ε₂ (.lineA i) :=
    fun i ↦ Sum.inr.inj (congrArg (fun σ ↦ σ (Sum.inr (.lineA i))) h)
  have hε0 : Multiplicative.toAdd ε₁ = 0 ↔ Multiplicative.toAdd ε₂ = 0 := by
    have h0 := hL 0; unfold schlafliPairLine at h0; split_ifs at h0 <;> simp_all
  have hε : ε₁ = ε₂ := by
    apply Multiplicative.toAdd.injective
    have hz : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
    exact hz _ _ hε0
  have hπ : π₁ = π₂ := by
    refine Equiv.ext fun i ↦ ?_
    have hi := hL i; rw [hε] at hi; unfold schlafliPairLine at hi
    split_ifs at hi
    · exact SchlafliLine.lineA.inj hi
    · exact SchlafliLine.lineB.inj hi
  exact Prod.ext hπ hε

private lemma schlafli_aut_preserves_parts
    (σ : Configuration.leviGraph SchlafliPoint SchlafliLine ≃g
      Configuration.leviGraph SchlafliPoint SchlafliLine) :
    (∀ p : SchlafliPoint, ∃ p' : SchlafliPoint, σ (Sum.inl p) = Sum.inl p') ∧
    (∀ l : SchlafliLine, ∃ l' : SchlafliLine, σ (Sum.inr l) = Sum.inr l') := by
  have hdeg : ∀ u, (Configuration.leviGraph SchlafliPoint SchlafliLine).degree (σ u) =
      (Configuration.leviGraph SchlafliPoint SchlafliLine).degree u := fun u ↦ by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_congr
      { toFun := fun ⟨v, hv⟩ ↦ ⟨σ.symm v, by simpa using σ.map_rel_iff.mp (by simpa using hv)⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨σ v, σ.map_rel_iff.mpr hv⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (σ.apply_symm_apply v)
        right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (σ.symm_apply_apply v) }
  refine ⟨fun p ↦ ?_, fun l ↦ ?_⟩
  · cases h : σ (Sum.inl p) with
    | inl p' => exact ⟨p', rfl⟩
    | inr l' =>
      have hd := hdeg (Sum.inl p)
      rw [h, degree_schlafliLevi_inr, degree_schlafliLevi_inl] at hd; omega
  · cases h : σ (Sum.inr l) with
    | inl p' =>
      have hd := hdeg (Sum.inr l)
      rw [h, degree_schlafliLevi_inl, degree_schlafliLevi_inr] at hd; omega
    | inr l' => exact ⟨l', rfl⟩

private def schlafliLinesAdj (l₁ l₂ : SchlafliLine) : Prop :=
  l₁ ≠ l₂ ∧ ∃ p : SchlafliPoint, p ∈ l₁ ∧ p ∈ l₂

private lemma schlafliLinesAdj_iff (l₁ l₂ : SchlafliLine) :
    schlafliLinesAdj l₁ l₂ ↔
      match l₁, l₂ with
      | .lineA _, .lineA _ => False
      | .lineB _, .lineB _ => False
      | .lineA i, .lineB j => i ≠ j
      | .lineB j, .lineA i => i ≠ j := by
  cases l₁ <;> cases l₂
  · simp only [schlafliLinesAdj, ne_eq, SchlafliLine.lineA.injEq, mem_lineA_iff, iff_false,
      not_and, not_exists]
    exact fun hne p h1 h2 ↦ hne (h1.symm.trans h2)
  · simp only [schlafliLinesAdj, ne_eq, reduceCtorEq, not_false_eq_true, mem_lineA_iff,
      mem_lineB_iff, true_and]
    exact ⟨fun ⟨⟨⟨_, _⟩, hab⟩, ha, hb⟩ ↦ by rwa [← ha, ← hb], fun hij ↦ ⟨⟨(_, _), hij⟩, rfl, rfl⟩⟩
  · simp only [schlafliLinesAdj, ne_eq, reduceCtorEq, not_false_eq_true, mem_lineB_iff,
      mem_lineA_iff, true_and]
    exact ⟨fun ⟨⟨⟨_, _⟩, hab⟩, hb, ha⟩ ↦ by rwa [← ha, ← hb], fun hij ↦ ⟨⟨(_, _), hij⟩, rfl, rfl⟩⟩
  · simp only [schlafliLinesAdj, ne_eq, SchlafliLine.lineB.injEq, mem_lineB_iff, iff_false,
      not_and, not_exists]
    exact fun hne p h1 h2 ↦ hne (h1.symm.trans h2)

private def schlafliSameFamily : SchlafliLine → SchlafliLine → Prop
  | .lineA _, .lineA _ => True
  | .lineB _, .lineB _ => True
  | .lineA _, .lineB _ => False
  | .lineB _, .lineA _ => False

private lemma exists_fin6_ne_two (a b : Fin 6) : ∃ k : Fin 6, k ≠ a ∧ k ≠ b := by
  revert a b; decide

private lemma schlafliSameFamily_iff_exists_common (l₁ l₂ : SchlafliLine) :
    schlafliSameFamily l₁ l₂ ↔
      ∃ l₃ : SchlafliLine, schlafliLinesAdj l₁ l₃ ∧ schlafliLinesAdj l₂ l₃ := by
  cases l₁ with
  | lineA i₁ =>
    cases l₂ with
    | lineA i₂ =>
      obtain ⟨k, hk1, hk2⟩ := exists_fin6_ne_two i₁ i₂
      exact ⟨fun _ ↦ ⟨.lineB k, (schlafliLinesAdj_iff _ _).mpr hk1.symm,
        (schlafliLinesAdj_iff _ _).mpr hk2.symm⟩, fun _ ↦ trivial⟩
    | lineB j₂ =>
      simp only [schlafliSameFamily, false_iff, not_exists, not_and]
      intro l₃ h1 h2; cases l₃ <;> simp [schlafliLinesAdj_iff] at h1 h2
  | lineB j₁ =>
    cases l₂ with
    | lineA i₂ =>
      simp only [schlafliSameFamily, false_iff, not_exists, not_and]
      intro l₃ h1 h2; cases l₃ <;> simp [schlafliLinesAdj_iff] at h1 h2
    | lineB j₂ =>
      obtain ⟨k, hk1, hk2⟩ := exists_fin6_ne_two j₁ j₂
      exact ⟨fun _ ↦ ⟨.lineA k, (schlafliLinesAdj_iff _ _).mpr hk1,
        (schlafliLinesAdj_iff _ _).mpr hk2⟩, fun _ ↦ trivial⟩

private lemma schlafliAutHom_surjective_of_lineA
    (σ : Configuration.leviGraph SchlafliPoint SchlafliLine ≃g
      Configuration.leviGraph SchlafliPoint SchlafliLine)
    (a0 : Fin 6) (h0 : σ (Sum.inr (.lineA 0)) = Sum.inr (.lineA a0)) :
    ∃ π : Equiv.Perm (Fin 6), schlafliAutHom (π, 1) = σ := by
  have hparts := schlafli_aut_preserves_parts σ
  have hparts_symm := schlafli_aut_preserves_parts σ.symm
  let σP : SchlafliPoint → SchlafliPoint := fun p ↦ (hparts.1 p).choose
  let σL : SchlafliLine → SchlafliLine := fun l ↦ (hparts.2 l).choose
  have hσP : ∀ p, σ (Sum.inl p) = Sum.inl (σP p) := fun p ↦ (hparts.1 p).choose_spec
  have hσL : ∀ l, σ (Sum.inr l) = Sum.inr (σL l) := fun l ↦ (hparts.2 l).choose_spec
  have hσL0 : σL (.lineA 0) = .lineA a0 := Sum.inr.inj ((hσL _).symm.trans h0)
  have hσL_inj : Function.Injective σL := fun l₁ l₂ h ↦
    Sum.inr.inj (σ.injective (by rw [hσL, hσL, h]))
  have hσL_surj : Function.Surjective σL := fun l' ↦ by
    obtain ⟨l, hl⟩ := hparts_symm.2 l'
    exact ⟨l, Sum.inr.inj (by rw [← hσL l, ← hl, σ.apply_symm_apply])⟩
  have hmem : ∀ p l, σP p ∈ σL l ↔ p ∈ l := fun p l ↦ by
    have h1 := σ.map_rel_iff (a := Sum.inl p) (b := Sum.inr l)
    rwa [hσP, hσL, Configuration.leviGraph_adj_inl_inr, Configuration.leviGraph_adj_inl_inr] at h1
  have hadj : ∀ l₁ l₂, schlafliLinesAdj (σL l₁) (σL l₂) ↔ schlafliLinesAdj l₁ l₂ := by
    intro l₁ l₂; constructor
    · rintro ⟨hne, p', hp1, hp2⟩
      obtain ⟨p, hp⟩ := hparts_symm.1 p'
      have hp_eq : σP p = p' := Sum.inl.inj (by rw [← hσP, ← hp, σ.apply_symm_apply])
      rw [← hp_eq] at hp1 hp2
      exact ⟨fun h ↦ hne (congrArg σL h), p, (hmem p l₁).mp hp1, (hmem p l₂).mp hp2⟩
    · rintro ⟨hne, p, hp1, hp2⟩
      exact ⟨hσL_inj.ne hne, σP p, (hmem p l₁).mpr hp1, (hmem p l₂).mpr hp2⟩
  have hfam : ∀ l₁ l₂, schlafliSameFamily (σL l₁) (σL l₂) ↔ schlafliSameFamily l₁ l₂ := by
    intro l₁ l₂
    rw [schlafliSameFamily_iff_exists_common, schlafliSameFamily_iff_exists_common]
    exact ⟨fun ⟨l₃', h1, h2⟩ ↦ let ⟨l₃, h3⟩ := hσL_surj l₃'; ⟨l₃, (hadj _ _).mp (h3 ▸ h1),
      (hadj _ _).mp (h3 ▸ h2)⟩, fun ⟨l₃, h1, h2⟩ ↦ ⟨σL l₃, (hadj _ _).mpr h1, (hadj _ _).mpr h2⟩⟩
  have hA : ∀ i : Fin 6, ∃ k : Fin 6, σL (.lineA i) = .lineA k := fun i ↦ by
    have hsf := (hfam (.lineA i) (.lineA 0)).mpr trivial; rw [hσL0] at hsf
    cases hi : σL (.lineA i) with
    | lineA k => exact ⟨k, rfl⟩
    | lineB k => rw [hi] at hsf; exact False.elim hsf
  have hB : ∀ j : Fin 6, ∃ k : Fin 6, σL (.lineB j) = .lineB k := fun j ↦ by
    have hsf : ¬ schlafliSameFamily (σL (.lineB j)) (σL (.lineA 0)) := by rw [hfam]; exact id
    rw [hσL0] at hsf
    cases hj : σL (.lineB j) with
    | lineA k => rw [hj] at hsf; exact False.elim (hsf trivial)
    | lineB k => exact ⟨k, rfl⟩
  let f : Fin 6 → Fin 6 := fun i ↦ (hA i).choose
  have hf : ∀ i, σL (.lineA i) = .lineA (f i) := fun i ↦ (hA i).choose_spec
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
    SchlafliLine.lineA.inj (hσL_inj (by rw [hf, hf, h]))
  let π : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hπA : ∀ i, σL (.lineA i) = .lineA (π i) := hf
  have hπB : ∀ j, σL (.lineB j) = .lineB (π j) := fun j ↦ by
    obtain ⟨k, hk⟩ := hB j
    have hnot : ¬ schlafliLinesAdj (σL (.lineA j)) (σL (.lineB j)) := by
      rw [hadj]; simp [schlafliLinesAdj_iff]
    rw [hπA j, hk, schlafliLinesAdj_iff, not_not] at hnot
    rw [hk, hnot]
  refine ⟨π, ?_⟩
  ext u
  cases u with
  | inl p =>
    rw [hσP]; change Sum.inl (schlafliPairPoint π 1 p) = Sum.inl (σP p); congr 1
    apply Subtype.ext
    have h1 : σP p ∈ σL (.lineA p.1.1) := (hmem p (.lineA p.1.1)).mpr rfl
    have h2 : σP p ∈ σL (.lineB p.1.2) := (hmem p (.lineB p.1.2)).mpr rfl
    rw [hπA, mem_lineA_iff] at h1; rw [hπB, mem_lineB_iff] at h2
    ext <;> simp [schlafliPairPoint, h1, h2]
  | inr l =>
    rw [hσL]
    cases l with
    | lineA i => simp [schlafliAutHom, schlafliPairToAut, schlafliPairLine, hπA]
    | lineB j => simp [schlafliAutHom, schlafliPairToAut, schlafliPairLine, hπB]

private lemma schlafliAutHom_surjective : Function.Surjective schlafliAutHom := by
  intro σ
  obtain ⟨l0, hl0⟩ := (schlafli_aut_preserves_parts σ).2 (.lineA 0)
  cases l0 with
  | lineA a0 =>
    obtain ⟨π, hπ⟩ := schlafliAutHom_surjective_of_lineA σ a0 hl0
    exact ⟨(π, 1), hπ⟩
  | lineB b0 =>
    let sw := schlafliAutHom (1, Multiplicative.ofAdd (1 : ZMod 2))
    have hsw : (sw * σ) (Sum.inr (.lineA 0)) = Sum.inr (.lineA b0) := by
      change sw (σ (Sum.inr (.lineA 0))) = Sum.inr (.lineA b0)
      rw [hl0]; simp [sw, schlafliAutHom, schlafliPairToAut, schlafliPairLine]
    obtain ⟨π, hπ⟩ := schlafliAutHom_surjective_of_lineA (sw * σ) b0 hsw
    have hsw2 : sw * sw = 1 := by
      rw [← map_mul]; convert map_one schlafliAutHom
      ext
      · simp
      · change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd (0 : ZMod 2)
        decide
    refine ⟨(π, Multiplicative.ofAdd (1 : ZMod 2)), ?_⟩
    have hmul : (π, Multiplicative.ofAdd (1 : ZMod 2)) =
        (1, Multiplicative.ofAdd (1 : ZMod 2)) * (π, 1) := by ext <;> simp
    rw [hmul, map_mul, hπ, ← mul_assoc, hsw2, one_mul]

/-- The automorphism group of the Schläfli double six Levi graph is isomorphic to
`S_6 × ℤ_2` (order `1440`). -/
noncomputable def schlafliLeviAutEquiv :
    (Configuration.leviGraph SchlafliPoint SchlafliLine ≃g
      Configuration.leviGraph SchlafliPoint SchlafliLine) ≃*
    Equiv.Perm (Fin 6) × Multiplicative (ZMod 2) :=
  (MulEquiv.ofBijective schlafliAutHom ⟨schlafliAutHom_injective, schlafliAutHom_surjective⟩).symm

/-- The automorphism group of the Schläfli double six Levi graph has order `1440`. -/
theorem card_schlafliLeviAut :
    Nat.card (Configuration.leviGraph SchlafliPoint SchlafliLine ≃g
      Configuration.leviGraph SchlafliPoint SchlafliLine) = 1440 := by
  rw [Nat.card_congr schlafliLeviAutEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  decide

end AutomorphismGroup

/-! ### Section 3: Schrödinger Equations (1)–(3) and Effective Squared Line Matrix -/

section SchrodingerAndEffectiveMatrix

/-- Action of the Schläfli tight-binding Hamiltonian on a point vertex `p_{ij}`. -/
theorem tightBindingOp_schlafli_inl {K : Type*} [CommRing K]
    (t : K) (ψ : SchlafliPoint ⊕ SchlafliLine → K) (i j : Fin 6) (hij : i ≠ j) :
    tightBindingOp SchlafliPoint SchlafliLine t ψ (Sum.inl ⟨(i, j), hij⟩) =
      -t * (ψ (Sum.inr (.lineA i)) + ψ (Sum.inr (.lineB j))) := by
  rw [tightBindingOp_apply_inl]; congr 1
  rw [← Equiv.sum_comp schlafliLineEquiv.symm, Fintype.sum_sum_type]
  have hA : (∑ x : Fin 6,
      if (⟨(i, j), hij⟩ : SchlafliPoint) ∈ schlafliLineEquiv.symm (Sum.inl x)
      then ψ (Sum.inr (schlafliLineEquiv.symm (Sum.inl x))) else 0) =
      ψ (Sum.inr (.lineA i)) := by simp [schlafliLineEquiv]
  have hB : (∑ y : Fin 6,
      if (⟨(i, j), hij⟩ : SchlafliPoint) ∈ schlafliLineEquiv.symm (Sum.inr y)
      then ψ (Sum.inr (schlafliLineEquiv.symm (Sum.inr y))) else 0) =
      ψ (Sum.inr (.lineB j)) := by simp [schlafliLineEquiv]
  rw [hA, hB]

/-- Action of the Schläfli tight-binding Hamiltonian on a family-A line `l_i`. -/
theorem tightBindingOp_schlafli_inr_lineA {K : Type*} [CommRing K]
    (t : K) (ψ : SchlafliPoint ⊕ SchlafliLine → K) (i : Fin 6) :
    tightBindingOp SchlafliPoint SchlafliLine t ψ (Sum.inr (.lineA i)) =
      -t * ∑ j : Fin 6, if h : i ≠ j then ψ (Sum.inl ⟨(i, j), h⟩) else 0 := by
  rw [tightBindingOp_apply_inr]; congr 1; rw [← Finset.sum_filter]
  have hfilt : (∑ j : Fin 6, if h : i ≠ j then ψ (Sum.inl ⟨(i, j), h⟩) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ i ≠ j),
        if h : i ≠ j then ψ (Sum.inl ⟨(i, j), h⟩) else 0 := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
  rw [hfilt]
  refine Finset.sum_bij (fun p _ ↦ p.1.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lineA_iff] at hp ⊢
    exact hp ▸ p.2
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lineA_iff] at hp₁ hp₂
    exact Subtype.ext (Prod.ext (hp₁.trans hp₂.symm) h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨(i, j), hj⟩, by simp [mem_lineA_iff], rfl⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lineA_iff] at hp
    split_ifs with hne
    · congr 2; exact Subtype.ext (Prod.ext hp rfl)
    · exact absurd (hp ▸ p.2) hne

/-- Action of the Schläfli tight-binding Hamiltonian on a family-B line `L_j`. -/
theorem tightBindingOp_schlafli_inr_lineB {K : Type*} [CommRing K]
    (t : K) (ψ : SchlafliPoint ⊕ SchlafliLine → K) (j : Fin 6) :
    tightBindingOp SchlafliPoint SchlafliLine t ψ (Sum.inr (.lineB j)) =
      -t * ∑ i : Fin 6, if h : i ≠ j then ψ (Sum.inl ⟨(i, j), h⟩) else 0 := by
  rw [tightBindingOp_apply_inr]; congr 1; rw [← Finset.sum_filter]
  have hfilt : (∑ i : Fin 6, if h : i ≠ j then ψ (Sum.inl ⟨(i, j), h⟩) else 0) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 6 ↦ i ≠ j),
        if h : i ≠ j then ψ (Sum.inl ⟨(i, j), h⟩) else 0 := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
  rw [hfilt]
  refine Finset.sum_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lineB_iff] at hp ⊢
    exact hp ▸ p.2
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lineB_iff] at hp₁ hp₂
    exact Subtype.ext (Prod.ext h (hp₁.trans hp₂.symm))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨(i, j), hi⟩, by simp [mem_lineB_iff], rfl⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lineB_iff] at hp
    split_ifs with hne
    · congr 2; exact Subtype.ext (Prod.ext rfl hp)
    · exact absurd (hp ▸ p.2) hne

/-- Coupled Schrödinger equations (1)–(3) for an eigenstate `H ψ = E • ψ`. -/
theorem schlafli_schrodinger_equations {K : Type*} [CommRing K]
    {t E : K} {ψ : SchlafliPoint ⊕ SchlafliLine → K}
    (hψ : tightBindingOp SchlafliPoint SchlafliLine t ψ = E • ψ) :
    (∀ (i j : Fin 6) (hij : i ≠ j),
      -t * (ψ (Sum.inr (.lineA i)) + ψ (Sum.inr (.lineB j))) = E * ψ (Sum.inl ⟨(i, j), hij⟩)) ∧
    (∀ i : Fin 6,
      -t * (∑ j : Fin 6, if h : i ≠ j then ψ (Sum.inl ⟨(i, j), h⟩) else 0) =
        E * ψ (Sum.inr (.lineA i))) ∧
    (∀ j : Fin 6,
      -t * (∑ i : Fin 6, if h : i ≠ j then ψ (Sum.inl ⟨(i, j), h⟩) else 0) =
        E * ψ (Sum.inr (.lineB j))) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · have h := congrFun hψ (Sum.inl ⟨(i, j), hij⟩)
    rw [tightBindingOp_schlafli_inl] at h; exact h
  · have h := congrFun hψ (Sum.inr (.lineA i))
    rw [tightBindingOp_schlafli_inr_lineA] at h; exact h
  · have h := congrFun hψ (Sum.inr (.lineB j))
    rw [tightBindingOp_schlafli_inr_lineB] at h; exact h

/-- The reduced `12 × 12` squared line block matrix `[[5 I_6, J_6 - I_6], [J_6 - I_6, 5 I_6]]`. -/
def schlafliReducedLineMatrix (K : Type*) [Semiring K] : Matrix SchlafliLine SchlafliLine K :=
  Matrix.of fun l₁ l₂ ↦
    match l₁, l₂ with
    | .lineA i, .lineA i' => if i = i' then 5 else 0
    | .lineB j, .lineB j' => if j = j' then 5 else 0
    | .lineA i, .lineB j => if i ≠ j then 1 else 0
    | .lineB j, .lineA i => if i ≠ j then 1 else 0

lemma schlafliReducedLineMatrix_def (K : Type*) [Semiring K] :
    schlafliReducedLineMatrix K = Matrix.of fun l₁ l₂ ↦
      match l₁, l₂ with
      | .lineA i, .lineA i' => if i = i' then 5 else 0
      | .lineB j, .lineB j' => if j = j' then 5 else 0
      | .lineA i, .lineB j => if i ≠ j then 1 else 0
      | .lineB j, .lineA i => if i ≠ j then 1 else 0 := by rfl

@[simp]
lemma schlafliReducedLineMatrix_lineA_lineA (K : Type*) [Semiring K] (i i' : Fin 6) :
    schlafliReducedLineMatrix K (.lineA i) (.lineA i') = if i = i' then 5 else 0 := by rfl

@[simp]
lemma schlafliReducedLineMatrix_lineB_lineB (K : Type*) [Semiring K] (j j' : Fin 6) :
    schlafliReducedLineMatrix K (.lineB j) (.lineB j') = if j = j' then 5 else 0 := by rfl

@[simp]
lemma schlafliReducedLineMatrix_lineA_lineB (K : Type*) [Semiring K] (i j : Fin 6) :
    schlafliReducedLineMatrix K (.lineA i) (.lineB j) = if i ≠ j then 1 else 0 := by rfl

@[simp]
lemma schlafliReducedLineMatrix_lineB_lineA (K : Type*) [Semiring K] (j i : Fin 6) :
    schlafliReducedLineMatrix K (.lineB j) (.lineA i) = if i ≠ j then 1 else 0 := by rfl

private lemma card_common_points_schlafli (l₁ l₂ : SchlafliLine) :
    (Finset.univ.filter fun p : SchlafliPoint ↦ p ∈ l₁ ∧ p ∈ l₂).card =
      match l₁, l₂ with
      | .lineA i, .lineA i' => if i = i' then 5 else 0
      | .lineB j, .lineB j' => if j = j' then 5 else 0
      | .lineA i, .lineB j => if i ≠ j then 1 else 0
      | .lineB j, .lineA i => if i ≠ j then 1 else 0 := by
  cases l₁ <;> cases l₂ <;> rename_i a b <;> revert a b <;> decide

/-- The reduced line Gram matrix `Bᵀ * B` of the Schläfli double six equals
`[[5 I_6, J_6 - I_6], [J_6 - I_6, 5 I_6]]`. -/
theorem schlafli_incidence_transpose_mul_incidence (K : Type*) [CommSemiring K] :
    (incidenceMatrix SchlafliPoint SchlafliLine K)ᵀ *
      incidenceMatrix SchlafliPoint SchlafliLine K =
    schlafliReducedLineMatrix K := by
  ext l₁ l₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, incidenceMatrix_apply]
  have hsum : (∑ p : SchlafliPoint,
      (if p ∈ l₁ then (1 : K) else 0) * (if p ∈ l₂ then (1 : K) else 0)) =
      ((Finset.univ.filter fun p : SchlafliPoint ↦ p ∈ l₁ ∧ p ∈ l₂).card : K) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : p ∈ l₁ <;> by_cases h2 : p ∈ l₂ <;> simp [h1, h2]
  rw [hsum, card_common_points_schlafli]
  cases l₁ <;> cases l₂ <;> simp only [schlafliReducedLineMatrix_lineA_lineA,
    schlafliReducedLineMatrix_lineA_lineB, schlafliReducedLineMatrix_lineB_lineA,
    schlafliReducedLineMatrix_lineB_lineB] <;> split_ifs <;> norm_num

/-- Effective squared Hamiltonian on the 12-dimensional line subspace. -/
theorem sq_tightBindingOp_schlafli_inr {K : Type*} [CommRing K]
    (t : K) (ψ : SchlafliPoint ⊕ SchlafliLine → K) (l : SchlafliLine) :
    ((tightBindingOp SchlafliPoint SchlafliLine t) ^ 2) ψ (Sum.inr l) =
      t ^ 2 * (schlafliReducedLineMatrix K *ᵥ (ψ ∘ Sum.inr)) l := by
  rw [sq_tightBindingOp_apply_inr, schlafli_incidence_transpose_mul_incidence]

end SchrodingerAndEffectiveMatrix

/-! ### Section 4: Explicit Multiplets (`±√10 t`, `±2t`, `±√6 t`) -/

section Multiplets

private lemma sum_ne_const_left (i : Fin 6) (c : ℂ) :
    (∑ j : Fin 6, if i ≠ j then c else 0) = 5 * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun j : Fin 6 ↦ i ≠ j).card = 5 := by
    have h1 : (Finset.univ.filter fun j : Fin 6 ↦ i ≠ j) = Finset.univ.erase i := by
      ext j; simp [ne_comm]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i)]; decide
  rw [hc]; norm_num

private lemma sum_ne_const_right (j : Fin 6) (c : ℂ) :
    (∑ i : Fin 6, if i ≠ j then c else 0) = 5 * c := by
  convert sum_ne_const_left j c using 2
  simp [ne_comm]

/-- Isotropic singlet state for `E = s * √10 * t` (`s = ±1`): `A_i = 1`, `B_j = 1`,
`C_{ij} = -s * √(2/5)`. -/
noncomputable def schlafliIsotropicState (s : ℂ) : SchlafliPoint ⊕ SchlafliLine → ℂ
  | Sum.inr (.lineA _) => 1
  | Sum.inr (.lineB _) => 1
  | Sum.inl _ => -s * ((Real.sqrt (2 / 5) : ℝ) : ℂ)

@[simp]
lemma schlafliIsotropicState_lineA (s : ℂ) (i : Fin 6) :
    schlafliIsotropicState s (Sum.inr (.lineA i)) = 1 := by rfl

@[simp]
lemma schlafliIsotropicState_lineB (s : ℂ) (j : Fin 6) :
    schlafliIsotropicState s (Sum.inr (.lineB j)) = 1 := by rfl

@[simp]
lemma schlafliIsotropicState_inl (s : ℂ) (p : SchlafliPoint) :
    schlafliIsotropicState s (Sum.inl p) = -s * ((Real.sqrt (2 / 5) : ℝ) : ℂ) := by rfl

/-- The isotropic singlets are exact eigenvectors with eigenvalues `±√10 * t`. -/
theorem schlafliIsotropicState_mem_eigenspace (t : ℝ) {s : ℂ} (hs : s ^ 2 = 1) :
    schlafliIsotropicState s ∈
      Module.End.eigenspace (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ))
        (s * ((Real.sqrt 10 : ℝ) : ℂ) * (t : ℂ)) := by
  rw [Module.End.mem_eigenspace_iff]
  have h10 : Real.sqrt 10 * Real.sqrt (2 / 5) = 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10),
      show (10 : ℝ) * (2 / 5) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h5 : (5 : ℝ) * Real.sqrt (2 / 5) = Real.sqrt 10 := by
    have hsq : ((5 : ℝ) * Real.sqrt (2 / 5)) ^ 2 = 10 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 5)]; norm_num
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 5 * Real.sqrt (2 / 5)), hsq]
  have h10C : ((Real.sqrt 10 : ℝ) : ℂ) * ((Real.sqrt (2 / 5) : ℝ) : ℂ) = 2 := by
    exact_mod_cast h10
  have h5C : (5 : ℂ) * ((Real.sqrt (2 / 5) : ℝ) : ℂ) = ((Real.sqrt 10 : ℝ) : ℂ) := by
    exact_mod_cast h5
  ext u
  cases u with
  | inl p =>
    rcases p with ⟨⟨i, j⟩, hij⟩
    rw [tightBindingOp_schlafli_inl]
    simp only [schlafliIsotropicState_lineA, schlafliIsotropicState_lineB,
      schlafliIsotropicState_inl, Pi.smul_apply, smul_eq_mul]
    calc -(t : ℂ) * (1 + 1)
        = -(s ^ 2) * (((Real.sqrt 10 : ℝ) : ℂ) * ((Real.sqrt (2 / 5) : ℝ) : ℂ)) * (t : ℂ) := by
          rw [hs, h10C]; ring
      _ = s * ((Real.sqrt 10 : ℝ) : ℂ) * (t : ℂ) *
            (-s * ((Real.sqrt (2 / 5) : ℝ) : ℂ)) := by ring
  | inr l =>
    cases l with
    | lineA i =>
      rw [tightBindingOp_schlafli_inr_lineA]
      simp only [schlafliIsotropicState_inl, schlafliIsotropicState_lineA, Pi.smul_apply,
        smul_eq_mul, mul_one, dite_eq_ite, sum_ne_const_left]
      linear_combination (s * (t : ℂ)) * h5C
    | lineB j =>
      rw [tightBindingOp_schlafli_inr_lineB]
      simp only [schlafliIsotropicState_inl, schlafliIsotropicState_lineB, Pi.smul_apply,
        smul_eq_mul, mul_one, dite_eq_ite, sum_ne_const_right]
      linear_combination (s * (t : ℂ)) * h5C

private def sumFin6 : (Fin 6 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ k : Fin 6, v k
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c v := by simp [Finset.mul_sum]

/-- The 5-dimensional subspace of traceless vectors `v : Fin 6 → ℂ` (`∑ k, v k = 0`). -/
def tracelessFin6 : Submodule ℂ (Fin 6 → ℂ) := LinearMap.ker sumFin6

@[simp]
lemma mem_tracelessFin6_iff (v : Fin 6 → ℂ) :
    v ∈ tracelessFin6 ↔ ∑ k : Fin 6, v k = 0 := Iff.rfl

/-- The traceless subspace of `ℂ⁶` has dimension 5. -/
theorem finrank_tracelessFin6 : Module.finrank ℂ tracelessFin6 = 5 := by
  have hrange : LinearMap.range sumFin6 = ⊤ :=
    Submodule.eq_top_iff'.mpr fun c ↦ ⟨fun k ↦ if k = 0 then c else 0, by simp [sumFin6]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker sumFin6
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hrk
  have : Module.finrank ℂ (LinearMap.ker sumFin6) = 5 := by omega
  exact this

private lemma sum_ne_of_traceless_left {v : Fin 6 → ℂ} (hv : v ∈ tracelessFin6) (i : Fin 6) :
    (∑ j : Fin 6, if i ≠ j then v j else 0) = -v i := by
  have hsum : ∑ j : Fin 6, v j = 0 := (mem_tracelessFin6_iff v).mp hv
  have hsplit : (∑ j : Fin 6, v j) = v i + ∑ j : Fin 6, if i ≠ j then v j else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1; rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp [ne_comm]) (fun _ _ ↦ rfl)
  linear_combination hsum - hsplit

private lemma sum_ne_of_traceless_right {v : Fin 6 → ℂ} (hv : v ∈ tracelessFin6) (j : Fin 6) :
    (∑ i : Fin 6, if i ≠ j then v i else 0) = -v j := by
  convert sum_ne_of_traceless_left hv j using 2; simp [ne_comm]

/-- Linear embedding of traceless weight vectors into the `E = ±2t` tensor multiplet. -/
noncomputable def schlafliTensorMap (s : ℂ) :
    (Fin 6 → ℂ) →ₗ[ℂ] (SchlafliPoint ⊕ SchlafliLine → ℂ) where
  toFun v u := match u with
    | Sum.inr (.lineA i) => v i
    | Sum.inr (.lineB j) => v j
    | Sum.inl p => -(s / 2) * (v p.1.1 + v p.1.2)
  map_add' _ _ := by ext x; cases x with | inl _ => simp; ring | inr l => cases l <;> simp
  map_smul' _ _ := by ext x; cases x with | inl _ => simp; ring | inr l => cases l <;> simp

@[simp]
lemma schlafliTensorMap_lineA (s : ℂ) (v : Fin 6 → ℂ) (i : Fin 6) :
    schlafliTensorMap s v (Sum.inr (.lineA i)) = v i := by rfl

@[simp]
lemma schlafliTensorMap_lineB (s : ℂ) (v : Fin 6 → ℂ) (j : Fin 6) :
    schlafliTensorMap s v (Sum.inr (.lineB j)) = v j := by rfl

@[simp]
lemma schlafliTensorMap_inl (s : ℂ) (v : Fin 6 → ℂ) (p : SchlafliPoint) :
    schlafliTensorMap s v (Sum.inl p) = -(s / 2) * (v p.1.1 + v p.1.2) := by rfl

lemma schlafliTensorMap_injective (s : ℂ) : Function.Injective (schlafliTensorMap s) :=
  fun _ _ h ↦ funext fun i ↦ congrFun h (Sum.inr (.lineA i))

/-- For any traceless `v`, `schlafliTensorMap s v` (`s^2 = 1`) is an exact `(2 * s * t)`-eigenvector
of the Schläfli tight-binding Hamiltonian. -/
theorem schlafliTensorMap_mem_eigenspace (t : ℝ) {s : ℂ} (hs : s ^ 2 = 1)
    {v : Fin 6 → ℂ} (hv : v ∈ tracelessFin6) :
    schlafliTensorMap s v ∈
      Module.End.eigenspace (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ))
        (s * 2 * (t : ℂ)) := by
  rw [Module.End.mem_eigenspace_iff]
  ext u
  cases u with
  | inl p =>
    rcases p with ⟨⟨i, j⟩, hij⟩; rw [tightBindingOp_schlafli_inl]
    simp only [schlafliTensorMap_lineA, schlafliTensorMap_lineB, schlafliTensorMap_inl,
      Pi.smul_apply, smul_eq_mul]
    linear_combination (-(t : ℂ) * (v i + v j)) * hs.symm
  | inr l =>
    cases l with
    | lineA i =>
      rw [tightBindingOp_schlafli_inr_lineA]
      simp only [schlafliTensorMap_inl, schlafliTensorMap_lineA, Pi.smul_apply, smul_eq_mul,
        dite_eq_ite]
      have hsplit : (∑ j : Fin 6, if i ≠ j then -(s / 2) * (v i + v j) else 0) =
          -(s / 2) * ((∑ j : Fin 6, if i ≠ j then v i else 0) +
            ∑ j : Fin 6, if i ≠ j then v j else 0) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      rw [hsplit, sum_ne_const_left, sum_ne_of_traceless_left hv]; ring
    | lineB j =>
      rw [tightBindingOp_schlafli_inr_lineB]
      simp only [schlafliTensorMap_inl, schlafliTensorMap_lineB, Pi.smul_apply, smul_eq_mul,
        dite_eq_ite]
      have hsplit : (∑ i : Fin 6, if i ≠ j then -(s / 2) * (v i + v j) else 0) =
          -(s / 2) * ((∑ i : Fin 6, if i ≠ j then v i else 0) +
            ∑ i : Fin 6, if i ≠ j then v j else 0) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [hsplit, sum_ne_const_right, sum_ne_of_traceless_right hv]; ring

/-- Linear embedding of traceless weight vectors into the `E = ±√6 t` vector multiplet. -/
noncomputable def schlafliVectorMap (s : ℂ) :
    (Fin 6 → ℂ) →ₗ[ℂ] (SchlafliPoint ⊕ SchlafliLine → ℂ) where
  toFun v u := match u with
    | Sum.inr (.lineA i) => v i
    | Sum.inr (.lineB j) => -v j
    | Sum.inl p => -(s / ((Real.sqrt 6 : ℝ) : ℂ)) * (v p.1.1 - v p.1.2)
  map_add' _ _ := by
    ext x; cases x with | inl _ => simp; ring | inr l => cases l <;> simp; ring
  map_smul' _ _ := by
    ext x; cases x with | inl _ => simp; ring | inr l => cases l <;> simp

@[simp]
lemma schlafliVectorMap_lineA (s : ℂ) (v : Fin 6 → ℂ) (i : Fin 6) :
    schlafliVectorMap s v (Sum.inr (.lineA i)) = v i := by rfl

@[simp]
lemma schlafliVectorMap_lineB (s : ℂ) (v : Fin 6 → ℂ) (j : Fin 6) :
    schlafliVectorMap s v (Sum.inr (.lineB j)) = -v j := by rfl

@[simp]
lemma schlafliVectorMap_inl (s : ℂ) (v : Fin 6 → ℂ) (p : SchlafliPoint) :
    schlafliVectorMap s v (Sum.inl p) =
      -(s / ((Real.sqrt 6 : ℝ) : ℂ)) * (v p.1.1 - v p.1.2) := by rfl

lemma schlafliVectorMap_injective (s : ℂ) : Function.Injective (schlafliVectorMap s) :=
  fun _ _ h ↦ funext fun i ↦ congrFun h (Sum.inr (.lineA i))

/-- For any traceless `v`, `schlafliVectorMap s v` (`s^2 = 1`) is an exact
`(s * √6 * t)`-eigenvector of the Schläfli tight-binding Hamiltonian. -/
theorem schlafliVectorMap_mem_eigenspace (t : ℝ) {s : ℂ} (hs : s ^ 2 = 1)
    {v : Fin 6 → ℂ} (hv : v ∈ tracelessFin6) :
    schlafliVectorMap s v ∈
      Module.End.eigenspace (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ))
        (s * ((Real.sqrt 6 : ℝ) : ℂ) * (t : ℂ)) := by
  rw [Module.End.mem_eigenspace_iff]
  have hsq6R : (Real.sqrt 6) ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsq6 : (((Real.sqrt 6 : ℝ) : ℂ)) ^ 2 = 6 := by exact_mod_cast hsq6R
  have hne6 : ((Real.sqrt 6 : ℝ) : ℂ) ≠ 0 := fun h ↦ by
    have h0 := Complex.ofReal_eq_zero.mp h; rw [h0] at hsq6R; norm_num at hsq6R
  ext u
  cases u with
  | inl p =>
    rcases p with ⟨⟨i, j⟩, hij⟩; rw [tightBindingOp_schlafli_inl]
    simp only [schlafliVectorMap_lineA, schlafliVectorMap_lineB, schlafliVectorMap_inl,
      Pi.smul_apply, smul_eq_mul]
    field_simp [hne6]
    linear_combination (-(t : ℂ) * (v i - v j)) * hs.symm
  | inr l =>
    cases l with
    | lineA i =>
      rw [tightBindingOp_schlafli_inr_lineA]
      simp only [schlafliVectorMap_inl, schlafliVectorMap_lineA, Pi.smul_apply, smul_eq_mul,
        dite_eq_ite]
      have hsplit : (∑ j : Fin 6,
            if i ≠ j then -(s / ((Real.sqrt 6 : ℝ) : ℂ)) * (v i - v j) else 0) =
          -(s / ((Real.sqrt 6 : ℝ) : ℂ)) * ((∑ j : Fin 6, if i ≠ j then v i else 0) -
            ∑ j : Fin 6, if i ≠ j then v j else 0) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      rw [hsplit, sum_ne_const_left, sum_ne_of_traceless_left hv]
      field_simp [hne6]
      linear_combination (s * (t : ℂ) * v i) * hsq6.symm
    | lineB j =>
      rw [tightBindingOp_schlafli_inr_lineB]
      simp only [schlafliVectorMap_inl, schlafliVectorMap_lineB, Pi.smul_apply, smul_eq_mul,
        dite_eq_ite]
      have hsplit : (∑ i : Fin 6,
            if i ≠ j then -(s / ((Real.sqrt 6 : ℝ) : ℂ)) * (v i - v j) else 0) =
          -(s / ((Real.sqrt 6 : ℝ) : ℂ)) * ((∑ i : Fin 6, if i ≠ j then v i else 0) -
            ∑ i : Fin 6, if i ≠ j then v j else 0) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [hsplit, sum_ne_const_right, sum_ne_of_traceless_right hv]
      field_simp [hne6]
      linear_combination (-(s * (t : ℂ) * v j)) * hsq6.symm

end Multiplets

/-! ### Section 5: Flat Band (`E = 0`), Erratum Disproofs, and Complete Spectrum -/

section FlatBandAndSpectrum

/-- Line-localized antisymmetric zero mode: `A_i = 1`, `B_j = -1`, `C_{ij} = 0`. -/
def schlafliLineZeroMode : SchlafliPoint ⊕ SchlafliLine → ℂ
  | Sum.inr (.lineA _) => 1
  | Sum.inr (.lineB _) => -1
  | Sum.inl _ => 0

@[simp]
lemma schlafliLineZeroMode_lineA (i : Fin 6) :
    schlafliLineZeroMode (Sum.inr (.lineA i)) = 1 := by rfl

@[simp]
lemma schlafliLineZeroMode_lineB (j : Fin 6) :
    schlafliLineZeroMode (Sum.inr (.lineB j)) = -1 := by rfl

@[simp]
lemma schlafliLineZeroMode_inl (p : SchlafliPoint) :
    schlafliLineZeroMode (Sum.inl p) = 0 := by rfl

/-- `schlafliLineZeroMode` is a line-localized zero-energy eigenstate of the Schläfli Hamiltonian
for every hopping amplitude `t`. -/
theorem schlafliLineZeroMode_mem_ker_inf_lineSubspace (t : ℝ) :
    schlafliLineZeroMode ∈
      LinearMap.ker (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ)) ⊓
        lineSubspace SchlafliPoint SchlafliLine ℂ := by
  rw [Submodule.mem_inf, LinearMap.mem_ker, mem_lineSubspace_iff]
  refine ⟨?_, fun _ ↦ rfl⟩
  ext u
  cases u with
  | inl p => rcases p with ⟨⟨i, j⟩, hij⟩; rw [tightBindingOp_schlafli_inl]; simp
  | inr l =>
    cases l with
    | lineA i => rw [tightBindingOp_schlafli_inr_lineA]; simp
    | lineB j => rw [tightBindingOp_schlafli_inr_lineB]; simp

/-- Erratum Disproof 1: contrary to the claim that `E = 0` forces `A_i = B_j = 0`,
`schlafliLineZeroMode` lies in `ker H` while having non-vanishing amplitudes on all 12 lines. -/
theorem schlafli_flatBand_lineAmplitudes_not_all_zero (t : ℝ) :
    schlafliLineZeroMode ∈ LinearMap.ker (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ)) ∧
    (∀ i : Fin 6, schlafliLineZeroMode (Sum.inr (.lineA i)) ≠ 0) ∧
    (∀ j : Fin 6, schlafliLineZeroMode (Sum.inr (.lineB j)) ≠ 0) :=
  ⟨(schlafliLineZeroMode_mem_ker_inf_lineSubspace t).1, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- A 4-cycle (rectangle) point-localized flat-band mode
`|p_{ij}⟩ - |p_{kj}⟩ + |p_{km}⟩ - |p_{im}⟩` for distinct `i ≠ k` and `j ≠ m`. -/
def schlafliFourCycleMode (i k j m : Fin 6) (_hik : i ≠ k) (_hjm : j ≠ m)
    (_hij : i ≠ j) (_hkj : k ≠ j) (_hkm : k ≠ m) (_him : i ≠ m) :
    SchlafliPoint ⊕ SchlafliLine → ℂ
  | Sum.inr _ => 0
  | Sum.inl p =>
    (if p.1 = (i, j) then 1 else 0) - (if p.1 = (k, j) then 1 else 0) +
    (if p.1 = (k, m) then 1 else 0) - (if p.1 = (i, m) then 1 else 0)

@[simp]
lemma schlafliFourCycleMode_inr (i k j m : Fin 6) (hik : i ≠ k) (hjm : j ≠ m)
    (hij : i ≠ j) (hkj : k ≠ j) (hkm : k ≠ m) (him : i ≠ m) (l : SchlafliLine) :
    schlafliFourCycleMode i k j m hik hjm hij hkj hkm him (Sum.inr l) = 0 := by rfl

@[simp]
lemma schlafliFourCycleMode_inl (i k j m : Fin 6) (hik : i ≠ k) (hjm : j ≠ m)
    (hij : i ≠ j) (hkj : k ≠ j) (hkm : k ≠ m) (him : i ≠ m) (p : SchlafliPoint) :
    schlafliFourCycleMode i k j m hik hjm hij hkj hkm him (Sum.inl p) =
      (if p.1 = (i, j) then 1 else 0) - (if p.1 = (k, j) then 1 else 0) +
      (if p.1 = (k, m) then 1 else 0) - (if p.1 = (i, m) then 1 else 0) := by rfl

private lemma sum_row_indicator (r a b : Fin 6) (hab : a ≠ b) :
    (∑ s : Fin 6, if r ≠ s then (if (r, s) = (a, b) then (1 : ℂ) else 0) else 0) =
      if r = a then 1 else 0 := by
  have h1 : ∀ s : Fin 6,
      (if r ≠ s then (if (r, s) = (a, b) then (1 : ℂ) else 0) else 0) =
        if s = b then (if r = a then 1 else 0) else 0 := fun s ↦ by
    by_cases hs : s = b
    · subst hs
      by_cases hr : r = a
      · subst hr; simp [hab]
      · simp [hr]
    · simp [hs]
  simp_rw [h1]; simp

private lemma sum_col_indicator (s a b : Fin 6) (hab : a ≠ b) :
    (∑ r : Fin 6, if r ≠ s then (if (r, s) = (a, b) then (1 : ℂ) else 0) else 0) =
      if s = b then 1 else 0 := by
  have h1 : ∀ r : Fin 6,
      (if r ≠ s then (if (r, s) = (a, b) then (1 : ℂ) else 0) else 0) =
        if r = a then (if s = b then 1 else 0) else 0 := fun r ↦ by
    by_cases hr : r = a
    · subst hr
      by_cases hs : s = b
      · subst hs; simp [hab]
      · simp [hs]
    · simp [hr]
  simp_rw [h1]; simp

private lemma sum_four_ite {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f₁ f₂ f₃ f₄ : α → ℂ) :
    (∑ x : α, if _ : P x then f₁ x - f₂ x + f₃ x - f₄ x else 0) =
      (∑ x : α, if P x then f₁ x else 0) - (∑ x : α, if P x then f₂ x else 0) +
      (∑ x : α, if P x then f₃ x else 0) - (∑ x : α, if P x then f₄ x else 0) := by
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring

/-- Every 4-cycle (rectangle) mode lies in `ker H ⊓ pointSubspace`. -/
theorem schlafliFourCycleMode_mem_ker_inf_pointSubspace (t : ℝ)
    (i k j m : Fin 6) (hik : i ≠ k) (hjm : j ≠ m)
    (hij : i ≠ j) (hkj : k ≠ j) (hkm : k ≠ m) (him : i ≠ m) :
    schlafliFourCycleMode i k j m hik hjm hij hkj hkm him ∈
      LinearMap.ker (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ)) ⊓
        pointSubspace SchlafliPoint SchlafliLine ℂ := by
  rw [Submodule.mem_inf, LinearMap.mem_ker, mem_pointSubspace_iff]
  refine ⟨?_, fun _ ↦ rfl⟩
  ext u
  cases u with
  | inl p => rcases p with ⟨⟨_, _⟩, _⟩; rw [tightBindingOp_schlafli_inl]; simp
  | inr l =>
    cases l with
    | lineA r =>
      rw [tightBindingOp_schlafli_inr_lineA]
      simp only [schlafliFourCycleMode_inl, Pi.zero_apply]
      rw [sum_four_ite (fun s ↦ r ≠ s) (fun s ↦ if (r, s) = (i, j) then 1 else 0)
        (fun s ↦ if (r, s) = (k, j) then 1 else 0) (fun s ↦ if (r, s) = (k, m) then 1 else 0)
        (fun s ↦ if (r, s) = (i, m) then 1 else 0),
        sum_row_indicator r i j hij, sum_row_indicator r k j hkj,
        sum_row_indicator r k m hkm, sum_row_indicator r i m him]; ring
    | lineB s =>
      rw [tightBindingOp_schlafli_inr_lineB]
      simp only [schlafliFourCycleMode_inl, Pi.zero_apply]
      rw [sum_four_ite (fun r ↦ r ≠ s) (fun r ↦ if (r, s) = (i, j) then 1 else 0)
        (fun r ↦ if (r, s) = (k, j) then 1 else 0) (fun r ↦ if (r, s) = (k, m) then 1 else 0)
        (fun r ↦ if (r, s) = (i, m) then 1 else 0),
        sum_col_indicator s i j hij, sum_col_indicator s k j hkj,
        sum_col_indicator s k m hkm, sum_col_indicator s i m him]; ring

/-- The set of all 4-cycle (rectangle) localized flat-band modes on the Schläfli double six. -/
def schlafliFourCycleSet : Set (SchlafliPoint ⊕ SchlafliLine → ℂ) :=
  {ψ | ∃ (i k j m : Fin 6) (hik : i ≠ k) (hjm : j ≠ m)
      (hij : i ≠ j) (hkj : k ≠ j) (hkm : k ≠ m) (him : i ≠ m),
      ψ = schlafliFourCycleMode i k j m hik hjm hij hkj hkm him}

private def schlafliNineteenData (r : Fin 19) : Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  match r.1 with
  | 0  => (2, 0, 3, 1) | 1  => (2, 0, 4, 1) | 2  => (2, 0, 5, 1)
  | 3  => (3, 0, 2, 1) | 4  => (3, 0, 4, 1) | 5  => (3, 0, 5, 1)
  | 6  => (4, 0, 2, 1) | 7  => (4, 0, 3, 1) | 8  => (4, 0, 5, 1)
  | 9  => (5, 0, 2, 1) | 10 => (5, 0, 3, 1) | 11 => (5, 0, 4, 1)
  | 12 => (1, 0, 3, 2) | 13 => (1, 0, 4, 2) | 14 => (1, 0, 5, 2)
  | 15 => (3, 1, 0, 2) | 16 => (4, 1, 0, 2) | 17 => (5, 1, 0, 2)
  | _  => (2, 1, 0, 3)

private lemma schlafliNineteenData_valid (r : Fin 19) :
    let d := schlafliNineteenData r
    d.1 ≠ d.2.1 ∧ d.2.2.1 ≠ d.2.2.2 ∧ d.1 ≠ d.2.2.1 ∧
    d.2.1 ≠ d.2.2.1 ∧ d.2.1 ≠ d.2.2.2 ∧ d.1 ≠ d.2.2.2 := by
  revert r; decide

private lemma schlafliNineteenData_tri (r s : Fin 19) (hrs : r < s) :
    let dr := schlafliNineteenData r
    let ds := schlafliNineteenData s
    (ds.1, ds.2.2.1) ≠ (dr.1, dr.2.2.1) ∧ (ds.1, ds.2.2.1) ≠ (dr.2.1, dr.2.2.1) ∧
    (ds.1, ds.2.2.1) ≠ (dr.2.1, dr.2.2.2) ∧ (ds.1, ds.2.2.1) ≠ (dr.1, dr.2.2.2) := by
  revert r s hrs; decide

private def schlafliNineteenModes (r : Fin 19) : SchlafliPoint ⊕ SchlafliLine → ℂ :=
  let d := schlafliNineteenData r; let h := schlafliNineteenData_valid r
  schlafliFourCycleMode d.1 d.2.1 d.2.2.1 d.2.2.2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2

private lemma schlafliNineteenModes_mem (r : Fin 19) :
    schlafliNineteenModes r ∈ schlafliFourCycleSet := by
  let d := schlafliNineteenData r; let h := schlafliNineteenData_valid r
  exact ⟨d.1, d.2.1, d.2.2.1, d.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2, rfl⟩

private lemma linearIndependent_schlafliNineteenModes :
    LinearIndependent ℂ schlafliNineteenModes := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hdown : ∀ n : ℕ, n ≤ 19 → ∀ s : Fin 19, 19 - n ≤ s.1 → c s = 0 := by
    intro n
    induction n with
    | zero => intro _ s hs; omega
    | succ k ih =>
      intro hk s hs
      by_cases hlt : 19 - k ≤ s.1
      · exact ih (by omega) s hlt
      · have hgt : ∀ r : Fin 19, s < r → c r = 0 := fun r hr ↦ ih (by omega) r (by omega)
        let ds := schlafliNineteenData s; let hv := schlafliNineteenData_valid s
        let piv : SchlafliPoint := ⟨(ds.1, ds.2.2.1), hv.2.2.1⟩
        have heval := congrFun hc (Sum.inl piv)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
        have hzero : ∀ r : Fin 19, r ≠ s → c r * schlafliNineteenModes r (Sum.inl piv) = 0 := by
          intro r hr
          rcases lt_or_gt_of_ne hr with hlt' | hgt'
          · have htri := schlafliNineteenData_tri r s hlt'
            have h0 : schlafliNineteenModes r (Sum.inl piv) = 0 := by
              simp only [schlafliNineteenModes, schlafliFourCycleMode_inl, piv]
              rw [ite_eq_right_iff.mpr (fun h ↦ (htri.1 h).elim),
                ite_eq_right_iff.mpr (fun h ↦ (htri.2.1 h).elim),
                ite_eq_right_iff.mpr (fun h ↦ (htri.2.2.1 h).elim),
                ite_eq_right_iff.mpr (fun h ↦ (htri.2.2.2 h).elim)]; ring
            rw [h0, mul_zero]
          · rw [hgt r hgt', zero_mul]
        rw [Finset.sum_eq_single s (fun r _ hr ↦ hzero r hr)
          (fun h ↦ absurd (Finset.mem_univ s) h)] at heval
        have hdiag : schlafliNineteenModes s (Sum.inl piv) = 1 := by
          simp only [schlafliNineteenModes, schlafliFourCycleMode_inl, piv]
          have h1 : (ds.1, ds.2.2.1) ≠ (ds.2.1, ds.2.2.1) := fun h ↦ hv.1 (Prod.mk.inj h).1
          have h2 : (ds.1, ds.2.2.1) ≠ (ds.2.1, ds.2.2.2) := fun h ↦ hv.1 (Prod.mk.inj h).1
          have h3 : (ds.1, ds.2.2.1) ≠ (ds.1, ds.2.2.2) := fun h ↦ hv.2.1 (Prod.mk.inj h).2
          rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim)]; ring
        rw [hdiag, mul_one] at heval; exact heval
  exact fun s ↦ hdown 19 le_rfl s (by omega)

private lemma nineteen_le_finrank_span_fourCycle :
    19 ≤ Module.finrank ℂ (Submodule.span ℂ schlafliFourCycleSet) := by
  have hle : Submodule.span ℂ (Set.range schlafliNineteenModes) ≤
      Submodule.span ℂ schlafliFourCycleSet :=
    Submodule.span_mono (Set.range_subset_iff.mpr schlafliNineteenModes_mem)
  have h19 : Module.finrank ℂ (Submodule.span ℂ (Set.range schlafliNineteenModes)) = 19 := by
    rw [finrank_span_eq_card linearIndependent_schlafliNineteenModes, Fintype.card_fin]
  exact h19 ▸ Submodule.finrank_mono hle

/-- The 7 distinct eigenvalues of the Schläfli double six tight-binding Hamiltonian for `t ≠ 0`,
listed in increasing order for `t > 0`: `-√10 t, -√6 t, -2t, 0, 2t, √6 t, √10 t`. -/
noncomputable def schlafliEigenvalues (t : ℝ) : Fin 7 → ℂ
  | 0 => (-((Real.sqrt 10 : ℝ) : ℂ)) * (t : ℂ)
  | 1 => (-((Real.sqrt 6 : ℝ) : ℂ)) * (t : ℂ)
  | 2 => (-2 : ℂ) * (t : ℂ)
  | 3 => 0
  | 4 => (2 : ℂ) * (t : ℂ)
  | 5 => ((Real.sqrt 6 : ℝ) : ℂ) * (t : ℂ)
  | 6 => ((Real.sqrt 10 : ℝ) : ℂ) * (t : ℂ)

/-- Expected multiplicities `(1, 5, 5, 20, 5, 5, 1)` of the 7 eigenvalues. -/
def schlafliMultiplicities : Fin 7 → ℕ
  | 0 => 1 | 1 => 5 | 2 => 5 | 3 => 20 | 4 => 5 | 5 => 5 | 6 => 1

private lemma schlafliEigenvalues_injective {t : ℝ} (ht : t ≠ 0) :
    Function.Injective (schlafliEigenvalues t) := by
  let r : Fin 7 → ℝ
    | 0 => -Real.sqrt 10 | 1 => -Real.sqrt 6 | 2 => -2
    | 3 => 0 | 4 => 2 | 5 => Real.sqrt 6 | 6 => Real.sqrt 10
  have h2lt6 : (2 : ℝ) < Real.sqrt 6 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h6lt10 : Real.sqrt 6 < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_strict : StrictMono r := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp only [r] at * <;>
      first | exact absurd hab (by decide) | linarith
  intro a b h
  have hmatch : ∀ k : Fin 7, schlafliEigenvalues t k = (r k : ℂ) * (t : ℂ) := fun k ↦ by
    fin_cases k <;> simp [schlafliEigenvalues, r]
  rw [hmatch a, hmatch b] at h
  exact hr_strict.injective
    (Complex.ofReal_injective (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr ht) h))

private noncomputable def schlafliCandidateSubspaces :
    Fin 7 → Submodule ℂ (SchlafliPoint ⊕ SchlafliLine → ℂ)
  | 0 => Submodule.span ℂ {schlafliIsotropicState (-1)}
  | 1 => Submodule.map (schlafliVectorMap (-1)) tracelessFin6
  | 2 => Submodule.map (schlafliTensorMap (-1)) tracelessFin6
  | 3 => Submodule.span ℂ schlafliFourCycleSet ⊔ Submodule.span ℂ {schlafliLineZeroMode}
  | 4 => Submodule.map (schlafliTensorMap 1) tracelessFin6
  | 5 => Submodule.map (schlafliVectorMap 1) tracelessFin6
  | 6 => Submodule.span ℂ {schlafliIsotropicState 1}

private lemma schlafliCandidateSubspaces_le (t : ℝ) (i : Fin 7) :
    schlafliCandidateSubspaces i ≤
      Module.End.eigenspace (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ))
        (schlafliEigenvalues t i) := by
  fin_cases i
  · change Submodule.span ℂ {schlafliIsotropicState (-1)} ≤ _
    rw [Submodule.span_singleton_le_iff_mem]
    simpa [schlafliEigenvalues] using
      schlafliIsotropicState_mem_eigenspace t (s := -1) (by norm_num)
  · rintro _ ⟨v, hv, rfl⟩
    simpa [schlafliEigenvalues] using schlafliVectorMap_mem_eigenspace t (s := -1) (by norm_num) hv
  · rintro _ ⟨v, hv, rfl⟩
    simpa [schlafliEigenvalues] using schlafliTensorMap_mem_eigenspace t (s := -1) (by norm_num) hv
  · change Submodule.span ℂ schlafliFourCycleSet ⊔ Submodule.span ℂ {schlafliLineZeroMode} ≤
      Module.End.eigenspace (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ)) 0
    rw [eigenspace_zero_eq_ker]
    refine sup_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i, k, j, m, hik, hjm, hij, hkj, hkm, him, rfl⟩
      exact (schlafliFourCycleMode_mem_ker_inf_pointSubspace t i k j m hik hjm hij hkj hkm him).1
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (schlafliLineZeroMode_mem_ker_inf_lineSubspace t).1
  · rintro _ ⟨v, hv, rfl⟩
    simpa [schlafliEigenvalues] using schlafliTensorMap_mem_eigenspace t (s := 1) (by norm_num) hv
  · rintro _ ⟨v, hv, rfl⟩
    simpa [schlafliEigenvalues] using schlafliVectorMap_mem_eigenspace t (s := 1) (by norm_num) hv
  · change Submodule.span ℂ {schlafliIsotropicState 1} ≤ _
    rw [Submodule.span_singleton_le_iff_mem]
    simpa [schlafliEigenvalues] using schlafliIsotropicState_mem_eigenspace t (s := 1) (by norm_num)

private lemma finrank_schlafliCandidateSubspaces_ge (i : Fin 7) :
    schlafliMultiplicities i ≤ Module.finrank ℂ (schlafliCandidateSubspaces i) := by
  fin_cases i
  · change 1 ≤ Module.finrank ℂ ↥(Submodule.span ℂ {schlafliIsotropicState (-1)})
    rw [finrank_span_singleton (fun h ↦ by have h0 := congrFun h (Sum.inr (.lineA 0)); simp at h0)]
  · change 5 ≤ Module.finrank ℂ ↥(Submodule.map (schlafliVectorMap (-1)) tracelessFin6)
    rw [(Submodule.equivMapOfInjective (schlafliVectorMap (-1))
      (schlafliVectorMap_injective (-1)) tracelessFin6).finrank_eq.symm, finrank_tracelessFin6]
  · change 5 ≤ Module.finrank ℂ ↥(Submodule.map (schlafliTensorMap (-1)) tracelessFin6)
    rw [(Submodule.equivMapOfInjective (schlafliTensorMap (-1))
      (schlafliTensorMap_injective (-1)) tracelessFin6).finrank_eq.symm, finrank_tracelessFin6]
  · change 20 ≤ Module.finrank ℂ
      ↥(Submodule.span ℂ schlafliFourCycleSet ⊔ Submodule.span ℂ {schlafliLineZeroMode})
    set P := pointSubspace SchlafliPoint SchlafliLine ℂ
    set L := lineSubspace SchlafliPoint SchlafliLine ℂ
    have hP : Submodule.span ℂ schlafliFourCycleSet ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨i, k, j, m, hik, hjm, hij, hkj, hkm, him, rfl⟩
      exact (schlafliFourCycleMode_mem_ker_inf_pointSubspace 1 i k j m hik hjm hij hkj hkm him).2
    have hL : Submodule.span ℂ {schlafliLineZeroMode} ≤ L := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact (schlafliLineZeroMode_mem_ker_inf_lineSubspace 1).2
    have hdisj := (disjoint_pointSubspace_lineSubspace SchlafliPoint SchlafliLine ℂ).mono hP hL
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span ℂ schlafliFourCycleSet) (Submodule.span ℂ {schlafliLineZeroMode})
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
    have h1 : Module.finrank ℂ (Submodule.span ℂ {schlafliLineZeroMode}) = 1 :=
      finrank_span_singleton (fun h ↦ by have h0 := congrFun h (Sum.inr (.lineA 0)); simp at h0)
    have h19 := nineteen_le_finrank_span_fourCycle; omega
  · change 5 ≤ Module.finrank ℂ ↥(Submodule.map (schlafliTensorMap 1) tracelessFin6)
    rw [(Submodule.equivMapOfInjective (schlafliTensorMap 1)
      (schlafliTensorMap_injective 1) tracelessFin6).finrank_eq.symm, finrank_tracelessFin6]
  · change 5 ≤ Module.finrank ℂ ↥(Submodule.map (schlafliVectorMap 1) tracelessFin6)
    rw [(Submodule.equivMapOfInjective (schlafliVectorMap 1)
      (schlafliVectorMap_injective 1) tracelessFin6).finrank_eq.symm, finrank_tracelessFin6]
  · change 1 ≤ Module.finrank ℂ ↥(Submodule.span ℂ {schlafliIsotropicState 1})
    rw [finrank_span_singleton (fun h ↦ by have h0 := congrFun h (Sum.inr (.lineA 0)); simp at h0)]

/-- Complete spectral decomposition of the 42-dimensional tight-binding Hamiltonian on the
Schläfli double six Levi graph for any `t ≠ 0`: the spectrum consists strictly of the 7 eigenvalues
`{-√10 t, -√6 t, -2t, 0, 2t, √6 t, √10 t}` with exact multiplicities `(1, 5, 5, 20, 5, 5, 1)`. -/
theorem schlafli_spectrum_complete {t : ℝ} (ht : t ≠ 0) :
    (∀ i : Fin 7,
      Module.finrank ℂ
        (Module.End.eigenspace (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ))
          (schlafliEigenvalues t i)) = schlafliMultiplicities i) ∧
    (⨆ i : Fin 7,
      Module.End.eigenspace (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ))
        (schlafliEigenvalues t i)) = ⊤ ∧
    (∀ lam : ℂ,
      Module.End.HasEigenvalue (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ)) lam ↔
        ∃ i : Fin 7, lam = schlafliEigenvalues t i) := by
  set H := tightBindingOp SchlafliPoint SchlafliLine (t : ℂ)
  have hsum_mult : ∑ i : Fin 7, schlafliMultiplicities i = 42 := by decide
  have hcard : Fintype.card (SchlafliPoint ⊕ SchlafliLine) ≤
      ∑ i : Fin 7, Module.finrank ℂ (schlafliCandidateSubspaces i) := by
    rw [card_schlafliLevi, ← hsum_mult]
    exact Finset.sum_le_sum fun i _ ↦ finrank_schlafliCandidateSubspaces_ge i
  have hcomp := spectrum_complete_of_finrank_sum (schlafliEigenvalues_injective ht)
    (schlafliCandidateSubspaces_le t) hcard
  have hsum_le : ∑ i : Fin 7, Module.finrank ℂ (schlafliCandidateSubspaces i) ≤ 42 := by
    have h1 := TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
      ((Module.End.eigenspaces_iSupIndep H).comp (schlafliEigenvalues_injective ht))
    dsimp only [Function.comp_apply] at h1
    have h2 : Module.finrank ℂ ↥(⨆ i : Fin 7, Module.End.eigenspace H (schlafliEigenvalues t i)) ≤
        Module.finrank ℂ (SchlafliPoint ⊕ SchlafliLine → ℂ) := Submodule.finrank_le _
    rw [Module.finrank_fintype_fun_eq_card, card_schlafliLevi] at h2
    have h3 : ∀ i : Fin 7, Module.finrank ℂ (schlafliCandidateSubspaces i) =
        Module.finrank ℂ (Module.End.eigenspace H (schlafliEigenvalues t i)) := fun i ↦ by
      rw [hcomp.1 i]
    simp_rw [h3]; omega
  have hfin_eq : ∀ i : Fin 7,
      Module.finrank ℂ (schlafliCandidateSubspaces i) = schlafliMultiplicities i := fun i ↦ by
    by_contra hne
    have hlt := lt_of_le_of_ne (finrank_schlafliCandidateSubspaces_ge i) (Ne.symm hne)
    have hstrict := Finset.sum_lt_sum (fun j _ ↦ finrank_schlafliCandidateSubspaces_ge j)
      ⟨i, Finset.mem_univ i, hlt⟩
    omega
  refine ⟨fun i ↦ by rw [← hcomp.1 i, hfin_eq i], hcomp.2.1, fun lam ↦ ?_⟩
  rw [hcomp.2.2 lam]
  refine ⟨fun ⟨i, h, _⟩ ↦ ⟨i, h⟩, fun ⟨i, h⟩ ↦ ⟨i, h, fun hbot ↦ ?_⟩⟩
  have h0 := hfin_eq i; rw [hbot, finrank_bot] at h0
  fin_cases i <;> simp [schlafliMultiplicities] at h0

/-- Exact flat-band dimension decomposition (Sharp Repair): for any `t ≠ 0`, the 20-dimensional
zero-energy flat band splits as the 19-dimensional point-localized 4-cycle subspace plus the
1-dimensional line-localized subspace spanned by `schlafliLineZeroMode`. -/
theorem schlafli_flatBand_decomposition {t : ℝ} (ht : t ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ))) = 20 ∧
    Module.finrank ℂ
      ↥(LinearMap.ker (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ)) ⊓
          pointSubspace SchlafliPoint SchlafliLine ℂ) = 19 ∧
    Module.finrank ℂ
      ↥(LinearMap.ker (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ)) ⊓
          lineSubspace SchlafliPoint SchlafliLine ℂ) = 1 ∧
    Submodule.span ℂ schlafliFourCycleSet =
      LinearMap.ker (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ)) ⊓
        pointSubspace SchlafliPoint SchlafliLine ℂ ∧
    Submodule.span ℂ {schlafliLineZeroMode} =
      LinearMap.ker (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ)) ⊓
        lineSubspace SchlafliPoint SchlafliLine ℂ := by
  set H := tightBindingOp SchlafliPoint SchlafliLine (t : ℂ)
  set P := pointSubspace SchlafliPoint SchlafliLine ℂ
  set L := lineSubspace SchlafliPoint SchlafliLine ℂ
  have hker20 : Module.finrank ℂ (LinearMap.ker H) = 20 := by
    rw [← eigenspace_zero_eq_ker]; exact (schlafli_spectrum_complete ht).1 3
  have hP_le : Submodule.span ℂ schlafliFourCycleSet ≤ LinearMap.ker H ⊓ P := by
    rw [Submodule.span_le]
    rintro _ ⟨i, k, j, m, hik, hjm, hij, hkj, hkm, him, rfl⟩
    exact schlafliFourCycleMode_mem_ker_inf_pointSubspace t i k j m hik hjm hij hkj hkm him
  have hL_le : Submodule.span ℂ {schlafliLineZeroMode} ≤ LinearMap.ker H ⊓ L := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact schlafliLineZeroMode_mem_ker_inf_lineSubspace t
  have hP_ge : 19 ≤ Module.finrank ℂ ↥(LinearMap.ker H ⊓ P) :=
    le_trans nineteen_le_finrank_span_fourCycle (Submodule.finrank_mono hP_le)
  have hL_span : Module.finrank ℂ (Submodule.span ℂ {schlafliLineZeroMode}) = 1 :=
    finrank_span_singleton (fun h ↦ by have h0 := congrFun h (Sum.inr (.lineA 0)); simp at h0)
  have hL_ge : 1 ≤ Module.finrank ℂ ↥(LinearMap.ker H ⊓ L) :=
    hL_span ▸ Submodule.finrank_mono hL_le
  have hsplit : Module.finrank ℂ (LinearMap.ker H) =
      Module.finrank ℂ ↥(LinearMap.ker H ⊓ P) + Module.finrank ℂ ↥(LinearMap.ker H ⊓ L) :=
    finrank_ker_tightBindingOp SchlafliPoint SchlafliLine (t : ℂ)
  have hP19 : Module.finrank ℂ ↥(LinearMap.ker H ⊓ P) = 19 := by omega
  have hL1 : Module.finrank ℂ ↥(LinearMap.ker H ⊓ L) = 1 := by omega
  have hspan_le := Submodule.finrank_mono hP_le
  have hspan_ge := nineteen_le_finrank_span_fourCycle
  exact ⟨hker20, hP19, hL1, Submodule.eq_of_le_of_finrank_eq hP_le (by omega),
    Submodule.eq_of_le_of_finrank_eq hL_le (by omega)⟩

/-- Erratum Disproof 2: the span of all 4-cycle (rectangle) modes has dimension exactly `19 < 20`
(matching `ker H ⊓ pointSubspace`), so no 20 linearly independent 4-cycle modes exist. -/
theorem schlafli_fourCycle_span_finrank_eq_nineteen {t : ℝ} (ht : t ≠ 0) :
    Module.finrank ℂ (Submodule.span ℂ schlafliFourCycleSet) = 19 ∧
    Module.finrank ℂ
      ↥(LinearMap.ker (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ)) ⊓
          pointSubspace SchlafliPoint SchlafliLine ℂ) = 19 ∧
    ¬ ∃ f : Fin 20 → SchlafliPoint ⊕ SchlafliLine → ℂ,
        (∀ r, f r ∈ schlafliFourCycleSet) ∧ LinearIndependent ℂ f := by
  have hdec := schlafli_flatBand_decomposition ht
  have hspan : Module.finrank ℂ (Submodule.span ℂ schlafliFourCycleSet) = 19 := by
    rw [hdec.2.2.2.1, hdec.2.1]
  refine ⟨hspan, hdec.2.1, ?_⟩
  rintro ⟨f, hmem, hind⟩
  have hc : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) ≤
      Module.finrank ℂ (Submodule.span ℂ schlafliFourCycleSet) :=
    Submodule.finrank_mono (Submodule.span_mono (Set.range_subset_iff.mpr hmem))
  rw [finrank_span_eq_card hind, Fintype.card_fin] at hc; omega

end FlatBandAndSpectrum

/-! ### Section 6: Part III Correspondences and Cubic Surface Double Six Bridge -/

section PartIIIAndDelPezzoBridge

/-- Section 8: the 20-dimensional flat band dimension matches the binomial count `C(6, 3) = 20`
of completely antisymmetric 3-flavor heavy baryon states. -/
theorem schlafli_flatBand_finrank_eq_choose {t : ℝ} (ht : t ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ))) =
      Nat.choose 6 3 := by
  rw [(schlafli_flatBand_decomposition ht).1]; decide

/-- Section 9: extending the Schläfli Hamiltonian by the non-Hermitian decay operator `-i Γ I`
shifts every flat-band zero mode uniformly to the complex eigenvalue `-i Γ`. -/
theorem schlafli_nonHermitian_flatBand_shift (t Γ : ℝ)
    {ψ : SchlafliPoint ⊕ SchlafliLine → ℂ}
    (hψ : ψ ∈ LinearMap.ker (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ))) :
    ψ ∈ Module.End.eigenspace
      (tightBindingOp SchlafliPoint SchlafliLine (t : ℂ) -
        (Complex.I * (Γ : ℂ)) • (1 : Module.End ℂ (SchlafliPoint ⊕ SchlafliLine → ℂ)))
      (-(Complex.I * (Γ : ℂ))) := by
  rw [Module.End.mem_eigenspace_iff]
  simp [LinearMap.mem_ker.mp hψ, neg_smul]

/-- Bridge to `PaperLib.AlgebraicGeometry.Surface.DelPezzo.DoubleSix`: the two families of six
lines of the standard Schläfli double six on a smooth cubic surface have intersection numbers
`0` for `i = j` and `1` for `i ≠ j`. -/
theorem schlafli_delPezzo_incidence (i j : Fin 6) :
    AlgebraicGeometry.delPezzoForm 6
      (AlgebraicGeometry.standardSixTupleA i)
      (AlgebraicGeometry.standardSixTupleB j) = if i = j then 0 else 1 :=
  (AlgebraicGeometry.isSchlafliDoubleSix_iff.mp
    AlgebraicGeometry.isSchlafliDoubleSix_standard).2.2 i j

/-- Embedding of `SchlafliLine` into the 12 lines of the standard Schläfli double six on a
smooth cubic surface (`Pic(S) ≅ ℤ × ℤ⁶`). -/
def schlafliLineToDelPezzo : SchlafliLine → ℤ × (Fin 6 → ℤ)
  | .lineA i => AlgebraicGeometry.standardSixTupleA i
  | .lineB j => AlgebraicGeometry.standardSixTupleB j

/-- Two distinct lines of the Schläfli double six meet in a point of the `(12_5, 30_2)`
configuration if and only if their classes on the cubic surface have intersection number `1`. -/
theorem schlafli_delPezzo_incidence_iff (l₁ l₂ : SchlafliLine) (hne : l₁ ≠ l₂) :
    AlgebraicGeometry.delPezzoForm 6
      (schlafliLineToDelPezzo l₁) (schlafliLineToDelPezzo l₂) = 1 ↔
      ∃ p : SchlafliPoint, p ∈ l₁ ∧ p ∈ l₂ := by
  have hA := AlgebraicGeometry.isDelPezzoSkewSixTuple_standardSixTupleA
  have hB := AlgebraicGeometry.isDelPezzoSkewSixTuple_standardSixTupleB
  cases l₁ <;> cases l₂
  · rename_i i₁ i₂
    have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg SchlafliLine.lineA h)
    have hform : AlgebraicGeometry.delPezzoForm 6
        (AlgebraicGeometry.standardSixTupleA i₁) (AlgebraicGeometry.standardSixTupleA i₂) = 0 := by
      rw [AlgebraicGeometry.delPezzoForm_of_isDelPezzoSkewSixTuple hA]; simp [hi]
    simp only [schlafliLineToDelPezzo, hform, zero_ne_one, false_iff, not_exists, not_and,
      mem_lineA_iff]
    exact fun p h1 h2 ↦ hi (h1.symm.trans h2)
  · rename_i i₁ j₂
    simp only [schlafliLineToDelPezzo, schlafli_delPezzo_incidence, mem_lineA_iff, mem_lineB_iff]
    refine ⟨fun h ↦ ⟨⟨(i₁, j₂), fun heq ↦ by simp [show i₁ = j₂ from heq] at h⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨⟨⟨_, _⟩, hab⟩, ha, hb⟩
    have hij : i₁ ≠ j₂ := by rwa [← ha, ← hb]
    simp [hij]
  · rename_i j₁ i₂
    have hsymm : AlgebraicGeometry.delPezzoForm 6
        (AlgebraicGeometry.standardSixTupleB j₁) (AlgebraicGeometry.standardSixTupleA i₂) =
        if i₂ = j₁ then 0 else 1 := by
      have h := (AlgebraicGeometry.isSchlafliDoubleSix_iff.mp
        (AlgebraicGeometry.isSchlafliDoubleSix_comm.mp
          AlgebraicGeometry.isSchlafliDoubleSix_standard)).2.2 j₁ i₂
      rw [h]
      by_cases hij : i₂ = j₁
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    simp only [schlafliLineToDelPezzo, hsymm, mem_lineB_iff, mem_lineA_iff]
    refine ⟨fun h ↦ ⟨⟨(i₂, j₁), fun heq ↦ by simp [show i₂ = j₁ from heq] at h⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨⟨⟨_, _⟩, hab⟩, hb, ha⟩
    have hij : i₂ ≠ j₁ := by rwa [← ha, ← hb]
    simp [hij]
  · rename_i j₁ j₂
    have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg SchlafliLine.lineB h)
    have hform : AlgebraicGeometry.delPezzoForm 6
        (AlgebraicGeometry.standardSixTupleB j₁) (AlgebraicGeometry.standardSixTupleB j₂) = 0 := by
      rw [AlgebraicGeometry.delPezzoForm_of_isDelPezzoSkewSixTuple hB]; simp [hj]
    simp only [schlafliLineToDelPezzo, hform, zero_ne_one, false_iff, not_exists, not_and,
      mem_lineB_iff]
    exact fun p h1 h2 ↦ hj (h1.symm.trans h2)

end PartIIIAndDelPezzoBridge

end

end Papers.arxiv_2606_08753
