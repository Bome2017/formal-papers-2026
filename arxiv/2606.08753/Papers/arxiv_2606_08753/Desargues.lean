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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Papers.arxiv_2606_08753.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# The Desargues $10_3$ Configuration and Its Tight-Binding Spectrum

Formalization of Part I (§1 and §2.1, Figure 1 Left) of `arXiv:2606.08753v1`
(P. Nurowski, *Tight-Binding Spectra of Finite Incidence Geometries: From Spatial Localization
to $SU(6)$ Flavor Symmetry*) under standard Lean axioms.

## Main definitions

- `Papers.«arxiv-2606.08753».DesarguesPoint`, `Papers.«arxiv-2606.08753».DesarguesLine`: the
  canonical $K_5$ pair/triple model of the Desargues $10_3$ configuration.
- `Papers.«arxiv-2606.08753».DesarguesFigPoint`, `Papers.«arxiv-2606.08753».DesarguesFigLine`:
  the Figure 1 Left incidence model on `ZMod 10`.
- `Papers.«arxiv-2606.08753».desarguesFigIso`: explicit configuration isomorphism between the
  Figure 1 Left model and the canonical $K_5$ model.
- `Papers.«arxiv-2606.08753».desarguesCollineationEquiv`: group isomorphism between the
  collineation group of the Desargues $10_3$ configuration and `Equiv.Perm (Fin 5)`.
- `Papers.«arxiv-2606.08753».desarguesVectorGen`, `Papers.«arxiv-2606.08753».desarguesPointGen`:
  the 10 explicit point-sublattice generators (singlet, 4 vector modes, 5 tensor modes).
- `Papers.«arxiv-2606.08753».desarguesSinglet`, `Papers.«arxiv-2606.08753».desarguesVectorState`,
  `Papers.«arxiv-2606.08753».desarguesTensorState`: the 20 normalized eigenstates of the
  tight-binding Hamiltonian on the Desargues Levi graph.

## Main theorems

- `Papers.«arxiv-2606.08753».isSymmetricConfig_desargues`,
  `Papers.«arxiv-2606.08753».partialLinear_desargues`,
  `Papers.«arxiv-2606.08753».six_le_egirth_desargues`,
  `Papers.«arxiv-2606.08753».card_edgeSet_desarguesLeviGraph`: combinatorial invariants of the
  Desargues $10_3$ configuration and its 3-regular 20-vertex, 30-edge Levi graph.
- `Papers.«arxiv-2606.08753».not_exists_orderOf_ten_collineation`,
  `Papers.«arxiv-2606.08753».not_exists_orderOf_ten_pointEquiv`,
  `Papers.«arxiv-2606.08753».not_exists_ten_cycle_pointEquiv`: absence of cyclic $\mathbb{Z}_{10}$
  translational symmetry.
- `Papers.«arxiv-2606.08753».desarguesPointGen_eigen`,
  `Papers.«arxiv-2606.08753».linearIndependent_desarguesPointGen`: exact $B B^{\mathsf{T}}$
  eigenvalues ($9, 4, 1$) and linear independence of the 10 point generators.
- `Papers.«arxiv-2606.08753».desargues_spectrum_complete`: complete 20-dimensional spectral
  decomposition $\{-3t, -2t, -t, t, 2t, 3t\}$ with exact multiplicities $1, 4, 5, 5, 4, 1$.
-/

namespace Papers.arxiv_2606_08753

public section

open scoped Matrix

/-! ### 1. Canonical $K_5$ Model of the Desargues $10_3$ Configuration -/

section CanonicalModel

/-- A point of the Desargues $10_3$ configuration, represented as an unordered pair in `Fin 5`. -/
@[ext]
structure DesarguesPoint where
  /-- The underlying 2-element subset of `Fin 5`. -/
  val : Finset (Fin 5)
  /-- Cardinality witness that `val` is a pair. -/
  card_eq : val.card = 2
  deriving DecidableEq

/-- A line of the Desargues $10_3$ configuration, represented as an unordered triple in `Fin 5`. -/
@[ext]
structure DesarguesLine where
  /-- The underlying 3-element subset of `Fin 5`. -/
  val : Finset (Fin 5)
  /-- Cardinality witness that `val` is a triple. -/
  card_eq : val.card = 3
  deriving DecidableEq

instance instMembershipDesargues : Membership DesarguesPoint DesarguesLine where
  mem l p := p.val ⊆ l.val

@[simp]
lemma mem_desarguesLine_iff (p : DesarguesPoint) (l : DesarguesLine) :
    p ∈ l ↔ p.val ⊆ l.val := Iff.rfl

instance instDecidableMemDesargues (p : DesarguesPoint) (l : DesarguesLine) :
    Decidable (p ∈ l) :=
  inferInstanceAs (Decidable (p.val ⊆ l.val))

private def fin10ToPair : Fin 10 → DesarguesPoint
  | 0 => ⟨{0, 1}, by decide⟩ | 1 => ⟨{0, 2}, by decide⟩ | 2 => ⟨{0, 3}, by decide⟩
  | 3 => ⟨{0, 4}, by decide⟩ | 4 => ⟨{1, 2}, by decide⟩ | 5 => ⟨{1, 3}, by decide⟩
  | 6 => ⟨{1, 4}, by decide⟩ | 7 => ⟨{2, 3}, by decide⟩ | 8 => ⟨{2, 4}, by decide⟩
  | 9 => ⟨{3, 4}, by decide⟩

private def pairValToFin10 (s : Finset (Fin 5)) : Fin 10 :=
  if (0 : Fin 5) ∈ s then
    if 1 ∈ s then 0 else if 2 ∈ s then 1 else if 3 ∈ s then 2 else 3
  else if 1 ∈ s then
    if 2 ∈ s then 4 else if 3 ∈ s then 5 else 6
  else if 2 ∈ s then
    if 3 ∈ s then 7 else 8
  else 9

private def fin10ToTriple : Fin 10 → DesarguesLine
  | 0 => ⟨{0, 1, 2}, by decide⟩ | 1 => ⟨{0, 1, 3}, by decide⟩ | 2 => ⟨{0, 1, 4}, by decide⟩
  | 3 => ⟨{0, 2, 3}, by decide⟩ | 4 => ⟨{0, 2, 4}, by decide⟩ | 5 => ⟨{0, 3, 4}, by decide⟩
  | 6 => ⟨{1, 2, 3}, by decide⟩ | 7 => ⟨{1, 2, 4}, by decide⟩ | 8 => ⟨{1, 3, 4}, by decide⟩
  | 9 => ⟨{2, 3, 4}, by decide⟩

private def tripleValToFin10 (s : Finset (Fin 5)) : Fin 10 :=
  Fin.rev (pairValToFin10 (Finset.univ \ s))

/-- Explicit lexicographic equivalence between `Fin 10` and `DesarguesPoint`. -/
def desarguesPointEquivFin10 : Fin 10 ≃ DesarguesPoint where
  toFun := fin10ToPair
  invFun p := pairValToFin10 p.val
  left_inv i := by fin_cases i <;> decide
  right_inv p := DesarguesPoint.ext <|
    (by decide : ∀ s : Finset (Fin 5), s.card = 2 → (fin10ToPair (pairValToFin10 s)).val = s)
      p.val p.card_eq

/-- Explicit lexicographic equivalence between `Fin 10` and `DesarguesLine`. -/
def desarguesLineEquivFin10 : Fin 10 ≃ DesarguesLine where
  toFun := fin10ToTriple
  invFun l := tripleValToFin10 l.val
  left_inv i := by fin_cases i <;> decide
  right_inv l := DesarguesLine.ext <|
    (by decide : ∀ s : Finset (Fin 5), s.card = 3 → (fin10ToTriple (tripleValToFin10 s)).val = s)
      l.val l.card_eq

instance instFintypeDesarguesPoint : Fintype DesarguesPoint :=
  Fintype.ofEquiv (Fin 10) desarguesPointEquivFin10

instance instFintypeDesarguesLine : Fintype DesarguesLine :=
  Fintype.ofEquiv (Fin 10) desarguesLineEquivFin10

theorem card_desarguesPoint : Fintype.card DesarguesPoint = 10 :=
  (Fintype.card_congr desarguesPointEquivFin10).symm.trans (Fintype.card_fin 10)

theorem card_desarguesLine : Fintype.card DesarguesLine = 10 :=
  (Fintype.card_congr desarguesLineEquivFin10).symm.trans (Fintype.card_fin 10)

theorem card_desarguesLeviVertices :
    Fintype.card (DesarguesPoint ⊕ DesarguesLine) = 20 := by
  rw [Fintype.card_sum, card_desarguesPoint, card_desarguesLine]

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] [DecidablePred (fun a ↦ P (e a))] :
    (Finset.univ.filter P).card = (Finset.univ.filter fun a ↦ P (e a)).card := by
  refine Finset.card_bij (fun b _ ↦ e.symm b) ?_ ?_ ?_
  · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; simpa using hb
  · intro _ _ _ _ h; exact e.symm.injective h
  · intro a ha
    exact ⟨e a, by simpa using ha, e.symm_apply_apply a⟩

/-- The Desargues configuration is a symmetric `10_3` configuration (3 lines per point and
3 points per line). -/
instance isSymmetricConfig_desargues :
    Configuration.IsSymmetricConfig DesarguesPoint DesarguesLine 3 where
  finite_linesThrough _ := inferInstance
  lineCount_eq p := by
    rw [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter_equiv desarguesLineEquivFin10]
    have h : ∀ i : Fin 10,
        (Finset.univ.filter fun j : Fin 10 ↦
          (desarguesPointEquivFin10 i).val ⊆ (desarguesLineEquivFin10 j).val).card = 3 := by
      decide
    simpa using h (desarguesPointEquivFin10.symm p)
  finite_pointsOn _ := inferInstance
  pointCount_eq l := by
    rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter_equiv desarguesPointEquivFin10]
    have h : ∀ j : Fin 10,
        (Finset.univ.filter fun i : Fin 10 ↦
          (desarguesPointEquivFin10 i).val ⊆ (desarguesLineEquivFin10 j).val).card = 3 := by
      decide
    simpa using h (desarguesLineEquivFin10.symm l)

/-- Any two distinct points of the Desargues configuration lie on at most one common line. -/
instance partialLinear_desargues :
    Configuration.PartialLinear DesarguesPoint DesarguesLine where
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    by_cases hp : p₁ = p₂
    · exact Or.inl hp
    · right
      have hne : p₁.val ≠ p₂.val := fun h ↦ hp (DesarguesPoint.ext h)
      have hunion_card : 3 ≤ (p₁.val ∪ p₂.val).card := by
        by_contra hlt
        push Not at hlt
        have hle : p₁.val.card ≤ (p₁.val ∪ p₂.val).card :=
          Finset.card_le_card Finset.subset_union_left
        rw [p₁.card_eq] at hle
        have heq_card : (p₁.val ∪ p₂.val).card = 2 := by omega
        have heq₁ := Finset.eq_of_subset_of_card_le Finset.subset_union_left
          (by rw [p₁.card_eq, heq_card])
        have heq₂ := Finset.eq_of_subset_of_card_le Finset.subset_union_right
          (by rw [p₂.card_eq, heq_card])
        exact hne (heq₁.trans heq₂.symm)
      have heq₁ := Finset.eq_of_subset_of_card_le (Finset.union_subset h₁₁ h₂₁)
        (by rw [l₁.card_eq]; exact hunion_card)
      have heq₂ := Finset.eq_of_subset_of_card_le (Finset.union_subset h₁₂ h₂₂)
        (by rw [l₂.card_eq]; exact hunion_card)
      exact DesarguesLine.ext (heq₁.symm.trans heq₂)

/-- The Desargues Levi graph has girth at least 6. -/
theorem six_le_egirth_desargues :
    6 ≤ (Configuration.leviGraph DesarguesPoint DesarguesLine).egirth :=
  (Configuration.six_le_egirth_leviGraph_iff_partialLinear
    (P := DesarguesPoint) (L := DesarguesLine)).mpr inferInstance

/-- The Desargues Levi graph is 3-regular. -/
theorem isRegularOfDegree_desarguesLeviGraph :
    (Configuration.leviGraph DesarguesPoint DesarguesLine).IsRegularOfDegree 3 :=
  (Configuration.isRegularOfDegree_leviGraph_iff
    (P := DesarguesPoint) (L := DesarguesLine)).mpr inferInstance

/-- The Desargues Levi graph has exactly 30 edges. -/
theorem card_edgeSet_desarguesLeviGraph :
    Fintype.card (Configuration.leviGraph DesarguesPoint DesarguesLine).edgeSet = 30 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges
    (Configuration.leviGraph DesarguesPoint DesarguesLine)
  have hdeg : ∀ v, (Configuration.leviGraph DesarguesPoint DesarguesLine).degree v = 3 :=
    isRegularOfDegree_desarguesLeviGraph
  simp only [hdeg, Finset.sum_const, Finset.card_univ, card_desarguesLeviVertices,
    smul_eq_mul] at hsum
  have hedge : (Configuration.leviGraph DesarguesPoint DesarguesLine).edgeFinset.card = 30 := by
    omega
  simpa [SimpleGraph.edgeFinset] using hedge

end CanonicalModel

/-! ### 2. Figure 1 Left Incidence Model and Explicit Isomorphism -/

section FigureModel

/-- A point vertex $p_i$ ($i \in \mathbb{Z}_{10}$) in Figure 1 Left. -/
@[ext]
structure DesarguesFigPoint where
  /-- Index in `ZMod 10`. -/
  val : ZMod 10
  deriving DecidableEq

/-- A line vertex $l_j$ ($j \in \mathbb{Z}_{10}$) in Figure 1 Left. -/
@[ext]
structure DesarguesFigLine where
  /-- Index in `ZMod 10`. -/
  val : ZMod 10
  deriving DecidableEq

/-- Equivalence between `ZMod 10` and `DesarguesFigPoint`. -/
def desarguesFigPointEquiv : ZMod 10 ≃ DesarguesFigPoint where
  toFun := DesarguesFigPoint.mk
  invFun := DesarguesFigPoint.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `ZMod 10` and `DesarguesFigLine`. -/
def desarguesFigLineEquiv : ZMod 10 ≃ DesarguesFigLine where
  toFun := DesarguesFigLine.mk
  invFun := DesarguesFigLine.val
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeDesarguesFigPoint : Fintype DesarguesFigPoint :=
  Fintype.ofEquiv (ZMod 10) desarguesFigPointEquiv

instance instFintypeDesarguesFigLine : Fintype DesarguesFigLine :=
  Fintype.ofEquiv (ZMod 10) desarguesFigLineEquiv

/-- Incidence relation of Figure 1 Left: $p_i$ is incident with $l_j$ iff $j = i$, $i = j + 1$,
($i$ even and $j = i + 2$), or ($i$ odd and $j = i + 4$) modulo 10. -/
instance instMembershipDesarguesFig : Membership DesarguesFigPoint DesarguesFigLine where
  mem l p :=
    l.val = p.val ∨ p.val = l.val + 1 ∨
    (p.val.val % 2 = 0 ∧ l.val = p.val + 2) ∨
    (p.val.val % 2 = 1 ∧ l.val = p.val + 4)

@[simp]
lemma mem_desarguesFigLine_iff (p : DesarguesFigPoint) (l : DesarguesFigLine) :
    p ∈ l ↔
      l.val = p.val ∨ p.val = l.val + 1 ∨
      (p.val.val % 2 = 0 ∧ l.val = p.val + 2) ∨
      (p.val.val % 2 = 1 ∧ l.val = p.val + 4) := Iff.rfl

instance instDecidableMemDesarguesFig (p : DesarguesFigPoint) (l : DesarguesFigLine) :
    Decidable (p ∈ l) :=
  inferInstanceAs (Decidable (l.val = p.val ∨ p.val = l.val + 1 ∨
    (p.val.val % 2 = 0 ∧ l.val = p.val + 2) ∨
    (p.val.val % 2 = 1 ∧ l.val = p.val + 4)))

private def figPointPerm : Fin 10 → Fin 10 := ![0, 1, 2, 5, 9, 3, 8, 7, 4, 6]
private def figPointPermInv : Fin 10 → Fin 10 := ![0, 1, 2, 5, 8, 3, 9, 7, 6, 4]
private def figLinePerm : Fin 10 → Fin 10 := ![0, 3, 1, 8, 5, 4, 9, 6, 7, 2]
private def figLinePermInv : Fin 10 → Fin 10 := ![0, 2, 9, 1, 5, 4, 7, 8, 3, 6]

private def figPointEquiv : DesarguesFigPoint ≃ DesarguesPoint :=
  desarguesFigPointEquiv.symm.trans <|
    (⟨figPointPerm, figPointPermInv, by intro i; revert i; decide,
      by intro i; revert i; decide⟩ : Fin 10 ≃ Fin 10).trans desarguesPointEquivFin10

private def figLineEquiv : DesarguesFigLine ≃ DesarguesLine :=
  desarguesFigLineEquiv.symm.trans <|
    (⟨figLinePerm, figLinePermInv, by intro j; revert j; decide,
      by intro j; revert j; decide⟩ : Fin 10 ≃ Fin 10).trans desarguesLineEquivFin10

/-- Explicit configuration isomorphism from the Figure 1 Left model to the canonical $K_5$
Desargues $10_3$ configuration. -/
def desarguesFigIso :
    Configuration.Iso DesarguesFigPoint DesarguesFigLine DesarguesPoint DesarguesLine where
  pointEquiv := figPointEquiv
  lineEquiv := figLineEquiv
  mem_iff' {p l} := by
    rcases p with ⟨i⟩
    rcases l with ⟨j⟩
    have h : ∀ (a b : ZMod 10),
        (desarguesPointEquivFin10 (figPointPerm a)).val ⊆
          (desarguesLineEquivFin10 (figLinePerm b)).val ↔
        (b = a ∨ a = b + 1 ∨ (a.val % 2 = 0 ∧ b = a + 2) ∨ (a.val % 2 = 1 ∧ b = a + 4)) := by
      decide
    change (desarguesPointEquivFin10 (figPointPerm i)).val ⊆
        (desarguesLineEquivFin10 (figLinePerm j)).val ↔ _
    exact h i j

/-- Explicit graph isomorphism between the Figure 1 Left Levi graph and the canonical $K_5$
Desargues Levi graph. -/
def desarguesFigLeviGraphIso :
    Configuration.leviGraph DesarguesFigPoint DesarguesFigLine ≃g
      Configuration.leviGraph DesarguesPoint DesarguesLine :=
  desarguesFigIso.leviGraphIso

end FigureModel

/-! ### 3. $S_5$ Collineation Group and Absence of Cyclic $\mathbb{Z}_{10}$ Symmetry -/

section Symmetry

private def permPoint (σ : Equiv.Perm (Fin 5)) : Equiv.Perm DesarguesPoint where
  toFun p := ⟨p.val.map σ.toEmbedding, by simp [p.card_eq]⟩
  invFun p := ⟨p.val.map σ.symm.toEmbedding, by simp [p.card_eq]⟩
  left_inv p := DesarguesPoint.ext (by ext x; simp)
  right_inv p := DesarguesPoint.ext (by ext x; simp)

private def permLine (σ : Equiv.Perm (Fin 5)) : Equiv.Perm DesarguesLine where
  toFun l := ⟨l.val.map σ.toEmbedding, by simp [l.card_eq]⟩
  invFun l := ⟨l.val.map σ.symm.toEmbedding, by simp [l.card_eq]⟩
  left_inv l := DesarguesLine.ext (by ext x; simp)
  right_inv l := DesarguesLine.ext (by ext x; simp)

private lemma map_perm_one (s : Finset (Fin 5)) :
    s.map (1 : Equiv.Perm (Fin 5)).toEmbedding = s := by
  ext x
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.coe_one, id_eq, exists_eq_right]

private lemma map_perm_mul (σ τ : Equiv.Perm (Fin 5)) (s : Finset (Fin 5)) :
    s.map (σ * τ).toEmbedding = (s.map τ.toEmbedding).map σ.toEmbedding := by
  rw [Finset.map_map]
  rfl

/-- Canonical group homomorphism `Equiv.Perm (Fin 5) →* Collineation DesarguesPoint DesarguesLine`
induced by permuting the 5 vertices of $K_5$. -/
def desarguesSymHom :
    Equiv.Perm (Fin 5) →* Configuration.Collineation DesarguesPoint DesarguesLine where
  toFun σ :=
    { pointEquiv := permPoint σ
      lineEquiv := permLine σ
      mem_iff' := fun {p l} ↦ by
        simp only [mem_desarguesLine_iff, permPoint, permLine, Equiv.coe_fn_mk,
          Finset.map_subset_map] }
  map_one' := Configuration.Collineation.ext
    (Equiv.ext fun p ↦ DesarguesPoint.ext (map_perm_one p.val))
    (Equiv.ext fun l ↦ DesarguesLine.ext (map_perm_one l.val))
  map_mul' σ τ := Configuration.Collineation.ext
    (Equiv.ext fun p ↦ DesarguesPoint.ext (map_perm_mul σ τ p.val))
    (Equiv.ext fun l ↦ DesarguesLine.ext (map_perm_mul σ τ l.val))

@[simp]
lemma desarguesSymHom_pointEquiv_val (σ : Equiv.Perm (Fin 5)) (p : DesarguesPoint) :
    ((desarguesSymHom σ).pointEquiv p).val = p.val.map σ.toEmbedding := by rfl

@[simp]
lemma desarguesSymHom_lineEquiv_val (σ : Equiv.Perm (Fin 5)) (l : DesarguesLine) :
    ((desarguesSymHom σ).lineEquiv l).val = l.val.map σ.toEmbedding := by rfl

private lemma permPoint_injective : Function.Injective permPoint := by
  intro σ τ h
  refine Equiv.ext fun a ↦ ?_
  have hpt : ∀ p : DesarguesPoint, p.val.map σ.toEmbedding = p.val.map τ.toEmbedding := fun p ↦
    congrArg (fun e ↦ (e p).val) h
  have h2 : ∃ b c : Fin 5, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
    fin_cases a
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  rcases h2 with ⟨b, c, hba, hca, hbc⟩
  let pab : DesarguesPoint := ⟨{a, b}, Finset.card_pair hba.symm⟩
  let pac : DesarguesPoint := ⟨{a, c}, Finset.card_pair hca.symm⟩
  have h1 : σ a ∈ pac.val.map τ.toEmbedding := by
    rw [← hpt pac]; exact Finset.mem_map.mpr ⟨a, by simp [pac], rfl⟩
  have h2' : σ a ∈ pab.val.map τ.toEmbedding := by
    rw [← hpt pab]; exact Finset.mem_map.mpr ⟨a, by simp [pab], rfl⟩
  simp only [pab, pac, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Equiv.toEmbedding_apply] at h1 h2'
  rcases h1 with ⟨x, rfl | rfl, hx⟩ <;> rcases h2' with ⟨y, rfl | rfl, hy⟩
  · exact hx.symm
  · exact hx.symm
  · exact hy.symm
  · exact absurd (τ.injective (hx.trans hy.symm)) hbc.symm

private lemma desarguesSymHom_injective : Function.Injective desarguesSymHom :=
  fun _ _ h ↦ permPoint_injective (congrArg (fun f ↦ f.pointEquiv) h)

private lemma collinear_iff_inter_nonempty {p₁ p₂ : DesarguesPoint} (hne : p₁ ≠ p₂) :
    (∃ l : DesarguesLine, p₁ ∈ l ∧ p₂ ∈ l) ↔ (p₁.val ∩ p₂.val).Nonempty := by
  constructor
  · rintro ⟨l, h₁, h₂⟩
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hcard : (p₁.val ∪ p₂.val).card = 4 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hemp),
        p₁.card_eq, p₂.card_eq]
    have hle := Finset.card_le_card (Finset.union_subset h₁ h₂)
    rw [hcard, l.card_eq] at hle
    omega
  · rintro ⟨a, ha⟩
    have hinter_le : (p₁.val ∩ p₂.val).card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hge : 2 ≤ (p₁.val ∩ p₂.val).card := hgt
      have heq₁ : p₁.val ∩ p₂.val = p₁.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [p₁.card_eq]; exact hge)
      have heq₂ : p₁.val ∩ p₂.val = p₂.val :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [p₂.card_eq]; exact hge)
      exact hne (DesarguesPoint.ext (heq₁.symm.trans heq₂))
    have hinter_eq : (p₁.val ∩ p₂.val).card = 1 :=
      le_antisymm hinter_le (Finset.card_pos.mpr ⟨a, ha⟩)
    have hunion : (p₁.val ∪ p₂.val).card = 3 := by
      have h := Finset.card_union_add_card_inter p₁.val p₂.val
      rw [p₁.card_eq, p₂.card_eq, hinter_eq] at h; omega
    exact ⟨⟨p₁.val ∪ p₂.val, hunion⟩, Finset.subset_union_left, Finset.subset_union_right⟩

private lemma pair_eq_of_mem {p : DesarguesPoint} {u v : Fin 5}
    (huv : u ≠ v) (hu : u ∈ p.val) (hv : v ∈ p.val) : p.val = {u, v} :=
  (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
    (by rw [p.card_eq, Finset.card_pair huv])).symm

private lemma exists_unique_common_of_four_collinear (g : Fin 4 ↪ DesarguesPoint)
    (hcol : ∀ i j : Fin 4, i ≠ j → ∃ l : DesarguesLine, g i ∈ l ∧ g j ∈ l) :
    ∃! b : Fin 5, ∀ i : Fin 4, b ∈ (g i).val := by
  have hinter : ∀ i j : Fin 4, i ≠ j → ((g i).val ∩ (g j).val).Nonempty := fun i j hij ↦
    (collinear_iff_inter_nonempty (fun h ↦ hij (g.injective h))).mp (hcol i j hij)
  rcases Finset.card_eq_two.mp (g 0).card_eq with ⟨x, y, hxy, h0⟩
  have hex : ∃ b : Fin 5, ∀ i : Fin 4, b ∈ (g i).val := by
    by_contra hnone
    push Not at hnone
    rcases hnone x with ⟨i, hxi⟩
    rcases hnone y with ⟨j, hyj⟩
    have hi0 : i ≠ 0 := fun h ↦ hxi (by rw [h, h0]; simp)
    have hj0 : j ≠ 0 := fun h ↦ hyj (by rw [h, h0]; simp)
    have hyi : y ∈ (g i).val := by
      rcases hinter i 0 hi0 with ⟨z, hz⟩
      rw [Finset.mem_inter, h0] at hz
      rcases Finset.mem_insert.mp hz.2 with rfl | hz2
      · exact absurd hz.1 hxi
      · exact Finset.mem_singleton.mp hz2 ▸ hz.1
    have hxj : x ∈ (g j).val := by
      rcases hinter j 0 hj0 with ⟨z, hz⟩
      rw [Finset.mem_inter, h0] at hz
      rcases Finset.mem_insert.mp hz.2 with rfl | hz2
      · exact hz.1
      · exact absurd (Finset.mem_singleton.mp hz2 ▸ hz.1) hyj
    have hij : i ≠ j := fun h ↦ hxi (h ▸ hxj)
    rcases hinter i j hij with ⟨z, hz⟩
    rw [Finset.mem_inter] at hz
    have hzx : z ≠ x := fun h ↦ hxi (h ▸ hz.1)
    have hzy : z ≠ y := fun h ↦ hyj (h ▸ hz.2)
    have hgi : (g i).val = {y, z} := pair_eq_of_mem hzy.symm hyi hz.1
    have hgj : (g j).val = {x, z} := pair_eq_of_mem hzx.symm hxj hz.2
    have hcard : ({(0 : Fin 4), i, j} : Finset (Fin 4)).card <
        (Finset.univ : Finset (Fin 4)).card :=
      lt_of_le_of_lt Finset.card_le_three (by decide)
    rcases Finset.exists_mem_notMem_of_card_lt_card hcard with ⟨k, _, hk⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases hk with ⟨hk0, hki, hkj⟩
    rcases hinter k 0 hk0 with ⟨a₀, ha₀⟩
    rcases hinter k i hki with ⟨a₁, ha₁⟩
    rcases hinter k j hkj with ⟨a₂, ha₂⟩
    rw [Finset.mem_inter, h0] at ha₀
    rw [Finset.mem_inter, hgi] at ha₁
    rw [Finset.mem_inter, hgj] at ha₂
    by_cases hxk : x ∈ (g k).val
    · rcases Finset.mem_insert.mp ha₁.2 with rfl | h1
      · exact hk0 (g.injective (DesarguesPoint.ext
          ((pair_eq_of_mem hxy hxk ha₁.1).trans h0.symm)))
      · rw [Finset.mem_singleton] at h1; subst h1
        exact hkj (g.injective (DesarguesPoint.ext
          ((pair_eq_of_mem hzx.symm hxk ha₁.1).trans hgj.symm)))
    · have hyk : y ∈ (g k).val := by
        rcases Finset.mem_insert.mp ha₀.2 with rfl | h0'
        · exact absurd ha₀.1 hxk
        · exact Finset.mem_singleton.mp h0' ▸ ha₀.1
      have hzk : z ∈ (g k).val := by
        rcases Finset.mem_insert.mp ha₂.2 with rfl | h2'
        · exact absurd ha₂.1 hxk
        · exact Finset.mem_singleton.mp h2' ▸ ha₂.1
      exact hki (g.injective (DesarguesPoint.ext
        ((pair_eq_of_mem hzy.symm hyk hzk).trans hgi.symm)))
  rcases hex with ⟨b, hb⟩
  refine ⟨b, hb, fun b' hb' ↦ ?_⟩
  by_contra hne
  have h01 : g 0 = g 1 := DesarguesPoint.ext
    ((pair_eq_of_mem (Ne.symm hne) (hb 0) (hb' 0)).trans
      (pair_eq_of_mem (Ne.symm hne) (hb 1) (hb' 1)).symm)
  exact absurd (g.injective h01) (by decide)

private lemma desarguesSymHom_surjective : Function.Surjective desarguesSymHom := by
  intro f
  have hstar : ∀ a : Fin 5, ∃! b : Fin 5, ∀ p : DesarguesPoint, a ∈ p.val →
      b ∈ (f.pointEquiv p).val := by
    intro a
    let mkP : Fin 4 → DesarguesPoint := fun i ↦
      ⟨{a, a.succAbove i}, Finset.card_pair (Fin.succAbove_ne a i).symm⟩
    have hmkP_inj : Function.Injective mkP := by
      intro i j hij
      have hval : ({a, a.succAbove i} : Finset (Fin 5)) = {a, a.succAbove j} :=
        congrArg DesarguesPoint.val hij
      have hmem : a.succAbove i ∈ ({a, a.succAbove j} : Finset (Fin 5)) := by rw [← hval]; simp
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact absurd h1 (Fin.succAbove_ne a i)
      · exact Fin.succAbove_right_injective (Finset.mem_singleton.mp h2)
    let g : Fin 4 ↪ DesarguesPoint :=
      ⟨fun i ↦ f.pointEquiv (mkP i), f.pointEquiv.injective.comp hmkP_inj⟩
    have hcol : ∀ i j : Fin 4, i ≠ j → ∃ l : DesarguesLine, g i ∈ l ∧ g j ∈ l := by
      intro i j hij
      have hl0 : ∃ l : DesarguesLine, mkP i ∈ l ∧ mkP j ∈ l :=
        (collinear_iff_inter_nonempty (fun h ↦ hij (hmkP_inj h))).mpr ⟨a, by simp [mkP]⟩
      rcases hl0 with ⟨l, hl1, hl2⟩
      exact ⟨f.lineEquiv l, (f.mem_iff).mpr hl1, (f.mem_iff).mpr hl2⟩
    rcases exists_unique_common_of_four_collinear g hcol with ⟨b, hb, huniq⟩
    refine ⟨b, ?_, fun b' hb' ↦ huniq b' fun i ↦ hb' (mkP i) (by simp [mkP])⟩
    intro p hap
    have hcard : (p.val.erase a).card = 1 := by rw [Finset.card_erase_of_mem hap, p.card_eq]
    rcases Finset.card_eq_one.mp hcard with ⟨c, hc⟩
    have hca : c ≠ a := (Finset.mem_erase.mp (by rw [hc]; simp)).1
    rcases Fin.exists_succAbove_eq hca with ⟨i, hi⟩
    have hp_eq : p = mkP i := DesarguesPoint.ext <| by
      rw [← Finset.insert_erase hap, hc, ← hi]
    rw [hp_eq]
    exact hb i
  choose σ hσ _ using hstar
  have hσ_inj : Function.Injective σ := by
    intro a₁ a₂ heq
    by_contra hne
    have hcard_star : ∀ b : Fin 5,
        (Finset.univ.filter fun p : DesarguesPoint ↦ b ∈ p.val).card = 4 := by
      intro b
      rw [card_filter_equiv desarguesPointEquivFin10]
      exact (by decide : ∀ x : Fin 5,
        (Finset.univ.filter fun i : Fin 10 ↦ x ∈ (desarguesPointEquivFin10 i).val).card = 4) b
    let S₁ := Finset.univ.filter fun p : DesarguesPoint ↦ a₁ ∈ p.val
    let S₂ := Finset.univ.filter fun p : DesarguesPoint ↦ a₂ ∈ p.val
    have hsub : (S₁ ∪ S₂).image f.pointEquiv ⊆
        Finset.univ.filter fun q : DesarguesPoint ↦ σ a₁ ∈ q.val := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with h1 | h2
      · exact hσ a₁ p h1
      · rw [heq]; exact hσ a₂ p h2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ f.pointEquiv.injective, hcard_star (σ a₁)] at hle
    have hinter_le : (S₁ ∩ S₂).card ≤ 1 := Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ by
      simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact DesarguesPoint.ext
        ((pair_eq_of_mem hne hp₁.1 hp₁.2).trans (pair_eq_of_mem hne hp₂.1 hp₂.2).symm)
    have hu := Finset.card_union_add_card_inter S₁ S₂
    rw [hcard_star a₁, hcard_star a₂] at hu
    omega
  let σe : Equiv.Perm (Fin 5) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  refine ⟨σe, ?_⟩
  have hpt : (desarguesSymHom σe).pointEquiv = f.pointEquiv := Equiv.ext fun p ↦
    DesarguesPoint.ext <| Finset.eq_of_subset_of_card_le
      (fun _ hx ↦ let ⟨a, ha, hax⟩ := Finset.mem_map.mp hx; hax ▸ hσ a p ha)
      (by simp [p.card_eq, (f.pointEquiv p).card_eq])
  refine Configuration.Collineation.ext hpt (Equiv.ext fun l ↦ DesarguesLine.ext ?_)
  refine Finset.eq_of_subset_of_card_le (fun _ hx ↦ ?_)
    (by simp [l.card_eq, (f.lineEquiv l).card_eq])
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha, l.card_eq]; omega :
    0 < (l.val.erase a).card) with ⟨b, hb⟩
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  let p : DesarguesPoint := ⟨{a, b}, Finset.card_pair hba.symm⟩
  have hmem : f.pointEquiv p ∈ f.lineEquiv l :=
    (f.mem_iff).mpr (Finset.insert_subset ha
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hb).2))
  rw [← hpt] at hmem
  exact hmem (Finset.mem_map.mpr ⟨a, by simp [p], rfl⟩)

/-- Group isomorphism between the collineation group of the Desargues $10_3$ configuration and
the symmetric group `Equiv.Perm (Fin 5)`. -/
noncomputable def desarguesCollineationEquiv :
    Configuration.Collineation DesarguesPoint DesarguesLine ≃* Equiv.Perm (Fin 5) :=
  (MulEquiv.ofBijective desarguesSymHom
    ⟨desarguesSymHom_injective, desarguesSymHom_surjective⟩).symm

private lemma orderOf_ne_ten_perm_fin5 (σ : Equiv.Perm (Fin 5)) : orderOf σ ≠ 10 := by
  intro hord
  have h10 : σ ^ 10 = 1 := by rw [← hord, pow_orderOf_eq_one]
  have h2ne : σ ^ 2 ≠ 1 := fun h ↦ by
    have hd := orderOf_dvd_of_pow_eq_one h; rw [hord] at hd; omega
  have h5ne : σ ^ 5 ≠ 1 := fun h ↦ by
    have hd := orderOf_dvd_of_pow_eq_one h; rw [hord] at hd; omega
  have hx_ex : ∃ x : Fin 5, (σ ^ 2) x ≠ x := by
    by_contra hall; push Not at hall; exact h2ne (Equiv.ext hall)
  rcases hx_ex with ⟨x, hx2⟩
  have hpow_ne : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → (σ ^ d) x ≠ x := by
    intro d hd1 hd4 hfix
    have hfix10 : (σ ^ 10) x = x := by simp [h10]
    have hstep : ∀ k : ℕ, (σ ^ (d * k)) x = x := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hfix, ih]
    interval_cases d
    · have h1 : σ x = x := by simpa using hfix
      exact hx2 (by change (σ * σ) x = x; simp [Equiv.Perm.mul_apply, h1])
    · exact hx2 hfix
    · have h9 : (σ ^ 9) x = x := hstep 3
      have h1 : σ x = x := by
        have h10' : (σ * σ ^ 9) x = x := by simpa [pow_succ'] using hfix10
        rwa [Equiv.Perm.mul_apply, h9] at h10'
      exact hx2 (by change (σ * σ) x = x; simp [Equiv.Perm.mul_apply, h1])
    · have h8 : (σ ^ 8) x = x := hstep 2
      have h10' : (σ ^ 2 * σ ^ 8) x = x := by simpa [← pow_add] using hfix10
      rw [Equiv.Perm.mul_apply, h8] at h10'
      exact hx2 h10'
  let orbit : Fin 5 → Fin 5 := fun k ↦ (σ ^ k.1) x
  have horbit_inj : Function.Injective orbit := fun i j hij ↦ by
    by_contra hne
    have hdiff : ∀ {a b : Fin 5}, a.1 < b.1 → orbit a = orbit b → False := fun {a b} hlt hab ↦ by
      have hfix : (σ ^ (b.1 - a.1)) x = x := (σ ^ a.1).injective <| by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hab.symm
      exact hpow_ne (b.1 - a.1) (by omega) (by omega) hfix
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hdiff hlt hij
    · exact hdiff hlt hij.symm
  have horbit_surj : Function.Surjective orbit := Finite.injective_iff_surjective.mp horbit_inj
  have h5x : (σ ^ 5) x = x := by
    rcases horbit_surj ((σ ^ 5) x) with ⟨k, hk⟩
    by_cases hk0 : k.1 = 0
    · simpa [orbit, hk0] using hk.symm
    · have hfix : (σ ^ (5 - k.1)) x = x := (σ ^ k.1).injective <| by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt k.2)]
        exact hk.symm
      exact absurd hfix (hpow_ne (5 - k.1) (by omega) (by omega))
  refine h5ne (Equiv.ext fun y ↦ ?_)
  rcases horbit_surj y with ⟨k, rfl⟩
  change (σ ^ 5) ((σ ^ k.1) x) = (σ ^ k.1) x
  rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, h5x]

/-- The Desargues $10_3$ configuration admits no collineation of order 10 (no cyclic
$\mathbb{Z}_{10}$ translational symmetry). -/
theorem not_exists_orderOf_ten_collineation :
    ¬ ∃ f : Configuration.Collineation DesarguesPoint DesarguesLine, orderOf f = 10 := by
  rintro ⟨f, hf⟩
  have h := orderOf_ne_ten_perm_fin5 (desarguesCollineationEquiv f)
  rw [MulEquiv.orderOf_eq] at h
  exact h hf

private lemma desargues_pointPermHom_injective :
    Function.Injective
      (Configuration.Collineation.pointPermHom (P := DesarguesPoint) (L := DesarguesLine)) := by
  intro f g hfg
  have hpt :
      permPoint (desarguesCollineationEquiv f) = permPoint (desarguesCollineationEquiv g) := by
    have hf : (desarguesSymHom (desarguesCollineationEquiv f)).pointEquiv = f.pointEquiv :=
      congrArg (fun x ↦ x.pointEquiv) (desarguesCollineationEquiv.symm_apply_apply f)
    have hg : (desarguesSymHom (desarguesCollineationEquiv g)).pointEquiv = g.pointEquiv :=
      congrArg (fun x ↦ x.pointEquiv) (desarguesCollineationEquiv.symm_apply_apply g)
    exact hf.trans (hfg.trans hg.symm)
  exact desarguesCollineationEquiv.injective (permPoint_injective hpt)

/-- No collineation of the Desargues $10_3$ configuration induces an order-10 point permutation. -/
theorem not_exists_orderOf_ten_pointEquiv :
    ¬ ∃ f : Configuration.Collineation DesarguesPoint DesarguesLine,
      orderOf (Configuration.Collineation.pointPermHom f) = 10 := by
  rintro ⟨f, hf⟩
  apply not_exists_orderOf_ten_collineation
  refine ⟨f, ?_⟩
  exact (orderOf_injective Configuration.Collineation.pointPermHom
    desargues_pointPermHom_injective f).symm.trans hf

/-- No collineation of the Desargues $10_3$ configuration acts as a single 10-cycle on points. -/
theorem not_exists_ten_cycle_pointEquiv :
    ¬ ∃ f : Configuration.Collineation DesarguesPoint DesarguesLine,
      (Configuration.Collineation.pointPermHom f).IsCycle ∧
      (Configuration.Collineation.pointPermHom f).support.card = 10 := by
  rintro ⟨f, hcyc, hcard⟩
  exact not_exists_orderOf_ten_pointEquiv ⟨f, by rw [hcyc.orderOf, hcard]⟩

end Symmetry

/-! ### 4. Explicit 10 Point-Sublattice Generators -/

section PointGenerators

/-- Vector-multiplet point mode parameterized by a weight vector `v : Fin 5 → ℂ`:
$c_{\{a,b\}} = v_a + v_b$. -/
def desarguesVectorGen (v : Fin 5 → ℂ) (p : DesarguesPoint) : ℂ :=
  ∑ k ∈ p.val, v k

lemma desarguesVectorGen_def (v : Fin 5 → ℂ) :
    desarguesVectorGen v = fun p ↦ ∑ k ∈ p.val, v k := by rfl

@[simp]
lemma desarguesVectorGen_apply (v : Fin 5 → ℂ) (p : DesarguesPoint) :
    desarguesVectorGen v p = ∑ k ∈ p.val, v k := by rfl

private lemma count_pairs_in_line_containing (j : Fin 10) (k : Fin 5) :
    (Finset.univ.filter fun i : Fin 10 ↦
      (desarguesPointEquivFin10 i).val ⊆ (desarguesLineEquivFin10 j).val ∧
      k ∈ (desarguesPointEquivFin10 i).val).card =
      if k ∈ (desarguesLineEquivFin10 j).val then 2 else 0 := by
  revert j k
  decide

private lemma count_lines_through_pair_containing (i : Fin 10) (k : Fin 5) :
    (Finset.univ.filter fun j : Fin 10 ↦
      (desarguesPointEquivFin10 i).val ⊆ (desarguesLineEquivFin10 j).val ∧
      k ∈ (desarguesLineEquivFin10 j).val).card =
      if k ∈ (desarguesPointEquivFin10 i).val then 3 else 1 := by
  revert i k
  decide

/-- Line-sublattice projection of `desarguesVectorGen v`: for every triple `l = {a,b,c}`,
$\sum_{p \in l} c_p = 2 (v_a + v_b + v_c)$. -/
theorem sum_desarguesVectorGen_on_line (v : Fin 5 → ℂ) (l : DesarguesLine) :
    (∑ p : DesarguesPoint, if p ∈ l then desarguesVectorGen v p else 0) =
      2 * ∑ k ∈ l.val, v k := by
  rw [← Equiv.sum_comp desarguesPointEquivFin10]
  have h1 : ∀ i : Fin 10,
      (if desarguesPointEquivFin10 i ∈ l then
        desarguesVectorGen v (desarguesPointEquivFin10 i) else 0) =
      ∑ k : Fin 5,
        if (desarguesPointEquivFin10 i).val ⊆ l.val ∧ k ∈ (desarguesPointEquivFin10 i).val
        then v k else 0 := fun i ↦ by
    simp only [desarguesVectorGen_apply, mem_desarguesLine_iff]
    by_cases h : (desarguesPointEquivFin10 i).val ⊆ l.val
    · simp [h, Finset.sum_ite_mem]
    · simp [h]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ k : Fin 5,
      (∑ i : Fin 10,
        if (desarguesPointEquivFin10 i).val ⊆ l.val ∧ k ∈ (desarguesPointEquivFin10 i).val
        then v k else 0) =
      (if k ∈ l.val then (2 : ℂ) else 0) * v k := fun k ↦ by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hc := count_pairs_in_line_containing (desarguesLineEquivFin10.symm l) k
    simp only [Equiv.apply_symm_apply] at hc
    rw [hc]
    split_ifs <;> simp
  simp_rw [h2]
  simp only [ite_mul, zero_mul, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]

/-- Every traceless weight vector `v` ($\sum_{k=0}^4 v_k = 0$) generates an eigenvector of
$B B^{\mathsf{T}}$ with eigenvalue $4$. -/
theorem desarguesVectorGen_eigen {v : Fin 5 → ℂ} (htrace : ∑ k : Fin 5, v k = 0) :
    (incidenceMatrix DesarguesPoint DesarguesLine ℂ *
      (incidenceMatrix DesarguesPoint DesarguesLine ℂ)ᵀ) *ᵥ desarguesVectorGen v =
      (4 : ℂ) • desarguesVectorGen v := by
  ext p
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix_apply,
    Pi.smul_apply, smul_eq_mul]
  have hinner : ∀ l : DesarguesLine,
      (∑ q : DesarguesPoint, (if q ∈ l then (1 : ℂ) else 0) * desarguesVectorGen v q) =
      2 * ∑ k ∈ l.val, v k := fun l ↦ by
    rw [← sum_desarguesVectorGen_on_line v l]
    refine Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp
  simp_rw [hinner]
  rw [← Equiv.sum_comp desarguesLineEquivFin10]
  have h1 : ∀ j : Fin 10,
      (if p ∈ desarguesLineEquivFin10 j then (1 : ℂ) else 0) *
        (2 * ∑ k ∈ (desarguesLineEquivFin10 j).val, v k) =
      2 * ∑ k : Fin 5,
        if p.val ⊆ (desarguesLineEquivFin10 j).val ∧ k ∈ (desarguesLineEquivFin10 j).val
        then v k else 0 := fun j ↦ by
    simp only [mem_desarguesLine_iff]
    by_cases h : p.val ⊆ (desarguesLineEquivFin10 j).val
    · simp [h, Finset.sum_ite_mem]
    · simp [h]
  simp_rw [h1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ k : Fin 5,
      (∑ j : Fin 10,
        if p.val ⊆ (desarguesLineEquivFin10 j).val ∧ k ∈ (desarguesLineEquivFin10 j).val
        then v k else 0) =
      (if k ∈ p.val then (2 : ℂ) * v k else 0) + v k := fun k ↦ by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    have hc := count_lines_through_pair_containing (desarguesPointEquivFin10.symm p) k
    simp only [Equiv.apply_symm_apply] at hc
    rw [hc]
    split_ifs <;> norm_num; ring
  simp_rw [h2]
  rw [Finset.sum_add_distrib, htrace, add_zero, Finset.sum_ite_mem, Finset.univ_inter,
    ← Finset.mul_sum, desarguesVectorGen_apply]
  ring

private def desarguesVecWeightInt : Fin 4 → Fin 5 → ℤ
  | 0 => ![1, -1, 0, 0, 0]
  | 1 => ![0, 1, -1, 0, 0]
  | 2 => ![0, 0, 1, -1, 0]
  | 3 => ![0, 0, 0, 1, -1]

/-- The four simple-root traceless weight vectors in `Fin 5 → ℂ` generating the dipole vector
basis $|\psi^{(2)}\rangle, \dots, |\psi^{(5)}\rangle$. -/
def desarguesVecWeight (i : Fin 4) (k : Fin 5) : ℂ :=
  (desarguesVecWeightInt i k : ℂ)

private lemma desarguesVecWeight_apply (i : Fin 4) (k : Fin 5) :
    desarguesVecWeight i k = (desarguesVecWeightInt i k : ℂ) := by rfl

/-- The five pentagon/pentagram `±1` sign patterns on the 10 pairs of $K_5$ generating the
tensor basis $|\psi^{(6)}\rangle, \dots, |\psi^{(10)}\rangle$. -/
def desarguesTensorSign : Fin 5 → Fin 10 → ℤ
  | 0 => ![1, -1, -1, 1, 1, -1, -1, 1, -1, 1]
  | 1 => ![1, -1, 1, -1, 1, -1, -1, -1, 1, 1]
  | 2 => ![1, -1, -1, 1, -1, 1, -1, 1, 1, -1]
  | 3 => ![1, 1, -1, -1, -1, 1, -1, -1, 1, 1]
  | 4 => ![1, -1, 1, -1, -1, -1, 1, 1, 1, -1]

/-- The 10 explicit spatial point generators $|\psi^{(1)}\rangle, \dots, |\psi^{(10)}\rangle$
from Part I §2.1:
- `n = 0`: isotropic singlet (constant `+1`);
- `n = 1, 2, 3, 4`: 4 dipole vector modes from simple-root weight vectors;
- `n = 5, 6, 7, 8, 9`: 5 pentagon/pentagram `±1` tensor modes. -/
def desarguesPointGen (n : Fin 10) (p : DesarguesPoint) : ℂ :=
  match n with
  | 0 => 1
  | 1 => desarguesVectorGen (desarguesVecWeight 0) p
  | 2 => desarguesVectorGen (desarguesVecWeight 1) p
  | 3 => desarguesVectorGen (desarguesVecWeight 2) p
  | 4 => desarguesVectorGen (desarguesVecWeight 3) p
  | 5 => (desarguesTensorSign 0 (desarguesPointEquivFin10.symm p) : ℂ)
  | 6 => (desarguesTensorSign 1 (desarguesPointEquivFin10.symm p) : ℂ)
  | 7 => (desarguesTensorSign 2 (desarguesPointEquivFin10.symm p) : ℂ)
  | 8 => (desarguesTensorSign 3 (desarguesPointEquivFin10.symm p) : ℂ)
  | 9 => (desarguesTensorSign 4 (desarguesPointEquivFin10.symm p) : ℂ)

lemma desarguesPointGen_zero : desarguesPointGen 0 = fun _ ↦ 1 := by rfl

lemma desarguesPointGen_vector (i : Fin 4) :
    desarguesPointGen ⟨i.1 + 1, by omega⟩ = desarguesVectorGen (desarguesVecWeight i) := by
  fin_cases i <;> rfl

lemma desarguesPointGen_tensor (i : Fin 5) (p : DesarguesPoint) :
    desarguesPointGen ⟨i.1 + 5, by omega⟩ p =
      (desarguesTensorSign i (desarguesPointEquivFin10.symm p) : ℂ) := by
  fin_cases i <;> rfl

/-- The isotropic singlet $|\psi^{(1)}\rangle$ is a `9`-eigenvector of $B B^{\mathsf{T}}$. -/
theorem desarguesPointGen_eigen_singlet :
    (incidenceMatrix DesarguesPoint DesarguesLine ℂ *
      (incidenceMatrix DesarguesPoint DesarguesLine ℂ)ᵀ) *ᵥ desarguesPointGen 0 =
      (9 : ℂ) • desarguesPointGen 0 := by
  ext p
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix_apply,
    desarguesPointGen_zero, Pi.smul_apply, smul_eq_mul, mul_one]
  have hline : ∀ l : DesarguesLine,
      (∑ q : DesarguesPoint, if q ∈ l then (1 : ℂ) else 0) = 3 := fun l ↦ by
    rw [Finset.sum_boole]
    have hc := isSymmetricConfig_desargues.pointCount_eq l
    rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    norm_cast
  simp_rw [hline]
  rw [← Finset.sum_mul, Finset.sum_boole]
  have hln := isSymmetricConfig_desargues.lineCount_eq p
  rw [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hln
  rw [hln]
  norm_num

/-- Each of the 4 vector generators $|\psi^{(2..5)}\rangle$ is a `4`-eigenvector of
$B B^{\mathsf{T}}$. -/
theorem desarguesPointGen_eigen_vector (i : Fin 4) :
    (incidenceMatrix DesarguesPoint DesarguesLine ℂ *
      (incidenceMatrix DesarguesPoint DesarguesLine ℂ)ᵀ) *ᵥ
        desarguesPointGen ⟨i.1 + 1, by omega⟩ =
      (4 : ℂ) • desarguesPointGen ⟨i.1 + 1, by omega⟩ := by
  rw [desarguesPointGen_vector]
  apply desarguesVectorGen_eigen
  fin_cases i <;> simp [desarguesVecWeight_apply, desarguesVecWeightInt, Fin.sum_univ_five]

private lemma desarguesTensorSign_bbt (k : Fin 5) (i : Fin 10) :
    (∑ j : Fin 10,
      (if (desarguesPointEquivFin10 i).val ⊆ (desarguesLineEquivFin10 j).val
       then (1 : ℤ) else 0) *
      (∑ r : Fin 10,
        (if (desarguesPointEquivFin10 r).val ⊆ (desarguesLineEquivFin10 j).val
         then (1 : ℤ) else 0) * desarguesTensorSign k r)) =
      desarguesTensorSign k i := by
  revert k i
  decide

/-- Each of the 5 tensor generators $|\psi^{(6..10)}\rangle$ is a `1`-eigenvector of
$B B^{\mathsf{T}}$. -/
theorem desarguesPointGen_eigen_tensor (k : Fin 5) :
    (incidenceMatrix DesarguesPoint DesarguesLine ℂ *
      (incidenceMatrix DesarguesPoint DesarguesLine ℂ)ᵀ) *ᵥ
        desarguesPointGen ⟨k.1 + 5, by omega⟩ =
      (1 : ℂ) • desarguesPointGen ⟨k.1 + 5, by omega⟩ := by
  ext p
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix_apply,
    Pi.smul_apply, smul_eq_mul, one_mul, desarguesPointGen_tensor]
  rw [← Equiv.sum_comp desarguesLineEquivFin10]
  let lineSum (j : Fin 10) : ℤ := ∑ r : Fin 10,
    (if (desarguesPointEquivFin10 r).val ⊆ (desarguesLineEquivFin10 j).val
     then (1 : ℤ) else 0) * desarguesTensorSign k r
  have hinner : ∀ j : Fin 10,
      (∑ q : DesarguesPoint,
        (if q ∈ desarguesLineEquivFin10 j then (1 : ℂ) else 0) *
          (desarguesTensorSign k (desarguesPointEquivFin10.symm q) : ℂ)) =
      (lineSum j : ℂ) := fun j ↦ by
    rw [← Equiv.sum_comp desarguesPointEquivFin10]
    simp only [lineSum, Int.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by
      simp only [Equiv.symm_apply_apply, mem_desarguesLine_iff, Int.cast_mul]
      split_ifs <;> simp
  simp_rw [hinner]
  have houter : (∑ j : Fin 10,
      (if p ∈ desarguesLineEquivFin10 j then (1 : ℂ) else 0) * (lineSum j : ℂ)) =
      ((∑ j : Fin 10,
        (if (desarguesPointEquivFin10 (desarguesPointEquivFin10.symm p)).val ⊆
            (desarguesLineEquivFin10 j).val then (1 : ℤ) else 0) * lineSum j : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by
      simp only [Equiv.apply_symm_apply, mem_desarguesLine_iff, Int.cast_mul]
      split_ifs <;> simp
  rw [houter, desarguesTensorSign_bbt]

/-- Unified $B B^{\mathsf{T}}$ eigenvalue statement for all 10 point generators. -/
theorem desarguesPointGen_eigen (n : Fin 10) :
    (incidenceMatrix DesarguesPoint DesarguesLine ℂ *
      (incidenceMatrix DesarguesPoint DesarguesLine ℂ)ᵀ) *ᵥ desarguesPointGen n =
      (if n.1 = 0 then (9 : ℂ) else if n.1 ≤ 4 then 4 else 1) • desarguesPointGen n := by
  fin_cases n <;> first
    | exact desarguesPointGen_eigen_singlet
    | exact desarguesPointGen_eigen_vector 0
    | exact desarguesPointGen_eigen_vector 1
    | exact desarguesPointGen_eigen_vector 2
    | exact desarguesPointGen_eigen_vector 3
    | exact desarguesPointGen_eigen_tensor 0
    | exact desarguesPointGen_eigen_tensor 1
    | exact desarguesPointGen_eigen_tensor 2
    | exact desarguesPointGen_eigen_tensor 3
    | exact desarguesPointGen_eigen_tensor 4

/-- The 4 vector point generators $|\psi^{(2..5)}\rangle$ are linearly independent over `ℂ`. -/
theorem linearIndependent_desarguesVectorGens :
    LinearIndependent ℂ (fun i : Fin 4 ↦ desarguesPointGen ⟨i.1 + 1, by omega⟩) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have heval : ∀ r : Fin 10,
      ∑ i : Fin 4, c i * desarguesPointGen ⟨i.1 + 1, by omega⟩ (desarguesPointEquivFin10 r) = 0 :=
    fun r ↦ by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun hc (desarguesPointEquivFin10 r)
  have h0 := heval 0; have h1 := heval 1; have h2 := heval 2; have h3 := heval 3
  simp only [Fin.sum_univ_four, desarguesPointGen_vector, desarguesVectorGen_apply,
    desarguesVecWeight_apply, desarguesVecWeightInt, desarguesPointEquivFin10, fin10ToPair,
    Equiv.coe_fn_mk] at h0 h1 h2 h3
  norm_num [Finset.sum_pair] at h0 h1 h2 h3
  have hc1 : c 1 = 0 := by linear_combination h0
  have hc0 : c 0 = 0 := by linear_combination (1 / 3 : ℂ) * (h0 + h1 + h2 + h3)
  have hc2 : c 2 = 0 := by linear_combination h1 + h0 - hc0
  have hc3 : c 3 = 0 := by linear_combination hc0 - h3
  intro i; fin_cases i <;> assumption

/-- The 5 tensor point generators $|\psi^{(6..10)}\rangle$ are linearly independent over `ℂ`. -/
theorem linearIndependent_desarguesTensorGens :
    LinearIndependent ℂ (fun i : Fin 5 ↦ desarguesPointGen ⟨i.1 + 5, by omega⟩) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have heval : ∀ r : Fin 10,
      ∑ i : Fin 5, c i * desarguesPointGen ⟨i.1 + 5, by omega⟩ (desarguesPointEquivFin10 r) = 0 :=
    fun r ↦ by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun hc (desarguesPointEquivFin10 r)
  have h1 := heval 1; have h2 := heval 2; have h4 := heval 4; have h5 := heval 5; have h6 := heval 6
  simp only [Fin.sum_univ_five, desarguesPointGen_tensor, Equiv.symm_apply_apply,
    desarguesTensorSign] at h1 h2 h4 h5 h6
  norm_num at h1 h2 h4 h5 h6
  have hc4 : c 4 = 0 := by linear_combination -(1 / 2 : ℂ) * (h4 + h5)
  have hc01 : c 0 + c 1 = 0 := by linear_combination (1 / 2 : ℂ) * (h4 - h6) + hc4
  have hc23 : c 2 + c 3 = 0 := by linear_combination -(1 / 2 : ℂ) * (h4 + h6)
  have hc3 : c 3 = 0 := by linear_combination (1 / 2 : ℂ) * (h1 + hc01 + hc23 + hc4)
  have hc2 : c 2 = 0 := by linear_combination hc23 - hc3
  have hc1 : c 1 = 0 := by linear_combination (1 / 2 : ℂ) * (h2 + hc01 + hc2 + hc3 - hc4)
  have hc0 : c 0 = 0 := by linear_combination hc01 - hc1
  intro i; fin_cases i <;> assumption

/-- All 10 spatial point generators $|\psi^{(1)}\rangle, \dots, |\psi^{(10)}\rangle$ form a
linearly independent basis of the 10-dimensional point space `DesarguesPoint → ℂ`. -/
theorem linearIndependent_desarguesPointGen :
    LinearIndependent ℂ desarguesPointGen := by
  let T : Module.End ℂ (DesarguesPoint → ℂ) :=
    Matrix.toLin' (incidenceMatrix DesarguesPoint DesarguesLine ℂ *
      (incidenceMatrix DesarguesPoint DesarguesLine ℂ)ᵀ)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let u₀ : DesarguesPoint → ℂ := c 0 • desarguesPointGen 0
  let u₁ : DesarguesPoint → ℂ :=
    ∑ i : Fin 4, c ⟨i.1 + 1, by omega⟩ • desarguesPointGen ⟨i.1 + 1, by omega⟩
  let u₂ : DesarguesPoint → ℂ :=
    ∑ i : Fin 5, c ⟨i.1 + 5, by omega⟩ • desarguesPointGen ⟨i.1 + 5, by omega⟩
  have hsum : u₀ + u₁ + u₂ = 0 := by
    rw [← hc]
    simp only [u₀, u₁, u₂, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    abel
  have hu₀ : T u₀ = (9 : ℂ) • u₀ := by
    simp only [u₀, map_smul, T, Matrix.toLin'_apply]
    rw [desarguesPointGen_eigen_singlet, smul_comm]
  have hu₁ : T u₁ = (4 : ℂ) • u₁ := by
    simp only [u₁, map_sum, map_smul, Finset.smul_sum, T, Matrix.toLin'_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [desarguesPointGen_eigen_vector i, smul_comm]
  have hu₂ : T u₂ = (1 : ℂ) • u₂ := by
    simp only [u₂, map_sum, map_smul, Finset.smul_sum, T, Matrix.toLin'_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [desarguesPointGen_eigen_tensor i, smul_comm]
  have hTu : (9 : ℂ) • u₀ + (4 : ℂ) • u₁ + u₂ = 0 := by
    simpa [map_add, hu₀, hu₁, hu₂] using congrArg T hsum
  have hT2u : (81 : ℂ) • u₀ + (16 : ℂ) • u₁ + u₂ = 0 := by
    have h := congrArg T hTu
    simp only [map_add, map_smul, hu₀, hu₁, hu₂, smul_smul, map_zero] at h
    norm_num at h; exact h
  have hz₀ : u₀ = 0 := funext fun p ↦ by
    have h0 := congrFun hsum p; have h1 := congrFun hTu p; have h2 := congrFun hT2u p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1 h2 ⊢
    linear_combination (1 / 40 : ℂ) * (h2 - 5 * h1 + 4 * h0)
  have hz₁ : u₁ = 0 := funext fun p ↦ by
    have h0 := congrFun hsum p; have h1 := congrFun hTu p; have h2 := congrFun hT2u p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1 h2 ⊢
    linear_combination -(1 / 15 : ℂ) * (h2 - 10 * h1 + 9 * h0)
  have hz₂ : u₂ = 0 := by rwa [hz₀, hz₁, zero_add, zero_add] at hsum
  have hc0 : c 0 = 0 := by
    simpa [u₀, desarguesPointGen_zero] using congrFun hz₀ (desarguesPointEquivFin10 0)
  have hcvec := (Fintype.linearIndependent_iff.mp linearIndependent_desarguesVectorGens) _ hz₁
  have hctens := (Fintype.linearIndependent_iff.mp linearIndependent_desarguesTensorGens) _ hz₂
  intro n
  fin_cases n <;> first
    | exact hc0
    | exact hcvec 0 | exact hcvec 1 | exact hcvec 2 | exact hcvec 3
    | exact hctens 0 | exact hctens 1 | exact hctens 2 | exact hctens 3 | exact hctens 4

end PointGenerators

/-! ### 5. Exact 20-Dimensional Eigenstates and Complete Spectral Decomposition -/

section EigenstatesAndSpectrum

private lemma sqNorm_invSqrt_scale {V : Type*} [Fintype V] {n : ℝ} (hn : 0 < n)
    {ψ : V → ℂ} (hψ : sqNorm ψ = n) :
    sqNorm (((1 / Real.sqrt n : ℝ) : ℂ) • ψ) = 1 := by
  rw [sqNorm_smul, hψ, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
    Real.sq_sqrt (le_of_lt hn), inv_mul_cancel₀ (ne_of_gt hn)]

/-- Normalized isotropic singlet eigenstates $|\Psi_{\pm 3t}^{(1)}\rangle$:
`s = true` gives $E = +3t$ (`-1` on lines) and `s = false` gives $E = -3t$ (`+1` on lines). -/
noncomputable def desarguesSinglet (s : Bool) : DesarguesPoint ⊕ DesarguesLine → ℂ :=
  ((1 / Real.sqrt 20 : ℝ) : ℂ) •
    Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ if s then (-1 : ℂ) else 1)

lemma desarguesSinglet_def (s : Bool) :
    desarguesSinglet s =
      ((1 / Real.sqrt 20 : ℝ) : ℂ) •
        Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ if s then (-1 : ℂ) else 1) := by rfl

@[simp]
lemma desarguesSinglet_apply_inl (s : Bool) (p : DesarguesPoint) :
    desarguesSinglet s (Sum.inl p) = ((1 / Real.sqrt 20 : ℝ) : ℂ) := by
  simp [desarguesSinglet_def]

@[simp]
lemma desarguesSinglet_apply_inr (s : Bool) (l : DesarguesLine) :
    desarguesSinglet s (Sum.inr l) =
      ((1 / Real.sqrt 20 : ℝ) : ℂ) * (if s then (-1 : ℂ) else 1) := by
  simp [desarguesSinglet_def]

/-- `desarguesSinglet s` has unit Euclidean norm. -/
theorem sqNorm_desarguesSinglet (s : Bool) : sqNorm (desarguesSinglet s) = 1 := by
  rw [desarguesSinglet_def]
  refine sqNorm_invSqrt_scale (by norm_num : (0 : ℝ) < 20) ?_
  rw [sqNorm_def, Fintype.sum_sum_type]
  cases s <;> simp [card_desarguesPoint, card_desarguesLine] <;> norm_num

/-- `desarguesSinglet s` matches the normalized bipartite point lift of $|\psi^{(1)}\rangle$. -/
theorem desarguesSinglet_eq_bipartitePointLift {t : ℝ} (ht : t ≠ 0) (s : Bool) :
    desarguesSinglet s =
      ((1 / Real.sqrt 20 : ℝ) : ℂ) •
        bipartitePointLift DesarguesPoint DesarguesLine (t : ℂ)
          (if s then 3 * (t : ℂ) else -3 * (t : ℂ)) (desarguesPointGen 0) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  ext u
  cases u with
  | inl p => simp [desarguesPointGen_zero]
  | inr l =>
    simp only [desarguesSinglet_apply_inr, Pi.smul_apply, smul_eq_mul,
      bipartitePointLift_apply_inr, desarguesPointGen_zero]
    congr 1
    have hline : (∑ p : DesarguesPoint, if p ∈ l then (1 : ℂ) else 0) = 3 := by
      rw [Finset.sum_boole]
      have hc := isSymmetricConfig_desargues.pointCount_eq l
      rw [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
      norm_cast
    rw [hline]
    cases s <;> simp <;> field_simp [htC]

/-- `desarguesSinglet s` is an exact eigenvector of `tightBindingOp` with eigenvalue `±3t`. -/
theorem desarguesSinglet_mem_eigenspace (t : ℝ) (s : Bool) :
    desarguesSinglet s ∈ Module.End.eigenspace
      (tightBindingOp DesarguesPoint DesarguesLine (t : ℂ))
      (if s then 3 * (t : ℂ) else -3 * (t : ℂ)) := by
  by_cases ht : t = 0
  · subst ht; rw [Module.End.mem_eigenspace_iff]; ext u; cases u <;> simp
  · rw [desarguesSinglet_eq_bipartitePointLift ht s]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    refine Submodule.smul_mem _ _ (bipartitePointLift_mem_eigenspace DesarguesPoint DesarguesLine
      (by cases s <;> simp [htC]) (by cases s <;> simp <;> ring) desarguesPointGen_eigen_singlet)

/-- Unnormalized lifted vector mode from any weight vector `v : Fin 5 → ℂ`:
`s = true` gives $E = +2t$ (`-1/2` line factor) and `s = false` gives $E = -2t$ (`+1/2` factor). -/
noncomputable def desarguesVectorMode (s : Bool) (v : Fin 5 → ℂ) :
    DesarguesPoint ⊕ DesarguesLine → ℂ :=
  Sum.elim (desarguesVectorGen v)
    (fun l ↦ (if s then (-1 / 2 : ℂ) else 1 / 2) *
      ∑ p : DesarguesPoint, if p ∈ l then desarguesVectorGen v p else 0)

lemma desarguesVectorMode_def (s : Bool) (v : Fin 5 → ℂ) :
    desarguesVectorMode s v =
      Sum.elim (desarguesVectorGen v)
        (fun l ↦ (if s then (-1 / 2 : ℂ) else 1 / 2) *
          ∑ p : DesarguesPoint, if p ∈ l then desarguesVectorGen v p else 0) := by rfl

@[simp]
lemma desarguesVectorMode_apply_inl (s : Bool) (v : Fin 5 → ℂ) (p : DesarguesPoint) :
    desarguesVectorMode s v (Sum.inl p) = desarguesVectorGen v p := by rfl

@[simp]
lemma desarguesVectorMode_apply_inr (s : Bool) (v : Fin 5 → ℂ) (l : DesarguesLine) :
    desarguesVectorMode s v (Sum.inr l) =
      (if s then (-1 / 2 : ℂ) else 1 / 2) *
        ∑ p : DesarguesPoint, if p ∈ l then desarguesVectorGen v p else 0 := by rfl

theorem desarguesVectorMode_eq_bipartitePointLift {t : ℝ} (ht : t ≠ 0) (s : Bool)
    (v : Fin 5 → ℂ) :
    desarguesVectorMode s v =
      bipartitePointLift DesarguesPoint DesarguesLine (t : ℂ)
        (if s then 2 * (t : ℂ) else -2 * (t : ℂ)) (desarguesVectorGen v) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  ext u
  cases u with
  | inl p => simp
  | inr l =>
    simp only [desarguesVectorMode_apply_inr, bipartitePointLift_apply_inr]
    congr 1
    cases s <;> simp <;> field_simp [htC]

/-- Every traceless weight vector `v` lifts via `desarguesVectorMode` to an exact `±2t`
eigenstate of `tightBindingOp`. -/
theorem desarguesVectorMode_mem_eigenspace (t : ℝ) (s : Bool) {v : Fin 5 → ℂ}
    (htrace : ∑ k : Fin 5, v k = 0) :
    desarguesVectorMode s v ∈ Module.End.eigenspace
      (tightBindingOp DesarguesPoint DesarguesLine (t : ℂ))
      (if s then 2 * (t : ℂ) else -2 * (t : ℂ)) := by
  by_cases ht : t = 0
  · subst ht; rw [Module.End.mem_eigenspace_iff]; ext u; cases u <;> simp
  · rw [desarguesVectorMode_eq_bipartitePointLift ht s v]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    exact bipartitePointLift_mem_eigenspace DesarguesPoint DesarguesLine
      (by cases s <;> simp [htC]) (by cases s <;> simp <;> ring) (desarguesVectorGen_eigen htrace)

/-- Normalized vector-multiplet basis states $|\Psi_{\pm 2t}^{(n)}\rangle$ ($n = 2, 3, 4, 5$),
with normalization factor $\mathcal{N}_v = \sqrt{12}$. -/
noncomputable def desarguesVectorState (s : Bool) (i : Fin 4) :
    DesarguesPoint ⊕ DesarguesLine → ℂ :=
  ((1 / Real.sqrt 12 : ℝ) : ℂ) • desarguesVectorMode s (desarguesVecWeight i)

lemma desarguesVectorState_def (s : Bool) (i : Fin 4) :
    desarguesVectorState s i =
      ((1 / Real.sqrt 12 : ℝ) : ℂ) • desarguesVectorMode s (desarguesVecWeight i) := by rfl

private lemma desarguesVecWeightInt_sqNorm (i : Fin 4) :
    (∑ r : Fin 10, (∑ k ∈ (desarguesPointEquivFin10 r).val, desarguesVecWeightInt i k) ^ 2) +
    (∑ j : Fin 10, (∑ k ∈ (desarguesLineEquivFin10 j).val, desarguesVecWeightInt i k) ^ 2) =
      12 := by
  revert i
  decide

/-- Each normalized vector-multiplet basis state has unit Euclidean norm. -/
theorem sqNorm_desarguesVectorState (s : Bool) (i : Fin 4) :
    sqNorm (desarguesVectorState s i) = 1 := by
  rw [desarguesVectorState_def]
  refine sqNorm_invSqrt_scale (by norm_num : (0 : ℝ) < 12) ?_
  rw [sqNorm_def, Fintype.sum_sum_type, ← Equiv.sum_comp desarguesPointEquivFin10,
    ← Equiv.sum_comp desarguesLineEquivFin10]
  have hP : (∑ r : Fin 10,
      ‖desarguesVectorMode s (desarguesVecWeight i) (Sum.inl (desarguesPointEquivFin10 r))‖ ^ 2) =
      ((∑ r : Fin 10,
        (∑ k ∈ (desarguesPointEquivFin10 r).val, desarguesVecWeightInt i k) ^ 2 : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Int.cast_pow]
    simp only [desarguesVectorMode_apply_inl, desarguesVectorGen_apply, desarguesVecWeight_apply,
      ← Int.cast_sum, Complex.norm_intCast, sq_abs]
  have hL : (∑ j : Fin 10,
      ‖desarguesVectorMode s (desarguesVecWeight i) (Sum.inr (desarguesLineEquivFin10 j))‖ ^ 2) =
      ((∑ j : Fin 10,
        (∑ k ∈ (desarguesLineEquivFin10 j).val, desarguesVecWeightInt i k) ^ 2 : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Int.cast_pow, desarguesVectorMode_apply_inr, sum_desarguesVectorGen_on_line]
    have hfac : (if s then (-1 / 2 : ℂ) else 1 / 2) *
        (2 * ∑ k ∈ (desarguesLineEquivFin10 j).val, desarguesVecWeight i k) =
        (if s then (-1 : ℂ) else 1) *
          ((∑ k ∈ (desarguesLineEquivFin10 j).val, desarguesVecWeightInt i k : ℤ) : ℂ) := by
      simp only [desarguesVecWeight_apply, Int.cast_sum]
      cases s <;> simp; ring
    have hsign : ‖(if s then (-1 : ℂ) else 1)‖ = 1 := by cases s <;> simp
    rw [hfac, norm_mul, hsign, one_mul, Complex.norm_intCast, sq_abs]
  rw [hP, hL, ← Int.cast_add, desarguesVecWeightInt_sqNorm i]
  norm_num

/-- Each normalized vector-multiplet basis state is an exact `±2t` eigenstate. -/
theorem desarguesVectorState_mem_eigenspace (t : ℝ) (s : Bool) (i : Fin 4) :
    desarguesVectorState s i ∈ Module.End.eigenspace
      (tightBindingOp DesarguesPoint DesarguesLine (t : ℂ))
      (if s then 2 * (t : ℂ) else -2 * (t : ℂ)) := by
  rw [desarguesVectorState_def]
  refine Submodule.smul_mem _ _ (desarguesVectorMode_mem_eigenspace t s ?_)
  fin_cases i <;> simp [desarguesVecWeight_apply, desarguesVecWeightInt, Fin.sum_univ_five]

/-- Normalized tensor-multiplet basis states $|\Psi_{\pm 1t}^{(n)}\rangle$ ($n = 6, 7, 8, 9, 10$),
with normalization factor $\mathcal{N}_t = \sqrt{20}$. -/
noncomputable def desarguesTensorState (s : Bool) (i : Fin 5) :
    DesarguesPoint ⊕ DesarguesLine → ℂ :=
  ((1 / Real.sqrt 20 : ℝ) : ℂ) •
    Sum.elim (desarguesPointGen ⟨i.1 + 5, by omega⟩)
      (fun l ↦ (if s then (-1 : ℂ) else 1) *
        ∑ p : DesarguesPoint, if p ∈ l then desarguesPointGen ⟨i.1 + 5, by omega⟩ p else 0)

lemma desarguesTensorState_def (s : Bool) (i : Fin 5) :
    desarguesTensorState s i =
      ((1 / Real.sqrt 20 : ℝ) : ℂ) •
        Sum.elim (desarguesPointGen ⟨i.1 + 5, by omega⟩)
          (fun l ↦ (if s then (-1 : ℂ) else 1) *
            ∑ p : DesarguesPoint,
              if p ∈ l then desarguesPointGen ⟨i.1 + 5, by omega⟩ p else 0) := by rfl

theorem desarguesTensorState_eq_bipartitePointLift {t : ℝ} (ht : t ≠ 0) (s : Bool) (i : Fin 5) :
    desarguesTensorState s i =
      ((1 / Real.sqrt 20 : ℝ) : ℂ) •
        bipartitePointLift DesarguesPoint DesarguesLine (t : ℂ)
          (if s then (t : ℂ) else -(t : ℂ)) (desarguesPointGen ⟨i.1 + 5, by omega⟩) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [desarguesTensorState_def]
  congr 1
  ext u
  cases u with
  | inl p => simp
  | inr l =>
    simp only [Sum.elim_inr, bipartitePointLift_apply_inr]
    congr 1
    cases s <;> simp <;> field_simp [htC]

private lemma desarguesTensorSign_sqNorm (k : Fin 5) :
    (∑ i : Fin 10, (desarguesTensorSign k i) ^ 2) +
    (∑ j : Fin 10,
      (∑ r : Fin 10,
        if (desarguesPointEquivFin10 r).val ⊆ (desarguesLineEquivFin10 j).val then
          desarguesTensorSign k r else 0) ^ 2) = 20 := by
  revert k
  decide

/-- Each normalized tensor-multiplet basis state has unit Euclidean norm. -/
theorem sqNorm_desarguesTensorState (s : Bool) (i : Fin 5) :
    sqNorm (desarguesTensorState s i) = 1 := by
  rw [desarguesTensorState_def]
  refine sqNorm_invSqrt_scale (by norm_num : (0 : ℝ) < 20) ?_
  rw [sqNorm_def, Fintype.sum_sum_type, ← Equiv.sum_comp desarguesPointEquivFin10,
    ← Equiv.sum_comp desarguesLineEquivFin10]
  let lineSum (j : Fin 10) : ℤ := ∑ r : Fin 10,
    if (desarguesPointEquivFin10 r).val ⊆ (desarguesLineEquivFin10 j).val then
      desarguesTensorSign i r else 0
  have hP : (∑ r : Fin 10,
      ‖desarguesPointGen ⟨i.1 + 5, by omega⟩ (desarguesPointEquivFin10 r)‖ ^ 2) =
      ((∑ r : Fin 10, (desarguesTensorSign i r) ^ 2 : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by
      rw [Int.cast_pow, desarguesPointGen_tensor, Equiv.symm_apply_apply,
        Complex.norm_intCast, sq_abs]
  have hL : (∑ j : Fin 10,
      ‖(if s then (-1 : ℂ) else 1) *
        ∑ p : DesarguesPoint,
          if p ∈ desarguesLineEquivFin10 j then
            desarguesPointGen ⟨i.1 + 5, by omega⟩ p else 0‖ ^ 2) =
      ((∑ j : Fin 10, (lineSum j) ^ 2 : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsign : ‖(if s then (-1 : ℂ) else 1)‖ = 1 := by cases s <;> simp
    have hcast : (∑ r : Fin 10,
        if desarguesPointEquivFin10 r ∈ desarguesLineEquivFin10 j then
          desarguesPointGen ⟨i.1 + 5, by omega⟩ (desarguesPointEquivFin10 r) else 0) =
        (lineSum j : ℂ) := by
      simp only [lineSum, Int.cast_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by
        simp only [desarguesPointGen_tensor, Equiv.symm_apply_apply, mem_desarguesLine_iff]
        split_ifs <;> simp
    rw [Int.cast_pow, norm_mul, hsign, one_mul, ← Equiv.sum_comp desarguesPointEquivFin10,
      hcast, Complex.norm_intCast, sq_abs]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [hP, hL, ← Int.cast_add, desarguesTensorSign_sqNorm i]
  norm_num

/-- Each normalized tensor-multiplet basis state is an exact `±t` eigenstate. -/
theorem desarguesTensorState_mem_eigenspace (t : ℝ) (s : Bool) (i : Fin 5) :
    desarguesTensorState s i ∈ Module.End.eigenspace
      (tightBindingOp DesarguesPoint DesarguesLine (t : ℂ))
      (if s then (t : ℂ) else -(t : ℂ)) := by
  by_cases ht : t = 0
  · subst ht; rw [Module.End.mem_eigenspace_iff]; ext u; cases u <;> simp
  · rw [desarguesTensorState_eq_bipartitePointLift ht s i]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    refine Submodule.smul_mem _ _ (bipartitePointLift_mem_eigenspace DesarguesPoint DesarguesLine
      (by cases s <;> simp [htC]) (by cases s <;> simp)
      (desarguesPointGen_eigen_tensor i))

private def pointRestrict :
    (DesarguesPoint ⊕ DesarguesLine → ℂ) →ₗ[ℂ] (DesarguesPoint → ℂ) where
  toFun ψ p := ψ (Sum.inl p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma linearIndependent_desarguesVectorState (s : Bool) :
    LinearIndependent ℂ (desarguesVectorState s) := by
  have hcomp : pointRestrict ∘ desarguesVectorState s =
      fun i : Fin 4 ↦ ((1 / Real.sqrt 12 : ℝ) : ℂ) • desarguesPointGen ⟨i.1 + 1, by omega⟩ := by
    ext i p; simp [pointRestrict, desarguesVectorState_def, desarguesPointGen_vector]
  have hne : ((1 / Real.sqrt 12 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact LinearIndependent.of_comp pointRestrict <| by
    rw [hcomp]
    exact linearIndependent_desarguesVectorGens.units_smul (fun _ ↦ Units.mk0 _ hne)

private lemma linearIndependent_desarguesTensorState (s : Bool) :
    LinearIndependent ℂ (desarguesTensorState s) := by
  have hcomp : pointRestrict ∘ desarguesTensorState s =
      fun i : Fin 5 ↦ ((1 / Real.sqrt 20 : ℝ) : ℂ) • desarguesPointGen ⟨i.1 + 5, by omega⟩ := by
    ext i p; simp [pointRestrict, desarguesTensorState_def]
  have hne : ((1 / Real.sqrt 20 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact LinearIndependent.of_comp pointRestrict <| by
    rw [hcomp]
    exact linearIndependent_desarguesTensorGens.units_smul (fun _ ↦ Units.mk0 _ hne)

/-- Complete 20-dimensional spectral decomposition of the tight-binding Hamiltonian on the
Desargues $10_3$ Levi graph: for every nonzero real hopping amplitude `t`, the exact spectrum is
`{-3t, -2t, -t, t, 2t, 3t}` with exact eigenspace multiplicities `1, 4, 5, 5, 4, 1`, and the six
eigenspaces span the full 20-dimensional Hilbert space. -/
theorem desargues_spectrum_complete (t : ℝ) (ht : t ≠ 0) :
    let H := tightBindingOp DesarguesPoint DesarguesLine (t : ℂ)
    let spec : Set ℂ := {-3 * (t : ℂ), -2 * (t : ℂ), -(t : ℂ), (t : ℂ), 2 * (t : ℂ), 3 * (t : ℂ)}
    (Module.finrank ℂ (Module.End.eigenspace H (3 * (t : ℂ))) = 1 ∧
     Module.finrank ℂ (Module.End.eigenspace H (-3 * (t : ℂ))) = 1 ∧
     Module.finrank ℂ (Module.End.eigenspace H (2 * (t : ℂ))) = 4 ∧
     Module.finrank ℂ (Module.End.eigenspace H (-2 * (t : ℂ))) = 4 ∧
     Module.finrank ℂ (Module.End.eigenspace H (t : ℂ)) = 5 ∧
     Module.finrank ℂ (Module.End.eigenspace H (-(t : ℂ))) = 5) ∧
    (⨆ E ∈ spec, Module.End.eigenspace H E) = ⊤ ∧
    (∀ lam : ℂ, Module.End.HasEigenvalue H lam ↔ lam ∈ spec) := by
  intro H spec
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  let μ : Fin 6 → ℂ := ![3 * (t : ℂ), -3 * (t : ℂ), 2 * (t : ℂ), -2 * (t : ℂ), (t : ℂ), -(t : ℂ)]
  have hμ : Function.Injective μ := fun i j hij ↦ by
    have hcoeff : ∀ a b : Fin 6, a ≠ b →
        (![(3 : ℂ), -3, 2, -2, 1, -1] a - ![(3 : ℂ), -3, 2, -2, 1, -1] b) ≠ 0 := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
    by_contra hab
    have heq :
        (![(3 : ℂ), -3, 2, -2, 1, -1] i - ![(3 : ℂ), -3, 2, -2, 1, -1] j) * (t : ℂ) = 0 := by
      have hμ' : ∀ k : Fin 6, μ k = ![(3 : ℂ), -3, 2, -2, 1, -1] k * (t : ℂ) := by
        intro k; fin_cases k <;> simp [μ]
      rw [sub_mul, ← hμ' i, ← hμ' j, hij, sub_self]
    exact (mul_eq_zero.mp heq).elim (hcoeff i j hab) htC
  let W : Fin 6 → Submodule ℂ (DesarguesPoint ⊕ DesarguesLine → ℂ) :=
    ![Submodule.span ℂ {desarguesSinglet true},
      Submodule.span ℂ {desarguesSinglet false},
      Submodule.span ℂ (Set.range (desarguesVectorState true)),
      Submodule.span ℂ (Set.range (desarguesVectorState false)),
      Submodule.span ℂ (Set.range (desarguesTensorState true)),
      Submodule.span ℂ (Set.range (desarguesTensorState false))]
  have hW : ∀ i : Fin 6, W i ≤ Module.End.eigenspace H (μ i) := fun i ↦ by
    fin_cases i
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (by simpa [H, μ] using desarguesSinglet_mem_eigenspace t true))
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (by simpa [H, μ] using desarguesSinglet_mem_eigenspace t false))
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k ↦
        by simpa [H, μ] using desarguesVectorState_mem_eigenspace t true k)
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k ↦
        by simpa [H, μ] using desarguesVectorState_mem_eigenspace t false k)
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k ↦
        by simpa [H, μ] using desarguesTensorState_mem_eigenspace t true k)
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k ↦
        by simpa [H, μ] using desarguesTensorState_mem_eigenspace t false k)
  have hsing_ne : ∀ s : Bool, desarguesSinglet s ≠ 0 := fun s h0 ↦ by
    have h1 := sqNorm_desarguesSinglet s; rw [h0, sqNorm_def] at h1; simp at h1
  have hdim : ∀ i : Fin 6, Module.finrank ℂ (W i) = ![1, 1, 4, 4, 5, 5] i := fun i ↦ by
    fin_cases i
    · exact finrank_span_singleton (hsing_ne true)
    · exact finrank_span_singleton (hsing_ne false)
    · exact (finrank_span_eq_card (linearIndependent_desarguesVectorState true)).trans
        (Fintype.card_fin 4)
    · exact (finrank_span_eq_card (linearIndependent_desarguesVectorState false)).trans
        (Fintype.card_fin 4)
    · exact (finrank_span_eq_card (linearIndependent_desarguesTensorState true)).trans
        (Fintype.card_fin 5)
    · exact (finrank_span_eq_card (linearIndependent_desarguesTensorState false)).trans
        (Fintype.card_fin 5)
  have hcard : Fintype.card (DesarguesPoint ⊕ DesarguesLine) ≤
      ∑ i : Fin 6, Module.finrank ℂ (W i) := by
    simp_rw [hdim]
    rw [card_desarguesLeviVertices]
    decide
  rcases spectrum_complete_of_finrank_sum hμ hW hcard with ⟨heq, htop, hspec⟩
  have hfr : ∀ i : Fin 6, Module.finrank ℂ (Module.End.eigenspace H (μ i)) =
      ![1, 1, 4, 4, 5, 5] i := fun i ↦ by
    rw [← heq i]; exact hdim i
  have hne_bot : ∀ i : Fin 6, W i ≠ ⊥ := fun i hbot ↦ by
    have h0 := hdim i; rw [hbot, finrank_bot] at h0; fin_cases i <;> contradiction
  refine ⟨⟨hfr 0, hfr 1, hfr 2, hfr 3, hfr 4, hfr 5⟩, ?_, ?_⟩
  · apply le_antisymm le_top
    rw [← htop]
    exact iSup_le fun i ↦ le_iSup₂_of_le (μ i) (by fin_cases i <;> simp [μ, spec]) le_rfl
  · intro lam
    rw [hspec]
    constructor
    · rintro ⟨i, rfl, _⟩; fin_cases i <;> simp [μ, spec]
    · intro hmem
      simp only [spec, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, rfl, hne_bot 1⟩
      · exact ⟨3, rfl, hne_bot 3⟩
      · exact ⟨5, rfl, hne_bot 5⟩
      · exact ⟨4, rfl, hne_bot 4⟩
      · exact ⟨2, rfl, hne_bot 2⟩
      · exact ⟨0, rfl, hne_bot 0⟩

end EigenstatesAndSpectrum

end

end Papers.arxiv_2606_08753
