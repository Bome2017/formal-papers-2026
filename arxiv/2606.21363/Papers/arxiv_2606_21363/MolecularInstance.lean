module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Ribas, "Zombie Compositions in
   Assembly Algebras and an Upper Bound on the Size of Chemical Space", arXiv:2606.21363,
   https://arxiv.org/abs/2606.21363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2606_21363.ConstructionSystem
public import Papers.arxiv_2606_21363.ErrataWitnessesCore
public import Papers.arxiv_2606_21363.GrowthBounds
public import Papers.arxiv_2606_21363.MolecularSchema
public import Papers.arxiv_2606_21363.PolytopeAsymptotics
public import Papers.arxiv_2606_21363.ToricMatroid
public import Papers.arxiv_2606_21363.ZombiePolytope

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Molecular Graph Assembly Algebra, Exact Growth Exponent, and Zombie Bounds

Formalization of the `5`-atom, `19`-bond connected molecular graph construction system
`molecularAssemblyAlgebra` (`ν(n₁, n₂) = n₁ * n₂`, `n₀ = 2`), establishing zombie soundness,
per-fiber upper bounds `|Fib(β)| ≤ 1900 ^ s` via BFS-lex tree codes, a balanced dyadic pure
`C-C` alkane lower bound giving exact growth exponent `ρ = log 2`, zombie-free vs.
stars-and-bars comparisons, and bond-order matroid restrictions for `arXiv:2606.21363v3`, proved
under standard Lean axioms.

## Source correspondence (`zombie_compositions_arxiv.tex`)
* Corollary 7, Corollary 9, Corollary 13 (3), Subsection 7.3, and Remark 10.
-/
public section
namespace Papers.arxiv_2606_21363
open Filter Set
open scoped BigOperators Matroid Matrix Topology

/-! ### 1. Concrete 19-Bond Endpoints, Molecular Graph Carrier, and Assembly Algebra -/
section MolecularCarrier
/-- First endpoint atom type (`0 = C, 1 = N, 2 = O, 3 = S, 4 = Cl`) of bond type `i : Fin 19`. -/
def bondEnd1 (i : Fin 19) : Fin 5 := ![0, 0, 1, 0, 0, 1, 1, 0, 2, 3, 0, 0, 1, 0, 0, 0, 1, 2, 3] i
theorem bondEnd1_def (i : Fin 19) :
    bondEnd1 i = ![0, 0, 1, 0, 0, 1, 1, 0, 2, 3, 0, 0, 1, 0, 0, 0, 1, 2, 3] i := by rfl
/-- Second endpoint atom type (`0 = C, 1 = N, 2 = O, 3 = S, 4 = Cl`) of bond type `i : Fin 19`. -/
def bondEnd2 (i : Fin 19) : Fin 5 := ![0, 1, 1, 2, 3, 2, 3, 0, 3, 3, 1, 4, 1, 0, 2, 3, 2, 3, 3] i
theorem bondEnd2_def (i : Fin 19) :
    bondEnd2 i = ![0, 1, 1, 2, 3, 2, 3, 0, 3, 3, 1, 4, 1, 0, 2, 3, 2, 3, 3] i := by rfl
/-- Chemical bond order (`1` single, `2` double, `3` triple) of bond type `i : Fin 19`. -/
def bondOrder (i : Fin 19) : ℕ := ![1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 3, 2, 2, 2, 2, 2] i
theorem bondOrder_def (i : Fin 19) :
    bondOrder i = ![1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 3, 2, 2, 2, 2, 2] i := by rfl
/-- Every bond type `i : Fin 19` has positive bond order (`1 ≤ bondOrder i`) at most `3`. -/
theorem bondOrder_bounds (i : Fin 19) : 1 ≤ bondOrder i ∧ bondOrder i ≤ 3 := by
  fin_cases i <;> decide
/-- Each bond order fits within the atomic valences of both its endpoint atom types. -/
theorem bondOrder_le_endpoint_valence (i : Fin 19) : bondOrder i ≤
    molecularSchema.valence (bondEnd1 i) ∧ bondOrder i ≤ molecularSchema.valence (bondEnd2 i) := by
  fin_cases i <;> decide
/-- Exact agreement between `molecularDemandRows t i` and endpoint bond-order contributions. -/
theorem molecularDemandRows_eq_bondOrder (t : Fin 5) (i : Fin 19) :
    molecularDemandRows t i = (if bondEnd1 i = t then bondOrder i else 0) +
      (if bondEnd2 i = t then bondOrder i else 0) := by fin_cases t <;> fin_cases i <;> decide
/-- Weighted bond-order degree of vertex `u : Fin n` in `G` with edge labels `bondLabel`. -/
noncomputable def graphWeightedDeg {n : ℕ} (G : SimpleGraph (Fin n))
    (bondLabel : Sym2 (Fin n) → Fin 19) (u : Fin n) : ℕ :=
  ∑ v : Fin n, @ite ℕ (G.Adj u v) (Classical.propDecidable _) (bondOrder (bondLabel s(u, v))) 0
theorem graphWeightedDeg_def {n : ℕ} (G : SimpleGraph (Fin n))
    (bondLabel : Sym2 (Fin n) → Fin 19) (u : Fin n) : graphWeightedDeg G bondLabel u = ∑ v : Fin n,
      @ite ℕ (G.Adj u v) (Classical.propDecidable _) (bondOrder (bondLabel s(u, v))) 0 := by rfl
/-- A finite connected typed valence-valid molecular tree over `molecularSchema`. -/
structure MolGraph where
  /-- Number of atoms in the molecular graph (`2 ≤ n`). -/
  n : ℕ
  /-- Every molecular graph in the system has at least `2` atoms. -/
  two_le_n : 2 ≤ n
  /-- Underlying finite simple tree on `Fin n` (`SimpleGraph.IsTree` extends `Connected`). -/
  G : SimpleGraph (Fin n)
  /-- Tree property of the underlying graph `G`. -/
  isTree : G.IsTree
  /-- Atom type (`Fin 5`) at each vertex. -/
  atomType : Fin n → Fin 5
  /-- Chemical bond type (`Fin 19`) on unordered vertex pairs. -/
  bondLabel : Sym2 (Fin n) → Fin 19
  /-- Endpoint atom types match `bondEnd1` and `bondEnd2` of `bondLabel` on every edge. -/
  edge_typed : ∀ ⦃u v : Fin n⦄, G.Adj u v →
    (atomType u = bondEnd1 (bondLabel s(u, v)) ∧ atomType v = bondEnd2 (bondLabel s(u, v))) ∨
      (atomType u = bondEnd2 (bondLabel s(u, v)) ∧ atomType v = bondEnd1 (bondLabel s(u, v)))
  /-- Total incident bond order at each vertex is bounded by atomic valence. -/
  valence_le : ∀ u : Fin n, graphWeightedDeg G bondLabel u ≤ molecularSchema.valence (atomType u)
/-- Weighted bond-order degree of vertex `u` in `M : MolGraph`. -/
noncomputable def molWeightedDeg (M : MolGraph) (u : Fin M.n) : ℕ :=
  graphWeightedDeg M.G M.bondLabel u
@[simp] theorem molWeightedDeg_apply (M : MolGraph) (u : Fin M.n) :
    molWeightedDeg M u = graphWeightedDeg M.G M.bondLabel u := by rfl
/-- Typed bond-preserving graph isomorphism between two molecular graphs `M₁` and `M₂`. -/
def MolGraphIso (M₁ M₂ : MolGraph) : Prop := ∃ e : M₁.G ≃g M₂.G,
  (∀ u : Fin M₁.n, M₂.atomType (e u) = M₁.atomType u) ∧
    ∀ u v : Fin M₁.n, M₁.G.Adj u v → M₂.bondLabel s(e u, e v) = M₁.bondLabel s(u, v)
theorem molGraphIso_def (M₁ M₂ : MolGraph) : MolGraphIso M₁ M₂ ↔ ∃ e : M₁.G ≃g M₂.G,
    (∀ u : Fin M₁.n, M₂.atomType (e u) = M₁.atomType u) ∧
    ∀ u v : Fin M₁.n, M₁.G.Adj u v → M₂.bondLabel s(e u, e v) = M₁.bondLabel s(u, v) := by rfl
/-- Equivalence setoid of typed bond-preserving molecular graph isomorphisms. -/
def molGraphSetoid : Setoid MolGraph where
  r := MolGraphIso; iseqv := ⟨fun _ ↦ ⟨SimpleGraph.Iso.refl, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
    fun ⟨e, ha, hb⟩ ↦ ⟨e.symm, fun u ↦ by simpa using (ha (e.symm u)).symm,
      fun u v h ↦ by simpa using (hb (e.symm u) (e.symm v) (e.symm.map_adj_iff.mpr h)).symm⟩,
    fun ⟨e₁, ha₁, hb₁⟩ ⟨e₂, ha₂, hb₂⟩ ↦ ⟨e₂.comp e₁, fun u ↦ (ha₂ (e₁ u)).trans (ha₁ u),
      fun u v h ↦ (hb₂ (e₁ u) (e₁ v) (e₁.map_adj_iff.mpr h)).trans (hb₁ u v h)⟩⟩
/-- Unlabelled molecular graph isomorphism class `MolGraph ⧸ molGraphSetoid`. -/
def MolGraphClass : Type := Quotient molGraphSetoid
theorem molGraphClass_def : MolGraphClass = Quotient molGraphSetoid := by rfl
/-- Canonical quotient projection sending `M : MolGraph` to its isomorphism class. -/
def mkMolGraphClass (M : MolGraph) : MolGraphClass := Quotient.mk molGraphSetoid M
theorem mkMolGraphClass_eq_iff {M₁ M₂ : MolGraph} :
    mkMolGraphClass M₁ = mkMolGraphClass M₂ ↔ MolGraphIso M₁ M₂ := Quotient.eq
private lemma graphWeightedDeg_iso {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)}
    {G₂ : SimpleGraph (Fin n₂)} {b₁ : Sym2 (Fin n₁) → Fin 19} {b₂ : Sym2 (Fin n₂) → Fin 19}
    (e : G₁ ≃g G₂) (hb : ∀ u v, G₁.Adj u v → b₂ s(e u, e v) = b₁ s(u, v)) (u : Fin n₁) :
    graphWeightedDeg G₂ b₂ (e u) = graphWeightedDeg G₁ b₁ u := by classical
  rw [graphWeightedDeg_def, graphWeightedDeg_def, ← Equiv.sum_comp e.toEquiv]
  exact Finset.sum_congr rfl fun v _ ↦ by by_cases h : G₁.Adj u v <;> simp [e.map_adj_iff, h, hb]
/-- Vertex-identification compatibility of `M₁` at `u` and `M₂` at `v`. -/
def IsCompatibleGlue (M₁ M₂ : MolGraph) (u : Fin M₁.n) (v : Fin M₂.n) : Prop :=
  M₁.atomType u = M₂.atomType v ∧
    molWeightedDeg M₁ u + molWeightedDeg M₂ v ≤ molecularSchema.valence (M₁.atomType u)
theorem isCompatibleGlue_def (M₁ M₂ : MolGraph) (u : Fin M₁.n) (v : Fin M₂.n) :
    IsCompatibleGlue M₁ M₂ u v ↔ M₁.atomType u = M₂.atomType v ∧
      molWeightedDeg M₁ u + molWeightedDeg M₂ v ≤ molecularSchema.valence (M₁.atomType u) := by rfl
private def glueInl {n₁ n₂ : ℕ} (_ : 2 ≤ n₂) (a : Fin n₁) : Fin (n₁ + n₂ - 1) := ⟨a.1, by omega⟩
private def glueInr {n₁ n₂ : ℕ} (_ : 2 ≤ n₂) (u₀ : Fin n₁) (v₀ b : Fin n₂) :
    Fin (n₁ + n₂ - 1) := if b = v₀ then ⟨u₀.1, by omega⟩ else
  ⟨n₁ + (if b.1 < v₀.1 then b.1 else b.1 - 1), by have := b.2; have := v₀.2; split_ifs <;> omega⟩
private def glueInvInr {n₁ n₂ : ℕ} (v₀ : Fin n₂) (z : Fin (n₁ + n₂ - 1)) : Fin n₂ := ⟨if z.1 < n₁
  then v₀.1 else if z.1 - n₁ < v₀.1 then z.1 - n₁ else z.1 - n₁ + 1,
  by have := v₀.2; have := z.2; split_ifs <;> omega⟩
private lemma glueInl_inj {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) :
    Function.Injective (glueInl (n₁ := n₁) hn₂) := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
private lemma glueInr_v0 {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (u₀ : Fin n₁) (v₀ : Fin n₂) :
    glueInr hn₂ u₀ v₀ v₀ = glueInl hn₂ u₀ := by simp [glueInr, glueInl]
private lemma glueInr_val_of_ne {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (u₀ : Fin n₁) {v₀ b : Fin n₂}
    (hb : b ≠ v₀) : (glueInr hn₂ u₀ v₀ b).1 = n₁ + if b.1 < v₀.1 then b.1 else b.1 - 1 := by
  simp [glueInr, hb]
private lemma glueInvInr_inr {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (u₀ : Fin n₁) (v₀ b : Fin n₂) :
    glueInvInr v₀ (glueInr hn₂ u₀ v₀ b) = b := by
  by_cases hb : b = v₀; · subst hb; rw [glueInr_v0]; exact Fin.ext (ite_eq_left u₀.2)
  apply Fin.ext; dsimp [glueInvInr]; rw [glueInr_val_of_ne hn₂ u₀ hb, ite_eq_right (by omega)]
  have := mt Fin.ext hb; split_ifs <;> omega
private lemma glueInr_inj {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (u₀ : Fin n₁) (v₀ : Fin n₂) :
    Function.Injective (glueInr hn₂ u₀ v₀) :=
  fun _ _ h ↦ by simpa [glueInvInr_inr] using congrArg (glueInvInr v₀) h
private lemma glueInl_eq_inr_iff {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (u₀ : Fin n₁) (v₀ : Fin n₂)
    (a : Fin n₁) (b : Fin n₂) : glueInl hn₂ a = glueInr hn₂ u₀ v₀ b ↔ a = u₀ ∧ b = v₀ := by
  by_cases hb : b = v₀; · subst hb; simp [glueInr_v0, (glueInl_inj hn₂).eq_iff]
  refine ⟨fun h ↦ False.elim ?_, fun ⟨_, h⟩ ↦ absurd h hb⟩
  have := congrArg Fin.val h; change a.1 = _ at this
  rw [glueInr_val_of_ne hn₂ u₀ hb] at this; omega
private def glueEquiv {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (v₀ : Fin n₂) :
    Fin n₁ ⊕ {b : Fin n₂ // b ≠ v₀} ≃ Fin (n₁ + n₂ - 1) where
  toFun | .inl a => glueInl hn₂ a | .inr ⟨b, _⟩ => ⟨n₁ + (if b.1 < v₀.1 then b.1 else b.1 - 1),
    by have := b.2; have := v₀.2; split_ifs <;> omega⟩
  invFun z := if hz : z.1 < n₁ then .inl ⟨z.1, hz⟩ else .inr ⟨glueInvInr v₀ z, fun h ↦ by
    have := congrArg Fin.val h; dsimp [glueInvInr] at this; split_ifs at this <;> omega⟩
  left_inv
    | .inl a => by simp [glueInl, a.2]
    | .inr ⟨b, hb⟩ => by
      have : b.1 ≠ v₀.1 := mt Fin.ext hb
      have hge : ¬(n₁ + (if b.1 < v₀.1 then b.1 else b.1 - 1) < n₁) := by split_ifs <;> omega
      refine (dite_eq_right_of_eq_false (eq_false hge)).trans (congrArg Sum.inr (Subtype.ext ?_))
      apply Fin.ext; dsimp only [glueInvInr]; rw [ite_eq_right hge]; split_ifs <;> omega
  right_inv z := by by_cases hz : z.1 < n₁ <;> [simp [hz, glueInl];
    (simp only [hz, ↓reduceDIte]; exact Fin.ext (by dsimp only [glueInvInr]; split_ifs <;> omega))]
private lemma glueEquiv_inr {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (u₀ : Fin n₁) (v₀ : Fin n₂)
    (b : {b : Fin n₂ // b ≠ v₀}) : glueEquiv hn₂ v₀ (.inr b) = glueInr hn₂ u₀ v₀ b.1 := by
  change Fin.mk _ _ = glueInr hn₂ u₀ v₀ b.1; rw [glueInr, ite_eq_right b.2]
private lemma glue_surj {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (u₀ : Fin n₁) (v₀ : Fin n₂)
    (z : Fin (n₁ + n₂ - 1)) : (∃ a : Fin n₁, glueInl hn₂ a = z) ∨
      (∃ b : Fin n₂, b ≠ v₀ ∧ glueInr hn₂ u₀ v₀ b = z) :=
  (glueEquiv hn₂ v₀).surjective z |>.elim fun x hx ↦ hx ▸ match x with
    | .inl a => Or.inl ⟨a, rfl⟩
    | .inr ⟨b, hb⟩ => Or.inr ⟨b, hb, (glueEquiv_inr hn₂ u₀ v₀ ⟨b, hb⟩).symm⟩
private def glueSimpleGraph {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (G₁ : SimpleGraph (Fin n₁))
    (G₂ : SimpleGraph (Fin n₂)) (u₀ : Fin n₁) (v₀ : Fin n₂) : SimpleGraph (Fin (n₁ + n₂ - 1)) where
  Adj z₁ z₂ := (∃ a₁ a₂ : Fin n₁, glueInl hn₂ a₁ = z₁ ∧ glueInl hn₂ a₂ = z₂ ∧ G₁.Adj a₁ a₂) ∨
    (∃ b₁ b₂ : Fin n₂, glueInr hn₂ u₀ v₀ b₁ = z₁ ∧ glueInr hn₂ u₀ v₀ b₂ = z₂ ∧ G₂.Adj b₁ b₂)
  symm := ⟨by rintro _ _ (⟨_, _, h₁, h₂, h⟩ | ⟨_, _, h₁, h₂, h⟩)
              exacts [Or.inl ⟨_, _, h₂, h₁, h.symm⟩, Or.inr ⟨_, _, h₂, h₁, h.symm⟩]⟩
  loopless := ⟨by rintro _ (⟨_, _, h₁, h₂, h⟩ | ⟨_, _, h₁, h₂, h⟩)
                  exacts [h.ne (glueInl_inj hn₂ (h₁.trans h₂.symm)),
                    h.ne (glueInr_inj hn₂ u₀ v₀ (h₁.trans h₂.symm))]⟩
private lemma glueSimpleGraph_edgeSet_eq {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (G₁ : SimpleGraph (Fin n₁))
    (G₂ : SimpleGraph (Fin n₂)) (u₀ : Fin n₁) (v₀ : Fin n₂) :
    (glueSimpleGraph hn₂ G₁ G₂ u₀ v₀).edgeSet = Sym2.map (glueInl hn₂) '' G₁.edgeSet ∪
        Sym2.map (glueInr hn₂ u₀ v₀) '' G₂.edgeSet ∧ Disjoint
      (Sym2.map (glueInl hn₂) '' G₁.edgeSet) (Sym2.map (glueInr hn₂ u₀ v₀) '' G₂.edgeSet) := by
  refine ⟨Set.ext fun e ↦ ?_, Set.disjoint_left.mpr ?_⟩
  · induction e using Sym2.ind; simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_image]
    refine ⟨by rintro (⟨a₁, a₂, rfl, rfl, h⟩ | ⟨b₁, b₂, rfl, rfl, h⟩)
               exacts [Or.inl ⟨s(a₁, a₂), h, rfl⟩, Or.inr ⟨s(b₁, b₂), h, rfl⟩], ?_⟩
    rintro (⟨e₁, he₁, hm⟩ | ⟨e₂, he₂, hm⟩) <;> [induction e₁ using Sym2.ind;
      induction e₂ using Sym2.ind] <;> rcases Sym2.eq_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨_, _, rfl, rfl, he₁⟩, Or.inl ⟨_, _, rfl, rfl, he₁.symm⟩,
      Or.inr ⟨_, _, rfl, rfl, he₂⟩, Or.inr ⟨_, _, rfl, rfl, he₂.symm⟩]
  · rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, _, heq⟩; induction e₁ using Sym2.ind; induction e₂ using Sym2.ind
    have h₁₂ {a : Fin n₁} {b : Fin n₂} (h : glueInr hn₂ u₀ v₀ b = glueInl hn₂ a) : a = u₀ :=
      ((glueInl_eq_inr_iff hn₂ u₀ v₀ a b).mp h.symm).1
    exact (Sym2.eq_iff.mp heq).elim (fun ⟨h₁, h₂⟩ ↦ he₁.ne ((h₁₂ h₁).trans (h₁₂ h₂).symm))
      fun ⟨h₁, h₂⟩ ↦ he₁.symm.ne ((h₁₂ h₁).trans (h₁₂ h₂).symm)
private def glueBondLabel {n₁ n₂ : ℕ} (b₁ : Sym2 (Fin n₁) → Fin 19)
    (b₂ : Sym2 (Fin n₂) → Fin 19) (v₀ : Fin n₂) : Sym2 (Fin (n₁ + n₂ - 1)) → Fin 19 :=
  Sym2.lift ⟨fun z₁ z₂ ↦ if hz : z₁.1 < n₁ ∧ z₂.1 < n₁ then b₁ s(⟨z₁.1, hz.1⟩, ⟨z₂.1, hz.2⟩) else
      b₂ s(glueInvInr v₀ z₁, glueInvInr v₀ z₂),
    fun z₁ z₂ ↦ by by_cases h1 : z₁.1 < n₁ ∧ z₂.1 < n₁ <;> [simp [h1, Sym2.eq_swap];
      simp [h1, show ¬(z₂.1 < n₁ ∧ z₁.1 < n₁) from fun h ↦ h1 ⟨h.2, h.1⟩, Sym2.eq_swap]]⟩
private lemma glueBondLabel_inl {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (b₁ : Sym2 (Fin n₁) → Fin 19)
    (b₂ : Sym2 (Fin n₂) → Fin 19) (v₀ : Fin n₂) (a₁ a₂ : Fin n₁) :
    glueBondLabel b₁ b₂ v₀ s(glueInl hn₂ a₁, glueInl hn₂ a₂) = b₁ s(a₁, a₂) :=
  dite_eq_left_of_eq_true (eq_true ⟨a₁.2, a₂.2⟩)
private lemma glueBondLabel_inr_ne {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) (b₁ : Sym2 (Fin n₁) → Fin 19)
    (b₂ : Sym2 (Fin n₂) → Fin 19) (u₀ : Fin n₁) (v₀ c₁ c₂ : Fin n₂) (hne : c₁ ≠ c₂) :
    glueBondLabel b₁ b₂ v₀ s(glueInr hn₂ u₀ v₀ c₁, glueInr hn₂ u₀ v₀ c₂) = b₂ s(c₁, c₂) := by
  have hnot : ¬((glueInr hn₂ u₀ v₀ c₁).1 < n₁ ∧ (glueInr hn₂ u₀ v₀ c₂).1 < n₁) := fun ⟨h₁, h₂⟩ ↦
    hne ((by_contra fun hc ↦ by rw [glueInr_val_of_ne hn₂ u₀ hc] at h₁; omega : c₁ = v₀).trans
      (by_contra fun hc ↦ by rw [glueInr_val_of_ne hn₂ u₀ hc] at h₂; omega : c₂ = v₀).symm)
  exact (dite_eq_right_of_eq_false (eq_false hnot)).trans (by rw [glueInvInr_inr, glueInvInr_inr])
private def glueAtomType (M₁ M₂ : MolGraph) (v₀ : Fin M₂.n) (z : Fin (M₁.n + M₂.n - 1)) : Fin 5 :=
  if hz : z.1 < M₁.n then M₁.atomType ⟨z.1, hz⟩ else M₂.atomType (glueInvInr v₀ z)
private lemma glueAtomType_inl (M₁ M₂ : MolGraph) (v₀ : Fin M₂.n) (a : Fin M₁.n) :
    glueAtomType M₁ M₂ v₀ (glueInl M₂.two_le_n a) = M₁.atomType a :=
  dite_eq_left_of_eq_true (eq_true a.2)
private lemma glueAtomType_inr (M₁ M₂ : MolGraph) {u₀ : Fin M₁.n} {v₀ : Fin M₂.n}
    (htype : M₁.atomType u₀ = M₂.atomType v₀) (b : Fin M₂.n) :
    glueAtomType M₁ M₂ v₀ (glueInr M₂.two_le_n u₀ v₀ b) = M₂.atomType b := by
  by_cases hb : b = v₀; · subst hb; rw [glueInr_v0, glueAtomType_inl, htype]
  exact (dite_eq_right_of_eq_false (eq_false (by rw [glueInr_val_of_ne M₂.two_le_n u₀ hb]; omega))
    : glueAtomType M₁ M₂ v₀ _ = _).trans (by rw [glueInvInr_inr])
private lemma graphWeightedDeg_ite_congr {α : Type*} [Fintype α] {p q : α → Prop}
    [∀ x, Decidable (p x)] [∀ x, Decidable (q x)] {a b : α → ℕ} (hpq : ∀ x, p x ↔ q x)
    (hab : ∀ x, p x → a x = b x) :
    (∑ x : α, if p x then a x else 0) = ∑ x : α, if q x then b x else 0 :=
  Finset.sum_congr rfl fun x _ ↦ by
    by_cases hp : p x <;> [simp [hp, (hpq x).mp hp, hab x hp]; simp [hp, mt (hpq x).mpr hp]]

/-- Explicit vertex-identification gluing of `M₁` at `u₀` and `M₂` at `v₀` on
`Fin (M₁.n + M₂.n - 1)`. -/
def glueMolGraph (M₁ M₂ : MolGraph) (u₀ : Fin M₁.n) (v₀ : Fin M₂.n)
    (hglue : IsCompatibleGlue M₁ M₂ u₀ v₀) : MolGraph where
  n := M₁.n + M₂.n - 1; two_le_n := by have := M₁.two_le_n; have := M₂.two_le_n; omega
  G := glueSimpleGraph M₂.two_le_n M₁.G M₂.G u₀ v₀
  isTree := by
    obtain ⟨hset, hdisj⟩ := glueSimpleGraph_edgeSet_eq M₂.two_le_n M₁.G M₂.G u₀ v₀
    have hc₁ := M₁.isTree.ncard_edgeSet_add_one; have hc₂ := M₂.isTree.ncard_edgeSet_add_one
    have := M₁.two_le_n; have := M₂.two_le_n; rw [Nat.card_fin] at hc₁ hc₂
    rw [SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.connected_iff_exists_forall_reachable
      ]; refine ⟨⟨glueInl M₂.two_le_n u₀, fun z ↦ (glue_surj M₂.two_le_n u₀ v₀ z).elim
      (fun ⟨a, ha⟩ ↦ ha ▸ (M₁.isTree.connected u₀ a).map ⟨glueInl _, (Or.inl ⟨_, _, rfl, rfl, ·⟩)⟩)
      fun ⟨b, _, hb⟩ ↦ hb ▸ glueInr_v0 M₂.two_le_n u₀ v₀ ▸ (M₂.isTree.connected v₀ b).map
        ⟨glueInr _ u₀ v₀, (Or.inr ⟨_, _, rfl, rfl, ·⟩)⟩⟩, by
      rw [Nat.card_coe_set_eq, Nat.card_fin, hset, Set.ncard_union_eq hdisj (Set.toFinite _)
          (Set.toFinite _), Set.ncard_image_of_injective _ (Sym2.map.injective (glueInl_inj _)),
        Set.ncard_image_of_injective _ (Sym2.map.injective (glueInr_inj _ u₀ v₀))]; omega⟩
  atomType := glueAtomType M₁ M₂ v₀; bondLabel := glueBondLabel M₁.bondLabel M₂.bondLabel v₀
  edge_typed := by
    rintro z₁ z₂ (⟨a₁, a₂, rfl, rfl, hadj⟩ | ⟨b₁, b₂, rfl, rfl, hadj⟩)
    · rw [glueAtomType_inl, glueAtomType_inl, glueBondLabel_inl]; exact M₁.edge_typed hadj
    · rw [glueAtomType_inr M₁ M₂ hglue.1, glueAtomType_inr M₁ M₂ hglue.1,
        glueBondLabel_inr_ne _ _ _ _ _ _ _ hadj.ne]; exact M₂.edge_typed hadj
  valence_le z := by classical
    let inl := glueInl (n₁ := M₁.n) M₂.two_le_n; let inr := glueInr M₂.two_le_n u₀ v₀
    let G := glueSimpleGraph M₂.two_le_n M₁.G M₂.G u₀ v₀
    let bl := glueBondLabel M₁.bondLabel M₂.bondLabel v₀
    let g x y := if G.Adj x y then bondOrder (bl s(x, y)) else 0
    have hadj_inl a₁ a₂ : G.Adj (inl a₁) (inl a₂) ↔ M₁.G.Adj a₁ a₂ := ⟨fun
      | .inl ⟨_, _, h₁, h₂, h⟩ => by rwa [glueInl_inj _ h₁, glueInl_inj _ h₂] at h
      | .inr ⟨_, _, h₁, h₂, h⟩ => absurd (((glueInl_eq_inr_iff _ u₀ v₀ _ _).mp h₁.symm).2.trans
          ((glueInl_eq_inr_iff _ u₀ v₀ _ _).mp h₂.symm).2.symm) h.ne,
      fun h ↦ Or.inl ⟨a₁, a₂, rfl, rfl, h⟩⟩
    have hadj_inr b₁ b₂ : G.Adj (inr b₁) (inr b₂) ↔ M₂.G.Adj b₁ b₂ := ⟨fun
      | .inl ⟨_, _, h₁, h₂, h⟩ => absurd (((glueInl_eq_inr_iff _ u₀ v₀ _ _).mp h₁).1.trans
          ((glueInl_eq_inr_iff _ u₀ v₀ _ _).mp h₂).1.symm) h.ne
      | .inr ⟨_, _, h₁, h₂, h⟩ => by rwa [glueInr_inj _ u₀ v₀ h₁, glueInr_inj _ u₀ v₀ h₂] at h,
      fun h ↦ Or.inr ⟨b₁, b₂, rfl, rfl, h⟩⟩
    have hadj_cross {b : Fin M₂.n} (hb : b ≠ v₀) (a : Fin M₁.n) :
        G.Adj (inl a) (inr b) ↔ a = u₀ ∧ M₂.G.Adj v₀ b :=
      ⟨fun | .inl ⟨_, _, _, hc₂, _⟩ => absurd ((glueInl_eq_inr_iff _ u₀ v₀ _ b).mp hc₂).2 hb
           | .inr ⟨_, _, hd₁, hd₂, h⟩ => by
               obtain ⟨h1, h2⟩ := (glueInl_eq_inr_iff _ u₀ v₀ a _).mp hd₁.symm
               exact ⟨h1, h2 ▸ (glueInr_inj _ u₀ v₀ hd₂) ▸ h⟩,
       fun ⟨h, ha⟩ ↦ h ▸ show G.Adj (inl u₀) (inr b) from by
         rw [show inl u₀ = inr v₀ from (glueInr_v0 _ u₀ v₀).symm]
         exact Or.inr ⟨v₀, b, rfl, rfl, ha⟩⟩
    have hsplit x : graphWeightedDeg G bl x = (∑ a : Fin M₁.n, g x (inl a)) +
        ∑ b : {b : Fin M₂.n // b ≠ v₀}, g x (inr b.1) := by
      rw [graphWeightedDeg_def, ← Equiv.sum_comp (glueEquiv M₂.two_le_n v₀), Fintype.sum_sum_type]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun b _ ↦ by dsimp [g]; rw [glueEquiv_inr])
    have hsum_ne (f : Fin M₂.n → ℕ) :
        (∑ b' : {b : Fin M₂.n // b ≠ v₀}, f b'.1) + f v₀ = ∑ b : Fin M₂.n, f b := by
      rw [← Finset.sum_subtype (Finset.univ.filter (· ≠ v₀)) (by simp), Finset.filter_ne',
        add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
    have h_inr (c : Fin M₂.n) : (∑ b' : {b : Fin M₂.n // b ≠ v₀}, g (inr c) (inr b'.1)) =
        ∑ b' : {b : Fin M₂.n // b ≠ v₀}, if M₂.G.Adj c b'.1 then
          bondOrder (M₂.bondLabel s(c, b'.1)) else 0 := graphWeightedDeg_ite_congr
      (hadj_inr c ·.1) fun _ h ↦ congrArg bondOrder (glueBondLabel_inr_ne _ _ _ _ _ _ _
        ((hadj_inr _ _).mp h).ne)
    rcases glue_surj M₂.two_le_n u₀ v₀ z with ⟨a, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [glueAtomType_inl]; change graphWeightedDeg G bl _ ≤ _; rw [hsplit,
        graphWeightedDeg_ite_congr (hadj_inl a) fun _ _ ↦
          congrArg bondOrder (glueBondLabel_inl _ _ _ _ _ _)]
      by_cases ha : a = u₀
      · subst a
        have hinl0 : (∑ b' : {b : Fin M₂.n // b ≠ v₀}, g (glueInl M₂.two_le_n u₀) (inr b'.1)) =
            ∑ b' : {b : Fin M₂.n // b ≠ v₀}, g (inr v₀) (inr b'.1) := by
          rw [show glueInl M₂.two_le_n u₀ = inr v₀ from (glueInr_v0 _ u₀ v₀).symm]
        rw [hinl0, h_inr v₀]
        have h2 := hsum_ne fun b' ↦ if M₂.G.Adj v₀ b' then bondOrder (M₂.bondLabel s(v₀, b')) else 0
        rw [ite_eq_right (M₂.G.loopless.irrefl v₀), add_zero] at h2; rw [h2]; exact hglue.2
      · rw [Finset.sum_eq_zero fun b' _ ↦ ite_eq_right fun h ↦ ha ((hadj_cross b'.2 a).mp h).1,
          add_zero]; exact M₁.valence_le a
    · rw [glueAtomType_inr M₁ M₂ hglue.1]; change graphWeightedDeg G bl _ ≤ _
      rw [hsplit, Finset.sum_eq_single u₀ (fun a' _ ha' ↦ ite_eq_right fun h ↦
          ha' ((hadj_cross hb a').mp h.symm).1) (by simp)]
      have h0 : g (glueInr M₂.two_le_n u₀ v₀ b) (glueInl M₂.two_le_n u₀) =
          if M₂.G.Adj b v₀ then bondOrder (M₂.bondLabel s(b, v₀)) else 0 := by
        change (if G.Adj (inr b) (inl u₀) then bondOrder (bl s(inr b, inl u₀)) else 0) = _
        rw [show inl u₀ = inr v₀ from (glueInr_v0 _ u₀ v₀).symm]
        by_cases hbv : G.Adj (inr b) (inr v₀)
        · simp only [hbv, ↓reduceIte, (hadj_inr _ _).mp hbv]
          exact congrArg bondOrder (glueBondLabel_inr_ne _ _ _ _ _ _ _ hb)
        · simp only [hbv, ↓reduceIte, mt (hadj_inr _ _).mpr hbv]
      change g (glueInr M₂.two_le_n u₀ v₀ b) (glueInl M₂.two_le_n u₀) + _ ≤ _
      rw [h0, h_inr b, add_comm]
      have h2 := hsum_ne fun x ↦ if M₂.G.Adj b x then bondOrder (M₂.bondLabel s(b, x)) else 0
      rw [show (∑ b' : {b : Fin M₂.n // b ≠ v₀}, if M₂.G.Adj b b'.1 then
          bondOrder (M₂.bondLabel s(b, b'.1)) else 0) + (if M₂.G.Adj b v₀ then
          bondOrder (M₂.bondLabel s(b, v₀)) else 0) = _ from h2]; exact M₂.valence_le b
@[simp] theorem glueMolGraph_n (M₁ M₂ : MolGraph) (u₀ : Fin M₁.n) (v₀ : Fin M₂.n)
    (hglue : IsCompatibleGlue M₁ M₂ u₀ v₀) :
    (glueMolGraph M₁ M₂ u₀ v₀ hglue).n = M₁.n + M₂.n - 1 := by rfl
private noncomputable def treeIsoOfAdjImp {n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)}
    {G₂ : SimpleGraph (Fin n₂)} (hT₁ : G₁.IsTree) (hT₂ : G₂.IsTree) (e : Fin n₁ ≃ Fin n₂)
    (hfwd : ∀ {x y : Fin n₁}, G₁.Adj x y → G₂.Adj (e x) (e y)) : G₁ ≃g G₂ := by
  have hsub : Sym2.map e '' G₁.edgeSet ⊆ G₂.edgeSet :=
    fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ Sym2.ind (fun _ _ h ↦ hfwd h) w hw
  have hc₁ := hT₁.ncard_edgeSet_add_one; have hc₂ := hT₂.ncard_edgeSet_add_one
  have hn : n₁ = n₂ := by simpa using Fintype.card_congr e
  rw [Nat.card_fin] at hc₁ hc₂; have heq := Set.eq_of_subset_of_ncard_le hsub (by
    rw [Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]; omega) (Set.toFinite _)
  refine ⟨e, fun {x y} ↦ ⟨fun h₂ ↦ ?_, fun h₁ ↦ hfwd h₁⟩⟩
  obtain ⟨w, hw, hw_eq⟩ : s(e x, e y) ∈ Sym2.map e '' G₁.edgeSet := heq.symm ▸ h₂
  change Sym2.map e w = Sym2.map e s(x, y) at hw_eq
  rwa [Sym2.map.injective e.injective hw_eq] at hw
private lemma glueMolGraph_iso {M₁ M₁' M₂ M₂' : MolGraph} (e₁ : M₁.G ≃g M₁'.G)
    (ha₁ : ∀ u, M₁'.atomType (e₁ u) = M₁.atomType u)
    (hb₁ : ∀ u v, M₁.G.Adj u v → M₁'.bondLabel s(e₁ u, e₁ v) = M₁.bondLabel s(u, v))
    (e₂ : M₂.G ≃g M₂'.G) (ha₂ : ∀ v, M₂'.atomType (e₂ v) = M₂.atomType v)
    (hb₂ : ∀ u v, M₂.G.Adj u v → M₂'.bondLabel s(e₂ u, e₂ v) = M₂.bondLabel s(u, v))
    (u₀ : Fin M₁.n) (v₀ : Fin M₂.n) (hg : IsCompatibleGlue M₁ M₂ u₀ v₀) :
    ∃ hg' : IsCompatibleGlue M₁' M₂' (e₁ u₀) (e₂ v₀),
      MolGraphIso (glueMolGraph M₁ M₂ u₀ v₀ hg) (glueMolGraph M₁' M₂' (e₁ u₀) (e₂ v₀) hg') := by
  have hg' : IsCompatibleGlue M₁' M₂' (e₁ u₀) (e₂ v₀) := ⟨by rw [ha₁, ha₂, hg.1], by
    rw [molWeightedDeg_apply, molWeightedDeg_apply, graphWeightedDeg_iso e₁ hb₁,
      graphWeightedDeg_iso e₂ hb₂, ha₁]; exact hg.2⟩
  let eqv : Fin (M₁.n + M₂.n - 1) ≃ Fin (M₁'.n + M₂'.n - 1) := (glueEquiv M₂.two_le_n v₀).symm.trans
    ((Equiv.sumCongr e₁.toEquiv (Equiv.subtypeEquiv e₂.toEquiv fun _ ↦
      ⟨mt (fun h ↦ e₂.injective h), mt (congrArg e₂)⟩)).trans (glueEquiv M₂'.two_le_n (e₂ v₀)))
  have hto_inl a : eqv (glueInl M₂.two_le_n a) = glueInl M₂'.two_le_n (e₁ a) := by
    have hs : (glueEquiv M₂.two_le_n v₀).symm (glueInl M₂.two_le_n a) = .inl a :=
      (glueEquiv M₂.two_le_n v₀).symm_apply_apply (.inl a)
    dsimp only [eqv, Equiv.trans_apply]; rw [hs]; rfl
  have hto_inr b :
      eqv (glueInr M₂.two_le_n u₀ v₀ b) = glueInr M₂'.two_le_n (e₁ u₀) (e₂ v₀) (e₂ b) := by
    by_cases hb : b = v₀; · subst hb; rw [glueInr_v0, hto_inl, glueInr_v0]
    have hs := (glueEquiv M₂.two_le_n v₀).symm_apply_eq.mpr
      (glueEquiv_inr M₂.two_le_n u₀ v₀ ⟨b, hb⟩).symm
    dsimp only [eqv, Equiv.trans_apply]; rw [hs]
    exact glueEquiv_inr M₂'.two_le_n (e₁ u₀) (e₂ v₀) ⟨e₂ b, mt (fun h ↦ e₂.injective h) hb⟩
  refine ⟨hg', ⟨treeIsoOfAdjImp (glueMolGraph M₁ M₂ u₀ v₀ hg).isTree
      (glueMolGraph M₁' M₂' (e₁ u₀) (e₂ v₀) hg').isTree eqv fun {z₁ z₂} hadj ↦ ?_,
    fun z ↦ ?_, fun z₁ z₂ hadj ↦ ?_⟩⟩
  · change (glueSimpleGraph _ _ _ _ _).Adj _ _ at hadj
    change (glueSimpleGraph _ _ _ _ _).Adj (eqv z₁) (eqv z₂)
    exact (hadj : _ ∨ _).elim (fun ⟨a₁, a₂, h1, h2, h⟩ ↦ h1 ▸ h2 ▸ by
      rw [hto_inl, hto_inl]; exact Or.inl ⟨_, _, rfl, rfl, e₁.map_adj_iff.mpr h⟩)
      fun ⟨b₁, b₂, h1, h2, h⟩ ↦ h1 ▸ h2 ▸ by
        rw [hto_inr, hto_inr]; exact Or.inr ⟨_, _, rfl, rfl, e₂.map_adj_iff.mpr h⟩
  · change glueAtomType _ _ _ (eqv z) = glueAtomType _ _ _ z; exact (glue_surj M₂.two_le_n u₀ v₀ z
      ).elim (fun ⟨a, ha⟩ ↦ ha ▸ by rw [hto_inl, glueAtomType_inl, glueAtomType_inl, ha₁])
      fun ⟨b, _, hb⟩ ↦ hb ▸ by
        rw [hto_inr, glueAtomType_inr M₁' M₂' hg'.1, glueAtomType_inr M₁ M₂ hg.1, ha₂]
  · change glueBondLabel _ _ _ s(eqv z₁, eqv z₂) = glueBondLabel _ _ _ s(z₁, z₂)
    exact (hadj : _ ∨ _).elim (fun ⟨a₁, a₂, h1, h2, h⟩ ↦ h1 ▸ h2 ▸ by
      rw [hto_inl, hto_inl, glueBondLabel_inl, glueBondLabel_inl, hb₁ a₁ a₂ h])
      fun ⟨b₁, b₂, h1, h2, h⟩ ↦ h1 ▸ h2 ▸ by
        rw [hto_inr, hto_inr, glueBondLabel_inr_ne _ _ _ _ _ _ _ (mt (e₂.injective ·) h.ne),
          glueBondLabel_inr_ne _ _ _ _ _ _ _ h.ne, hb₂ b₁ b₂ h]
private lemma k2_edgeSet : (⊤ : SimpleGraph (Fin 2)).edgeSet = {s(0, 1)} := by
  ext e; induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]; fin_cases u <;> fin_cases v <;> decide
/-- Two-atom building-block graph `K₂` on `Fin 2` carrying a single chemical bond `i : Fin 19`. -/
def blockMolGraph (i : Fin 19) : MolGraph where
  n := 2; two_le_n := le_rfl; G := ⊤; atomType := ![bondEnd1 i, bondEnd2 i]; bondLabel := fun _ ↦ i
  isTree := (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨SimpleGraph.connected_top, by
    rw [k2_edgeSet, Nat.card_coe_set_eq, Set.ncard_singleton, Nat.card_fin]⟩
  edge_typed := by intro u v _; fin_cases u <;> fin_cases v <;> simp_all
  valence_le u := by have hb := bondOrder_le_endpoint_valence i; rw [graphWeightedDeg_def,
    Fin.sum_univ_two]; fin_cases u <;> [simpa [SimpleGraph.top_adj] using hb.1;
    simpa [SimpleGraph.top_adj] using hb.2]
@[simp] theorem blockMolGraph_n (i : Fin 19) : (blockMolGraph i).n = 2 := by rfl
/-- Edge-label multiplicity vector of a concrete `MolGraph`. -/
noncomputable def rawMolComp (M : MolGraph) (i : Fin 19) : ℕ :=
  {e ∈ M.G.edgeSet | M.bondLabel e = i}.ncard
private lemma rawMolComp_iso {M₁ M₂ : MolGraph} (h : MolGraphIso M₁ M₂) :
    rawMolComp M₁ = rawMolComp M₂ := by
  obtain ⟨e, _, hb⟩ := h; ext i; rw [rawMolComp, rawMolComp, ← Set.ncard_image_of_injective
    {x ∈ M₁.G.edgeSet | M₁.bondLabel x = i} (Sym2.map.injective e.injective)]
  refine congrArg Set.ncard (Set.ext fun y ↦ ⟨fun ⟨x, ⟨hx, hbx⟩, hxy⟩ ↦ by
    induction x using Sym2.ind; exact hxy ▸ ⟨e.map_adj_iff.mpr hx, (hb _ _ hx).trans hbx⟩,
    fun ⟨hy, hby⟩ ↦ by induction y using Sym2.ind with | _ u' v' =>
      have hx := e.symm.map_adj_iff.mpr hy
      exact ⟨_, ⟨hx, ((by simpa using hb (e.symm u') (e.symm v') hx :
        M₂.bondLabel s(u', v') = _).symm.trans hby)⟩, by simp⟩⟩)
/-- Composition vector `molComp C : Fin 19 → ℕ` counting edges of each bond label in `C`. -/
noncomputable def molComp : MolGraphClass → (Fin 19 → ℕ) :=
  Quotient.lift rawMolComp fun _ _ h ↦ rawMolComp_iso h
@[simp] theorem molComp_mk (M : MolGraph) : molComp (mkMolGraphClass M) = rawMolComp M := by rfl
private lemma rawMolComp_block (i : Fin 19) : rawMolComp (blockMolGraph i) = Pi.single i 1 := by
  ext j; change {e ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet | i = j}.ncard = _; by_cases hji : j = i
  · subst hji; rw [show {e ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet | j = j} =
      (⊤ : SimpleGraph (Fin 2)).edgeSet by ext; simp, k2_edgeSet, Set.ncard_singleton,
      Pi.single_eq_same]
  · simp [Ne.symm hji, hji]
private lemma rawMolComp_glue (M₁ M₂ : MolGraph) (u₀ : Fin M₁.n) (v₀ : Fin M₂.n)
    (hg : IsCompatibleGlue M₁ M₂ u₀ v₀) :
    rawMolComp (glueMolGraph M₁ M₂ u₀ v₀ hg) = rawMolComp M₁ + rawMolComp M₂ := by
  ext i; obtain ⟨hset, hdisj⟩ := glueSimpleGraph_edgeSet_eq M₂.two_le_n M₁.G M₂.G u₀ v₀
  have heq : {e ∈ (glueSimpleGraph M₂.two_le_n M₁.G M₂.G u₀ v₀).edgeSet |
        glueBondLabel M₁.bondLabel M₂.bondLabel v₀ e = i} =
      Sym2.map (glueInl M₂.two_le_n) '' {e ∈ M₁.G.edgeSet | M₁.bondLabel e = i} ∪
      Sym2.map (glueInr M₂.two_le_n u₀ v₀) '' {e ∈ M₂.G.edgeSet | M₂.bondLabel e = i} := by
    ext e; refine ⟨fun ⟨he, hbl⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hset ▸ he with ⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩ <;> [induction e₁ using Sym2.ind;
        induction e₂ using Sym2.ind]
      exacts [Or.inl ⟨_, ⟨he₁, (glueBondLabel_inl _ _ _ _ _ _).symm.trans hbl⟩, rfl⟩,
        Or.inr ⟨_, ⟨he₂, (glueBondLabel_inr_ne _ _ _ _ _ _ _ he₂.ne).symm.trans hbl⟩, rfl⟩]
    · rcases h with ⟨e₁, ⟨he₁, hb₁⟩, rfl⟩ | ⟨e₂, ⟨he₂, hb₂⟩, rfl⟩ <;> [induction e₁ using Sym2.ind;
        induction e₂ using Sym2.ind]
      exacts [⟨hset ▸ Or.inl ⟨_, he₁, rfl⟩, (glueBondLabel_inl _ _ _ _ _ _).trans hb₁⟩,
        ⟨hset ▸ Or.inr ⟨_, he₂, rfl⟩, (glueBondLabel_inr_ne _ _ _ _ _ _ _ he₂.ne).trans hb₂⟩]
  change {e ∈ (glueSimpleGraph _ _ _ _ _).edgeSet | glueBondLabel _ _ _ e = i}.ncard = _
  rw [heq, Set.ncard_union_eq (hdisj.mono (Set.image_mono (Set.sep_subset _ _))
      (Set.image_mono (Set.sep_subset _ _))) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sym2.map.injective (glueInl_inj M₂.two_le_n)),
    Set.ncard_image_of_injective _ (Sym2.map.injective (glueInr_inj M₂.two_le_n u₀ v₀))]; rfl
/-- `19`-bond connected molecular graph assembly algebra (`ν(n₁, n₂) = n₁ * n₂`, `n₀ = 2`). -/
noncomputable def molecularAssemblyAlgebra : AssemblyAlgebra 19 MolGraphClass where
  blocks := ⟨fun i ↦ mkMolGraphClass (blockMolGraph i), fun i j h ↦ by
    have hc := congrFun (congrArg molComp h) i
    rw [molComp_mk, molComp_mk, rawMolComp_block, rawMolComp_block, Pi.single_eq_same] at hc
    by_contra hij; rw [Pi.single_eq_of_ne hij] at hc; exact one_ne_zero hc⟩
  join C₁ C₂ := {C | ∃ (M₁ M₂ : MolGraph) (u : Fin M₁.n) (v : Fin M₂.n)
    (hg : IsCompatibleGlue M₁ M₂ u v), mkMolGraphClass M₁ = C₁ ∧ mkMolGraphClass M₂ = C₂ ∧
      mkMolGraphClass (glueMolGraph M₁ M₂ u v hg) = C}; nu n₁ n₂ := n₁ * n₂; n0 := 2
@[simp] theorem molecularAssemblyAlgebra_blocks (i : Fin 19) :
    molecularAssemblyAlgebra.blocks i = mkMolGraphClass (blockMolGraph i) := by rfl
@[simp] theorem molecularAssemblyAlgebra_nu (n₁ n₂ : ℕ) :
    molecularAssemblyAlgebra.nu n₁ n₂ = n₁ * n₂ := by rfl
@[simp] theorem molecularAssemblyAlgebra_n0 : molecularAssemblyAlgebra.n0 = 2 := by rfl
/-- Design signature `(19, n₁ * n₂, 2)` of `molecularAssemblyAlgebra`. -/
theorem molecularAssemblyAlgebra_designSignature :
    molecularAssemblyAlgebra.designSignature = ⟨19, fun n₁ n₂ ↦ n₁ * n₂, 2⟩ := by rfl
/-- Characterization of `molecularAssemblyAlgebra.join` on representatives `M₁` and `M₂`. -/
theorem mem_molecularAssemblyAlgebra_join_iff (M₁ M₂ : MolGraph) (C : MolGraphClass) :
    C ∈ molecularAssemblyAlgebra.join (mkMolGraphClass M₁) (mkMolGraphClass M₂) ↔
      ∃ (u : Fin M₁.n) (v : Fin M₂.n) (hg : IsCompatibleGlue M₁ M₂ u v),
        C = mkMolGraphClass (glueMolGraph M₁ M₂ u v hg) := by
  refine ⟨?_, fun ⟨u, v, hg, hC⟩ ↦ hC ▸ ⟨M₁, M₂, u, v, hg, rfl, rfl, rfl⟩⟩
  rintro ⟨M₁', M₂', u', v', hg', h₁, h₂, rfl⟩; obtain ⟨e₁, ha₁, hb₁⟩ := mkMolGraphClass_eq_iff.mp h₁
  obtain ⟨e₂, ha₂, hb₂⟩ := mkMolGraphClass_eq_iff.mp h₂
  obtain ⟨hg, hiso⟩ := glueMolGraph_iso e₁ ha₁ hb₁ e₂ ha₂ hb₂ u' v' hg'
  exact ⟨e₁ u', e₂ v', hg, mkMolGraphClass_eq_iff.mpr hiso⟩
/-- Every join in `molecularAssemblyAlgebra` is finite, with cardinality at most `M₁.n * M₂.n`. -/
theorem molecularAssemblyAlgebra_join_finite_and_ncard (M₁ M₂ : MolGraph) :
    (molecularAssemblyAlgebra.join (mkMolGraphClass M₁) (mkMolGraphClass M₂)).Finite ∧
      (molecularAssemblyAlgebra.join (mkMolGraphClass M₁) (mkMolGraphClass M₂)).ncard ≤
        M₁.n * M₂.n := by classical
  let f : Fin M₁.n × Fin M₂.n → MolGraphClass := fun p ↦
    if h : IsCompatibleGlue M₁ M₂ p.1 p.2
    then mkMolGraphClass (glueMolGraph M₁ M₂ p.1 p.2 h) else mkMolGraphClass M₁
  have hsub : molecularAssemblyAlgebra.join (mkMolGraphClass M₁) (mkMolGraphClass M₂) ⊆
      Finset.univ.image f := fun C hC ↦ by
    obtain ⟨u, v, hg, rfl⟩ := (mem_molecularAssemblyAlgebra_join_iff M₁ M₂ C).mp hC
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, dite_eq_left_of_eq_true (eq_true hg)⟩
  exact ⟨(Finset.univ.image f).finite_toSet.subset hsub,
    (Set.ncard_le_ncard hsub (Finset.univ.image f).finite_toSet).trans <|
      (Set.ncard_coe_finset _).symm ▸ Finset.card_image_le.trans_eq (by simp [Fintype.card_prod])⟩
/-- Every binary join in `molecularAssemblyAlgebra` is finite. -/
theorem molecularAssemblyAlgebra_join_finite (C₁ C₂ : MolGraphClass) :
    (molecularAssemblyAlgebra.join C₁ C₂).Finite :=
  Quotient.inductionOn₂ C₁ C₂ fun M₁ M₂ ↦ (molecularAssemblyAlgebra_join_finite_and_ncard M₁ M₂).1
/-- `molComp` is a composition morphism for `molecularAssemblyAlgebra`. -/
theorem isCompositionMorphism_molComp : IsCompositionMorphism molecularAssemblyAlgebra molComp := by
  rw [isCompositionMorphism_def]; refine ⟨fun i ↦ by rw [molecularAssemblyAlgebra_blocks,
    molComp_mk, rawMolComp_block], ?_⟩; rintro _ _ _ ⟨M₁, M₂, u, v, hg, rfl, rfl, rfl⟩
  rw [molComp_mk, molComp_mk, molComp_mk, rawMolComp_glue]
private lemma rawMolComp_eq_card_edgeFinset (M : MolGraph) [Fintype M.G.edgeSet] (i : Fin 19) :
    rawMolComp M i = (M.G.edgeFinset.filter (M.bondLabel · = i)).card := by
  rw [rawMolComp, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (Set.ext fun e ↦ by simp [M.G.mem_edgeFinset])
/-- Total bond count `totalSize (molComp [M])` equals `M.n - 1` for every molecular tree `M`. -/
theorem totalSize_molComp_mk (M : MolGraph) :
    totalSize (molComp (mkMolGraphClass M)) = M.n - 1 := by classical
  have htree := M.isTree.ncard_edgeSet_add_one; rw [Nat.card_fin] at htree
  have hcard : M.G.edgeFinset.card = M.n - 1 := by
    rw [← Set.ncard_coe_finset, M.G.coe_edgeFinset]; omega
  rw [molComp_mk, totalSize_def]; simp_rw [rawMolComp_eq_card_edgeFinset]
  rw [← Finset.card_eq_sum_card_fiberwise (f := M.bondLabel) (s := M.G.edgeFinset)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), hcard]
private lemma degreeDemand_rawMolComp_eq_sum_weightedDeg (M : MolGraph) (t : Fin 5) :
    degreeDemand molecularSchema (rawMolComp M) t =
      ∑ u ∈ Finset.univ.filter (fun u : Fin M.n ↦ M.atomType u = t), molWeightedDeg M u := by
  classical
  let S := Finset.univ.filter fun p : Fin M.n × Fin M.n ↦ M.G.Adj p.1 p.2
  let w (p : Fin M.n × Fin M.n) :=
    if M.atomType p.1 = t then bondOrder (M.bondLabel s(p.1, p.2)) else 0
  have heord : degreeDemand molecularSchema (rawMolComp M) t =
      ∑ e ∈ M.G.edgeFinset, molecularDemandRows t (M.bondLabel e) := by
    rw [degreeDemand_apply, ← Finset.sum_fiberwise_of_maps_to (g := M.bondLabel)
      (f := fun e ↦ molecularDemandRows t (M.bondLabel e)) (s := M.G.edgeFinset) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [molecularSchema_demandMat,
      rawMolComp_eq_card_edgeFinset, Finset.sum_congr rfl fun _ he ↦ by
        rw [(Finset.mem_filter.mp he).2], Finset.sum_const, smul_eq_mul, mul_comm]
  have hrhs : (∑ u ∈ Finset.univ.filter (fun u : Fin M.n ↦ M.atomType u = t), molWeightedDeg M u) =
      ∑ p ∈ S, w p := by
    rw [Finset.sum_filter, show (∑ u : Fin M.n, if M.atomType u = t then molWeightedDeg M u else 0)
        = ∑ u : Fin M.n, ∑ v : Fin M.n, if M.G.Adj u v then w (u, v) else 0 from
      Finset.sum_congr rfl fun u _ ↦ by by_cases hu : M.atomType u = t <;>
        simp [hu, molWeightedDeg_apply, graphWeightedDeg_def, w],
      Finset.sum_filter, Fintype.sum_prod_type]
  rw [heord, hrhs, ← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin M.n × Fin M.n ↦ s(p.1, p.2))
    (f := w) (s := S) (t := M.G.edgeFinset)
    (fun _ hp ↦ M.G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2)]
  refine Finset.sum_congr rfl fun e he ↦ ?_; induction e using Sym2.ind with | _ u v =>
  have hadj : M.G.Adj u v := M.G.mem_edgeFinset.mp he
  have hfilt : S.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := Finset.ext fun p ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff, Prod.ext_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts
      [⟨hadj, Or.inl ⟨rfl, rfl⟩⟩, ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩]⟩
  rw [hfilt, Finset.sum_pair (fun h ↦ hadj.ne (congrArg Prod.fst h)), eq_comm]; dsimp [w]
  rw [Sym2.eq_swap (a := v), show (molecularDemandList t).getD (M.bondLabel s(u, v)).1 0
    = (if bondEnd1 (M.bondLabel s(u, v)) = t then bondOrder (M.bondLabel s(u, v)) else 0) +
      if bondEnd2 (M.bondLabel s(u, v)) = t then bondOrder (M.bondLabel s(u, v)) else 0 from
    molecularDemandRows_eq_bondOrder t (M.bondLabel s(u, v))]
  rcases M.edge_typed hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [by rw [← h1, ← h2], by rw [← h1, ← h2, add_comm]]
/-- **Zombie Soundness**: every `C : MolGraphClass` has valence-feasible composition. -/
theorem isValenceFeasible_molComp (C : MolGraphClass) :
    IsValenceFeasible molecularSchema (molComp C) := by
  refine Quotient.inductionOn C fun M ↦ ?_; classical
  have hsz := totalSize_molComp_mk M; have h2 := M.two_le_n; rw [molComp_mk, totalSize_def] at hsz
  rw [show Quotient.mk molGraphSetoid M = mkMolGraphClass M from rfl, molComp_mk,
    isValenceFeasible_def, show (∑ i : Fin 19, rawMolComp M i) + 1 = M.n by omega]
  refine (Finset.sum_le_sum fun t _ ↦ ?_).trans_eq <| by simpa using
    (Finset.card_eq_sum_card_fiberwise (f := M.atomType) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [ceilDiv_le_iff (molecularSchema.valence_pos t),
    degreeDemand_rawMolComp_eq_sum_weightedDeg, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun u hu ↦ (Finset.mem_filter.mp hu).2 ▸ M.valence_le u
/-- Any zombie composition `α` has empty composition fiber in `MolGraphClass`. -/
theorem fiber_molComp_eq_empty_of_isZombie {α : Fin 19 → ℕ} (hz : IsZombie molecularSchema α) :
    fiber molComp α = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun C hC ↦
  (isZombie_iff_not_isValenceFeasible _ α).mp hz
    ((mem_fiber_iff _ _ _).mp hC ▸ isValenceFeasible_molComp C)
/-- Any zombie composition `α` has empty exact depth fiber in `molecularAssemblyAlgebra`. -/
theorem depthFiber_molComp_eq_empty_of_isZombie (a : ℕ) {α : Fin 19 → ℕ}
    (hz : IsZombie molecularSchema α) : depthFiber molecularAssemblyAlgebra molComp a α = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun C hC ↦ Set.notMem_empty C
    (fiber_molComp_eq_empty_of_isZombie hz ▸ ((mem_depthFiber_iff _ _ _ _ _).mp hC).1)
/-- Any zombie composition `α` has empty cumulative depth fiber in `molecularAssemblyAlgebra`. -/
theorem subDepthFiber_molComp_eq_empty_of_isZombie (a : ℕ) {α : Fin 19 → ℕ}
    (hz : IsZombie molecularSchema α) : subDepthFiber molecularAssemblyAlgebra molComp a α = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun C hC ↦ Set.notMem_empty C
    (fiber_molComp_eq_empty_of_isZombie hz ▸ ((mem_subDepthFiber_iff _ _ _ _ _).mp hC).1)
end MolecularCarrier

/-! ### 2. Canonical BFS-Lex Tree Encoding and Exponential Per-Fiber Upper Bound -/
section FiberUpperBound
private def molRoot (M : MolGraph) : Fin M.n := ⟨0, by have := M.two_le_n; omega⟩
private lemma mol_dist_pos {M : MolGraph} {u : Fin M.n} (hu : u.1 ≠ 0) :
    0 < M.G.dist (molRoot M) u := by
  rw [Nat.pos_iff_ne_zero, ne_eq, SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  rintro (h | h) <;> [exact hu (congrArg Fin.val h.symm); exact h (M.isTree.connected _ u)]
private noncomputable def molParent (M : MolGraph) (u : Fin M.n) : Fin M.n := by classical
  exact if h : 0 < M.G.dist (molRoot M) u then (Finset.univ.filter fun p : Fin M.n ↦
    M.G.Adj p u ∧ M.G.dist (molRoot M) p + 1 = M.G.dist (molRoot M) u).min' (by
      obtain ⟨w, _⟩ := (M.isTree.connected (molRoot M) u).exists_walk_length_eq_dist
      have hadj := w.adj_penultimate fun he ↦ by have := he.length_eq_zero; omega
      have hm : w.penultimate ∈ w.support := w.getVert_mem_support _
      have := SimpleGraph.dist_le (w.takeUntil w.penultimate hm)
      have := SimpleGraph.Walk.length_takeUntil_lt_length hm hadj.ne
      rcases M.isTree.dist_eq_dist_add_one_of_adj (molRoot M) hadj with h' | h' <;>
        exact ⟨w.penultimate, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hadj, by omega⟩⟩) else molRoot M
private lemma molParent_spec {M : MolGraph} {u : Fin M.n} (h : 0 < M.G.dist (molRoot M) u) :
    M.G.Adj (molParent M u) u ∧ M.G.dist (molRoot M) (molParent M u) + 1 = M.G.dist (molRoot M) u :=
  by classical exact (Finset.mem_filter.mp (show molParent M u ∈ Finset.univ.filter fun p ↦
    M.G.Adj p u ∧ M.G.dist (molRoot M) p + 1 = M.G.dist (molRoot M) u by
      unfold molParent; simp only [h, ↓reduceDIte]; exact Finset.min'_mem _ _)).2
private lemma molGraph_adj_iff_molParent (M : MolGraph) {u v : Fin M.n} :
    M.G.Adj u v ↔ (v.1 ≠ 0 ∧ u = molParent M v) ∨ (u.1 ≠ 0 ∧ v = molParent M u) := by
  have huniq {x p : Fin M.n} (hadj : M.G.Adj p x)
      (hd : M.G.dist (molRoot M) p + 1 = M.G.dist (molRoot M) x) : p = molParent M x := by
    obtain ⟨hpa, hpd⟩ := molParent_spec (show 0 < M.G.dist (molRoot M) x by omega)
    obtain ⟨wp, hwp⟩ := (M.isTree.connected (molRoot M) p).exists_walk_length_eq_dist
    obtain ⟨wq, hwq⟩ := (M.isTree.connected (molRoot M) (molParent M x)).exists_walk_length_eq_dist
    have hnu {y} {w : M.G.Walk (molRoot M) y} (hw : w.length = M.G.dist (molRoot M) y)
        (hy : M.G.dist (molRoot M) y + 1 = M.G.dist (molRoot M) x) : x ∉ w.support := fun hm ↦ by
      have := SimpleGraph.dist_le (w.takeUntil x hm)
      have := SimpleGraph.Walk.length_takeUntil_le_length _ hm; omega
    have hp := congrArg SimpleGraph.Walk.penultimate ((M.isTree.existsUnique_path (molRoot M)
      x).unique ((wp.isPath_of_length_eq_dist hwp).concat (hnu hwp hd) hadj)
        ((wq.isPath_of_length_eq_dist hwq).concat (hnu hwq hpd) hpa))
    rwa [SimpleGraph.Walk.penultimate_concat, SimpleGraph.Walk.penultimate_concat] at hp
  have hp x : x.1 ≠ 0 ↔ 0 < M.G.dist (molRoot M) x := ⟨mol_dist_pos,
    fun h hx ↦ by have : x = molRoot M := Fin.ext hx; subst this; simp at h⟩
  refine ⟨fun hadj ↦ ?_, fun h ↦ by rcases h with ⟨hv, rfl⟩ | ⟨hu, rfl⟩; exacts
    [(molParent_spec ((hp v).mp hv)).1, (molParent_spec ((hp u).mp hu)).1.symm]⟩
  rcases M.isTree.dist_eq_dist_add_one_of_adj (molRoot M) hadj with h | h
  exacts [Or.inr ⟨(hp u).mpr (by omega), huniq hadj.symm h.symm⟩,
    Or.inl ⟨(hp v).mpr (by omega), huniq hadj h.symm⟩]
private noncomputable def bfsAnc (M : MolGraph) : ℕ → Fin M.n → List (Fin M.n)
  | 0, _ => []
  | d + 1, x => if 0 < M.G.dist (molRoot M) x then bfsAnc M d (molParent M x) ++ [x] else []
private lemma bfsAnc_len {M : MolGraph} :
    ∀ d (x : Fin M.n), M.G.dist (molRoot M) x = d → (bfsAnc M d x).length = d
  | 0, _, _ => rfl | d + 1, x, hx => by
    have hpd := (molParent_spec (show 0 < M.G.dist (molRoot M) x by omega)).2
    simp [bfsAnc, show 0 < M.G.dist (molRoot M) x by omega, bfsAnc_len d (molParent M x) (by omega)]
private lemma bfsAnc_eq_iff {M : MolGraph} : ∀ d (x y : Fin M.n),
    M.G.dist (molRoot M) x = d → M.G.dist (molRoot M) y = d → (bfsAnc M d x = bfsAnc M d y ↔ x = y)
  | 0, x, y, hx, hy => by
    have h0 z (hz : M.G.dist (molRoot M) z = 0) : z = molRoot M :=
      ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hz).resolve_right
        (not_not.mpr (M.isTree.connected (molRoot M) z))).symm
    simp [bfsAnc, h0 x hx, h0 y hy]
  | d + 1, x, y, hx, hy => ⟨fun heq ↦ by
    have hl z (hz : M.G.dist (molRoot M) z = d + 1) : (bfsAnc M (d + 1) z).getLast? = some z := by
      simp [bfsAnc, show 0 < M.G.dist (molRoot M) z by omega]
    have h1 := hl x hx; rw [heq, hl y hy, Option.some.injEq] at h1; exact h1.symm, (· ▸ rfl)⟩
private lemma list_append_singleton_lt_iff {α : Type*} [LinearOrder α] : ∀ (l₁ l₂ : List α)
    (a b : α), l₁.length = l₂.length → (l₁ ++ [a] < l₂ ++ [b] ↔ l₁ < l₂ ∨ (l₁ = l₂ ∧ a < b))
  | [], [], _, _, _ => by simp [List.cons_lt_cons_iff]
  | _ :: _, [], _, _, h | [], _ :: _, _, _, h => by simp at h
  | u :: us, v :: vs, a, b, h => by
    simp only [List.cons_append, List.cons_lt_cons_iff]; by_cases huv : u = v <;>
      [(subst huv; simp [list_append_singleton_lt_iff us vs a b (by simpa using h)]); simp [huv]]
private noncomputable def bfsKeyFn (M : MolGraph) (u : Fin M.n) : ℕ ×ₗ List (Fin M.n) :=
  toLex (M.G.dist (molRoot M) u, bfsAnc M (M.G.dist (molRoot M) u) u)
private lemma bfsKeyFn_inj (M : MolGraph) : Function.Injective (bfsKeyFn M) := fun x y h ↦ by
  have h1 : M.G.dist (molRoot M) x = M.G.dist (molRoot M) y := congrArg (fun z ↦ (ofLex z).1) h
  have h2 : bfsAnc M (M.G.dist (molRoot M) x) x = bfsAnc M (M.G.dist (molRoot M) y) y :=
    congrArg (fun z ↦ (ofLex z).2) h
  rw [← h1] at h2; exact (bfsAnc_eq_iff _ x y rfl h1.symm).mp h2
private noncomputable def bfsEquiv (M : MolGraph) : Fin M.n ≃ Fin M.n :=
  ((Equiv.Set.univ (Fin M.n)).symm.trans ((Equiv.Set.imageOfInjOn (bfsKeyFn M) Set.univ
    (bfsKeyFn_inj M).injOn).trans (Equiv.subtypeEquivRight fun _ ↦ by simp))).trans
    ((Finset.univ.image (bfsKeyFn M)).orderIsoOfFin (by
      rw [Finset.card_image_of_injective _ (bfsKeyFn_inj M), Finset.card_univ, Fintype.card_fin])
      ).toEquiv.symm
private lemma bfsEquiv_props (M : MolGraph) :
    (∀ u v : Fin M.n, bfsEquiv M u < bfsEquiv M v ↔ M.G.dist (molRoot M) u < M.G.dist (molRoot M) v
      ∨ (M.G.dist (molRoot M) u = M.G.dist (molRoot M) v ∧
        bfsAnc M (M.G.dist (molRoot M) u) u < bfsAnc M (M.G.dist (molRoot M) v) v)) ∧
    bfsEquiv M (molRoot M) = molRoot M ∧
    (∀ u : Fin M.n, u.1 ≠ 0 → bfsEquiv M (molParent M u) < bfsEquiv M u) ∧
    (∀ u v : Fin M.n, u.1 ≠ 0 → v.1 ≠ 0 → bfsEquiv M u < bfsEquiv M v →
      bfsEquiv M (molParent M u) ≤ bfsEquiv M (molParent M v)) := by
  have hlt (u v : Fin M.n) : bfsEquiv M u < bfsEquiv M v ↔
      M.G.dist (molRoot M) u < M.G.dist (molRoot M) v ∨
      (M.G.dist (molRoot M) u = M.G.dist (molRoot M) v ∧
        bfsAnc M (M.G.dist (molRoot M) u) u < bfsAnc M (M.G.dist (molRoot M) v) v) := by
    let o := (Finset.univ.image (bfsKeyFn M)).orderIsoOfFin (by
      rw [Finset.card_image_of_injective _ (bfsKeyFn_inj M), Finset.card_univ, Fintype.card_fin])
    have ho x : (o (bfsEquiv M x) : ℕ ×ₗ List (Fin M.n)) = bfsKeyFn M x := congrArg Subtype.val
      (o.apply_symm_apply ⟨bfsKeyFn M x,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
    rw [← OrderIso.lt_iff_lt o, Subtype.mk_lt_mk, ho u, ho v]; exact Prod.Lex.toLex_lt_toLex
  refine ⟨hlt, ?_, fun u hu ↦ (hlt _ _).mpr (Or.inl (by
      have := (molParent_spec (mol_dist_pos hu)).2; omega)), fun u v hu hv h ↦ ?_⟩
  · apply Fin.ext; by_contra hne; obtain ⟨u, hu⟩ := (bfsEquiv M).surjective (molRoot M)
    have hp : bfsEquiv M u < bfsEquiv M (molRoot M) :=
      hu.symm ▸ Fin.lt_def.mpr (Nat.pos_of_ne_zero hne)
    rw [hlt] at hp; rcases hp with h | ⟨_, h⟩ <;> simp [molRoot, bfsAnc] at h
  · have hdu := mol_dist_pos hu; have hdv := mol_dist_pos hv
    have hpu := (molParent_spec hdu).2; have hpv := (molParent_spec hdv).2
    rw [hlt] at h; rw [le_iff_lt_or_eq, hlt]; rcases h with hdist | ⟨hdeq, hlex⟩
    · exact Or.inl (Or.inl (by omega))
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hdu.ne'
    have hdx : M.G.dist (molRoot M) (molParent M u) = d := by omega
    have hdy : M.G.dist (molRoot M) (molParent M v) = d := by omega
    rw [hd, show M.G.dist (molRoot M) v = d + 1 from hdeq.symm.trans hd] at hlex
    simp only [bfsAnc, hdu, hdv, ↓reduceIte] at hlex; rw [list_append_singleton_lt_iff _ _ u v
      ((bfsAnc_len d _ hdx).trans (bfsAnc_len d _ hdy).symm), bfsAnc_eq_iff d _ _ hdx hdy] at hlex
    exact hlex.elim (fun h' ↦ Or.inl (Or.inr ⟨by omega, by rwa [hdx, hdy]⟩))
      fun ⟨h', _⟩ ↦ Or.inr (congrArg (bfsEquiv M) h')
private noncomputable def bfsFin {s : ℕ} (M : MolGraph) (hn : M.n = s + 1) :
    Fin M.n ≃ Fin (s + 1) := (bfsEquiv M).trans (finCongr hn)
private lemma bfsFin_symm_ne_zero {s : ℕ} (M : MolGraph) (hn : M.n = s + 1) {y : Fin (s + 1)}
    (hy : y.1 ≠ 0) : ((bfsFin M hn).symm y).1 ≠ 0 := fun h0 ↦ by
  have he0 := congrArg (bfsFin M hn) (Fin.ext h0 : (bfsFin M hn).symm y = molRoot M)
  rw [(bfsFin M hn).apply_symm_apply] at he0
  exact hy ((congrArg Fin.val he0).trans (congrArg Fin.val (bfsEquiv_props M).2.1))
private noncomputable def bfsPar {s : ℕ} (M : MolGraph) (hn : M.n = s + 1) (j : Fin s) :
    Fin (s + 1) := bfsFin M hn (molParent M ((bfsFin M hn).symm j.succ))
private lemma bfsPar_props {s : ℕ} (M : MolGraph) (hn : M.n = s + 1) :
    (∀ j : Fin s, (bfsPar M hn j).1 < j.1 + 1) ∧ Monotone (bfsPar M hn) := by
  have hne0 (j : Fin s) : ((bfsFin M hn).symm j.succ).1 ≠ 0 := bfsFin_symm_ne_zero M hn (by simp)
  refine ⟨fun j ↦ (Fin.lt_def.mp ((bfsEquiv_props M).2.2.1 _ (hne0 j))).trans_eq
    (by simp [bfsFin]), fun j k hjk ↦ ?_⟩; rcases eq_or_ne j k with rfl | hne; · exact le_rfl
  exact (bfsEquiv_props M).2.2.2 _ _ (hne0 j) (hne0 k) (by
    rw [Fin.lt_def, show (bfsEquiv M ((bfsFin M hn).symm j.succ)).1 = j.1 + 1 by simp [bfsFin],
      show (bfsEquiv M ((bfsFin M hn).symm k.succ)).1 = k.1 + 1 by simp [bfsFin]]
    have := Fin.lt_def.mp (lt_of_le_of_ne hjk hne); omega)
private noncomputable def molTreeCode4 (s : ℕ) (M : MolGraph) (hn : M.n = s + 1) :
    (Fin (s + 1) → Fin 5) × (Fin s → Fin 19) × (Fin (s - 1) → Fin 4) :=
  let e := bfsFin M hn
  (fun j ↦ M.atomType (e.symm j), fun j ↦ M.bondLabel s(e.symm j.succ, molParent M (e.symm j.succ)),
   fun w ↦ let uw : Fin (s + 1) := ⟨w.1 + 1, by have := w.2; omega⟩
    let S := Finset.univ.filter fun j : Fin s ↦ bfsPar M hn j = uw; ⟨S.card, by classical
      let u := e.symm uw; have hu0 := bfsFin_symm_ne_zero M hn (y := uw) (by simp [uw])
      have hsub : Finset.image (fun j : Fin s ↦ e.symm j.succ) S ⊆
          (Finset.univ.filter (M.G.Adj u)).erase (molParent M u) := fun x hx ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hp : molParent M (e.symm j.succ) = u := e.symm_apply_apply
          (molParent M (e.symm j.succ)) ▸ congrArg e.symm (Finset.mem_filter.mp hj).2
        have hne0 := bfsFin_symm_ne_zero M hn (by simp : (j.succ : Fin (s + 1)).1 ≠ 0)
        refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (molGraph_adj_iff_molParent M).mpr (Or.inl ⟨hne0, hp.symm⟩)⟩⟩
        have h1 := ((bfsEquiv_props M).2.2.1 u hu0).asymm
        have h2 := (bfsEquiv_props M).2.2.1 (e.symm j.succ) hne0; rw [hp, hEq] at h2; exact h1 h2
      have hpmem : molParent M u ∈ Finset.univ.filter (M.G.Adj u) := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (molGraph_adj_iff_molParent M).mpr (Or.inr ⟨hu0, rfl⟩)⟩
      have hle := Nat.add_le_add_right (Finset.card_le_card hsub) 1
      rw [Finset.card_image_of_injective S (fun _ _ h ↦ Fin.succ_injective _ (e.symm.injective h)),
        Finset.card_erase_add_one hpmem] at hle
      have hdeg : (Finset.univ.filter (M.G.Adj u)).card ≤ graphWeightedDeg M.G M.bondLabel u := by
        rw [Finset.card_filter, graphWeightedDeg_def]; exact Finset.sum_le_sum fun x _ ↦ by
          by_cases hx : M.G.Adj u x <;> simp [hx, (bondOrder_bounds _).1]
      have hat : molecularSchema.valence (M.atomType u) ≤ 4 := by
        generalize M.atomType u = t; fin_cases t <;> decide
      have := ((hle.trans hdeg).trans (M.valence_le u)).trans hat; omega⟩)
private lemma molGraphIso_of_molTreeCode4_eq {s : ℕ} (M₁ M₂ : MolGraph) (hn₁ : M₁.n = s + 1)
    (hn₂ : M₂.n = s + 1) (hcode : molTreeCode4 s M₁ hn₁ = molTreeCode4 s M₂ hn₂) :
    MolGraphIso M₁ M₂ := by classical
  let e₁ := bfsFin M₁ hn₁; let e₂ := bfsFin M₂ hn₂; let e := e₁.trans e₂.symm
  have ha := congrArg Prod.fst hcode; have hb := congrArg (·.2.1) hcode
  have hc := congrArg (·.2.2) hcode; dsimp only [molTreeCode4] at ha hb hc
  have hp : bfsPar M₁ hn₁ = bfsPar M₂ hn₂ := by
    let p₁ := bfsPar M₁ hn₁; let p₂ := bfsPar M₂ hn₂
    let c (p : Fin s → Fin (s + 1)) (v : Fin (s + 1)) : ℕ := (Finset.univ.filter (p · = v)).card
    have hne0 (v : Fin (s + 1)) (hv : v ≠ 0) : c p₁ v = c p₂ v := by
      have hv0 : v.1 ≠ 0 := fun h ↦ hv (Fin.ext h); by_cases hvs : v.1 < s
      · simpa only [c, p₁, p₂, show (⟨(⟨v.1 - 1, by omega⟩ : Fin (s - 1)).1 + 1, by omega⟩ :
          Fin (s + 1)) = v from Fin.ext (by dsimp; omega)] using
          congrArg Fin.val (congrFun hc ⟨v.1 - 1, by omega⟩)
      · have hl p (hlt : ∀ j : Fin s, (p j).1 < j.1 + 1) : c p (Fin.last s) = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ h ↦ by
            have := hlt j; have := congrArg Fin.val h; dsimp at this; omega)
        rw [show v = Fin.last s from Fin.ext (by rw [Fin.val_last]; have := v.2; omega),
          hl p₁ (bfsPar_props M₁ hn₁).1, hl p₂ (bfsPar_props M₂ hn₂).1]
    have hfib (v : Fin (s + 1)) : c p₁ v = c p₂ v := by
      by_cases hv : v = 0
      · have hs p : c p 0 + ∑ w ∈ Finset.univ.erase (0 : Fin (s + 1)), c p w = s :=
          (Finset.add_sum_erase Finset.univ (c p) (Finset.mem_univ 0)).trans (by simpa [c] using
            (Finset.card_eq_sum_card_fiberwise (f := p) (s := Finset.univ) (t := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _)).symm)
        have hsum : (∑ w ∈ Finset.univ.erase (0 : Fin (s + 1)), c p₁ w) =
            ∑ w ∈ Finset.univ.erase 0, c p₂ w :=
          Finset.sum_congr rfl fun w hw ↦ hne0 w (Finset.mem_erase.mp hw).1
        have := hs p₁; have := hs p₂; subst hv; omega
      · exact hne0 v hv
    have hp_iff p (hm : Monotone p) k j : p j ≤ k ↔ j.1 < ∑ v ∈ Finset.Iic k, c p v := by
      rw [show ∑ v ∈ Finset.Iic k, c p v = (Finset.univ.filter (p · ≤ k)).card by
        simp only [c, Finset.card_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : p i ≤ k <;> simp [hi]]
      refine ⟨fun hj ↦ ?_, fun hj ↦ by_contra fun hn ↦ ?_⟩
      · have := Finset.card_le_card (show Finset.Iic j ⊆ Finset.univ.filter (p · ≤ k) from fun _ hi
          ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hm (Finset.mem_Iic.mp hi)).trans hj⟩)
        rw [Fin.card_Iic] at this; omega
      · have := Finset.card_le_card (show Finset.univ.filter (p · ≤ k) ⊆ Finset.Iio j from fun _ hi
          ↦ Finset.mem_Iio.mpr <| by_contra fun hij ↦ hn (((Finset.mem_filter.mp hi).2).trans'
            (hm (not_lt.mp hij)))); rw [Fin.card_Iio] at this; omega
    have hle {a b : Fin s → Fin (s + 1)} (ha : Monotone a) (hb : Monotone b)
        (hcv : ∀ v, c a v = c b v) j : a j ≤ b j := (hp_iff a ha (b j) j).mpr <| by
      simpa [Finset.sum_congr rfl fun v _ ↦ hcv v] using (hp_iff b hb (b j) j).mp le_rfl
    exact funext fun j ↦ le_antisymm (hle (bfsPar_props M₁ hn₁).2 (bfsPar_props M₂ hn₂).2 hfib j)
      (hle (bfsPar_props M₂ hn₂).2 (bfsPar_props M₁ hn₁).2 (fun v ↦ (hfib v).symm) j)
  have h0 (M : MolGraph) (hn : M.n = s + 1) : bfsFin M hn (molRoot M) = ⟨0, by omega⟩ :=
    Fin.ext (by change (bfsEquiv M (molRoot M)).1 = 0; rw [(bfsEquiv_props M).2.1]; rfl)
  have he0 : e (molRoot M₁) = molRoot M₂ := by
    dsimp [e]; rw [h0 M₁ hn₁, ← h0 M₂ hn₂, e₂.symm_apply_apply]
  have hne0 u : u.1 ≠ 0 ↔ (e u).1 ≠ 0 := ⟨fun hu h0 ↦ hu <| congrArg Fin.val <| e.injective <|
    (Fin.ext h0 : e u = molRoot M₂).trans he0.symm,
    fun h h0 ↦ h <| congrArg Fin.val <| (Fin.ext h0 : u = molRoot M₁) ▸ he0⟩
  have hidx u (hu : u.1 ≠ 0) : ∃ j : Fin s, j.succ = e₁ u :=
    have hne : (e₁ u).1 ≠ 0 := fun h ↦ hu <| congrArg Fin.val <| e₁.injective <|
      Fin.ext (h.trans (congrArg Fin.val (h0 M₁ hn₁)).symm)
    ⟨⟨(e₁ u).1 - 1, by have := (e₁ u).2; omega⟩, Fin.ext (by dsimp; omega)⟩
  have hpar u (hu : u.1 ≠ 0) : e (molParent M₁ u) = molParent M₂ (e u) := by
    obtain ⟨j, hj⟩ := hidx u hu; have hpj := congrFun hp j; dsimp only [bfsPar] at hpj
    rw [hj, e₁.symm_apply_apply] at hpj; exact e₂.symm_apply_eq.mpr hpj
  refine ⟨treeIsoOfAdjImp M₁.isTree M₂.isTree e fun {u v} hadj ↦ ?_,
    fun u ↦ by have h := congrFun ha (e₁ u); rw [e₁.symm_apply_apply] at h; exact h.symm, ?_⟩
  · rw [molGraph_adj_iff_molParent] at hadj ⊢; exact hadj.elim
      (fun ⟨hv, h⟩ ↦ h ▸ Or.inl ⟨(hne0 v).mp hv, hpar v hv⟩)
      fun ⟨hu, h⟩ ↦ h ▸ Or.inr ⟨(hne0 u).mp hu, hpar u hu⟩
  · intro u v hadj; change M₂.bondLabel s(e u, e v) = M₁.bondLabel s(u, v)
    have hstep x (hx : x.1 ≠ 0) :
        M₂.bondLabel s(e x, molParent M₂ (e x)) = M₁.bondLabel s(x, molParent M₁ x) := by
      obtain ⟨j, hj⟩ := hidx x hx; have hbj := congrFun hb j
      rw [show e₁.symm j.succ = x by rw [hj, e₁.symm_apply_apply],
        show e₂.symm j.succ = e x by dsimp [e]; rw [hj]] at hbj; exact hbj.symm
    rw [molGraph_adj_iff_molParent] at hadj; exact hadj.elim (fun ⟨hv, h⟩ ↦ h ▸ by
        rw [hpar v hv, Sym2.eq_swap, Sym2.eq_swap (a := molParent M₁ v)]; exact hstep v hv)
      fun ⟨hu, h⟩ ↦ h ▸ by rw [hpar u hu]; exact hstep u hu
/-- Every composition fiber `fiber molComp β` at `1 ≤ s` has cardinality at most `1900 ^ s`. -/
theorem fiber_molComp_finite_and_ncard_le {s : ℕ} (hs : 1 ≤ s) {β : Fin 19 → ℕ}
    (hβ : β ∈ compSlice 19 s) : (fiber molComp β).Finite ∧ (fiber molComp β).ncard ≤ 1900 ^ s := by
  let Code := (Fin (s + 1) → Fin 5) × (Fin s → Fin 19) × (Fin (s - 1) → Fin 4)
  let f : fiber molComp β → Code := fun C ↦ molTreeCode4 s C.1.out (by
    have hsz := totalSize_molComp_mk C.1.out
    have hout : mkMolGraphClass C.1.out = C.1 := Quotient.out_eq C.1
    rw [hout, (mem_fiber_iff _ _ _).mp C.2, totalSize_def, mem_compSlice.mp hβ] at hsz
    have := C.1.out.two_le_n; omega)
  have hf_inj : Function.Injective f := fun C₁ C₂ heq ↦ Subtype.ext <| by
    rw [← Quotient.out_eq C₁.1, ← Quotient.out_eq C₂.1]
    exact mkMolGraphClass_eq_iff.mpr (molGraphIso_of_molTreeCode4_eq C₁.1.out C₂.1.out _ _ heq)
  have : Finite (fiber molComp β) := Finite.of_injective f hf_inj
  refine ⟨Set.toFinite _, (Nat.card_coe_set_eq _ ▸ Finite.card_le_of_injective' hf_inj fun hz ↦
    False.elim ((Nat.card_pos (α := Code)).ne' hz)).trans ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  calc Nat.card Code = 5 ^ (t + 1 + 1) * 19 ^ (t + 1) * 4 ^ t := by dsimp [Code]; simp [mul_assoc]
    _ = 25 * (5 * 4) ^ t * 19 ^ (t + 1) := by rw [mul_pow]; ring
    _ ≤ 100 * 100 ^ t * 19 ^ (t + 1) := by gcongr <;> decide
    _ = 1900 ^ (t + 1) := by rw [← pow_succ', ← mul_pow]; norm_num
/-- Exponential per-fiber upper bound (`1 ≤ s`, `β ∈ compSlice 19 s`). -/
theorem molecular_subDepthFiber_upper_bound (a : ℕ) {s : ℕ} (hs : 1 ≤ s) {β : Fin 19 → ℕ}
    (hβ : β ∈ compSlice 19 s) :
    ((subDepthFiber molecularAssemblyAlgebra molComp a β).ncard : ℝ) ≤ (1900 : ℝ) ^ s := by
  obtain ⟨hfin, hle⟩ := fiber_molComp_finite_and_ncard_le hs hβ; exact_mod_cast
    (Set.ncard_le_ncard (fun _ hC ↦ ((mem_subDepthFiber_iff _ _ _ _ _).mp hC).1) hfin).trans hle
end FiberUpperBound

/-! ### 3. Unconditional Dyadic Alkane Lower Bound and Exact Growth Exponent (`ρ = log 2`) -/
section DyadicAlkaneExponent
private def segParent (b : ℕ → Bool) (s v : ℕ) : ℕ := let q := (v - 1) / 4; let r := (v - 1) % 4 + 1
  if s + q = 0 ∨ r = 1 then 4 * q else if r = 2 then 4 * q + 1
  else if r = 3 then 4 * q + (if b (s + q) then 2 else 1) else 4 * q + 2
private lemma segParent_lt {b : ℕ → Bool} {s v : ℕ} (hv : 1 ≤ v) : segParent b s v < v := by
  have := Nat.div_add_mod (v - 1) 4; have := Nat.mod_lt (v - 1) (by decide : 0 < 4)
  dsimp only [segParent]; split_ifs <;> omega
private lemma segParent_div4 {b : ℕ → Bool} {s v : ℕ} : segParent b s v / 4 = (v - 1) / 4 := by
  dsimp only [segParent]; split_ifs <;> omega
private lemma segParent_shift {b : ℕ → Bool} {s m y : ℕ} (hm : 1 ≤ m) (hy : 1 ≤ y) :
    segParent b s (4 * m + y) = 4 * m + segParent b (s + m) y := by
  have := Nat.div_add_mod (y - 1) 4; have := Nat.mod_lt (y - 1) (by decide : 0 < 4)
  dsimp [segParent]; rw [show (4 * m + y - 1) / 4 = m + (y - 1) / 4 by omega,
    show (4 * m + y - 1) % 4 = (y - 1) % 4 by omega,
    show s + (m + (y - 1) / 4) = s + m + (y - 1) / 4 by omega]; split_ifs <;> omega
private def segGraph (b : ℕ → Bool) (s len : ℕ) : SimpleGraph (Fin (4 * len + 1)) where
  Adj x y := (1 ≤ x.1 ∧ y.1 = segParent b s x.1) ∨ (1 ≤ y.1 ∧ x.1 = segParent b s y.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩; loopless := ⟨fun _ h ↦ by
    rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> have := segParent_lt (b := b) (s := s) hx <;> omega⟩
private lemma segGraph_isTree (b : ℕ → Bool) (s len : ℕ) : (segGraph b s len).IsTree := by
  let G := segGraph b s len; let r0 : Fin (4 * len + 1) := ⟨0, by omega⟩
  let f : Fin (4 * len) → Sym2 (Fin (4 * len + 1)) := fun k ↦
    s(k.succ, ⟨segParent b s k.succ.1, (segParent_lt (Nat.succ_pos _)).trans k.succ.2⟩)
  have hfinj : Function.Injective f := fun i j h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩; · exact Fin.succ_injective _ h1
    have := segParent_lt (b := b) (s := s) (Nat.succ_pos i.1)
    have := segParent_lt (b := b) (s := s) (Nat.succ_pos j.1)
    have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp [Fin.succ] at *; omega
  have hrange : Set.range f = G.edgeSet := Set.ext fun e ↦ by
    induction e using Sym2.ind with | _ x y =>
    simp only [SimpleGraph.mem_edgeSet, Set.mem_range]; have := x.2; have := y.2
    refine ⟨fun ⟨k, hk⟩ ↦ (Sym2.eq_iff.mp hk).elim
        (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Or.inl ⟨Nat.succ_pos _, rfl⟩)
        (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Or.inr ⟨Nat.succ_pos _, rfl⟩), ?_⟩
    rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · exact ⟨⟨x.1 - 1, by omega⟩, congrArg₂ (s(·, ·)) (Fin.ext (by dsimp; omega))
        (Fin.ext (by dsimp; rw [hy]; congr 2; omega))⟩
    · exact ⟨⟨y.1 - 1, by omega⟩, (congrArg₂ (s(·, ·)) (Fin.ext (by dsimp; omega))
        (Fin.ext (by dsimp; rw [hx]; congr 2; omega))).trans Sym2.eq_swap⟩
  have hreach (k : ℕ) (hk : k < 4 * len + 1) : G.Reachable r0 ⟨k, hk⟩ := Nat.strongRecOn k
    (fun m ih hm ↦ if hm0 : m = 0 then by subst hm0; exact .refl r0 else
      have hp := segParent_lt (b := b) (s := s) (Nat.pos_of_ne_zero hm0)
      (ih _ hp (hp.trans hm)).trans
        (SimpleGraph.Adj.reachable (Or.inr ⟨Nat.pos_of_ne_zero hm0, rfl⟩))) hk
  rw [SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨⟨r0, fun v ↦ hreach v.1 v.2⟩, by rw [Nat.card_coe_set_eq, ← hrange,
    Set.ncard_range_of_injective hfinj, Nat.card_fin, Nat.card_fin]⟩
private def childPred (z : Bool) (r c : Fin 4) (bv : Bool) : Bool := if z then r == 0 else
  match c.1 with | 0 => r == 0 | 1 => r == 1 | 2 => if bv then r == 2 else r == 1 | _ => r == 2
private def childCount (z : Bool) (r : Fin 4) (bv : Bool) : ℕ :=
  (Finset.univ.filter fun c : Fin 4 ↦ childPred z r c bv = true).card
private lemma segParent_piece_iff (b : ℕ → Bool) (s q : ℕ) (r c : Fin 4) :
    segParent b s (4 * q + c.1 + 1) = 4 * q + r.1 ↔
      childPred (s + q == 0) r c (b (s + q)) = true := by
  dsimp only [segParent]; rw [show (4 * q + c.1 + 1 - 1) / 4 = q by omega,
    show (4 * q + c.1 + 1 - 1) % 4 = c.1 by omega]
  by_cases hsq : s + q = 0 <;> [simp only [hsq, beq_self_eq_true, ↓reduceIte, true_or];
    (simp only [hsq, beq_false_of_ne hsq, false_or]; cases b (s + q))] <;>
    fin_cases c <;> fin_cases r <;> simp [childPred]
private lemma childCount_props (z : Bool) (r : Fin 4) (bit : Bool) :
    (z = true → r = 0 → childCount z r bit = 4) ∧ (z = false → r = 0 → childCount z r bit = 1) ∧
    (z = false → r = 1 → childCount z r bit = if bit then 1 else 2) ∧
    (¬(z = true ∧ r = 0) → childCount z r bit ≤ 2) := by
  fin_cases r <;> cases z <;> cases bit <;> decide
private lemma segGraph_deg_props (b : ℕ → Bool) (s len : ℕ) (hlen : 1 ≤ len) :
    (∀ u : Fin (4 * len + 1), graphWeightedDeg (segGraph b s len) (fun _ ↦ 0) u ≤ 4) ∧
    (s = 0 → graphWeightedDeg (segGraph b s len) (fun _ ↦ 0) ⟨0, by omega⟩ = 4) ∧
    (s ≠ 0 → graphWeightedDeg (segGraph b s len) (fun _ ↦ 0) ⟨0, by omega⟩ = 1) ∧
    (graphWeightedDeg (segGraph b s len) (fun _ ↦ 0) ⟨4 * len, by omega⟩ = 1) ∧
    (∀ u : Fin (4 * len + 1), u.1 ≠ 0 → graphWeightedDeg (segGraph b s len) (fun _ ↦ 0) u ≤ 3) ∧
    (∀ q : ℕ, (hq : q < len) → s + q ≠ 0 → graphWeightedDeg (segGraph b s len)
      (fun _ ↦ 0) ⟨4 * q + 1, by omega⟩ = if b (s + q) then 2 else 3) := by classical
  let G := segGraph b s len
  have hformula (u : Fin (4 * len + 1)) : graphWeightedDeg G (fun _ ↦ 0) u =
      (if u.1 = 0 then 0 else 1) + if u.1 / 4 < len then
        childCount (s + u.1 / 4 == 0) ⟨u.1 % 4, Nat.mod_lt _ (by decide)⟩ (b (s + u.1 / 4))
      else 0 := by
    rw [graphWeightedDeg_def, show bondOrder 0 = 1 from rfl, ← Finset.card_filter]
    let P := Finset.univ.filter fun v : Fin (4 * len + 1) ↦ 1 ≤ u.1 ∧ v.1 = segParent b s u.1
    let C := Finset.univ.filter fun v : Fin (4 * len + 1) ↦ 1 ≤ v.1 ∧ u.1 = segParent b s v.1
    have hdisj : Disjoint P C := Finset.disjoint_left.mpr fun v h₁ h₂ ↦ by
      have h := (Finset.mem_filter.mp h₁).2; have h' := (Finset.mem_filter.mp h₂).2
      have := segParent_lt (b := b) (s := s) h.1; have := segParent_lt (b := b) (s := s) h'.1; omega
    have hpcard : P.card = if u.1 = 0 then 0 else 1 := by
      by_cases hu0 : u.1 = 0; · simp [P, hu0]
      have hu1 : 1 ≤ u.1 := Nat.pos_of_ne_zero hu0; rw [show P = {⟨segParent b s u.1,
        (segParent_lt hu1).trans u.2⟩} from Finset.ext fun v ↦ by simp [P, hu1, Fin.ext_iff]]
      simp [hu0]
    let q := u.1 / 4; let r : Fin 4 := ⟨u.1 % 4, Nat.mod_lt _ (by decide)⟩
    have hccard : C.card = if q < len then childCount (s + q == 0) r (b (s + q)) else 0 := by
      split_ifs with hq
      · let emb : Fin 4 ↪ Fin (4 * len + 1) := ⟨fun c ↦ ⟨4 * q + c.1 + 1, by omega⟩,
          fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
        rw [childCount, show C = (Finset.univ.filter fun c : Fin 4 ↦
            childPred (s + q == 0) r c (b (s + q)) = true).map emb from Finset.ext fun v ↦ by
          have hu_eq : u.1 = 4 * q + r.1 := by have := Nat.div_add_mod u.1 4; dsimp [q, r]; omega
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
          refine ⟨fun ⟨_, hp⟩ ↦ ?_, fun ⟨c, hc, hvc⟩ ↦ by subst hvc; exact
            ⟨Nat.le_add_left 1 _, hu_eq.trans ((segParent_piece_iff b s q r c).mpr hc).symm⟩⟩
          have := segParent_div4 (b := b) (s := s) (v := v.1)
          have := Nat.div_add_mod (v.1 - 1) 4; have := Nat.mod_lt (v.1 - 1) (by decide : 0 < 4)
          exact ⟨⟨(v.1 - 1) % 4, by omega⟩, (segParent_piece_iff b s q r _).mp (by
              rw [show 4 * q + ((v.1 - 1) % 4) + 1 = v.1 by dsimp [q]; omega, ← hu_eq, hp]),
            Fin.ext (by change 4 * (u.1 / 4) + (v.1 - 1) % 4 + 1 = v.1; omega)⟩, Finset.card_map]
      · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ ⟨_, hp⟩ ↦ by
          have := segParent_div4 (b := b) (s := s) (v := v.1); have := v.2; dsimp [q] at *; omega)
    rw [show Finset.univ.filter (G.Adj u) = P ∪ C by ext v; simp [P, C, G, segGraph],
      Finset.card_union_of_disjoint hdisj, hpcard, hccard]
  have hd0 (hs : s = 0) : graphWeightedDeg G (fun _ ↦ 0) ⟨0, by omega⟩ = 4 := by
    rw [hformula]; simp [hs, show 0 < len from hlen, (childCount_props true 0 (b 0)).1 rfl rfl]
  have hds (hs : s ≠ 0) : graphWeightedDeg G (fun _ ↦ 0) ⟨0, by omega⟩ = 1 := by
    rw [hformula]; simp [show 0 < len from hlen, beq_false_of_ne hs,
      (childCount_props false 0 (b s)).2.1 rfl rfl]
  have hnon0 (u : Fin (4 * len + 1)) (hu0 : u.1 ≠ 0) : graphWeightedDeg G (fun _ ↦ 0) u ≤ 3 := by
    rw [hformula]; simp only [hu0, ↓reduceIte]; split_ifs with hq
    · have hnot : ¬((s + u.1 / 4 == 0) = true ∧
          (⟨u.1 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0) :=
        fun ⟨hz, hr⟩ ↦ by rw [beq_iff_eq] at hz; have := Nat.div_add_mod u.1 4
                          have : u.1 % 4 = 0 := congrArg Fin.val hr; omega
      have := (childCount_props _ _ (b (s + u.1 / 4))).2.2.2 hnot; omega
    · omega
  refine ⟨fun u ↦ ?_, hd0, hds, ?_, hnon0, fun q hq hsq ↦ ?_⟩
  · by_cases hu0 : u.1 = 0
    · rw [show u = ⟨0, by omega⟩ from Fin.ext hu0]; by_cases hs : s = 0 <;> [rw [hd0 hs];
        (rw [hds hs]; omega)]
    · exact (hnon0 u hu0).trans (by omega)
  · rw [hformula]; simp [show 4 * len ≠ 0 by omega, show (4 * len) / 4 = len by omega]
  · rw [hformula]; simp only [show 4 * q + 1 ≠ 0 by omega, ↓reduceIte,
      show (4 * q + 1) / 4 = q by omega, hq, beq_false_of_ne hsq,
      show (⟨(4 * q + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 1 from Fin.ext (by dsimp; omega)]
    rw [(childCount_props false 1 (b (s + q))).2.2.1 rfl rfl]; split_ifs <;> omega
private def segAlkane (b : ℕ → Bool) (s len : ℕ) (hlen : 1 ≤ len) : MolGraph :=
  ⟨4 * len + 1, by omega, segGraph b s len, segGraph_isTree b s len, fun _ ↦ 0, fun _ ↦ 0,
    fun _ _ _ ↦ Or.inl ⟨rfl, rfl⟩, fun u ↦ (segGraph_deg_props b s len hlen).1 u⟩
private lemma rawMolComp_pure_cc (M : MolGraph) (hbl : M.bondLabel = fun _ ↦ 0) :
    rawMolComp M = Pi.single 0 (M.n - 1) := by
  have htot := totalSize_molComp_mk M; rw [molComp_mk, totalSize_def] at htot
  have hz i (hi : i ≠ 0) : rawMolComp M i = 0 := by rw [rawMolComp, hbl,
    show {e ∈ M.G.edgeSet | (0 : Fin 19) = i} = ∅ by simp [hi.symm], Set.ncard_empty]
  ext i; by_cases hi : i = 0
  · subst hi; rw [Pi.single_eq_same, ← htot]
    exact (Finset.sum_eq_single 0 (fun _ _ hj ↦ hz _ hj) (by simp)).symm
  · rw [hz i hi, Pi.single_eq_of_ne hi]
private lemma segAlkane_glue_iso (b : ℕ → Bool) (s m : ℕ) (hm : 1 ≤ m) :
    ∃ hg : IsCompatibleGlue (segAlkane b s m hm) (segAlkane b (s + m) m hm)
      ⟨4 * m, by dsimp [segAlkane]; omega⟩ ⟨0, by dsimp [segAlkane]; omega⟩,
      MolGraphIso (glueMolGraph (segAlkane b s m hm) (segAlkane b (s + m) m hm)
        ⟨4 * m, by dsimp [segAlkane]; omega⟩ ⟨0, by dsimp [segAlkane]; omega⟩ hg)
        (segAlkane b s (2 * m) (by omega)) := by
  let M₁ := segAlkane b s m hm; let M₂ := segAlkane b (s + m) m hm
  let u₀ : Fin M₁.n := ⟨4 * m, by dsimp [M₁, segAlkane]; omega⟩
  let v₀ : Fin M₂.n := ⟨0, by dsimp [M₂, segAlkane]; omega⟩
  have hg : IsCompatibleGlue M₁ M₂ u₀ v₀ := ⟨rfl, by
    change graphWeightedDeg (segGraph b s m) (fun _ ↦ 0) ⟨4 * m, by omega⟩ +
      graphWeightedDeg (segGraph b (s + m) m) (fun _ ↦ 0) ⟨0, by omega⟩ ≤ 4
    rw [(segGraph_deg_props b s m hm).2.2.2.1,
      (segGraph_deg_props b (s + m) m hm).2.2.1 (by omega)]; decide⟩
  have hinr (y : Fin M₂.n) : (glueInr M₂.two_le_n u₀ v₀ y).1 = 4 * m + y.1 := by
    by_cases hy : y = v₀; · subst hy; rw [glueInr_v0]; rfl
    rw [glueInr_val_of_ne M₂.two_le_n _ hy]; have := Nat.pos_of_ne_zero fun hz ↦ hy (Fin.ext hz)
    have hv0 : v₀.1 = 0 := rfl; dsimp [M₁, segAlkane]; rw [ite_eq_right (by omega)]; omega
  refine ⟨hg, ⟨treeIsoOfAdjImp (glueMolGraph M₁ M₂ u₀ v₀ hg).isTree
      (segAlkane b s (2 * m) (by omega)).isTree
      (finCongr (by change (4 * m + 1) + (4 * m + 1) - 1 = 4 * (2 * m) + 1; omega)) fun hadj ↦ ?_,
    fun z ↦ by change (0 : Fin 5) = glueAtomType M₁ M₂ v₀ z; unfold glueAtomType; split_ifs <;> rfl,
    fun _ _ _ ↦ by change (0 : Fin 19) = if hz : _ then (0 : Fin 19) else 0; split_ifs <;> rfl⟩⟩
  rcases (hadj : (glueSimpleGraph _ _ _ _ _).Adj _ _) with ⟨_, _, rfl, rfl, h⟩ | ⟨_, _, rfl, rfl, h⟩
  · exact h
  rcases (h : (segGraph b (s + m) m).Adj _ _) with ⟨hb, hp⟩ | ⟨hb, hp⟩ <;> [left; right] <;>
    exact ⟨by change 1 ≤ (glueInr _ _ _ _).1; rw [hinr]; omega, by
      change (glueInr _ _ _ _).1 = segParent b s (glueInr _ _ _ _).1; rw [hinr, hinr, hp,
        segParent_shift hm hb]⟩
private lemma block0_deg0 : molWeightedDeg (blockMolGraph 0) ⟨0, by decide⟩ = 1 := by
  rw [molWeightedDeg_apply, graphWeightedDeg_def]; change (∑ v : Fin 2, @ite ℕ
    ((⊤ : SimpleGraph (Fin 2)).Adj 0 v) (Classical.propDecidable _) (bondOrder 0) 0) = 1
  simp [SimpleGraph.top_adj, Fin.sum_univ_two, bondOrder]
private def star2Mol : MolGraph := glueMolGraph (blockMolGraph 0) (blockMolGraph 0)
  ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨rfl, by rw [block0_deg0]; decide⟩
private lemma star2Mol_constructible :
    Constructible molecularAssemblyAlgebra (mkMolGraphClass star2Mol) ∧
    assemblyIndex molecularAssemblyAlgebra (mkMolGraphClass star2Mol) ≤ 1 :=
  have hc := constructible_block molecularAssemblyAlgebra 0
  have hm := (mem_molecularAssemblyAlgebra_join_iff _ _ _).mpr ⟨_, _, _, rfl⟩
  ⟨constructible_join hc hc hm,
    (assemblyIndex_join_le hc hc hm).trans_eq (by rw [assemblyIndex_block]; rfl)⟩
private lemma star2Mol_props : (∀ z : Fin star2Mol.n, star2Mol.atomType z = 0) ∧
    (∀ e, star2Mol.bondLabel e = 0) ∧ (∀ u : Fin star2Mol.n, molWeightedDeg star2Mol u ≤ 2) ∧
    star2Mol.G.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    star2Mol.G.Adj ⟨0, by decide⟩ ⟨2, by decide⟩ := by classical
  have h0 (x : Fin 2) : (blockMolGraph 0).atomType x = 0 := by fin_cases x <;> decide
  have hbl e : star2Mol.bondLabel e = 0 := by
    induction e using Sym2.ind; change (if hz : _ then (0 : Fin 19) else 0) = 0; split_ifs <;> rfl
  refine ⟨fun z ↦ by
      change glueAtomType (blockMolGraph 0) (blockMolGraph 0) _ z = 0
      unfold glueAtomType; split_ifs <;> exact h0 _, hbl, fun u ↦ ?_,
    Or.inl ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl, by simp [blockMolGraph]⟩,
    Or.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Fin.ext (by rw [glueInr_v0]; rfl),
      Fin.ext (by rw [glueInr_val_of_ne _ _ (by decide)]; decide), by simp [blockMolGraph]⟩⟩
  rw [molWeightedDeg_apply, graphWeightedDeg_def]
  refine (Finset.sum_le_sum fun v _ ↦ show (if star2Mol.G.Adj u v then
      bondOrder (star2Mol.bondLabel s(u, v)) else 0) ≤ if v = u then 0 else 1 by
    by_cases hv : v = u <;> [simp [hv]; (by_cases ha : star2Mol.G.Adj u v <;>
      simp [hv, ha, hbl, bondOrder])]).trans_eq ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]; rfl
private lemma star4_adj (u₀ : Fin star2Mol.n) {x y : Fin 5}
    (h : (x.1 = 0 ∧ (y.1 = 1 ∨ y.1 = 2)) ∨ (x.1 = u₀.1 ∧ (y.1 = 3 ∨ y.1 = 4))) :
    (glueSimpleGraph star2Mol.two_le_n star2Mol.G star2Mol.G u₀ ⟨0, by decide⟩).Adj x y := by
  let s0 : Fin star2Mol.n := ⟨0, by decide⟩; let s1 : Fin star2Mol.n := ⟨1, by decide⟩
  let s2 : Fin star2Mol.n := ⟨2, by decide⟩; rcases h with ⟨hx, hy | hy⟩ | ⟨hx, hy | hy⟩
  exacts [Or.inl ⟨s0, s1, Fin.ext hx.symm, Fin.ext hy.symm, star2Mol_props.2.2.2.1⟩,
    Or.inl ⟨s0, s2, Fin.ext hx.symm, Fin.ext hy.symm, star2Mol_props.2.2.2.2⟩,
    Or.inr ⟨s0, s1, Fin.ext (by rw [glueInr_v0]; exact hx.symm),
      Fin.ext (by rw [glueInr_val_of_ne _ _ (by decide), hy]; decide), star2Mol_props.2.2.2.1⟩,
    Or.inr ⟨s0, s2, Fin.ext (by rw [glueInr_v0]; exact hx.symm),
      Fin.ext (by rw [glueInr_val_of_ne _ _ (by decide), hy]; decide), star2Mol_props.2.2.2.2⟩]
private lemma segAlkane_base_constructible (b : ℕ → Bool) (s : ℕ) :
    Constructible molecularAssemblyAlgebra (mkMolGraphClass (segAlkane b s 1 le_rfl)) ∧
      assemblyIndex molecularAssemblyAlgebra (mkMolGraphClass (segAlkane b s 1 le_rfl)) ≤ 2 := by
  let s0 : Fin star2Mol.n := ⟨0, by decide⟩; let s1 : Fin star2Mol.n := ⟨1, by decide⟩
  have hgl (u₀ : Fin star2Mol.n) (e : Fin 5 ≃ Fin 5)
      (he : ∀ x : Fin 5, 1 ≤ x.1 → ∀ y : Fin 5, y.1 = segParent b s x.1 →
        (glueSimpleGraph star2Mol.two_le_n star2Mol.G star2Mol.G u₀ s0).Adj (e x) (e y)) :
      Constructible molecularAssemblyAlgebra (mkMolGraphClass (segAlkane b s 1 le_rfl)) ∧
        assemblyIndex molecularAssemblyAlgebra (mkMolGraphClass (segAlkane b s 1 le_rfl)) ≤ 2 := by
    have hg : IsCompatibleGlue star2Mol star2Mol u₀ s0 :=
      ⟨(star2Mol_props.1 _).trans (star2Mol_props.1 _).symm, by
        rw [star2Mol_props.1]; have := star2Mol_props.2.2.1 u₀
        have := star2Mol_props.2.2.1 s0; change _ ≤ 4; omega⟩
    let G4 := glueMolGraph star2Mol star2Mol u₀ s0 hg
    have hiso : MolGraphIso (segAlkane b s 1 le_rfl) G4 :=
      ⟨treeIsoOfAdjImp (segAlkane b s 1 le_rfl).isTree G4.isTree e fun {z₁ z₂} h ↦
          (h : (segGraph b s 1).Adj z₁ z₂).elim
            (fun ⟨h1, h2⟩ ↦ he z₁ h1 z₂ h2) fun ⟨h1, h2⟩ ↦ (he z₂ h1 z₁ h2).symm,
        fun z ↦ by change glueAtomType star2Mol star2Mol s0 (e z) = 0
                   unfold glueAtomType; split_ifs <;> apply star2Mol_props.1,
        fun _ _ _ ↦ by change (if hz : _ then star2Mol.bondLabel _ else star2Mol.bondLabel _) =
          (0 : Fin 19); split_ifs <;> simp [star2Mol_props.2.1]⟩
    have hm := (mem_molecularAssemblyAlgebra_join_iff star2Mol star2Mol _).mpr
      ⟨u₀, s0, hg, mkMolGraphClass_eq_iff.mpr hiso⟩
    exact ⟨constructible_join star2Mol_constructible.1 star2Mol_constructible.1 hm,
      (assemblyIndex_join_le star2Mol_constructible.1 star2Mol_constructible.1 hm).trans
        (by have := star2Mol_constructible.2; omega)⟩
  by_cases hs : s = 0
  · subst hs; refine hgl s0 (Equiv.refl (Fin 5)) fun x hx y hy ↦ (star4_adj s0 ?_).symm
    have hp : segParent b 0 x.1 = 0 := by
      dsimp [segParent]; rw [show (x.1 - 1) / 4 = 0 by omega]; simp
    rw [hp] at hy; rcases (by omega : x.1 ≤ 2 ∨ 3 ≤ x.1) with h | h
    exacts [Or.inl ⟨hy, by dsimp [Equiv.refl]; omega⟩,
      Or.inr ⟨by dsimp [s0]; omega, by dsimp [Equiv.refl]; omega⟩]
  · let e : Fin 5 ≃ Fin 5 := if b s then Equiv.ofBijective ![2, 0, 1, 3, 4] (by decide)
      else Equiv.ofBijective ![4, 1, 0, 3, 2] (by decide)
    let pat : Fin 5 → ℕ := if b s then ![0, 0, 1, 2, 2] else ![0, 0, 1, 1, 2]
    refine hgl s1 e fun x hx y hy ↦ ?_; have hpar : segParent b s x.1 = pat x := by
      dsimp [segParent, pat]; rw [show (x.1 - 1) / 4 = 0 by omega, show s + 0 = s by omega]
      simp only [hs, false_or]; cases b s <;> fin_cases x <;> simp at hx ⊢
    rw [hpar] at hy; cases hb : b s <;>
      [simp only [e, pat, hb, Bool.false_eq_true, ↓reduceIte] at hy ⊢;
        simp only [e, pat, hb, ↓reduceIte] at hy ⊢] <;> fin_cases x <;> fin_cases y <;>
      simp at hx hy <;> first | exact star4_adj s1 (by dsimp [s1]; decide) |
        exact (star4_adj s1 (by dsimp [s1]; decide)).symm
private lemma segAlkane_dyadic_constructible (b : ℕ → Bool) :
    ∀ k s : ℕ, Constructible molecularAssemblyAlgebra
        (mkMolGraphClass (segAlkane b s (2 ^ k) Nat.one_le_two_pow)) ∧
      assemblyIndex molecularAssemblyAlgebra
        (mkMolGraphClass (segAlkane b s (2 ^ k) Nat.one_le_two_pow)) ≤ k + 2
  | 0, s => segAlkane_base_constructible b s | k + 1, s => by
    obtain ⟨hc₁, _⟩ := segAlkane_dyadic_constructible b k s
    obtain ⟨hc₂, _⟩ := segAlkane_dyadic_constructible b k (s + 2 ^ k)
    obtain ⟨hg, hiso⟩ := segAlkane_glue_iso b s (2 ^ k) Nat.one_le_two_pow
    rw [show segAlkane b s (2 ^ (k + 1)) Nat.one_le_two_pow = segAlkane b s (2 * 2 ^ k)
        (by have := @Nat.one_le_two_pow k; omega) by congr 1; rw [pow_succ, mul_comm]]
    have hmem := (mem_molecularAssemblyAlgebra_join_iff _ _ _).mpr
      ⟨_, _, hg, (mkMolGraphClass_eq_iff.mpr hiso).symm⟩
    exact ⟨constructible_join hc₁ hc₂ hmem, (assemblyIndex_join_le hc₁ hc₂ hmem).trans (by omega)⟩
private def segPot (b : ℕ → Bool) (v : ℕ) : ℕ := let q := (v - 1) / 4; let r := (v - 1) % 4 + 1
  if v = 0 then 0 else if q = 0 then 1 else if r = 1 then 3 * q - 1 else if r = 2 then 3 * q
  else if r = 3 then (if b q then 3 * q + 1 else 3 * q) else 3 * q + 1
private lemma segPot_segParent (b : ℕ → Bool) {v : ℕ} (hv : 1 ≤ v) :
    segPot b (segParent b 0 v) + 1 = segPot b v := by
  have := Nat.div_add_mod (v - 1) 4; have := Nat.mod_lt (v - 1) (by decide : 0 < 4)
  let p := segParent b 0 v; have := Nat.div_add_mod (p - 1) 4
  have := Nat.mod_lt (p - 1) (by decide : 0 < 4); have hp : p = segParent b 0 v := rfl
  change segPot b p + 1 = segPot b v; dsimp only [segParent] at hp; rw [zero_add] at hp
  dsimp only [segPot]; split_ifs at hp ⊢ <;> omega
private lemma segGraph_dist_eq_segPot (b : ℕ → Bool) (len : ℕ) (v : Fin (4 * len + 1)) :
    (segGraph b 0 len).dist ⟨0, by omega⟩ v = segPot b v.1 := by
  let G := segGraph b 0 len; let r0 : Fin (4 * len + 1) := ⟨0, by omega⟩
  have hlip {x y : Fin (4 * len + 1)} (h : G.Adj x y) : segPot b y.1 ≤ segPot b x.1 + 1 := by
    rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> [have := segPot_segParent b hx;
      have := segPot_segParent b hy] <;> [rw [← hy] at this; rw [← hx] at this] <;> omega
  have hwalk {x y : Fin (4 * len + 1)} (w : G.Walk x y) :
      segPot b y.1 ≤ segPot b x.1 + w.length := by
    induction w with | nil => simp | @cons _ _ _ hadj _ _ => have := hlip hadj; simp; omega
  obtain ⟨w_min, hw_min⟩ := ((segGraph_isTree b 0 len).connected r0 v).exists_walk_length_eq_dist
  have hlb := hwalk w_min; rw [hw_min, show segPot b r0.1 = 0 from rfl, zero_add] at hlb
  have hub (m : ℕ) (hm : m < 4 * len + 1) : G.dist r0 ⟨m, hm⟩ ≤ segPot b m :=
    Nat.strongRecOn m (fun k ih hk ↦ if hk0 : k = 0 then by subst hk0; simp [r0, segPot] else by
      have hk1 := Nat.pos_of_ne_zero hk0; have hp_lt := segParent_lt (b := b) (s := 0) hk1
      obtain ⟨wp, hwp⟩ := ((segGraph_isTree b 0 len).connected r0
        ⟨segParent b 0 k, hp_lt.trans hk⟩).exists_walk_length_eq_dist
      have hs : G.dist r0 ⟨k, hk⟩ ≤ wp.length + 1 := (SimpleGraph.dist_le (wp.concat
        (Or.inr ⟨hk1, rfl⟩ : G.Adj ⟨segParent b 0 k, _⟩ ⟨k, hk⟩))).trans_eq (wp.length_concat _)
      change wp.length = G.dist r0 ⟨segParent b 0 k, hp_lt.trans hk⟩ at hwp
      have := ih _ hp_lt (hp_lt.trans hk); have := segPot_segParent b hk1; omega) hm
  exact le_antisymm (hub v.1 v.2) hlb
private lemma segPot_eq_three_mul_add_two_iff (b : ℕ → Bool) (v j : ℕ) :
    segPot b v = 3 * j + 2 ↔ v = 4 * j + 5 := by
  by_cases hv : v = 0; · subst hv; simp [segPot]
  have h1 := Nat.div_add_mod (v - 1) 4; have h2 := Nat.mod_lt (v - 1) (by decide : 0 < 4)
  dsimp only [segPot]; simp only [hv, ↓reduceIte]
  generalize (v - 1) / 4 = q at h1 ⊢; generalize (v - 1) % 4 = r at h1 h2 ⊢
  cases b q <;> split_ifs <;> omega
private def extendAlkaneBits {k : ℕ} (β : Fin (2 ^ k - 1) → Bool) (t : ℕ) : Bool :=
  if h : 1 ≤ t ∧ t - 1 < 2 ^ k - 1 then β ⟨t - 1, h.2⟩ else false
/-- Concrete dyadic pure `C-C` alkane tree of size `4 * 2 ^ k` indexed by bit vector `β`. -/
def dyadicAlkane (k : ℕ) (β : Fin (2 ^ k - 1) → Bool) : MolGraph :=
  segAlkane (extendAlkaneBits β) 0 (2 ^ k) Nat.one_le_two_pow
@[simp] theorem dyadicAlkane_n (k : ℕ) (β : Fin (2 ^ k - 1) → Bool) :
    (dyadicAlkane k β).n = 4 * 2 ^ k + 1 := by rfl
/-- Distinct bit vectors `β₁ ≠ β₂` yield non-isomorphic dyadic alkane trees in `MolGraphClass`. -/
theorem mkMolGraphClass_dyadicAlkane_injective (k : ℕ) :
    Function.Injective (fun β : Fin (2 ^ k - 1) → Bool ↦ mkMolGraphClass (dyadicAlkane k β)) := by
  intro β₁ β₂ heq; obtain ⟨e, _, _⟩ := mkMolGraphClass_eq_iff.mp heq
  let e' : segGraph (extendAlkaneBits β₁) 0 (2 ^ k) ≃g segGraph (extendAlkaneBits β₂) 0 (2 ^ k) := e
  have hp₁ := segGraph_deg_props (extendAlkaneBits β₁) 0 (2 ^ k) Nat.one_le_two_pow
  have hp₂ := segGraph_deg_props (extendAlkaneBits β₂) 0 (2 ^ k) Nat.one_le_two_pow
  let r0 : Fin (4 * 2 ^ k + 1) := ⟨0, by omega⟩; have he0 : e' r0 = r0 := by
    have hd := graphWeightedDeg_iso (b₁ := fun _ ↦ 0) (b₂ := fun _ ↦ 0) e' (fun _ _ _ ↦ rfl) r0
    rw [hp₁.2.1 rfl] at hd; by_contra hne
    have := hp₂.2.2.2.2.1 (e' r0) fun hz ↦ hne (Fin.ext hz); omega
  ext j; have hj_lt : j.1 + 1 < 2 ^ k := by have := j.2; have := @Nat.one_le_two_pow k; omega
  let vj : Fin (4 * 2 ^ k + 1) := ⟨4 * (j.1 + 1) + 1, by omega⟩; have hevj : e' vj = vj := by
    have hdist := e'.dist_eq r0 vj; rw [he0] at hdist
    rw [segGraph_dist_eq_segPot _ (2 ^ k) (e' vj), segGraph_dist_eq_segPot _ (2 ^ k) vj,
      (segPot_eq_three_mul_add_two_iff _ vj.1 j.1).mpr (by dsimp [vj]; omega)] at hdist
    exact Fin.ext ((segPot_eq_three_mul_add_two_iff _ (e' vj).1 j.1).mp hdist)
  have hdeg := graphWeightedDeg_iso (b₁ := fun _ ↦ 0) (b₂ := fun _ ↦ 0) e' (fun _ _ _ ↦ rfl) vj
  rw [hevj, hp₂.2.2.2.2.2 (j.1 + 1) hj_lt (by omega),
    hp₁.2.2.2.2.2 (j.1 + 1) hj_lt (by omega)] at hdeg
  have hb_eq (β : Fin (2 ^ k - 1) → Bool) : extendAlkaneBits β (0 + (j.1 + 1)) = β j := by
    dsimp [extendAlkaneBits]; rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩)]
    exact congrArg β (Fin.ext (by dsimp; omega))
  change (if extendAlkaneBits β₂ (0 + (j.1 + 1)) then 2 else 3) =
    if extendAlkaneBits β₁ (0 + (j.1 + 1)) then 2 else 3 at hdeg
  rw [hb_eq β₁, hb_eq β₂] at hdeg; cases h1 : β₁ j <;> cases h2 : β₂ j <;> simp_all
/-- At dyadic pure `C-C` size `4 * 2 ^ k`, the depth-`(k + 2)` fiber in
`molecularAssemblyAlgebra` has at least `2 ^ (2 ^ k - 1)` distinct alkane classes. -/
theorem two_pow_le_ncard_dyadic_subDepthFiber (k : ℕ) : 2 ^ (2 ^ k - 1) ≤
    (subDepthFiber molecularAssemblyAlgebra molComp (k + 2) (Pi.single 0 (4 * 2 ^ k))).ncard := by
  let α : Fin 19 → ℕ := Pi.single 0 (4 * 2 ^ k)
  have hfin_sub : (subDepthFiber molecularAssemblyAlgebra molComp (k + 2) α).Finite :=
    (fiber_molComp_finite_and_ncard_le (s := 4 * 2 ^ k) (by have := @Nat.one_le_two_pow k; omega)
      (by rw [mem_compSlice]; simp [α])).1.subset
      fun _ hC ↦ ((mem_subDepthFiber_iff _ _ _ _ _).mp hC).1
  let f : (Fin (2 ^ k - 1) → Bool) → MolGraphClass := fun β ↦ mkMolGraphClass (dyadicAlkane k β)
  have hsub : Set.range f ⊆ subDepthFiber molecularAssemblyAlgebra molComp (k + 2) α := by
    rintro _ ⟨β, rfl⟩; rw [mem_subDepthFiber_iff]
    obtain ⟨hc, hai⟩ := segAlkane_dyadic_constructible (extendAlkaneBits β) k 0
    exact ⟨by rw [molComp_mk, rawMolComp_pure_cc (dyadicAlkane k β) rfl, dyadicAlkane_n]; simp [α],
      hc, hai⟩
  exact (by rw [Set.ncard_range_of_injective (mkMolGraphClass_dyadicAlkane_injective k),
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] :
    (Set.range f).ncard = 2 ^ (2 ^ k - 1)) ▸ Set.ncard_le_ncard hsub hfin_sub
/-- **Exact Growth Exponent** (`\label{cor:molecular-exponent}`): `rhoSeq` converges to
`Real.log 2` along `Filter.atTop` and `growthExponent molecularAssemblyAlgebra = Real.log 2`. -/
theorem molecular_growth_exponent_eq_log_two :
    Filter.Tendsto (rhoSeq (growthFunction molecularAssemblyAlgebra)) Filter.atTop
        (nhds (Real.log 2)) ∧
      growthExponent molecularAssemblyAlgebra = Real.log 2 := by
  let α : ℕ → (Fin 19 → ℕ) := fun k ↦ Pi.single 0 (4 * 2 ^ k)
  let γ_min : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 8)
  have hmain := exact_growth_exponent_of_efficient_fiber molecularAssemblyAlgebra molecularSchema
    (by decide : 1 ≤ 19) molecularAssemblyAlgebra_join_finite isCompositionMorphism_molComp
    ⟨1900, fun a s hs β hβ ↦ molecular_subDepthFiber_upper_bound a hs hβ⟩ (d := 4) (C := 2)
    (by decide : 0 < 4) (γ_min := γ_min)
    (Real.one_lt_rpow one_lt_two (by norm_num : (0 : ℝ) < 1 / 8)) α ?_
  · exact ⟨hmain.2.1, hmain.2.2⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hsz : totalSize (α k) = 4 * 2 ^ k := by simp [totalSize_def, α]
    refine ⟨hsz, ?_, ?_⟩
    · rw [Finset.sum_eq_single 0 (fun _ _ hj ↦ by simp [α, Pi.single_eq_of_ne hj]) (by simp),
        show linearCoeff molecularSchema 0 = -1 / 2 by
          rw [← linearCoeffRat_cast, molecularSchema_linearCoeffRat_eq,
            molecularCoeffRatList_def]; norm_num,
        show α k 0 = 4 * 2 ^ k from Pi.single_eq_same 0 _]
      have : (0 : ℝ) < ((4 * 2 ^ k : ℕ) : ℝ) := by positivity
      linarith
    · rw [hsz]; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have h8 : γ_min ^ (8 : ℕ) = 2 := by
        dsimp [γ_min]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
      have hle : 2 ^ k' ≤ 2 ^ (k' + 1) - 1 := by
        have := @Nat.one_le_two_pow k'; rw [pow_succ]; omega
      rw [show 4 * 2 ^ (k' + 1) = 8 * 2 ^ k' by rw [pow_succ]; ring, pow_mul, h8]
      exact (pow_le_pow_right₀ one_le_two hle).trans
        (by exact_mod_cast two_pow_le_ncard_dyadic_subDepthFiber (k' + 1))
end DyadicAlkaneExponent

/-! ### 4. Molecular Complexity Bounds, Zombie-Free vs. Stars-and-Bars, and Constraints -/
section BoundsAndConstraints
/-- Stars-and-bars bound `∑_{S = 1}^{2 ^ a} C(S + 18, 18) * γ ^ S` (`\label{sec:comparison}`). -/
noncomputable def naiveMolBound (γ : ℝ) (a : ℕ) : ℝ :=
  ∑ S ∈ Finset.Icc 1 (2 ^ a), (((S + 18).choose 18 : ℕ) : ℝ) * γ ^ S
theorem naiveMolBound_apply (γ : ℝ) (a : ℕ) : naiveMolBound γ a =
    ∑ S ∈ Finset.Icc 1 (2 ^ a), (((S + 18).choose 18 : ℕ) : ℝ) * γ ^ S := by rfl
theorem naiveMolBound_def (γ : ℝ) (a : ℕ) : naiveMolBound γ a =
    ∑ S ∈ Finset.Icc 1 (2 ^ a), (((S + 18).choose 18 : ℕ) : ℝ) * γ ^ S := by rfl
/-- Zombie-free bound `∑_{S = 1}^{2 ^ a} E_P(S) * γ ^ S` (`\label{sec:comparison}`). -/
noncomputable def zombieFreeMolBound (γ : ℝ) (a : ℕ) : ℝ :=
  ∑ S ∈ Finset.Icc 1 (2 ^ a), (feasibleCount molecularSchema S : ℝ) * γ ^ S
@[simp] theorem zombieFreeMolBound_apply (γ : ℝ) (a : ℕ) : zombieFreeMolBound γ a =
    ∑ S ∈ Finset.Icc 1 (2 ^ a), (feasibleCount molecularSchema S : ℝ) * γ ^ S := by rfl
theorem zombieFreeMolBound_def (γ : ℝ) (a : ℕ) : zombieFreeMolBound γ a =
    ∑ S ∈ Finset.Icc 1 (2 ^ a), (feasibleCount molecularSchema S : ℝ) * γ ^ S := by rfl
/-- At every assembly depth `a : ℕ`, `reachableSet molecularAssemblyAlgebra a` is finite. -/
theorem molecular_reachableSet_finite (a : ℕ) : (reachableSet molecularAssemblyAlgebra a).Finite :=
  finite_reachableSet_of_finite_join molecularAssemblyAlgebra molecularAssemblyAlgebra_join_finite a
/-- Individual complexity bounds (`\label{cor:cronin}` (1)): `⌈log₂ S(C)⌉ ≤ AI(C) ≤ S(C) - 1`. -/
theorem molecular_individual_complexity_bounds {C : MolGraphClass}
    (hC : Constructible molecularAssemblyAlgebra C) :
    Nat.clog 2 (totalSize (molComp C)) ≤ assemblyIndex molecularAssemblyAlgebra C ∧
      assemblyIndex molecularAssemblyAlgebra C ≤ totalSize (molComp C) - 1 :=
  individual_complexity_bounds isCompositionMorphism_molComp hC
/-- Labelled lower bound (`\label{cor:cronin}` (2)): `a ^ 2 * log 2 - a * log 2 ≤ log N(a)`. -/
theorem labelledMolecular_growthFunction_lower_bound (a : ℕ) :
    19 * (∏ i ∈ Finset.range a, (2 ^ i + 1) ^ 2) ≤ growthFunction (labelledVertexIdAlgebra 19) a ∧
      19 * 2 ^ (a * (a - 1)) ≤ growthFunction (labelledVertexIdAlgebra 19) a ∧
      (a : ℝ) ^ 2 * Real.log 2 - (a : ℝ) * Real.log 2 ≤
        Real.log (growthFunction (labelledVertexIdAlgebra 19) a : ℝ) :=
  labelledVertexIdAlgebra_growthFunction_lower_bound (by decide : 1 ≤ 19) a
/-- **Zombie-Free Growth Ceiling** (`\label{cor:cronin}` (3), `\label{thm:zombie}`):
`(growthFunction molecularAssemblyAlgebra a : ℝ) ≤ zombieFreeMolBound 1900 a`. -/
theorem molecular_growthFunction_le_zombieFreeMolBound (a : ℕ) :
    (growthFunction molecularAssemblyAlgebra a : ℝ) ≤ zombieFreeMolBound 1900 a :=
  let hr := refined_growth_bound molecularSchema (2 ^ a) (growthFunction molecularAssemblyAlgebra a)
    (fun α ↦ (subDepthFiber molecularAssemblyAlgebra molComp a α).ncard) (fun S ↦ 1900 ^ S) 1900
    (growthFunction_eq_sum_compSlice isCompositionMorphism_molComp
      (molecular_reachableSet_finite a)).le
    (fun _ _ _ _ hz ↦ by rw [subDepthFiber_molComp_eq_empty_of_isZombie a hz, Set.ncard_empty])
    (fun _ hS _ hα ↦
      have hf := fiber_molComp_finite_and_ncard_le (Finset.mem_Icc.mp hS).1
        (mem_compSlice.mpr ((mem_feasibleSlice molecularSchema).mp hα).1)
      (Set.ncard_le_ncard (fun _ hC ↦ ((mem_subDepthFiber_iff _ _ _ _ _).mp hC).1) hf.1).trans hf.2)
    (fun _ _ ↦ by push_cast; rfl); hr.1.trans hr.2
/-- Strict positivity of `zombieCount molecularSchema 2` witnessed by `(O=S)₂`. -/
theorem zombieCount_molecularSchema_two_pos : 0 < zombieCount molecularSchema 2 := by
  rw [zombieCount_def, Finset.card_pos]
  exact ⟨Pi.single 17 2, Finset.mem_filter.mpr ⟨by rw [mem_compSlice]; simp, soDouble_isZombie⟩⟩
/-- Non-strict comparison `zombieFreeMolBound γ a ≤ naiveMolBound γ a` for `0 ≤ γ`. -/
theorem zombieFreeMolBound_le_naiveMolBound {γ : ℝ} (hγ : 0 ≤ γ) (a : ℕ) :
    zombieFreeMolBound γ a ≤ naiveMolBound γ a :=
  (sum_feasibleCount_mul_pow_le_naive (by decide : 0 < 19) molecularSchema (2 ^ a) hγ).1
/-- Strict inequality `zombieFreeMolBound γ a < naiveMolBound γ a` (`\label{sec:comparison}`). -/
theorem zombieFreeMolBound_lt_naiveMolBound {γ : ℝ} (hγ : 0 < γ) {a : ℕ} (ha : 1 ≤ a) :
    zombieFreeMolBound γ a < naiveMolBound γ a :=
  (sum_feasibleCount_mul_pow_le_naive (by decide : 0 < 19) molecularSchema (2 ^ a) hγ.le).2 hγ
    ⟨2, Finset.mem_Icc.mpr ⟨by decide, Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha⟩,
      zombieCount_molecularSchema_two_pos⟩
private lemma tendsto_iterated_log_of_pow_sandwich {γ : ℝ} (hγ : 1 < γ) {F : ℕ → ℝ}
    (hlo : ∀ a, γ ^ (2 ^ a) ≤ F a) (hhi : ∀ a, F a ≤ ((2 ^ a + 1 : ℕ) : ℝ) ^ 19 * γ ^ (2 ^ a)) :
    Filter.Tendsto (fun a : ℕ ↦ Real.log (Real.log (F a)) / (a : ℝ))
      Filter.atTop (nhds (Real.log 2)) := by
  let c₁ := Real.log γ; let c₂ := 19 + Real.log γ; have hc₁ : 0 < c₁ := Real.log_pos hγ
  have h1 a : (2 : ℝ) ^ a * c₁ ≤ Real.log (F a) := by
    simpa [c₁, Real.log_pow] using Real.log_le_log (by positivity) (hlo a)
  have h2 a : Real.log (F a) ≤ (2 : ℝ) ^ a * c₂ := (Real.log_le_log ((by positivity :
      (0 : ℝ) < γ ^ (2 ^ a)).trans_le (hlo a)) (hhi a)).trans <| by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ a + 1)
    push_cast; dsimp [c₂]; linarith
  have hlim c : Filter.Tendsto (fun a : ℕ ↦ c / (a : ℝ) + Real.log 2) Filter.atTop
      (nhds (Real.log 2)) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add_const (Real.log 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (Real.log c₁))
    (hlim (Real.log c₂)) ?_ ?_ <;> filter_upwards [Filter.eventually_ge_atTop 1] with a ha <;>
    [have h := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ a * c₁) (h1 a);
      have h := Real.log_le_log ((by positivity : 0 < (2 : ℝ) ^ a * c₁).trans_le (h1 a)) (h2 a)] <;>
    · have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
      have := div_le_div_of_nonneg_right h ha0.le
      rw [add_div, mul_div_cancel_left₀ _ ha0.ne'] at this; linarith
private lemma pow_le_zombieFree_and_naive_le {γ : ℝ} (hγ : 1 < γ) (a : ℕ) :
    γ ^ (2 ^ a) ≤ zombieFreeMolBound γ a ∧
      naiveMolBound γ a ≤ ((2 ^ a + 1 : ℕ) : ℝ) ^ 19 * γ ^ (2 ^ a) := by classical
  have hsum_ch : ∑ S ∈ Finset.Icc 1 (2 ^ a), (S + 18).choose 18 ≤ (2 ^ a + 1) ^ 19 := by
    simp_rw [show ∀ S, (S + 18).choose 18 = (compSlice 19 S).card from fun S ↦ by
      rw [card_compSlice_eq_choose (by decide : 0 < 19) S, show S + 19 - 1 = S + 18 by omega]]
    rw [← Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((mem_compSlice.mp h₁).symm.trans (mem_compSlice.mp h₂))]
    exact (Finset.card_le_card fun α hα ↦ by
      obtain ⟨S, hS, hαS⟩ := Finset.mem_biUnion.mp hα
      exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
          (mem_compSlice.mp hαS)).trans (Finset.mem_Icc.mp hS).2).trans_eq (by simp)
  have h1le : 1 ≤ feasibleCount molecularSchema (2 ^ a) := Finset.card_pos.mpr ⟨Pi.single 0 (2 ^ a),
    (mem_feasibleSlice molecularSchema).mpr ⟨by simp, allCC_isValenceFeasible _⟩⟩
  refine ⟨(le_mul_of_one_le_left (by positivity) (by exact_mod_cast h1le)).trans
    (zombieFreeMolBound_def γ a ▸ Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_Icc.mpr ⟨Nat.one_le_two_pow, le_rfl⟩)), ?_⟩
  exact naiveMolBound_def γ a ▸ ((Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hγ.le (Finset.mem_Icc.mp hS).2) (Nat.cast_nonneg _)).trans_eq
    (Finset.sum_mul _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hsum_ch) (by positivity))
/-- **Doubly-Exponential Exponent of `zombieFreeMolBound`** (`\label{cor:zombies-cronin}` (3)):
`1 < γ → log (log (zombieFreeMolBound γ a)) / a → Real.log 2`. -/
theorem tendsto_zombieFreeMolBound_exponent {γ : ℝ} (hγ : 1 < γ) :
    Filter.Tendsto (fun a : ℕ ↦ Real.log (Real.log (zombieFreeMolBound γ a)) / (a : ℝ))
      Filter.atTop (nhds (Real.log 2)) :=
  tendsto_iterated_log_of_pow_sandwich hγ (fun a ↦ (pow_le_zombieFree_and_naive_le hγ a).1)
    fun a ↦ (zombieFreeMolBound_le_naiveMolBound (zero_le_one.trans hγ.le) a).trans
      (pow_le_zombieFree_and_naive_le hγ a).2
/-- **Doubly-Exponential Exponent of `naiveMolBound`** (`\label{sec:comparison}`,
`\label{rem:exponent-gap}`): `1 < γ → log (log (naiveMolBound γ a)) / a → Real.log 2`. -/
theorem tendsto_naiveMolBound_exponent {γ : ℝ} (hγ : 1 < γ) :
    Filter.Tendsto (fun a : ℕ ↦ Real.log (Real.log (naiveMolBound γ a)) / (a : ℝ))
      Filter.atTop (nhds (Real.log 2)) :=
  tendsto_iterated_log_of_pow_sandwich hγ (fun a ↦ (pow_le_zombieFree_and_naive_le hγ a).1.trans
    (zombieFreeMolBound_le_naiveMolBound (zero_le_one.trans hγ.le) a))
    fun a ↦ (pow_le_zombieFree_and_naive_le hγ a).2
/-- Embedding of the `10` single-bond types (`bondOrder i = 1`) into `Fin 19`. -/
def singleBondEmb : Fin 10 ↪ Fin 19 := ⟨![0, 1, 2, 3, 4, 5, 6, 8, 9, 11], by decide⟩
/-- Embedding of the `8` double-bond types (`bondOrder i = 2`) into `Fin 19`. -/
def doubleBondEmb : Fin 8 ↪ Fin 19 := ⟨![7, 10, 12, 14, 15, 16, 17, 18], by decide⟩
/-- Embedding of the unique triple-bond type (`bondOrder i = 3`, `C≡C`) into `Fin 19`. -/
def tripleBondEmb : Fin 1 ↪ Fin 19 := ⟨![13], by decide⟩
/-- `Set.range singleBondEmb` is precisely the single-bond locus `{i | bondOrder i = 1}`. -/
theorem range_singleBondEmb : Set.range singleBondEmb = {i : Fin 19 | bondOrder i = 1} := by
  ext i; simp only [Set.mem_range, Set.mem_ofPred_eq]; fin_cases i <;> decide
/-- `Set.range doubleBondEmb` is precisely the double-bond locus `{i | bondOrder i = 2}`. -/
theorem range_doubleBondEmb : Set.range doubleBondEmb = {i : Fin 19 | bondOrder i = 2} := by
  ext i; simp only [Set.mem_range, Set.mem_ofPred_eq]; fin_cases i <;> decide
/-- `Set.range tripleBondEmb` is precisely the triple-bond locus `{i | bondOrder i = 3}`. -/
theorem range_tripleBondEmb : Set.range tripleBondEmb = {i : Fin 19 | bondOrder i = 3} := by
  ext i; simp only [Set.mem_range, Set.mem_ofPred_eq]; fin_cases i <;> decide
/-- **Molecular Block-Matroid Rank and Chemical Rules** (`\label{cor:cronin}` (4)). -/
theorem molecular_blockMatroid_rank_add_rules {N : ℕ} (C : Fin N → MolGraphClass) :
    (blockMatroid (molComp ∘ C)).rank +
      Module.finrank ℚ (LinearMap.ker ((compositionMatrixRat (molComp ∘ C))ᵀ).mulVecLin) = 19 :=
  blockMatroid_rank_add_ker_eq (molComp ∘ C)
/-- **Constrained Molecular Growth** (`\label{cor:cronin}` (4), `\label{thm:constrained}`). -/
theorem molecular_constrained_growth_upper_bound {m' : ℕ} (ι : Fin m' ↪ Fin 19) (hm' : 1 ≤ m')
    (a : ℕ) : growthFunction (molecularAssemblyAlgebra.restrictBlocks ι) a ≤
        growthFunction molecularAssemblyAlgebra a ∧
      (growthFunction (molecularAssemblyAlgebra.restrictBlocks ι) a : ℝ) ≤
        ((2 ^ a + 1 : ℕ) : ℝ) ^ m' * (1900 : ℝ) ^ (2 ^ a) ∧
      Real.log (growthFunction (molecularAssemblyAlgebra.restrictBlocks ι) a : ℝ) ≤
        (2 : ℝ) ^ a * Real.log ((m' : ℝ) * 1900) + (m' : ℝ) * Real.log ((2 ^ a + 1 : ℕ) : ℝ) :=
  let hfin := molecular_reachableSet_finite a
  let ⟨_, _, hp, hl⟩ := constrained_growth_upper_bound molecularAssemblyAlgebra ι hm'
    (hfin.subset (reachableSet_restrictBlocks_subset molecularAssemblyAlgebra ι a))
    isCompositionMorphism_molComp fun _ hs _ _ ↦ (Nat.cast_le.mpr
      (subDepthFiber_restrictBlocks_ncard_le molecularAssemblyAlgebra isCompositionMorphism_molComp
        ι hfin _)).trans (molecular_subDepthFiber_upper_bound a (Finset.mem_Icc.mp hs).1 (by
          rwa [mem_compSlice, ← totalSize_def, totalSize_extendComp,
            totalSize_def, ← mem_compSlice]))
  ⟨growthFunction_restrictBlocks_le molecularAssemblyAlgebra ι hfin, hp, hl⟩
/-- Sub-ensemble block-matroid rank bound (`\label{cor:cronin}` (4)). -/
theorem molecular_restricted_ensemble_rank_le {m' N N' : ℕ} (ι : Fin m' ↪ Fin 19)
    (C : Fin N → MolGraphClass) (f : Fin N' → Fin N)
    (hcons : ∀ j : Fin N', Constructible (molecularAssemblyAlgebra.restrictBlocks ι) (C (f j))) :
    (blockMatroid fun j k ↦ molComp (C (f j)) (ι k)).rank ≤
        ((blockMatroid (molComp ∘ C)) ↾ Set.range ι).rank ∧
      ((blockMatroid (molComp ∘ C)) ↾ Set.range ι).rank ≤ (blockMatroid (molComp ∘ C)).rank :=
  ⟨blockMatroid_restrictBlocks_ensemble_rank_le isCompositionMorphism_molComp hcons,
    blockMatroid_restrict_rank_le (molComp ∘ C) (Set.range ι)⟩
private lemma blockMatroid_molecularBlocks_restrict_rank (B : Set (Fin 19)) :
    ((blockMatroid (molComp ∘ molecularAssemblyAlgebra.blocks)) ↾ B).rank = B.ncard := by classical
  have _ : Fintype B := Fintype.ofFinite B
  have hind : (blockMatroid (molComp ∘ molecularAssemblyAlgebra.blocks)).Indep B := by
    rw [blockMatroid_indep_iff, Fintype.linearIndependent_iff]; intro g hsum x
    have hx := congrFun hsum x.1
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, compositionMatrixRat_apply,
      Function.comp_apply, isCompositionMorphism_molComp.1, smul_eq_mul, Pi.zero_apply] at hx
    rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [Subtype.coe_ne_coe.mpr hy]) (by simp),
      Pi.single_eq_same] at hx; simpa using hx
  exact (Matroid.isBase_iff_maximal_indep.mpr ⟨Matroid.restrict_indep_iff.mpr ⟨hind, Subset.rfl⟩,
    fun _ hJ _ ↦ (Matroid.restrict_indep_iff.mp hJ).2⟩).ncard_eq_rank.symm
/-- Exact block-matroid ranks (`19`, `10`, `8`, `1`) of blocks (`\label{cor:cronin}` (4)). -/
theorem molecular_blocks_bondOrder_restrict_ranks :
    (blockMatroid (molComp ∘ molecularAssemblyAlgebra.blocks)).rank = 19 ∧
      ((blockMatroid (molComp ∘ molecularAssemblyAlgebra.blocks)) ↾ Set.range singleBondEmb).rank
        = 10 ∧
      ((blockMatroid (molComp ∘ molecularAssemblyAlgebra.blocks)) ↾ Set.range doubleBondEmb).rank
        = 8 ∧
      ((blockMatroid (molComp ∘ molecularAssemblyAlgebra.blocks)) ↾ Set.range tripleBondEmb).rank
        = 1 :=
  let hu : (blockMatroid (molComp ∘ molecularAssemblyAlgebra.blocks)) ↾ Set.univ =
      blockMatroid (molComp ∘ molecularAssemblyAlgebra.blocks) :=
    Matroid.ext_indep rfl fun _ _ ↦ by simp [Matroid.restrict_indep_iff]
  let hr := blockMatroid_molecularBlocks_restrict_rank
  ⟨by rw [← hu, hr, Set.ncard_univ, Nat.card_fin],
   by rw [hr, Set.ncard_range_of_injective singleBondEmb.injective, Nat.card_fin],
   by rw [hr, Set.ncard_range_of_injective doubleBondEmb.injective, Nat.card_fin],
   by rw [hr, Set.ncard_range_of_injective tripleBondEmb.injective, Nat.card_fin]⟩
end BoundsAndConstraints
end Papers.arxiv_2606_21363
