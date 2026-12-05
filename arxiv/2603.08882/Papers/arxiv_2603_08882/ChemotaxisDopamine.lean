module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinni Lin, Fernando Antoneli, Yangyang
   Wang, "Automated Classification of Homeostasis Structure in Input-Output Networks",
   arXiv:2603.08882 (v1), https://arxiv.org/abs/2603.08882v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Homeostasis.Basic
public import PaperLib.Dynamics.Homeostasis.BlockIrreducibility
public import PaperLib.Dynamics.Homeostasis.CoreReduction
public import PaperLib.Dynamics.Homeostasis.CycleSeparation
public import PaperLib.Dynamics.Homeostasis.Factorization
public import PaperLib.Dynamics.Homeostasis.MultipleInput
public import Papers.arxiv_2603_08882.AugmentedMISO
public import Papers.arxiv_2603_08882.InputEqOutput

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases

/-!
# *E. coli* Chemotaxis and Dopamine Multiple-Input Network Case Studies

Formalizes Subsections 4.2, 4.3, and
Appendix B of Xinni Lin, Fernando Antoneli, and Yangyang Wang,
*Automated Classification of Homeostasis Structure in Input-Output Networks* (`arXiv:2603.08882v1`),
under standard Lean axioms:

1. ***E. coli* chemotaxis**: MWC activity
   `mwcFreeEnergy`/`mwcPhi`, 4-node `chemotaxisDigraph`, 5-node `chemotaxisAugDigraph`, exact 2
   `ιo`-simple paths and 3 homeostasis blocks (`A₁ = {b_p}`, `L'(L, a_p) = {L, m, a_p}`,
   `L'(a_p, y_p) = {a_p, y_p}`), determinant factorization and block irreducibility, analytic proof
   that the counterweight block vanishes identically at every equilibrium while the other two stay
   nonzero, and a linearly stable perfect-homeostasis witness on `Set.Ici 0`.
2. **10-node Dopamine network (`\label{eq:DA-admissible}`, Appendix B)**: `dopamineAugDigraph` on
   `Fin 10`, exclusion of `DAT`, enumeration of all 8 `ιo`-simple paths, super-simple chain
   `TH < L-dopa < cDa < vDa < eDa`, cycle attachment of `tyrpool` to `L'(TH, L-dopa)`, and Appendix
   B factorization `det H_core = - f_{6,5} f_{7,6} f_{10,7} det B₁` with block irreducibility.
-/

public section

namespace Papers.arxiv_2603_08882

open Dynamics Filter Finset Function Matrix Relation
open scoped Topology

section Helpers

private def enumPathsFinAux {n : ℕ} (adj : Fin n → Fin n → Bool) (o : Fin n) :
    ℕ → Fin n → List (Fin n) → List (List (Fin n))
  | 0, u, _ => if u == o then [[o]] else []
  | k + 1, u, vis => if u == o then [[o]] else (List.finRange n).flatMap fun w ↦
      if adj u w && !vis.contains w && w != u then
        (enumPathsFinAux adj o k w (u :: vis)).map (u :: ·) else []

private lemma enumPathsFinAux_sound {n : ℕ} {adj : Fin n → Fin n → Bool} {D : Digraph (Fin n)}
    (hadj : ∀ a b, D.Adj a b ↔ adj a b = true) (o : Fin n) :
    ∀ k u vis {P}, u ∉ vis → P ∈ enumPathsFinAux adj o k u vis →
      D.IsDirectedPathFromTo P u o ∧ ∀ x ∈ P, x ∉ vis
  | k, u, vis, _, hu, hm => by
    have hbase : ∀ {P}, P = [o] → u = o →
        D.IsDirectedPathFromTo P u o ∧ ∀ x ∈ P, x ∉ vis := fun h1 h2 ↦
      h1 ▸ h2 ▸ ⟨⟨Digraph.isDirectedPath_singleton D u, rfl, rfl⟩, by simp [hu]⟩
    cases k with
    | zero =>
      simp only [enumPathsFinAux, beq_iff_eq] at hm; split_ifs at hm with huo
      · exact hbase (List.mem_singleton.mp hm) huo
      · simp at hm
    | succ k =>
      simp only [enumPathsFinAux, beq_iff_eq] at hm; split_ifs at hm with huo
      · exact hbase (List.mem_singleton.mp hm) huo
      · rw [List.mem_flatMap] at hm; obtain ⟨w, _, hw⟩ := hm; split_ifs at hw with hc
        · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not, bne_iff_ne, ← hadj] at hc
          obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hw
          obtain ⟨hQp, hQd⟩ := enumPathsFinAux_sound hadj o k w (u :: vis)
            (by simp [hc.1.2, hc.2]) hQ
          rcases Q with _ | ⟨y, qs⟩; · exact absurd rfl hQp.1.1
          obtain rfl : y = w := Option.some.inj hQp.2.1
          exact ⟨⟨⟨by simp, List.nodup_cons.mpr ⟨fun h ↦ hQd u h List.mem_cons_self, hQp.1.2.1⟩,
            List.isChain_cons_cons.mpr ⟨hc.1.1, hQp.1.2.2⟩⟩, rfl, hQp.2.2⟩, fun x hx ↦
              (List.mem_cons.mp hx).elim (· ▸ hu) fun hxQ ↦ hQd x hxQ ∘ List.mem_cons_of_mem u⟩
        · simp at hw

private lemma enumPathsFinAux_complete {n : ℕ} {adj : Fin n → Fin n → Bool} {D : Digraph (Fin n)}
    (hadj : ∀ a b, D.Adj a b ↔ adj a b = true) (o : Fin n) :
    ∀ k u vis {P}, D.IsDirectedPathFromTo P u o → (∀ x ∈ P, x ∉ vis) → P.length ≤ k + 1 →
      P ∈ enumPathsFinAux adj o k u vis
  | k, u, vis, P, hP, hdisj, hlen => by
    rcases P with _ | ⟨x, tail⟩; · exact absurd rfl hP.1.1
    obtain rfl : x = u := Option.some.inj hP.2.1; by_cases huo : x = o
    · subst o; rcases tail with _ | ⟨w, rest⟩
      · cases k <;> simp [enumPathsFinAux]
      · have hl : (x :: w :: rest).getLast (by simp) = x :=
          Option.some.inj ((List.getLast?_eq_some_getLast (by simp)).symm.trans hP.2.2)
        have hc := List.getLast_cons (l := w :: rest) (a := x) (by simp)
        exact absurd (hl.symm ▸ hc ▸ List.getLast_mem (by simp)) (List.nodup_cons.mp hP.1.2.1).1
    · rcases tail with _ | ⟨w, rest⟩; · exact absurd (Option.some.inj hP.2.2) huo
      rcases k with _ | k; · simp at hlen
      simp only [enumPathsFinAux, beq_iff_eq]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h huo]
      rw [List.mem_flatMap]
      have hnd := List.nodup_cons.mp hP.1.2.1; have hch := List.isChain_cons_cons.mp hP.1.2.2
      have hc : (adj x w && !vis.contains w && w != x) = true := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not, bne_iff_ne, ← hadj]
        exact ⟨⟨hch.1, hdisj w (List.mem_cons_of_mem x List.mem_cons_self)⟩,
          fun hwx ↦ hnd.1 (hwx ▸ List.mem_cons_self)⟩
      refine ⟨w, List.mem_finRange w, ?_⟩; rw [hc]; simp only [↓reduceIte, List.mem_map]
      exact ⟨w :: rest, enumPathsFinAux_complete hadj o k w (x :: vis)
        ⟨⟨by simp, hnd.2, hch.2⟩, rfl, hP.2.2⟩ (fun z hz ↦ List.not_mem_cons_of_ne_of_not_mem
          (fun hzx ↦ hnd.1 (hzx ▸ hz)) (hdisj z (List.mem_cons_of_mem x hz)))
        (by simpa using hlen), rfl⟩

private lemma isIOPath_iff_mem_enumPathsFin {n : ℕ} {adj : Fin n → Fin n → Bool}
    {D : Digraph (Fin n)} (hadj : ∀ a b, D.Adj a b ↔ adj a b = true)
    {ι o : Fin n} (hne : ι ≠ o) {P : List (Fin n)} :
    IsIOPath D ι o P ↔ P ∈ enumPathsFinAux adj o n ι [] := by
  refine ⟨fun h ↦ enumPathsFinAux_complete hadj o n ι [] h.1 (by simp)
    (h.1.1.2.1.length_le_card.trans (by simp)), fun hm ↦ ?_⟩
  have hP := (enumPathsFinAux_sound hadj o n ι [] (by simp) hm).1; refine ⟨hP, ?_⟩
  rcases P with _ | ⟨_, _ | ⟨_, _⟩⟩
  · exact absurd rfl hP.1.1
  · exact absurd ((Option.some.inj hP.2.1).symm.trans (Option.some.inj hP.2.2)) hne
  · simp

private lemma reflTransGen_of_walk {W : Type*} {G : Digraph W} :
    ∀ u L v, (u :: (L ++ [v])).IsChain G.Adj → ReflTransGen G.Adj u v
  | _, [], _, h => .single (List.isChain_cons_cons.mp h).1
  | _, w :: tl, v, h => .head (List.isChain_cons_cons.mp h).1
      (reflTransGen_of_walk w tl v (List.isChain_cons_cons.mp h).2)

private lemma subblock_det_fin1 {R α : Type*} [CommRing R] [DecidableEq α] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (blk : Fin n → α) (b : α) (i₀ : Fin n) (hi₀ : blk i₀ = b)
    (hc : Fintype.card {i : Fin n // blk i = b} = 1 := by decide) :
    (M.toSquareBlock blk b).det = M i₀ i₀ := by
  let eqv := Equiv.ofBijective (fun _ : Fin 1 ↦ (⟨i₀, hi₀⟩ : {i : Fin n // blk i = b}))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨injective_of_subsingleton _, by simp [hc]⟩)
  rw [Matrix.toSquareBlock_def, ← Matrix.det_submatrix_equiv_self eqv, Matrix.det_fin_one]; rfl

private lemma irreducible_formalJacobian_entry {W : Type*} [DecidableEq W]
    (D : Digraph W) {r c : W} (hrc : r = c ∨ D.Adj c r) :
    Irreducible (formalJacobian D r c) := by
  have hdet := irreducible_det_submatrix_formalJacobian D (f := fun _ : Fin 1 ↦ r)
    (g := fun _ : Fin 1 ↦ c) (injective_of_subsingleton _) (injective_of_subsingleton _)
    (isFullyIndecomposable_fintype_iff.mpr
      ⟨inferInstance, fun _ _ ↦ hrc, fun h2 ↦ absurd h2 (by decide)⟩)
  rwa [Matrix.det_fin_one] at hdet

private lemma noCycle_of_in_superSimple {W : Type*} [Finite W] {G : Digraph W} {ι o : W}
    (hne : ι ≠ o) (hdown : IsDownstream G ι o) (K : AppendageComponent G ι o)
    (hIn : ∀ x : appendageVertexSet G ι o, x.1 ∈ K.vertexSet →
      ∀ u : W, G.Adj u x.1 → IsSuperSimpleNode G ι o u) :
    SatisfiesNoCycleCondition G ι o K := by
  by_contra hnot
  obtain ⟨C, hC, ⟨x, hxC, hxK⟩, -⟩ := (not_satisfiesNoCycleCondition_iff hne hdown K).mp hnot
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hxC
  cases idx with
  | zero =>
    have hadj : G.Adj (C.getLast hC.ne_nil).1 x.1 := Digraph.induce_adj.mp
      (((List.head_eq_getElem_zero hC.ne_nil).trans hget) ▸ hC.adj_getLast_head)
    exact (C.getLast hC.ne_nil).2 (hIn ⟨x.1, K.vertexSet_subset hxK⟩ hxK _ hadj)
  | succ k =>
    have hadj : G.Adj C[k].1 x.1 :=
      Digraph.induce_adj.mp (hget ▸ List.isChain_iff_getElem.mp hC.isChain k (by omega))
    exact C[k].2 (hIn ⟨x.1, K.vertexSet_subset hxK⟩ hxK _ hadj)

end Helpers

/-! ### Section 1: *E. coli* Chemotaxis Network and MWC Receptor Model -/

section Chemotaxis

/-- Rate constants of the non-dimensional *E. coli* chemotaxis MWC ODEs. -/
@[ext] structure ChemotaxisRates where
  /-- Methylation rate `γ_R`. -/ γ_R : ℝ
  /-- Demethylation rate `γ_B`. -/ γ_B : ℝ
  /-- CheA autophosphorylation rate `k₁`. -/ k₁ : ℝ
  /-- Phosphotransfer rate `k₂` to CheY. -/ k₂ : ℝ
  /-- Phosphotransfer rate `k₃` to CheB. -/ k₃ : ℝ
  /-- CheY-P dephosphorylation rate `k₄`. -/ k₄ : ℝ
  /-- CheB-P dephosphorylation rate `k₅`. -/ k₅ : ℝ
  /-- Concentration ratio `α₁`. -/ α₁ : ℝ
  /-- Concentration ratio `α₂`. -/ α₂ : ℝ
  /-- Receptor cluster size `N`. -/ N : ℝ
  /-- Inactive dissociation constant `K_a^{\mathrm{off}}`. -/ K_off : ℝ
  /-- Active dissociation constant `K_a^{\mathrm{on}}`. -/ K_on : ℝ

/-- Positivity and non-degeneracy predicate on `ChemotaxisRates`. -/
@[expose] def ChemotaxisRates.IsPositive (p : ChemotaxisRates) : Prop :=
  0 < p.γ_R ∧ 0 < p.γ_B ∧ 0 < p.k₁ ∧ 0 < p.k₂ ∧ 0 < p.k₃ ∧ 0 < p.k₄ ∧ 0 < p.k₅ ∧
    0 < p.α₁ ∧ 0 < p.α₂ ∧ 0 < p.N ∧ 0 < p.K_off ∧ 0 < p.K_on ∧ p.K_off ≠ p.K_on
/-- Definitional unfolding of `ChemotaxisRates.IsPositive`. -/
theorem ChemotaxisRates.isPositive_def (p : ChemotaxisRates) :
    p.IsPositive = (0 < p.γ_R ∧ 0 < p.γ_B ∧ 0 < p.k₁ ∧ 0 < p.k₂ ∧ 0 < p.k₃ ∧ 0 < p.k₄ ∧ 0 < p.k₅ ∧
      0 < p.α₁ ∧ 0 < p.α₂ ∧ 0 < p.N ∧ 0 < p.K_off ∧ 0 < p.K_on ∧ p.K_off ≠ p.K_on) := rfl
/-- Characterization of `ChemotaxisRates.IsPositive`. -/
@[simp, grind =] theorem ChemotaxisRates.isPositive_iff {p : ChemotaxisRates} :
    p.IsPositive ↔ 0 < p.γ_R ∧ 0 < p.γ_B ∧ 0 < p.k₁ ∧ 0 < p.k₂ ∧ 0 < p.k₃ ∧ 0 < p.k₄ ∧ 0 < p.k₅ ∧
      0 < p.α₁ ∧ 0 < p.α₂ ∧ 0 < p.N ∧ 0 < p.K_off ∧ 0 < p.K_on ∧ p.K_off ≠ p.K_on := .rfl

/-- MWC free-energy function `F(m, L)`. -/
@[expose] noncomputable def mwcFreeEnergy (p : ChemotaxisRates) (m L : ℝ) : ℝ :=
  p.N * (1 - m / 2 + Real.log ((1 + L / p.K_off) / (1 + L / p.K_on)))
/-- Definitional unfolding of `mwcFreeEnergy`. -/
theorem mwcFreeEnergy_def (p : ChemotaxisRates) (m L : ℝ) :
    mwcFreeEnergy p m L =
      p.N * (1 - m / 2 + Real.log ((1 + L / p.K_off) / (1 + L / p.K_on))) := rfl
/-- MWC receptor activity `φ(m, L) = (1 + exp(F(m, L)))⁻¹`. -/
@[expose] noncomputable def mwcPhi (p : ChemotaxisRates) (m L : ℝ) : ℝ :=
  1 / (1 + Real.exp (mwcFreeEnergy p m L))
/-- Definitional unfolding of `mwcPhi`. -/
theorem mwcPhi_def (p : ChemotaxisRates) (m L : ℝ) :
    mwcPhi p m L = 1 / (1 + Real.exp (mwcFreeEnergy p m L)) := rfl
/-- For any `p, m, L`, `0 < mwcPhi p m L < 1`. -/
theorem mwcPhi_bounds (p : ChemotaxisRates) (m L : ℝ) :
    0 < mwcPhi p m L ∧ mwcPhi p m L < 1 := by
  have he : 0 < Real.exp (mwcFreeEnergy p m L) := Real.exp_pos _
  rw [mwcPhi_def]; exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Decidable edge table for the 6 directed arcs of `chemotaxisDigraph` (`Fig. 10`, left). -/
@[expose] def chemotaxisAdjBool (u v : Fin 4) : Bool :=
  match u.1, v.1 with | 2, 0 | 0, 1 | 2, 1 | 3, 1 | 1, 2 | 1, 3 => true | _, _ => false
/-- Four-node *E. coli* chemotaxis network (`0 = m`, `1 = a_p`, `2 = b_p`, `3 = y_p`). -/
@[expose] def chemotaxisDigraph : Digraph (Fin 4) := ⟨fun u v ↦ chemotaxisAdjBool u v = true⟩
instance instDecidableRelChemotaxisAdj : DecidableRel chemotaxisDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (chemotaxisAdjBool u v = true))
/-- Adjacency characterization for `chemotaxisDigraph`. -/
@[simp, grind =] theorem chemotaxisDigraph_adj {u v : Fin 4} :
    chemotaxisDigraph.Adj u v ↔
      (u, v) ∈ ({(2, 0), (0, 1), (2, 1), (3, 1), (1, 2), (1, 3)} : Set (Fin 4 × Fin 4)) := by
  fin_cases u <;> fin_cases v <;> decide

/-- The two input nodes `{m, a_p}` (`0, 1`) receiving extracellular ligand `L`. -/
@[expose] def chemotaxisInputs : Fin 2 → Fin 4 := ![0, 1]
/-- Evaluation of `chemotaxisInputs`. -/
@[simp, grind =] theorem chemotaxisInputs_apply (i : Fin 2) :
    chemotaxisInputs i = (![0, 1] : Fin 2 → Fin 4) i := rfl
/-- Augmented 5-node chemotaxis network `G^◇` on `Option (Fin 4)` (`none = L`). -/
abbrev chemotaxisAugDigraph : Digraph (Option (Fin 4)) :=
  augmentedDigraph chemotaxisDigraph chemotaxisInputs
/-- Definitional unfolding of `chemotaxisAugDigraph`. -/
theorem chemotaxisAugDigraph_def :
    chemotaxisAugDigraph = augmentedDigraph chemotaxisDigraph chemotaxisInputs := rfl

/-- Four-variable *E. coli* chemotaxis ODE vector field. -/
@[expose] noncomputable def chemotaxisField (p : ChemotaxisRates) :
    EuclideanSpace ℝ (Fin 4) × ℝ → EuclideanSpace ℝ (Fin 4) := fun q ↦
  let m := q.1 0; let a_p := q.1 1; let b_p := q.1 2; let y_p := q.1 3; let φ := mwcPhi p m q.2
  WithLp.toLp 2 ![
    p.γ_R * (1 - φ) - p.γ_B * φ * b_p ^ 2,
    φ * p.k₁ * (1 - a_p) - p.k₂ * (1 - y_p) * a_p - p.k₃ * (1 - b_p) * a_p,
    p.α₂ * p.k₃ * (1 - b_p) * a_p - p.k₅ * b_p,
    p.α₁ * p.k₂ * (1 - y_p) * a_p - p.k₄ * y_p]
/-- Evaluation of `chemotaxisField`. -/
@[simp, grind =] theorem chemotaxisField_apply (p : ChemotaxisRates)
    (q : EuclideanSpace ℝ (Fin 4) × ℝ) (i : Fin 4) :
    chemotaxisField p q i =
      (![p.γ_R * (1 - mwcPhi p (q.1 0) q.2) - p.γ_B * mwcPhi p (q.1 0) q.2 * q.1 2 ^ 2,
         mwcPhi p (q.1 0) q.2 * p.k₁ * (1 - q.1 1) - p.k₂ * (1 - q.1 3) * q.1 1 -
           p.k₃ * (1 - q.1 2) * q.1 1,
         p.α₂ * p.k₃ * (1 - q.1 2) * q.1 1 - p.k₅ * q.1 2,
         p.α₁ * p.k₂ * (1 - q.1 3) * q.1 1 - p.k₄ * q.1 3] : Fin 4 → ℝ) i := rfl

private lemma isIOPath_chemotaxisAug_iff (P : List (Option (Fin 4))) :
    IsIOPath chemotaxisAugDigraph none (some 3) P ↔
      P = [none, some 0, some 1, some 3] ∨ P = [none, some 1, some 3] := by
  constructor
  · rintro ⟨⟨⟨hne, hnd, hch⟩, hhd, hlt⟩, _⟩
    rcases P with _ | ⟨x, _ | ⟨y, tl⟩⟩; · simp at hne
    · simp_all
    obtain rfl : x = none := Option.some.inj hhd
    have hxy := (List.isChain_cons_cons.mp hch).1
    have hch1 := (List.isChain_cons_cons.mp hch).2
    have hnd1 := (List.nodup_cons.mp hnd).2
    have hy01 : y = some 0 ∨ y = some 1 := by
      rcases y with _ | y
      · exact False.elim ((List.nodup_cons.mp hnd).1 List.mem_cons_self)
      · obtain ⟨k, hk⟩ := (augmentedDigraph_adj_none_some ..).mp hxy
        fin_cases k <;> simp_all [chemotaxisInputs]
    have step1 (u : Fin 4) {w : Option (Fin 4)} {rest : List (Option (Fin 4))}
        (hL : (some u :: w :: rest).IsChain chemotaxisAugDigraph.Adj) :
        ∃ v : Fin 4, w = some v ∧ chemotaxisDigraph.Adj u v := by
      have hw := (List.isChain_cons_cons.mp hL).1
      rcases w with _ | v; · simp [chemotaxisAugDigraph] at hw
      exact ⟨v, rfl, (augmentedDigraph_adj_some_some ..).mp hw⟩
    rcases hy01 with rfl | rfl
    · rcases tl with _ | ⟨z, tl2⟩
      · simp at hlt
      obtain ⟨vz, rfl, h0z⟩ := step1 0 hch1
      have hvz : vz = 1 := by fin_cases vz <;> simp at h0z; rfl
      subst hvz
      rcases tl2 with _ | ⟨w, tl3⟩
      · simp at hlt
      obtain ⟨vw, rfl, h1w⟩ := step1 1 (List.isChain_cons_cons.mp hch1).2
      rcases (show vw = 2 ∨ vw = 3 by fin_cases vw <;> simp_all) with rfl | rfl
      · rcases tl3 with _ | ⟨u, tl4⟩
        · simp at hlt
        obtain ⟨vu, rfl, h2u⟩ :=
          step1 2 (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch1).2).2
        have hnd' := (List.nodup_cons.mp (List.nodup_cons.mp
          (List.nodup_cons.mp hnd1).2).2).1
        exfalso; fin_cases vu <;> simp_all
      · cases tl3 with
        | nil => exact .inl rfl
        | cons u tl4 =>
          obtain ⟨vu, rfl, h3u⟩ :=
            step1 3 (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch1).2).2
          exfalso; fin_cases vu <;> simp_all
    · rcases tl with _ | ⟨z, tl2⟩
      · simp at hlt
      obtain ⟨vz, rfl, h1z⟩ := step1 1 hch1
      rcases (show vz = 2 ∨ vz = 3 by fin_cases vz <;> simp_all) with rfl | rfl
      · rcases tl2 with _ | ⟨w, tl3⟩
        · simp at hlt
        obtain ⟨vw, rfl, h2w⟩ := step1 2 (List.isChain_cons_cons.mp hch1).2
        have h12 : vw = 0 := by fin_cases vw <;> simp_all
        subst h12
        rcases tl3 with _ | ⟨u, tl4⟩
        · simp at hlt
        obtain ⟨vu, rfl, h0u⟩ :=
          step1 0 (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch1).2).2
        have : vu = 1 := by fin_cases vu <;> simp_all
        subst this; simp at hnd1
      · cases tl2 with
        | nil => exact .inr rfl
        | cons w tl3 =>
          obtain ⟨vw, rfl, h3w⟩ := step1 3 (List.isChain_cons_cons.mp hch1).2
          have : vw = 1 := by fin_cases vw <;> simp_all
          subst this; simp at hnd1
  · rintro (rfl | rfl) <;> refine ⟨⟨⟨by simp, by decide, ?_⟩, rfl, rfl⟩, by simp⟩
    · exact List.isChain_cons_cons.mpr ⟨⟨0, rfl⟩, List.isChain_cons_cons.mpr
        ⟨(augmentedDigraph_adj_some_some ..).mpr (by decide),
          List.isChain_cons_cons.mpr ⟨(augmentedDigraph_adj_some_some ..).mpr (by decide),
            List.isChain_singleton _⟩⟩⟩
    · exact List.isChain_cons_cons.mpr ⟨⟨1, rfl⟩, List.isChain_cons_cons.mpr
        ⟨(augmentedDigraph_adj_some_some ..).mpr (by decide), List.isChain_singleton _⟩⟩

/-- **Topological Classification of Augmented *E. coli* Chemotaxis `G^◇`**: core SISO network with
2 `ιo`-simple paths (`[L, m, a_p, y_p]`, `[L, a_p, y_p]`), `superSimpleOrderCount = 2`
(`L < a_p < y_p`), appendage `A₁ = {b_p}` satisfying `SatisfiesNoCycleCondition`, and structural
subnetworks `L'(L, a_p) = {L, m, a_p}` and `L'(a_p, y_p) = {a_p, y_p}`. -/
theorem chemotaxisAugDigraph_classification :
    IsCoreSISO chemotaxisAugDigraph none (some 3) ∧
      (∀ P, IsIOPath chemotaxisAugDigraph none (some 3) P ↔
        P = [none, some 0, some 1, some 3] ∨ P = [none, some 1, some 3]) ∧
      superSimpleOrderCount chemotaxisAugDigraph none (some 3) = 2 ∧
      (∀ v, IsSuperSimpleNode chemotaxisAugDigraph none (some 3) v ↔
        v = none ∨ v = some 1 ∨ v = some 3) ∧
      (∀ v, IsAppendageNode chemotaxisAugDigraph none (some 3) v ↔ v = some 2) ∧
      (∀ K : AppendageComponent chemotaxisAugDigraph none (some 3),
        K.vertexSet = {some 2} ∧ SatisfiesNoCycleCondition chemotaxisAugDigraph none (some 3) K) ∧
      (∃ j₀ j₁ : Fin (superSimpleOrderCount chemotaxisAugDigraph none (some 3)),
        j₀.1 = 0 ∧ j₁.1 = 1 ∧
        superSimpleStructuralVertexSet chemotaxisAugDigraph none (some 3) j₀ =
          {none, some 0, some 1} ∧
        superSimpleStructuralVertexSet chemotaxisAugDigraph none (some 3) j₁ =
          {some 1, some 3}) := by
  classical
  let G := chemotaxisAugDigraph
  have hAdj (u v : Fin 4) (h : chemotaxisDigraph.Adj u v) : IsDownstream G (some u) (some v) :=
    isDownstream_of_adj ((augmentedDigraph_adj_some_some ..).mpr h)
  have hL0 : IsDownstream G none (some 0) := isDownstream_of_adj ⟨0, rfl⟩
  have hL1 : IsDownstream G none (some 1) := isDownstream_of_adj ⟨1, rfl⟩
  have h13 := hAdj 1 3 (by decide)
  have hL3 : IsDownstream G none (some 3) := hL1.trans h13
  have hne : (none : Option (Fin 4)) ≠ some 3 := augmentedDigraph_input_ne_output 3
  have hCore : IsCoreSISO G none (some 3) := isCoreSISO_iff.mpr fun v ↦ by
    rcases v with _ | v
    · exact ⟨isDownstream_refl _ _, hL3⟩
    · fin_cases v
      exacts [⟨hL0, (hAdj 0 1 (by decide)).trans h13⟩, ⟨hL1, h13⟩,
        ⟨hL1.trans (hAdj 1 2 (by decide)), (hAdj 2 1 (by decide)).trans h13⟩,
        ⟨hL3, isUpstream_refl _ _⟩]
  have hPaths := isIOPath_chemotaxisAug_iff
  have hSS : ∀ v, IsSuperSimpleNode G none (some 3) v ↔ v = none ∨ v = some 1 ∨ v = some 3 :=
    fun v ↦ ⟨fun ⟨_, hall⟩ ↦ by simpa using hall _ ((hPaths _).mpr (.inr rfl)), fun hv ↦
      ⟨⟨_, (hPaths _).mpr (.inr rfl), by simpa using hv⟩, fun P hP ↦ by
        rcases (hPaths P).mp hP with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp⟩⟩
  have hApp : ∀ v, IsAppendageNode G none (some 3) v ↔ v = some 2 := fun v ↦ by
    rw [isAppendageNode_iff, isSimpleNode_iff]; refine ⟨fun hna ↦ ?_, ?_⟩
    · rcases v with _ | v
      · exact absurd ⟨_, (hPaths _).mpr (.inr rfl), by simp⟩ hna
      · fin_cases v
        exacts [absurd ⟨_, (hPaths _).mpr (.inl rfl), by simp⟩ hna,
          absurd ⟨_, (hPaths _).mpr (.inr rfl), by simp⟩ hna, rfl,
          absurd ⟨_, (hPaths _).mpr (.inr rfl), by simp⟩ hna]
    · rintro rfl ⟨P, hP, h2P⟩; rcases (hPaths P).mp hP with rfl | rfl <;> simp at h2P
  have hq : superSimpleOrderCount G none (some 3) = 2 := by
    rw [superSimpleOrderCount_def, Nat.card_eq_fintype_card, Fintype.card_of_subtype
      ({none, some 1, some 3} : Finset (Option (Fin 4)))
      fun v ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, ← hSS v]]
    decide
  have hAppK : ∀ K : AppendageComponent G none (some 3),
      K.vertexSet = {some 2} ∧ SatisfiesNoCycleCondition G none (some 3) K := fun K ↦ by
    have hKset : K.vertexSet = {some 2} := by
      ext v; simp only [Set.mem_singleton_iff]; refine ⟨fun hv ↦ (hApp v).mp hv.1, fun hv ↦ ?_⟩
      obtain ⟨w, hwK⟩ := K.carrier_nonempty
      rw [hv, ← (hApp w.1).mp (mem_appendageVertexSet_iff.mp w.2)]; exact ⟨w.2, hwK⟩
    refine ⟨hKset, noCycle_of_in_superSimple hne hL3 K fun x hx u hu ↦ ?_⟩
    rw [hKset, Set.mem_singleton_iff] at hx; rw [hx] at hu
    rcases u with _ | u
    · obtain ⟨k, hk⟩ := (augmentedDigraph_adj_none_some ..).mp hu
      fin_cases k <;> simp [chemotaxisInputs] at hk
    · rw [augmentedDigraph_adj_some_some] at hu
      exact (hSS _).mpr (.inr (.inl (by fin_cases u <;> simp_all)))
  let j₀ : Fin (superSimpleOrderCount G none (some 3)) := ⟨0, by omega⟩
  let j₁ : Fin (superSimpleOrderCount G none (some 3)) := ⟨1, by omega⟩
  have hseq0 : superSimpleSeq G none (some 3) j₀.castSucc = none :=
    (rfl : j₀.castSucc = 0) ▸ superSimpleSeq_zero hne hL3
  have hseq2 : superSimpleSeq G none (some 3) j₁.succ = some 3 :=
    (Fin.ext (by simp [j₁, hq]) :
      j₁.succ = ⟨superSimpleOrderCount G none (some 3), Nat.lt_succ_self _⟩) ▸
      superSimpleSeq_last hne hL3
  have hseq1 : superSimpleSeq G none (some 3) j₀.succ = some 1 := by
    have hmem := (hSS _).mp ((mem_range_superSimpleSeq_iff hne hL3).mp ⟨j₀.succ, rfl⟩)
    have hne0 : superSimpleSeq G none (some 3) j₀.succ ≠ none := fun h ↦
      (by simp [j₀, Fin.ext_iff] : j₀.succ ≠ j₀.castSucc)
        ((superSimpleSeq_injective hne hL3) (h.trans hseq0.symm))
    have hne2 : superSimpleSeq G none (some 3) j₀.succ ≠ some 3 := fun h ↦
      (by simp [j₀, j₁, Fin.ext_iff] : j₀.succ ≠ j₁.succ)
        ((superSimpleSeq_injective hne hL3) (h.trans hseq2.symm))
    rcases hmem with h | h | h; exacts [absurd h hne0, h, absurd h hne2]
  have hseq1' : superSimpleSeq G none (some 3) j₁.castSucc = some 1 :=
    (congrArg (superSimpleSeq G none (some 3)) (Fin.ext rfl)).trans hseq1
  have h0int : (some 0 : Option (Fin 4)) ∈ simpleInterval G none (some 3) j₀ :=
    mem_simpleInterval_of_isIOPath_between hne hL3 j₀ ((hPaths _).mpr (.inl rfl))
      (L := []) (M := [some 0]) (R := [some 3]) (by rw [hseq0, hseq1]; rfl) (by simp)
  have hint_eq (v : Option (Fin 4)) {j} (hv : v ∈ simpleInterval G none (some 3) j) :
      v = some 0 := by
    have hna := fun h2 : v = some 2 ↦ (hApp v).mpr h2 (isSimpleNode_of_mem_simpleInterval hv)
    have hns := not_isSuperSimpleNode_of_mem_simpleInterval hv
    rcases v with _ | v
    · exact absurd ((hSS none).mpr (.inl rfl)) hns
    · fin_cases v
      exacts [rfl, absurd ((hSS _).mpr (.inr (.inl rfl))) hns, absurd rfl hna,
        absurd ((hSS _).mpr (.inr (.inr rfl))) hns]
  have hV_mem (v : Option (Fin 4)) (j : Fin (superSimpleOrderCount G none (some 3))) :
      v ∈ superSimpleStructuralVertexSet G none (some 3) j ↔
        v = superSimpleSeq G none (some 3) j.castSucc ∨
        v = superSimpleSeq G none (some 3) j.succ ∨ (j = j₀ ∧ v = some 0) := by
    rw [mem_superSimpleStructuralVertexSet_iff]
    refine or_congr_right (or_congr_right ⟨?_, fun ⟨hj, hv⟩ ↦ .inl (hj ▸ hv ▸ h0int)⟩)
    rintro (hv | ⟨K, hK, _⟩)
    · refine ⟨by_contra fun hne' ↦ Set.disjoint_left.mp
        (pairwise_disjoint_simpleInterval hne hL3 hne') hv (hint_eq v hv ▸ h0int), hint_eq v hv⟩
    · rw [attachedStructuralIdx_eq_none_of_satisfies (hAppK K).2] at hK; simp at hK
  refine ⟨hCore, hPaths, hq, hSS, hApp, hAppK, j₀, j₁, rfl, rfl, ?_, ?_⟩
  · ext v
    change v ∈ superSimpleStructuralVertexSet G none (some 3) j₀ ↔
      v = none ∨ v = some 0 ∨ v = some 1
    rw [hV_mem, hseq0, hseq1]
    rcases v with _ | v <;> [simp; fin_cases v <;> simp]
  · ext v
    change v ∈ superSimpleStructuralVertexSet G none (some 3) j₁ ↔ v = some 1 ∨ v = some 3
    rw [hV_mem, hseq1', hseq2, eq_false (show j₁ ≠ j₀ by simp [j₀, j₁, Fin.ext_iff]), false_and,
      or_false]

/-- The `2 × 2` input counterweight homeostasis block `L'(L, a_p)` on rows `(m, a_p)` and columns
`(L, m)` for any matrix `J` indexed by `Option (Fin 4)`. -/
@[expose] def chemotaxisCounterweightBlock {R : Type*}
    (J : Matrix (Option (Fin 4)) (Option (Fin 4)) R) : Matrix (Fin 2) (Fin 2) R :=
  J.submatrix ![some 0, some 1] ![none, some 0]
/-- Evaluation of `chemotaxisCounterweightBlock`. -/
@[simp, grind =] theorem chemotaxisCounterweightBlock_apply {R : Type*}
    (J : Matrix (Option (Fin 4)) (Option (Fin 4)) R) (i j : Fin 2) :
    chemotaxisCounterweightBlock J i j =
      J ((![some 0, some 1] : Fin 2 → Option (Fin 4)) i)
        ((![none, some 0] : Fin 2 → Option (Fin 4)) j) := rfl

/-- **Chemotaxis Homeostasis Determinant Factorization and Block Irreducibility**: for every
`chemotaxisAugDigraph`-compatible `J`, `det H^◇ = J(b_p,b_p) * det(L'(L,a_p)) * J(y_p,a_p)`, and
all three formal blocks are `Irreducible`. -/
theorem chemotaxisAugDigraph_det_factorization_and_irreducibility :
    (∀ {R : Type*} [CommRing R] (J : Matrix (Option (Fin 4)) (Option (Fin 4)) R),
      IsMatrixCompatible chemotaxisAugDigraph J →
      (sisoHomeostasisMatrix J none (some 3)).det =
        J (some 2) (some 2) * (chemotaxisCounterweightBlock J).det * J (some 3) (some 1)) ∧
    (let F := formalJacobian chemotaxisAugDigraph
     Irreducible (F (some 2) (some 2)) ∧ Irreducible (chemotaxisCounterweightBlock F).det ∧
       Irreducible (F (some 3) (some 1))) := by
  refine ⟨fun {R} _ J hComp ↦ ?_, ?_⟩
  · let eR : Fin 4 ≃ {w : Option (Fin 4) // w ≠ none} := Equiv.ofBijective
      ![⟨some 0, by decide⟩, ⟨some 1, by decide⟩, ⟨some 2, by decide⟩, ⟨some 3, by decide⟩]
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide, by decide⟩)
    let σ : Equiv.Perm (Fin 4) := ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩
    let M := ((sisoHomeostasisMatrix J none (some 3)).submatrix eR eR).submatrix id σ
    let blk : Fin 4 → Fin 3 := ![0, 0, 1, 2]
    have hEntry (i j : Fin 4) : M i j =
        J ((![some 0, some 1, some 2, some 3] : Fin 4 → Option (Fin 4)) i)
          ((![none, some 0, some 2, some 1] : Fin 4 → Option (Fin 4)) j) := by
      simp only [M, Matrix.submatrix_apply, id_eq, sisoHomeostasisMatrix_apply]
      fin_cases i <;> fin_cases j <;> rfl
    have hBT : M.BlockTriangular blk := fun i j hij ↦ by
      rw [hEntry]; fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | exact hComp _ _ (by decide) (by simp)
    have hcol : M.det = (sisoHomeostasisMatrix J none (some 3)).det := by
      rw [Matrix.det_permute', Matrix.det_submatrix_equiv_self eR]
      simp [show Equiv.Perm.sign σ = 1 by decide]
    have hb0 : (M.toSquareBlock blk 0).det = (chemotaxisCounterweightBlock J).det := by
      let e0 : Fin 2 ≃ {i : Fin 4 // blk i = 0} := Equiv.ofBijective ![⟨0, rfl⟩, ⟨1, rfl⟩]
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide, by decide⟩)
      rw [Matrix.toSquareBlock_def, ← Matrix.det_submatrix_equiv_self e0]; congr 1
      ext i j; simp only [Matrix.submatrix_apply, hEntry]; fin_cases i <;> fin_cases j <;> rfl
    rw [← hcol, Matrix.BlockTriangular.det_fintype hBT, Fin.prod_univ_three, hb0,
      subblock_det_fin1 M blk 1 2 rfl, subblock_det_fin1 M blk 2 3 rfl, hEntry 2 2, hEntry 3 3]
    simp only [Fin.isValue, Matrix.cons_val]; ring
  · refine ⟨irreducible_formalJacobian_entry _ (.inl rfl), ?_,
      irreducible_formalJacobian_entry _
        (.inr ((augmentedDigraph_adj_some_some ..).mpr (by decide)))⟩
    exact irreducible_det_submatrix_formalJacobian chemotaxisAugDigraph
      (f := ![some 0, some 1]) (g := ![none, some 0])
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (isFullyIndecomposable_top_fin2.mono fun i j _ ↦ by
        fin_cases i <;> fin_cases j
        exacts [.inr ⟨0, rfl⟩, .inl rfl, .inr ⟨1, rfl⟩,
          .inr ((augmentedDigraph_adj_some_some ..).mpr (by decide))])

private lemma hasStrictFDerivAt_chemotaxisField (p : ChemotaxisRates) (hp : p.IsPositive)
    (X₀ : EuclideanSpace ℝ (Fin 4)) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    let φ₀ := mwcPhi p (X₀ 0) L₀
    let dφm := (p.N / 2) * φ₀ * (1 - φ₀)
    let dφL := - p.N * φ₀ * (1 - φ₀) * (1 / (p.K_off + L₀) - 1 / (p.K_on + L₀))
    (∃ F' : EuclideanSpace ℝ (Fin 4) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4),
      HasStrictFDerivAt (chemotaxisField p) F' (X₀, L₀)) ∧
    spatialJacobian (chemotaxisField p) X₀ L₀ = Matrix.of ![
      ![(- p.γ_R - p.γ_B * X₀ 2 ^ 2) * dφm, 0, - 2 * p.γ_B * φ₀ * X₀ 2, 0],
      ![p.k₁ * (1 - X₀ 1) * dφm,
        - φ₀ * p.k₁ - p.k₂ * (1 - X₀ 3) - p.k₃ * (1 - X₀ 2), p.k₃ * X₀ 1, p.k₂ * X₀ 1],
      ![0, p.α₂ * p.k₃ * (1 - X₀ 2), - p.α₂ * p.k₃ * X₀ 1 - p.k₅, 0],
      ![0, p.α₁ * p.k₂ * (1 - X₀ 3), 0, - p.α₁ * p.k₂ * X₀ 1 - p.k₄]] ∧
    inputSensitivity (chemotaxisField p) X₀ L₀ = ![
      (- p.γ_R - p.γ_B * X₀ 2 ^ 2) * dφL, p.k₁ * (1 - X₀ 1) * dφL, 0, 0] := by
  intro φ₀ dφm dφL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hKoff, hKon, _⟩ := ChemotaxisRates.isPositive_iff.mp hp
  let P (i : Fin 4) : EuclideanSpace ℝ (Fin 4) × ℝ →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ _ _)
  let PL : EuclideanSpace ℝ (Fin 4) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _
  let Dφ := dφm • P 0 + dφL • PL
  have h1off : 0 < 1 + L₀ / p.K_off := by positivity
  have h1on : 0 < 1 + L₀ / p.K_on := by positivity
  have hKoffL : 0 < p.K_off + L₀ := by linarith
  have hKonL : 0 < p.K_on + L₀ := by linarith
  have hDφ : HasStrictFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) × ℝ ↦ mwcPhi p (q.1 0) q.2)
      Dφ (X₀, L₀) := by
    have hlog : HasStrictDerivAt (fun L : ℝ ↦ Real.log ((1 + L / p.K_off) / (1 + L / p.K_on)))
        (1 / (p.K_off + L₀) - 1 / (p.K_on + L₀)) L₀ := by
      have hg1 : HasStrictDerivAt (fun L : ℝ ↦ 1 + L / p.K_off) (1 / p.K_off) L₀ := by
        simpa [add_comm] using ((hasStrictDerivAt_id L₀).div_const p.K_off).add_const (1 : ℝ)
      have hg2 : HasStrictDerivAt (fun L : ℝ ↦ 1 + L / p.K_on) (1 / p.K_on) L₀ := by
        simpa [add_comm] using ((hasStrictDerivAt_id L₀).div_const p.K_on).add_const (1 : ℝ)
      refine ((hg1.div hg2 h1on.ne').log (div_pos h1off h1on).ne').congr_deriv ?_
      change ((1 / p.K_off) * (1 + L₀ / p.K_on) - (1 + L₀ / p.K_off) * (1 / p.K_on)) /
          (1 + L₀ / p.K_on) ^ 2 / ((1 + L₀ / p.K_off) / (1 + L₀ / p.K_on)) = _
      field_simp [hKoff.ne', hKon.ne', h1off.ne', h1on.ne', hKoffL.ne', hKonL.ne']
    have hF : HasStrictFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) × ℝ ↦ mwcFreeEnergy p (q.1 0) q.2)
        ((- p.N / 2) • P 0 + (p.N * (1 / (p.K_off + L₀) - 1 / (p.K_on + L₀))) • PL) (X₀, L₀) := by
      have hlin : HasStrictFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) × ℝ ↦ 1 - q.1 0 / 2)
          ((- (1 / 2 : ℝ)) • P 0) (X₀, L₀) := by
        convert (hasStrictFDerivAt_const (1 : ℝ) (X₀, L₀)).sub
          ((P 0).hasStrictFDerivAt.const_mul (1 / 2)) using 1
        · ext q; simp [P]; ring
        · exact ContinuousLinearMap.ext fun q ↦ by simp
      refine ((hlin.add (hlog.hasStrictFDerivAt.comp (X₀, L₀) PL.hasStrictFDerivAt)).const_mul
        p.N).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring
    have hePos : 0 < 1 + Real.exp (mwcFreeEnergy p (X₀ 0) L₀) := by positivity
    have hden : HasStrictDerivAt (fun u : ℝ ↦ 1 + Real.exp u)
        (Real.exp (mwcFreeEnergy p (X₀ 0) L₀)) (mwcFreeEnergy p (X₀ 0) L₀) := by
      simpa using (hasStrictDerivAt_id (mwcFreeEnergy p (X₀ 0) L₀)).exp.const_add (1 : ℝ)
    have hsig := ((hasStrictDerivAt_const (mwcFreeEnergy p (X₀ 0) L₀) (1 : ℝ)).div hden
      hePos.ne').congr_deriv (show (0 * _ - 1 * Real.exp _) / _ =
        - Real.exp (mwcFreeEnergy p (X₀ 0) L₀) /
          (1 + Real.exp (mwcFreeEnergy p (X₀ 0) L₀)) ^ 2 by ring)
    refine (hsig.hasStrictFDerivAt.comp (X₀, L₀) hF).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ ?_)
    have hφ1 : 1 - φ₀ =
        Real.exp (mwcFreeEnergy p (X₀ 0) L₀) / (1 + Real.exp (mwcFreeEnergy p (X₀ 0) L₀)) := by
      rw [show φ₀ = 1 / (1 + Real.exp (mwcFreeEnergy p (X₀ 0) L₀)) from rfl]
      field_simp [hePos.ne']; ring
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      add_apply, smul_apply, smul_eq_mul, Dφ, dφm, dφL]
    rw [hφ1, show φ₀ = 1 / (1 + Real.exp (mwcFreeEnergy p (X₀ 0) L₀)) from rfl]
    field_simp [hePos.ne']; ring
  let Li : Fin 4 → (EuclideanSpace ℝ (Fin 4) × ℝ →L[ℝ] ℝ) := ![
    (- p.γ_R - p.γ_B * X₀ 2 ^ 2) • Dφ + (- 2 * p.γ_B * φ₀ * X₀ 2) • P 2,
    (p.k₁ * (1 - X₀ 1)) • Dφ + (- φ₀ * p.k₁ - p.k₂ * (1 - X₀ 3) - p.k₃ * (1 - X₀ 2)) • P 1 +
      (p.k₃ * X₀ 1) • P 2 + (p.k₂ * X₀ 1) • P 3,
    (p.α₂ * p.k₃ * (1 - X₀ 2)) • P 1 + (- p.α₂ * p.k₃ * X₀ 1 - p.k₅) • P 2,
    (p.α₁ * p.k₂ * (1 - X₀ 3)) • P 1 + (- p.α₁ * p.k₂ * X₀ 1 - p.k₄) • P 3]
  have hP_eval (i : Fin 4) : P i (X₀, L₀) = X₀ i := rfl
  have hsub (i : Fin 4) : HasStrictFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) × ℝ ↦ 1 - q.1 i)
      (- P i) (X₀, L₀) :=
    ((hasStrictFDerivAt_const (1 : ℝ) (X₀, L₀)).sub (P i).hasStrictFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun q ↦ by simp)
  have hDi (i : Fin 4) : HasStrictFDerivAt (fun q ↦ chemotaxisField p q i) (Li i) (X₀, L₀) := by
    fin_cases i
    · exact ((((hasStrictFDerivAt_const (1 : ℝ) (X₀, L₀)).sub hDφ).const_mul p.γ_R).sub
        ((hDφ.const_mul p.γ_B).mul ((P 2).hasStrictFDerivAt.pow 2))).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by
          simp [Li, hP_eval]; ring)
    · exact ((((hDφ.mul_const p.k₁).mul (hsub 1)).sub
        (((hsub 3).const_mul p.k₂).mul (P 1).hasStrictFDerivAt)).sub
        (((hsub 2).const_mul p.k₃).mul (P 1).hasStrictFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [Li, hP_eval]; ring)
    · exact ((((hsub 2).const_mul (p.α₂ * p.k₃)).mul (P 1).hasStrictFDerivAt).sub
        ((P 2).hasStrictFDerivAt.const_mul p.k₅)).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [Li, hP_eval]; ring)
    · exact ((((hsub 3).const_mul (p.α₁ * p.k₂)).mul (P 1).hasStrictFDerivAt).sub
        ((P 3).hasStrictFDerivAt.const_mul p.k₄)).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [Li, hP_eval]; ring)
  have hStrict : HasStrictFDerivAt (chemotaxisField p)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi Li)) (X₀, L₀) := by
    rw [hasStrictFDerivAt_euclidean]; intro i
    exact (hDi i).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  have hinl : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ (x, L₀))
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))).prod 0) X₀ :=
    (hasStrictFDerivAt_id X₀).prodMk (hasStrictFDerivAt_const L₀ X₀)
  have hinr : HasStrictFDerivAt (fun L : ℝ ↦ (X₀, L))
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)).prod (ContinuousLinearMap.id ℝ ℝ)) L₀ :=
    (hasStrictFDerivAt_const X₀ L₀).prodMk (hasStrictFDerivAt_id L₀)
  refine ⟨⟨_, hStrict⟩, ?_, ?_⟩
  · ext i j; rw [spatialJacobian_apply, ((hDi i).comp X₀ hinl).hasFDerivAt.fderiv]
    fin_cases i <;> fin_cases j <;> simp [Li, Dφ, P, PL, EuclideanSpace.basisFun_apply]
  · ext i; rw [inputSensitivity_apply, ((hDi i).comp L₀ hinr).hasFDerivAt.hasDerivAt.deriv]
    fin_cases i <;> simp [Li, Dφ, P, PL]

/-- **Analytic Counterweight Homeostasis of *E. coli* Chemotaxis**:
for any positive `p`, `0 ≤ L₀`, and nonnegative-CheA equilibrium `(X₀, L₀)` (`0 ≤ X₀ 1`,
`chemotaxisField p (X₀, L₀) = 0`), `0 < a_p, b_p, y_p < 1`, MISO/augmented admissibility hold,
`∂f_{b_p}/∂b_p < 0`, `∂f_{y_p}/∂a_p > 0`, and `(chemotaxisCounterweightBlock J^◇).det = 0`,
forcing `det H^◇ = 0`. -/
theorem chemotaxisField_counterweight_block_vanishes (p : ChemotaxisRates) (hp : p.IsPositive)
    (X₀ : EuclideanSpace ℝ (Fin 4)) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (ha_nonneg : 0 ≤ X₀ 1)
    (hEq : chemotaxisField p (X₀, L₀) = 0) :
    let J := spatialJacobian (chemotaxisField p) X₀ L₀
    let b := inputSensitivity (chemotaxisField p) X₀ L₀
    let Jaug := augmentedJacobian J (-1) b
    (0 < X₀ 1 ∧ X₀ 1 < 1) ∧ (0 < X₀ 2 ∧ X₀ 2 < 1) ∧ (0 < X₀ 3 ∧ X₀ 3 < 1) ∧
    IsAdmissibleMultiInputSISO chemotaxisDigraph chemotaxisInputs (chemotaxisField p) X₀ L₀ ∧
    IsAdmissibleSISO chemotaxisAugDigraph none
      (augmentedField (chemotaxisField p)) (augState L₀ X₀) L₀ ∧
    Jaug (some 2) (some 2) < 0 ∧ 0 < Jaug (some 3) (some 1) ∧
    (chemotaxisCounterweightBlock Jaug).det = 0 ∧
    (sisoHomeostasisMatrix Jaug none (some 3)).det = 0 := by
  intro J b Jaug
  obtain ⟨hγR, hγB, hk₁, hk₂, hk₃, hk₄, hk₅, hα₁, hα₂, _, _, _, _⟩ :=
    ChemotaxisRates.isPositive_iff.mp hp
  have hφ := mwcPhi_bounds p (X₀ 0) L₀
  have hE (i : Fin 4) : chemotaxisField p (X₀, L₀) i = 0 := by rw [hEq]; rfl
  have hE0 := hE 0; have hE1 := hE 1; have hE2 := hE 2; have hE3 := hE 3
  simp only [chemotaxisField_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hE0 hE1 hE2 hE3
  have hb_ne0 : X₀ 2 ≠ 0 := fun h0 ↦ by rw [h0] at hE0; nlinarith [hφ.2]
  have hap_pos : 0 < X₀ 1 := lt_of_le_of_ne ha_nonneg fun h0 ↦
    hb_ne0 (by rw [← h0] at hE2; nlinarith)
  have hb_bounds : 0 < X₀ 2 ∧ X₀ 2 < 1 := by
    have hden : 0 < p.α₂ * p.k₃ * X₀ 1 + p.k₅ := by positivity
    have hnum : 0 < p.α₂ * p.k₃ * X₀ 1 := by positivity
    exact ⟨by nlinarith, by nlinarith⟩
  have hy_bounds : 0 < X₀ 3 ∧ X₀ 3 < 1 := by
    have hden : 0 < p.α₁ * p.k₂ * X₀ 1 + p.k₄ := by positivity
    have hnum : 0 < p.α₁ * p.k₂ * X₀ 1 := by positivity
    exact ⟨by nlinarith, by nlinarith⟩
  have hap_lt1 : X₀ 1 < 1 := by
    have h1y : 0 < 1 - X₀ 3 := by linarith
    have h1b : 0 < 1 - X₀ 2 := by linarith
    have hrhs : 0 < (p.k₂ * (1 - X₀ 3) + p.k₃ * (1 - X₀ 2)) * X₀ 1 := by positivity
    nlinarith [mul_pos hφ.1 hk₁]
  obtain ⟨hStrict, hJac, hbVec⟩ := hasStrictFDerivAt_chemotaxisField p hp X₀ L₀ hL₀
  have hComp : IsMatrixCompatible chemotaxisDigraph J := fun i j hij hnadj ↦ by
    change spatialJacobian (chemotaxisField p) X₀ L₀ i j = 0; rw [hJac]
    fin_cases i <;> fin_cases j <;> simp_all
  have hSens : ∀ j : Fin 4, j ∉ Set.range chemotaxisInputs → b j = 0 := fun j hj ↦ by
    change inputSensitivity (chemotaxisField p) X₀ L₀ j = 0; rw [hbVec]; fin_cases j
    exacts [absurd ⟨0, rfl⟩ hj, absurd ⟨1, rfl⟩ hj, rfl, rfl]
  have hAdm : IsAdmissibleMultiInputSISO chemotaxisDigraph chemotaxisInputs
      (chemotaxisField p) X₀ L₀ :=
    (isAdmissibleMultiInputSISO_iff ..).mpr ⟨hEq, hStrict, hComp, hSens⟩
  have hJ22 : Jaug (some 2) (some 2) < 0 := by
    change spatialJacobian (chemotaxisField p) X₀ L₀ 2 2 < 0; rw [hJac]
    simp only [Matrix.of_apply, Matrix.cons_val]; linarith [mul_pos (mul_pos hα₂ hk₃) hap_pos]
  have hJ31 : 0 < Jaug (some 3) (some 1) := by
    change 0 < spatialJacobian (chemotaxisField p) X₀ L₀ 3 1; rw [hJac]
    simp only [Matrix.of_apply, Matrix.cons_val]; exact mul_pos (mul_pos hα₁ hk₂) (by linarith)
  have hCW0 : (chemotaxisCounterweightBlock Jaug).det = 0 := by
    rw [Matrix.det_fin_two]
    change inputSensitivity (chemotaxisField p) X₀ L₀ 0 *
        spatialJacobian (chemotaxisField p) X₀ L₀ 1 0 -
      spatialJacobian (chemotaxisField p) X₀ L₀ 0 0 *
        inputSensitivity (chemotaxisField p) X₀ L₀ 1 = 0
    rw [hJac, hbVec]; simp; ring
  have hCompAug : IsMatrixCompatible chemotaxisAugDigraph Jaug := fun r c hne hnadj ↦ by
    rcases r with _ | i <;> rcases c with _ | j
    · exact absurd rfl hne
    · exact augmentedJacobian_apply_none_some J (-1) b j
    · exact (augmentedJacobian_apply_some_none J (-1) b i).trans (hSens i (by simpa using hnadj))
    · exact (augmentedJacobian_apply_some_some J (-1) b i j).trans
        (hComp i j (fun h ↦ hne (congrArg some h)) (by simpa using hnadj))
  have hDetH0 : (sisoHomeostasisMatrix Jaug none (some 3)).det = 0 := by
    rw [chemotaxisAugDigraph_det_factorization_and_irreducibility.1 Jaug hCompAug, hCW0,
      mul_zero, zero_mul]
  exact ⟨⟨hap_pos, hap_lt1⟩, hb_bounds, hy_bounds, hAdm,
    (thm_genH_augmented_siso_equivalence 3 hAdm).2.1, hJ22, hJ31, hCW0, hDetH0⟩

private lemma isLinearlyStableMatrix_of_scaled_diag_dom {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |M i j| * w j < (-M i i) * w i) :
    IsLinearlyStableMatrix M := by
  rw [isLinearlyStableMatrix_iff]; intro μ hμ; rw [Module.End.hasEigenvalue_iff] at hμ
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ ‖v i‖ / w i)
    ⟨0, Finset.mem_univ 0⟩
  have hM_pos : 0 < ‖v i₀‖ / w i₀ := by
    obtain ⟨j, hj⟩ := not_forall.mp fun h ↦ hv0 (funext h)
    exact lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hj) (hw j)) (hi₀ j (Finset.mem_univ j))
  have hv_pos : 0 < ‖v i₀‖ := (div_pos_iff_of_pos_right (hw i₀)).mp hM_pos
  have hrow : (μ - (M i₀ i₀ : ℂ)) * v i₀ = ∑ j ∈ Finset.univ.erase i₀, (M i₀ j : ℂ) * v j := by
    have hrv := congrFun hv_mem i₀
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      RingHom.algebraMap_toAlgebra, Pi.smul_apply, smul_eq_mul] at hrv
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hrv; linear_combination -hrv
  have hnorm : ‖μ - (M i₀ i₀ : ℂ)‖ * ‖v i₀‖ ≤
      (∑ j ∈ Finset.univ.erase i₀, |M i₀ j| * w j) * (‖v i₀‖ / w i₀) := by
    rw [← norm_mul, hrow]
    calc ‖∑ j ∈ Finset.univ.erase i₀, (M i₀ j : ℂ) * v j‖
        ≤ ∑ j ∈ Finset.univ.erase i₀, ‖(M i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, |M i₀ j| * (w j * (‖v i₀‖ / w i₀)) := by
          gcongr with j _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
          exact ((div_le_iff₀ (hw j)).mp (hi₀ j (Finset.mem_univ j))).trans_eq (mul_comm _ _)
      _ = (∑ j ∈ Finset.univ.erase i₀, |M i₀ j| * w j) * (‖v i₀‖ / w i₀) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlt : ‖μ - (M i₀ i₀ : ℂ)‖ * ‖v i₀‖ < (-M i₀ i₀) * ‖v i₀‖ := by
    refine lt_of_le_of_lt hnorm ?_
    have hmul := mul_lt_mul_of_pos_right (hdom i₀) hM_pos
    rwa [mul_assoc, mul_div_cancel₀ _ (hw i₀).ne'] at hmul
  have hμlt : ‖μ - (M i₀ i₀ : ℂ)‖ < -M i₀ i₀ := lt_of_mul_lt_mul_right hlt hv_pos.le
  have hre := Complex.re_le_norm (μ - (M i₀ i₀ : ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re] at hre; linarith

/-- Concrete positive *E. coli* chemotaxis rates with equilibrium `(m*(L), 1/3, 2/3, 1/2)`. -/
@[expose] def chemotaxisWitnessRates : ChemotaxisRates :=
  { γ_R := 4, γ_B := 9, k₁ := 12, k₂ := 12, k₃ := 18, k₄ := 4, k₅ := 3,
    α₁ := 1, α₂ := 1, N := 4, K_off := 1, K_on := 2 }
/-- Exact equilibrium branch `X*(L)` for `chemotaxisWitnessRates` with `X*(L) 3 = 1/2`. -/
@[expose] noncomputable def chemotaxisWitnessEquilibrium (L : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![2 + 2 * Real.log ((1 + L) / (1 + L / 2)), 1 / 3, 2 / 3, 1 / 2]

/-- **Linearly Stable Perfect Homeostasis Witness for *E. coli* Chemotaxis**:
`chemotaxisWitnessRates` satisfies `IsPositive`, `chemotaxisWitnessEquilibrium` solves
`chemotaxisField` for every `L ≥ 0` with `y_p*(L) = 1 / 2` (`ExhibitsPerfectHomeostasis` on
`Set.Ici 0`), and at `L₀ = 1` the spatial Jacobian is linearly stable (scaled Gershgorin weights
`(7/4, 1, 1, 1)`). -/
theorem chemotaxisWitness_admissible_stable_and_perfectHomeostasis :
    chemotaxisWitnessRates.IsPositive ∧
      (∀ L : ℝ, 0 ≤ L → chemotaxisField chemotaxisWitnessRates
        (chemotaxisWitnessEquilibrium L, L) = 0) ∧
      IsAdmissibleMultiInputSISO chemotaxisDigraph chemotaxisInputs
        (chemotaxisField chemotaxisWitnessRates) (chemotaxisWitnessEquilibrium 1) 1 ∧
      IsLinearlyStableMatrix (spatialJacobian (chemotaxisField chemotaxisWitnessRates)
        (chemotaxisWitnessEquilibrium 1) 1) ∧
      ExhibitsPerfectHomeostasis (fun L ↦ chemotaxisWitnessEquilibrium L 3) (Set.Ici 0) ∧
      ExhibitsInfinitesimalHomeostasis (fun L ↦ chemotaxisWitnessEquilibrium L 3) 1 := by
  have hp : chemotaxisWitnessRates.IsPositive := by
    rw [ChemotaxisRates.isPositive_iff]; norm_num [chemotaxisWitnessRates]
  have hPhiHalf (L : ℝ) :
      mwcPhi chemotaxisWitnessRates (chemotaxisWitnessEquilibrium L 0) L = 1 / 2 := by
    rw [mwcPhi_def, mwcFreeEnergy_def]
    have hF0 : chemotaxisWitnessRates.N * (1 - chemotaxisWitnessEquilibrium L 0 / 2 +
        Real.log ((1 + L / chemotaxisWitnessRates.K_off) /
          (1 + L / chemotaxisWitnessRates.K_on))) = 0 := by
      simp only [chemotaxisWitnessRates, chemotaxisWitnessEquilibrium, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, div_one]; ring
    rw [hF0, Real.exp_zero]; norm_num
  have hEqAll (L : ℝ) (_ : 0 ≤ L) :
      chemotaxisField chemotaxisWitnessRates (chemotaxisWitnessEquilibrium L, L) = 0 := by
    ext i; rw [chemotaxisField_apply, hPhiHalf L]
    fin_cases i <;> simp [chemotaxisWitnessRates, chemotaxisWitnessEquilibrium] <;> norm_num
  have hAdm := (chemotaxisField_counterweight_block_vanishes chemotaxisWitnessRates hp
    (chemotaxisWitnessEquilibrium 1) 1 (by norm_num) (by simp [chemotaxisWitnessEquilibrium])
    (hEqAll 1 (by norm_num))).2.2.2.1
  have hStab : IsLinearlyStableMatrix (spatialJacobian (chemotaxisField chemotaxisWitnessRates)
      (chemotaxisWitnessEquilibrium 1) 1) := by
    obtain ⟨_, hJac, _⟩ := hasStrictFDerivAt_chemotaxisField chemotaxisWitnessRates hp
      (chemotaxisWitnessEquilibrium 1) 1 (by norm_num)
    have hJval : spatialJacobian (chemotaxisField chemotaxisWitnessRates)
        (chemotaxisWitnessEquilibrium 1) 1 =
        Matrix.of ![![-4, 0, -6, 0], ![4, -18, 6, 4], ![0, 6, -9, 0], ![0, 6, 0, -8]] := by
      rw [hJac, hPhiHalf 1]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [chemotaxisWitnessRates, chemotaxisWitnessEquilibrium] <;> norm_num
    rw [hJval]
    refine isLinearlyStableMatrix_of_scaled_diag_dom _ ![7 / 4, 1, 1, 1]
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ ?_)
    fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num
  have hPerf : ExhibitsPerfectHomeostasis (fun L ↦ chemotaxisWitnessEquilibrium L 3) (Set.Ici 0) :=
    exhibitsPerfectHomeostasis_iff.mpr fun L _ ↦
      exhibitsInfinitesimalHomeostasis_iff_hasDerivAt_zero.mpr (hasDerivAt_const L (1 / 2 : ℝ))
  exact ⟨hp, hEqAll, hAdm, hStab, hPerf, hPerf.exhibitsInfinitesimalHomeostasis (by norm_num)⟩

end Chemotaxis

/-! ### Section 2: 10-Node Dopamine Network and Appendix B Cofactor Factorization -/

section Dopamine

/-- Node `1` (`TH`, input node) of the 10-node augmented Dopamine network (Table 4). -/
abbrev dopa_TH : Fin 10 := 0
/-- Node `2` (`bh2`) of the Dopamine network. -/ abbrev dopa_bh2 : Fin 10 := 1
/-- Node `3` (`bh4`) of the Dopamine network. -/ abbrev dopa_bh4 : Fin 10 := 2
/-- Node `4` (`tyr`) of the Dopamine network. -/ abbrev dopa_tyr : Fin 10 := 3
/-- Node `5` (`L-dopa`) of the Dopamine network. -/ abbrev dopa_Ldopa : Fin 10 := 4
/-- Node `6` (`cDa`) of the Dopamine network. -/ abbrev dopa_cDa : Fin 10 := 5
/-- Node `7` (`vDa`) of the Dopamine network. -/ abbrev dopa_vDa : Fin 10 := 6
/-- Node `8` (`DAT`, non-core) of the Dopamine network. -/ abbrev dopa_DAT : Fin 10 := 7
/-- Node `9` (`tyrpool`, appendage node) of the Dopamine network. -/
abbrev dopa_tyrpool : Fin 10 := 8
/-- Node `10` (`eDa`, output node) of the Dopamine network. -/ abbrev dopa_eDa : Fin 10 := 9

/-- Decidable edge table for the 28 directed arcs of `\label{eq:DA-admissible}` (Appendix B). -/
@[expose] def dopaAdjBool (u v : Fin 10) : Bool :=
  match u.1, v.1 with
  | 0, 1 | 2, 1 | 3, 1 | 5, 1 | 9, 1 | 0, 2 | 1, 2 | 3, 2 | 5, 2 | 9, 2
  | 0, 3 | 2, 3 | 5, 3 | 8, 3 | 9, 3 | 0, 4 | 2, 4 | 3, 4 | 5, 4 | 9, 4
  | 4, 5 | 6, 5 | 7, 5 | 9, 5 | 5, 6 | 3, 8 | 6, 9 | 7, 9 => true
  | _, _ => false

/-- Augmented 10-node Dopamine digraph matching `\label{eq:DA-admissible}` (Appendix B). -/
@[expose] def dopamineAugDigraph : Digraph (Fin 10) := ⟨fun u v ↦ dopaAdjBool u v = true⟩
instance instDecidableRelDopaAdj : DecidableRel dopamineAugDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (dopaAdjBool u v = true))

/-- Adjacency characterization for `dopamineAugDigraph`. -/
@[simp, grind =] theorem dopamineAugDigraph_adj {u v : Fin 10} :
    dopamineAugDigraph.Adj u v ↔
      (u, v) ∈ ({
        (0, 1), (2, 1), (3, 1), (5, 1), (9, 1), (0, 2), (1, 2), (3, 2), (5, 2), (9, 2),
        (0, 3), (2, 3), (5, 3), (8, 3), (9, 3), (0, 4), (2, 4), (3, 4), (5, 4), (9, 4),
        (4, 5), (6, 5), (7, 5), (9, 5), (5, 6), (3, 8), (6, 9), (7, 9)} : Set (Fin 10 × Fin 10)) :=
  by fin_cases u <;> fin_cases v <;> decide

private lemma not_dopa_adj_DAT (u : Fin 10) : ¬ dopamineAugDigraph.Adj u dopa_DAT := by
  fin_cases u <;> decide

/-- Core vertex set of `dopamineAugDigraph` excludes exactly `dopa_DAT` (node `8`). -/
theorem dopamineAugDigraph_coreVertexSet :
    coreVertexSet dopamineAugDigraph dopa_TH dopa_eDa = {v : Fin 10 | v ≠ dopa_DAT} := by
  let w (u : Fin 10) (L : List (Fin 10)) (v : Fin 10)
      (h : (u :: (L ++ [v])).IsChain dopamineAugDigraph.Adj := by decide) :=
    reflTransGen_of_walk u L v h
  ext v; simp only [mem_coreVertexSet, Set.mem_ofPred_eq]
  fin_cases v
  · exact iff_of_true ⟨.refl, w 0 [4, 5, 6] 9⟩ (by decide)
  · exact iff_of_true ⟨w 0 [] 1, w 1 [2, 4, 5, 6] 9⟩ (by decide)
  · exact iff_of_true ⟨w 0 [] 2, w 2 [4, 5, 6] 9⟩ (by decide)
  · exact iff_of_true ⟨w 0 [] 3, w 3 [4, 5, 6] 9⟩ (by decide)
  · exact iff_of_true ⟨w 0 [] 4, w 4 [5, 6] 9⟩ (by decide)
  · exact iff_of_true ⟨w 0 [4] 5, w 5 [6] 9⟩ (by decide)
  · exact iff_of_true ⟨w 0 [4, 5] 6, w 6 [] 9⟩ (by decide)
  · refine iff_of_false (fun h ↦ ?_) (by decide)
    rcases ReflTransGen.cases_tail h.1 with heq | ⟨u, _, hu7⟩
    exacts [absurd heq (by decide), not_dopa_adj_DAT u hu7]
  · exact iff_of_true ⟨w 0 [3] 8, w 8 [3, 4, 5, 6] 9⟩ (by decide)
  · exact iff_of_true ⟨w 0 [4, 5, 6] 9, .refl⟩ (by decide)

/-- Membership criterion for the Dopamine core vertex set. -/
theorem mem_dopamineCoreVertexSet_iff {v : Fin 10} :
    v ∈ coreVertexSet dopamineAugDigraph dopa_TH dopa_eDa ↔ v ≠ dopa_DAT := by
  rw [dopamineAugDigraph_coreVertexSet]; rfl

/-- The 8 `ιo`-simple paths of `dopamineAugDigraph` (`Fig. 12`, `Dopamine_Result.png`). -/
@[expose] def dopamineSimplePaths : List (List (Fin 10)) :=
  [[0, 1, 2, 3, 4, 5, 6, 9], [0, 1, 2, 4, 5, 6, 9], [0, 2, 3, 4, 5, 6, 9], [0, 2, 4, 5, 6, 9],
   [0, 3, 1, 2, 4, 5, 6, 9], [0, 3, 2, 4, 5, 6, 9], [0, 3, 4, 5, 6, 9], [0, 4, 5, 6, 9]]

/-- Exact enumeration of all 8 `ιo`-simple paths of `dopamineAugDigraph`. -/
theorem isIOPath_dopamineAugDigraph_iff (P : List (Fin 10)) :
    IsIOPath dopamineAugDigraph dopa_TH dopa_eDa P ↔ P ∈ dopamineSimplePaths := by
  rw [isIOPath_iff_mem_enumPathsFin (fun _ _ ↦ .rfl) (by decide : dopa_TH ≠ dopa_eDa)]
  exact Iff.of_eq (congrArg (P ∈ ·) (by decide))

/-- **Structural Classification of the 10-Node Dopamine Network**:
`superSimpleOrderCount = 4` (`TH < L-dopa < cDa < vDa < eDa`), simple non-super-simple
`{bh2, bh4, tyr}`, appendage `K_tp = {tyrpool}` violating `SatisfiesNoCycleCondition` via
`[tyr, tyrpool]` and attaching to `L'(TH, L-dopa) = {TH, bh2, bh4, tyr, L-dopa, tyrpool}`, leaving
the four structural blocks `L'(TH, L-dopa)`, `L'(L-dopa, cDa)`, `L'(cDa, vDa)`, `L'(vDa, eDa)`. -/
theorem dopamineAugDigraph_structural_classification :
    let G := dopamineAugDigraph
    superSimpleOrderCount G dopa_TH dopa_eDa = 4 ∧
      (∀ v, IsSuperSimpleNode G dopa_TH dopa_eDa v ↔
        v = dopa_TH ∨ v = dopa_Ldopa ∨ v = dopa_cDa ∨ v = dopa_vDa ∨ v = dopa_eDa) ∧
      (∀ v, IsSimpleNode G dopa_TH dopa_eDa v ↔ v ≠ dopa_DAT ∧ v ≠ dopa_tyrpool) ∧
      ∃ (j₀ j₁ j₂ j₃ : Fin (superSimpleOrderCount G dopa_TH dopa_eDa)),
        j₀.1 = 0 ∧ j₁.1 = 1 ∧ j₂.1 = 2 ∧ j₃.1 = 3 ∧
        (∃ K_tp : AppendageComponent G dopa_TH dopa_eDa,
          K_tp.vertexSet = {dopa_tyrpool} ∧
          ¬ SatisfiesNoCycleCondition G dopa_TH dopa_eDa K_tp ∧
          attachedStructuralIdx G dopa_TH dopa_eDa K_tp = some j₀) ∧
        superSimpleStructuralVertexSet G dopa_TH dopa_eDa j₀ =
          {dopa_TH, dopa_bh2, dopa_bh4, dopa_tyr, dopa_Ldopa, dopa_tyrpool} ∧
        superSimpleStructuralVertexSet G dopa_TH dopa_eDa j₁ = {dopa_Ldopa, dopa_cDa} ∧
        superSimpleStructuralVertexSet G dopa_TH dopa_eDa j₂ = {dopa_cDa, dopa_vDa} ∧
        superSimpleStructuralVertexSet G dopa_TH dopa_eDa j₃ = {dopa_vDa, dopa_eDa} := by
  intro G
  have hSimp : ∀ v, IsSimpleNode G dopa_TH dopa_eDa v ↔ v ≠ dopa_DAT ∧ v ≠ dopa_tyrpool :=
    fun v ↦ by
      simp only [G, isSimpleNode_iff, isIOPath_dopamineAugDigraph_iff]
      fin_cases v <;> decide
  have hSS : ∀ v, IsSuperSimpleNode G dopa_TH dopa_eDa v ↔
      v = dopa_TH ∨ v = dopa_Ldopa ∨ v = dopa_cDa ∨ v = dopa_vDa ∨ v = dopa_eDa := fun v ↦ by
    simp only [G, isSuperSimpleNode_iff, isSimpleNode_iff, isIOPath_dopamineAugDigraph_iff]
    fin_cases v <;> decide
  have hApp_iff (v : Fin 10) : IsAppendageNode G dopa_TH dopa_eDa v ↔ v = 7 ∨ v = 8 := by
    rw [isAppendageNode_iff, hSimp]; fin_cases v <;> decide
  classical
  have hne : dopa_TH ≠ dopa_eDa := by decide
  have hdown : IsDownstream G dopa_TH dopa_eDa :=
    (mem_coreVertexSet.mp (mem_dopamineCoreVertexSet_iff.mpr (by decide : dopa_TH ≠ dopa_DAT))).2
  have hPshort : IsIOPath G dopa_TH dopa_eDa [0, 4, 5, 6, 9] :=
    (isIOPath_dopamineAugDigraph_iff _).mpr (by decide)
  have hPlong : IsIOPath G dopa_TH dopa_eDa [0, 1, 2, 3, 4, 5, 6, 9] :=
    (isIOPath_dopamineAugDigraph_iff _).mpr (by decide)
  have hq : superSimpleOrderCount G dopa_TH dopa_eDa = 4 := by
    rw [superSimpleOrderCount_def, Nat.card_eq_fintype_card, Fintype.card_of_subtype
      ({0, 4, 5, 6, 9} : Finset (Fin 10)) fun v ↦ by rw [hSS]; fin_cases v <;> decide]
    decide
  have hcast : superSimpleOrderCount G dopa_TH dopa_eDa + 1 = 5 := by rw [hq]
  have hseq (i : Fin (superSimpleOrderCount G dopa_TH dopa_eDa + 1)) :
      superSimpleSeq G dopa_TH dopa_eDa i = (![0, 4, 5, 6, 9] : Fin 5 → Fin 10) (i.cast hcast) := by
    let f : Fin 5 → Fin 10 := fun k ↦ superSimpleSeq G dopa_TH dopa_eDa (k.cast hcast.symm)
    let g : Fin 5 → Fin 10 := ![0, 4, 5, 6, 9]
    have hidx : ∀ u v : Fin 10, u ∈ ({0, 4, 5, 6, 9} : Finset (Fin 10)) →
        v ∈ ({0, 4, 5, 6, 9} : Finset (Fin 10)) → v < u →
        ([0, 4, 5, 6, 9] : List (Fin 10)).idxOf v < ([0, 4, 5, 6, 9] : List (Fin 10)).idxOf u :=
      by decide
    have hf_mono : StrictMono f := fun a b hab ↦ by
      have huv := (superSimplePrecedes_superSimpleSeq_iff (i := a.cast hcast.symm)
        (j := b.cast hcast.symm) hne hdown).mpr hab
      rcases lt_trichotomy (f a) (f b) with hlt | heq | hgt
      · exact hlt
      · change superSimplePrecedes G dopa_TH dopa_eDa (f a) (f b) at huv
        rw [heq] at huv; exact absurd huv superSimplePrecedes_irrefl
      · have hfa : f a ∈ ({0, 4, 5, 6, 9} : Finset (Fin 10)) := by
          rcases (hSS (f a)).mp huv.1 with h | h | h | h | h <;> simp [h]
        have hfb : f b ∈ ({0, 4, 5, 6, 9} : Finset (Fin 10)) := by
          rcases (hSS (f b)).mp huv.2.1 with h | h | h | h | h <;> simp [h]
        exact absurd (superSimplePrecedes_iff_idxOf.mpr ⟨huv.2.1, huv.1, _, hPshort,
          hidx _ _ hfa hfb hgt⟩) (superSimplePrecedes_asymm huv)
    have hrange : Set.range f = Set.range g := by
      ext v; refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩ <;> subst hk
      · rcases (hSS (f k)).mp ((mem_range_superSimpleSeq_iff hne hdown).mp
          ⟨k.cast hcast.symm, rfl⟩) with heq | heq | heq | heq | heq <;> rw [heq]
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
      · obtain ⟨j, hj⟩ := (mem_range_superSimpleSeq_iff hne hdown).mpr
          ((hSS (g k)).mpr (by fin_cases k <;> decide))
        exact ⟨j.cast hcast, by simpa [f] using hj⟩
    exact congrFun ((hf_mono.range_inj_of_wellFoundedLT (by decide : StrictMono g)).mp hrange)
      (i.cast hcast)
  let j₀ : Fin (superSimpleOrderCount G dopa_TH dopa_eDa) := ⟨0, by omega⟩
  let j₁ : Fin (superSimpleOrderCount G dopa_TH dopa_eDa) := ⟨1, by omega⟩
  let j₂ : Fin (superSimpleOrderCount G dopa_TH dopa_eDa) := ⟨2, by omega⟩
  let j₃ : Fin (superSimpleOrderCount G dopa_TH dopa_eDa) := ⟨3, by omega⟩
  have hint0 (v : Fin 10) (hv : v ∈ ({1, 2, 3} : Set (Fin 10))) :
      v ∈ simpleInterval G dopa_TH dopa_eDa j₀ :=
    mem_simpleInterval_of_isIOPath_between hne hdown j₀ hPlong
      (L := []) (M := [1, 2, 3]) (R := [5, 6, 9]) (by rw [hseq, hseq]; rfl) (by simpa using hv)
  have hApp8 : IsAppendageNode G dopa_TH dopa_eDa 8 := (hApp_iff 8).mpr (.inr rfl)
  let K_tp : AppendageComponent G dopa_TH dopa_eDa :=
    (appendageSubnetwork G dopa_TH dopa_eDa).toSCC ⟨8, hApp8⟩
  have h7_unique {x : appendageVertexSet G dopa_TH dopa_eDa}
      (hwalk : ReflTransGen (appendageSubnetwork G dopa_TH dopa_eDa).Adj x
        ⟨7, (hApp_iff 7).mpr (.inl rfl)⟩) :
      x.1 = 7 := by
    rcases ReflTransGen.cases_tail hwalk with rfl | ⟨w, _, hw7⟩
    exacts [rfl, absurd (appendageSubnetwork_adj.mp hw7) (not_dopa_adj_DAT w.1)]
  have hKtp_set : K_tp.vertexSet = {8} := by
    ext v; simp only [Set.mem_singleton_iff]
    refine ⟨fun ⟨hvApp, hvCar⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨hApp8, rfl⟩⟩
    rcases (hApp_iff v).mp hvApp with rfl | rfl
    · have h8eq7 := h7_unique (Digraph.SCC.reflTransGen_of_mem_carrier
        (rfl : ⟨8, hApp8⟩ ∈ K_tp.carrier) hvCar)
      simp at h8eq7
    · rfl
  let u3 : {x : Fin 10 // ¬ IsSuperSimpleNode G dopa_TH dopa_eDa x} :=
    ⟨3, fun h ↦ absurd ((hSS 3).mp h) (by decide)⟩
  let u8 : {x : Fin 10 // ¬ IsSuperSimpleNode G dopa_TH dopa_eDa x} :=
    ⟨8, fun h ↦ absurd ((hSS 8).mp h) (by decide)⟩
  have hC38 : (G.induce {x : Fin 10 | ¬ IsSuperSimpleNode G dopa_TH dopa_eDa x}).IsDirectedCycle
      [u3, u8] :=
    ⟨by simp, by simp [u3, u8],
      List.isChain_cons_cons.mpr ⟨Digraph.induce_adj.mpr (by decide : G.Adj 3 8), .singleton _⟩,
      Digraph.induce_adj.mpr (by decide : G.Adj 8 3)⟩
  have hNotNoCycle : ¬ SatisfiesNoCycleCondition G dopa_TH dopa_eDa K_tp :=
    (not_satisfiesNoCycleCondition_iff hne hdown K_tp).mpr
      ⟨[u3, u8], hC38, ⟨u8, by simp, by simp [hKtp_set, u8]⟩, ⟨u3, by simp, by simp [hKtp_set, u3]⟩⟩
  have hAttTp : attachedStructuralIdx G dopa_TH dopa_eDa K_tp = some j₀ :=
    (attachedStructuralIdx_eq_some_iff hne hdown K_tp j₀).mpr
      ⟨hNotNoCycle, [u3, u8], hC38, ⟨u8, by simp, by simp [hKtp_set, u8]⟩,
        ⟨u3, by simp, hint0 3 (by simp)⟩⟩
  have hNoAtt7 (K : AppendageComponent G dopa_TH dopa_eDa) (h7K : (7 : Fin 10) ∈ K.vertexSet) :
      attachedStructuralIdx G dopa_TH dopa_eDa K = none :=
    attachedStructuralIdx_eq_none_of_satisfies (noCycle_of_in_superSimple hne hdown K
      fun x hx u hu ↦ by
        rw [h7_unique (Digraph.SCC.reflTransGen_of_mem_carrier hx.2 h7K.2)] at hu
        exact absurd hu (not_dopa_adj_DAT u))
  have hmem_struct (j : Fin (superSimpleOrderCount G dopa_TH dopa_eDa)) (v : Fin 10) :
      v ∈ superSimpleStructuralVertexSet G dopa_TH dopa_eDa j ↔
        v = superSimpleSeq G dopa_TH dopa_eDa j.castSucc ∨
        v = superSimpleSeq G dopa_TH dopa_eDa j.succ ∨
        (j = j₀ ∧ (v ∈ ({1, 2, 3} : Set (Fin 10)) ∨ v = 8)) := by
    rw [mem_superSimpleStructuralVertexSet_iff]
    refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
    · rintro (hv | ⟨K, hK, hvK⟩)
      · have hv123 : v ∈ ({1, 2, 3} : Set (Fin 10)) := by
          have h1 := (hSimp v).mp (isSimpleNode_of_mem_simpleInterval hv)
          have h2 := not_isSuperSimpleNode_of_mem_simpleInterval hv; rw [hSS] at h2
          revert h1 h2; fin_cases v <;> decide
        exact ⟨by_contra fun hne' ↦ Set.disjoint_left.mp
          (pairwise_disjoint_simpleInterval hne hdown hne') hv (hint0 v hv123), .inl hv123⟩
      · rcases (hApp_iff v).mp hvK.1 with rfl | rfl
        · rw [hNoAtt7 K hvK] at hK; exact absurd hK (by simp)
        · rw [← Digraph.SCC.mem_carrier.mp hvK.2, hAttTp] at hK
          exact ⟨(Option.some.inj hK).symm, .inr rfl⟩
    · rintro ⟨rfl, hv123 | rfl⟩
      · exact .inl (hint0 v hv123)
      · exact .inr ⟨K_tp, hAttTp, by simp [hKtp_set]⟩
  have hV (k : Fin 4) (S : Set (Fin 10))
      (hdec : ∀ v : Fin 10, (v = (![0, 4, 5, 6, 9] : Fin 5 → Fin 10) k.castSucc ∨
        v = (![0, 4, 5, 6, 9] : Fin 5 → Fin 10) k.succ ∨
        (k.1 = 0 ∧ (v ∈ ({1, 2, 3} : Set (Fin 10)) ∨ v = 8))) ↔ v ∈ S) :
      superSimpleStructuralVertexSet G dopa_TH dopa_eDa (k.cast hq.symm) = S := by
    ext v
    rw [hmem_struct, hseq, hseq, show (k.cast hq.symm = j₀) ↔ k.1 = 0 from Fin.ext_iff,
      show ((k.cast hq.symm).castSucc.cast hcast) = k.castSucc from Fin.ext rfl,
      show ((k.cast hq.symm).succ.cast hcast) = k.succ from Fin.ext rfl]
    exact hdec v
  refine ⟨hq, hSS, hSimp, j₀, j₁, j₂, j₃, rfl, rfl, rfl, rfl,
    ⟨K_tp, hKtp_set, hNotNoCycle, hAttTp⟩,
    hV 0 _ (fun v ↦ by fin_cases v <;> decide),
    hV 1 _ (fun v ↦ by fin_cases v <;> decide),
    hV 2 _ (fun v ↦ by fin_cases v <;> decide),
    hV 3 _ (fun v ↦ by fin_cases v <;> decide)⟩

/-- The `5 × 5` Dopamine structural homeostasis block `B₁` for `L'(TH, L-dopa)` displayed in
Appendix B (`Manuscript.tex` L1759–1766): rows `(bh2, bh4, tyr, tyrpool, L-dopa)` (`1,2,3,8,4`)
and columns `(TH, bh2, bh4, tyr, tyrpool)` (`0,1,2,3,8`). -/
@[expose] def dopamineBlockB1 {R : Type*} (J : Matrix (Fin 10) (Fin 10) R) :
    Matrix (Fin 5) (Fin 5) R := J.submatrix ![1, 2, 3, 8, 4] ![0, 1, 2, 3, 8]
/-- Evaluation of `dopamineBlockB1`. -/
@[simp, grind =] theorem dopamineBlockB1_apply {R : Type*} (J : Matrix (Fin 10) (Fin 10) R)
    (i j : Fin 5) :
    dopamineBlockB1 J i j =
      J ((![1, 2, 3, 8, 4] : Fin 5 → Fin 10) i) ((![0, 1, 2, 3, 8] : Fin 5 → Fin 10) j) := rfl

/-- Core vertex subtype `{v : Fin 10 // v ≠ dopa_DAT}` of the 10-node Dopamine network. -/
abbrev DopamineCoreNode : Type := {v : Fin 10 // v ≠ dopa_DAT}

/-- **Appendix B Dopamine Cofactor Factorization and Block Irreducibility**: for every
`dopamineAugDigraph`-compatible matrix `J`, `det H` reduces to `± J dopa_DAT dopa_DAT * det H_core`,
`det H_core = - J dopa_cDa dopa_Ldopa * J dopa_vDa dopa_cDa * J dopa_eDa dopa_vDa * det B₁`, and
all four formal core factors (`f_{6,5}`, `f_{7,6}`, `f_{10,7}`, `det B₁`) are `Irreducible`. -/
theorem dopamineAugDigraph_det_factorization_and_irreducibility :
    (∀ {R : Type*} [CommRing R] (J : Matrix (Fin 10) (Fin 10) R),
      IsMatrixCompatible dopamineAugDigraph J →
      let Jc : Matrix DopamineCoreNode DopamineCoreNode R := J.submatrix Subtype.val Subtype.val
      let thC : DopamineCoreNode := ⟨dopa_TH, by decide⟩
      let edaC : DopamineCoreNode := ⟨dopa_eDa, by decide⟩
      (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        (sisoHomeostasisMatrix J dopa_TH dopa_eDa).det =
          ε * J dopa_DAT dopa_DAT * (sisoHomeostasisMatrix Jc thC edaC).det) ∧
      (sisoHomeostasisMatrix Jc thC edaC).det =
        - (J dopa_cDa dopa_Ldopa * J dopa_vDa dopa_cDa * J dopa_eDa dopa_vDa *
            (dopamineBlockB1 J).det)) ∧
    (let F := formalJacobian dopamineAugDigraph
     Irreducible (F dopa_cDa dopa_Ldopa) ∧ Irreducible (F dopa_vDa dopa_cDa) ∧
       Irreducible (F dopa_eDa dopa_vDa) ∧ Irreducible (dopamineBlockB1 F).det) := by
  refine ⟨fun {R} _ J hComp ↦ ?_, ?_⟩
  · classical
    intro Jc thC edaC
    have hdown : IsDownstream dopamineAugDigraph dopa_TH dopa_eDa :=
      (mem_coreVertexSet.mp (mem_dopamineCoreVertexSet_iff.mpr (by decide))).2
    have hCoreRed : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        (sisoHomeostasisMatrix J dopa_TH dopa_eDa).det =
          ε * J dopa_DAT dopa_DAT * (sisoHomeostasisMatrix Jc thC edaC).det := by
      obtain ⟨_, hH⟩ := core_reduction_det_siso dopamineAugDigraph J dopa_TH dopa_eDa hComp
      obtain ⟨ε, hε, hEq⟩ := hH hdown
      have hV1 : (J.submatrix
          (Subtype.val : {v : Fin 10 | ¬ IsDownstream dopamineAugDigraph 0 v} → Fin 10)
          Subtype.val).det = J 7 7 := by
        let e1 : Unit ≃ {v : Fin 10 | ¬ IsDownstream dopamineAugDigraph 0 v} := Equiv.mk
          (fun _ ↦ ⟨7, fun h ↦ mem_dopamineCoreVertexSet_iff.mp
            ⟨h, isDownstream_of_adj (by decide : dopamineAugDigraph.Adj 7 9)⟩ rfl⟩)
          (fun _ ↦ ()) (fun ⟨⟩ ↦ rfl)
          (fun ⟨v, hv⟩ ↦ Subtype.ext (by_contra fun hne ↦
            hv (mem_coreVertexSet.mp (mem_dopamineCoreVertexSet_iff.mpr (Ne.symm hne))).1))
        rw [← Matrix.det_submatrix_equiv_self e1, Matrix.det_unique]; rfl
      have hV3 : (J.submatrix
          (Subtype.val : {v : Fin 10 | IsDownstream dopamineAugDigraph 0 v ∧
            ¬ IsUpstream dopamineAugDigraph 9 v} → Fin 10) Subtype.val).det = 1 :=
        @Matrix.det_isEmpty _ _ _ _ _ ⟨fun ⟨v, hv1, hv2⟩ ↦ by
          by_cases h7 : v = 7
          · exact hv2 (h7 ▸ isDownstream_of_adj (by decide : dopamineAugDigraph.Adj 7 9))
          · exact hv2 (mem_coreVertexSet.mp (mem_dopamineCoreVertexSet_iff.mpr h7)).2⟩ _
      let eCore : DopamineCoreNode ≃ coreVertexSet dopamineAugDigraph dopa_TH dopa_eDa := Equiv.mk
        (fun x ↦ ⟨x.1, mem_dopamineCoreVertexSet_iff.mpr x.2⟩)
        (fun x ↦ ⟨x.1, mem_dopamineCoreVertexSet_iff.mp x.2⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
      let thV : coreVertexSet dopamineAugDigraph dopa_TH dopa_eDa :=
        ⟨dopa_TH, isDownstream_refl _ _, hdown⟩
      let eCoreSub : {v : DopamineCoreNode // v ≠ thC} ≃
          {v : coreVertexSet dopamineAugDigraph dopa_TH dopa_eDa // v ≠ thV} := Equiv.mk
        (fun v ↦ ⟨eCore v.1, fun h ↦ by
          have hv : (eCore v.1).1 = thV.1 := congrArg Subtype.val h
          exact v.2 (Subtype.ext hv)⟩)
        (fun v ↦ ⟨eCore.symm v.1, fun h ↦ by
          have hv : (eCore.symm v.1).1 = thC.1 := congrArg Subtype.val h
          exact v.2 (Subtype.ext hv)⟩)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hDetCoreEq :
          (sisoHomeostasisMatrix
            (J.submatrix (Subtype.val : coreVertexSet dopamineAugDigraph 0 9 → Fin 10) Subtype.val)
            thV ⟨dopa_eDa, hdown, isUpstream_refl _ _⟩).det =
          (sisoHomeostasisMatrix Jc thC edaC).det := by
        rw [← Matrix.det_submatrix_equiv_self eCoreSub]; congr 1; ext r c
        simp only [Matrix.submatrix_apply, sisoHomeostasisMatrix_apply, Jc]
        have hsw (x : DopamineCoreNode) :
            (Equiv.swap thV ⟨9, hdown, isUpstream_refl _ _⟩ (eCore x)).1 =
              (Equiv.swap thC edaC x).1 := by
          by_cases h0 : x = thC
          · subst h0; simp [eCore, thC, edaC, thV]
          · by_cases h9 : x = edaC
            · subst h9; simp [eCore, thC, edaC, thV]
            · rw [Equiv.swap_apply_of_ne_of_ne
                (fun h ↦ h0 (Subtype.ext (by simpa [eCore, thC, thV] using congrArg Subtype.val h)))
                (fun h ↦ h9 (Subtype.ext (by simpa [eCore, edaC] using congrArg Subtype.val h))),
                Equiv.swap_apply_of_ne_of_ne h0 h9]; rfl
        exact congrArg (J r.1.1) (hsw c.1)
      rw [hV1, hV3, mul_one, hDetCoreEq] at hEq; exact ⟨ε, hε, hEq⟩
    let rVec : Fin 8 → {v : DopamineCoreNode // v ≠ thC} :=
      ![⟨⟨1, by decide⟩, by decide⟩, ⟨⟨2, by decide⟩, by decide⟩, ⟨⟨3, by decide⟩, by decide⟩,
        ⟨⟨8, by decide⟩, by decide⟩, ⟨⟨4, by decide⟩, by decide⟩, ⟨⟨5, by decide⟩, by decide⟩,
        ⟨⟨6, by decide⟩, by decide⟩, ⟨⟨9, by decide⟩, by decide⟩]
    let eR : Fin 8 ≃ {v : DopamineCoreNode // v ≠ thC} := Equiv.ofBijective rVec
      ((Fintype.bijective_iff_injective_and_card rVec).mpr ⟨by decide, by decide⟩)
    let σ : Equiv.Perm (Fin 8) :=
      ⟨![7, 0, 1, 2, 3, 4, 5, 6], ![1, 2, 3, 4, 5, 6, 7, 0], by decide, by decide⟩
    let Hc := sisoHomeostasisMatrix Jc thC edaC
    let M := (Hc.submatrix eR eR).submatrix id σ
    have hSwapVal (x : DopamineCoreNode) :
        (Equiv.swap thC edaC x).1 = if x.1 = 0 then 9 else if x.1 = 9 then 0 else x.1 := by
      by_cases h0 : x.1 = 0
      · rw [show x = thC from Subtype.ext h0]; decide
      · by_cases h9 : x.1 = 9
        · rw [show x = edaC from Subtype.ext h9]; decide
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ h0 (congrArg Subtype.val h))
            (fun h ↦ h9 (congrArg Subtype.val h))]
          simp [h0, h9]
    have hEntry (i j : Fin 8) : M i j =
        J ((![1, 2, 3, 8, 4, 5, 6, 9] : Fin 8 → Fin 10) i)
          ((![0, 1, 2, 3, 8, 4, 5, 6] : Fin 8 → Fin 10) j) := by
      simp only [M, Matrix.submatrix_apply, id_eq, Hc, Jc, sisoHomeostasisMatrix_apply, hSwapVal]
      fin_cases i <;> fin_cases j <;> rfl
    let blk : Fin 8 → Fin 4 := ![0, 0, 0, 0, 0, 1, 2, 3]
    have hBT : M.BlockTriangular blk := fun i j hij ↦ by
      rw [hEntry]
      have h0 : (![0, 1, 2, 3, 8, 4, 5, 6] : Fin 8 → Fin 10) j ≠
          (![1, 2, 3, 8, 4, 5, 6, 9] : Fin 8 → Fin 10) i ∧
          dopaAdjBool ((![0, 1, 2, 3, 8, 4, 5, 6] : Fin 8 → Fin 10) j)
            ((![1, 2, 3, 8, 4, 5, 6, 9] : Fin 8 → Fin 10) i) = false := by
        revert hij; fin_cases i <;> fin_cases j <;> decide
      exact hComp _ _ h0.1 (by change ¬ dopaAdjBool _ _ = true; rw [h0.2]; decide)
    have hcol : M.det = - Hc.det := by
      rw [Matrix.det_permute', Matrix.det_submatrix_equiv_self eR]
      simp [show Equiv.Perm.sign σ = -1 by decide]
    have hb0 : (M.toSquareBlock blk 0).det = (dopamineBlockB1 J).det := by
      let emb : Fin 5 ≃ {i : Fin 8 // blk i = 0} :=
        Equiv.ofBijective ![⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide, by decide⟩)
      rw [Matrix.toSquareBlock_def, ← Matrix.det_submatrix_equiv_self emb]; congr 1
      ext i j; simp only [Matrix.submatrix_apply, hEntry]; fin_cases i <;> fin_cases j <;> rfl
    have hdetM := Matrix.BlockTriangular.det_fintype hBT
    rw [hcol, Fin.prod_univ_four, hb0, subblock_det_fin1 M blk 1 5 rfl,
      subblock_det_fin1 M blk 2 6 rfl, subblock_det_fin1 M blk 3 7 rfl,
      hEntry 5 5, hEntry 6 6, hEntry 7 7] at hdetM
    change - Hc.det = (dopamineBlockB1 J).det * J 5 4 * J 6 5 * J 9 6 at hdetM
    exact ⟨hCoreRed, by rw [← neg_eq_iff_eq_neg, hdetM]; ring⟩
  · refine ⟨irreducible_formalJacobian_entry _ (.inr (by decide)),
      irreducible_formalJacobian_entry _ (.inr (by decide)),
      irreducible_formalJacobian_entry _ (.inr (by decide)), ?_⟩
    exact irreducible_det_submatrix_formalJacobian dopamineAugDigraph (by decide) (by decide)
      (isFullyIndecomposable_fintype_iff.mpr ⟨inferInstance, fun h1 ↦ absurd h1 (by decide), by
        simp only [Finset.nonempty_iff_ne_empty]; decide⟩)

end Dopamine

end Papers.arxiv_2603_08882
