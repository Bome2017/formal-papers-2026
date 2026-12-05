module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur F. Ramos, David Barros Hulak, Ruy J.
   G. B. de Queiroz, "Pair-Trace Absorption Certificates for Regular Induced Subgraphs",
   arXiv:2604.23882, https://arxiv.org/abs/2604.23882. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23882.Defs
public import Papers.arxiv_2604_23882.ModularThreshold
public import Papers.arxiv_2604_23882.TwinTailAbsorption
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basis-Tail Absorption, Worked Example, and Structural Calibrations

This module formalizes Sections 9.1–9.4 of Ramos, Hulak, and de Queiroz,
*Pair-Trace Absorption Certificates for Regular Induced Subgraphs* (`arXiv:2604.23882`), under
standard Lean axioms:

- **Singleton basis and basis-tail absorption** (§9.1, `thm:basis-tail`, `cor:first-bit-basis`):
  `singleton_basis_expansion_smul`, `singleton_basis_expansion`, `singleton_linearIndependent`,
  `singleton_span_top`, `basis_tail_absorption`, and `first_bit_basis_pair_absorption`.
- **Worked example of a mod-2 to mod-4 lift** (§9.2): `workedExampleGraph`, `workedExampleCore`,
  and `worked_example_mod2_to_mod4`.
- **Perfect graph calibration** (§9.3, `prop:perfect`): `card_le_indepNum_mul_chromaticNumber`,
  `perfect_graph_calibration`, and the six named subclass calibrations for split graphs, threshold
  graphs, cographs, interval graphs, chordal graphs, and bipartite graphs.
- **Neighborhood diversity calibration and structure of hard graphs** (§9.4, `prop:nd`,
  `cor:hard-structure`): `HasNeighborhoodDiversityAtMost`, `neighborhoodDiversity`,
  `neighborhood_diversity_calibration`, `hard_graph_neighborhood_diversity_gt`, and
  `hard_family_neighborhood_diversity_omega`.
-/

namespace Papers.arxiv_2604_23882

public section

variable {V : Type*}

/-! ### Singleton basis in `QuotConst (ZMod 2) U` and basis-tail absorption (§9.1) -/

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_sub_add_cancel (a c : ZMod 2) : a - (a + c) = c := by
  fin_cases a <;> fin_cases c <;> rfl

/-- In `QuotConst (ZMod 2) U`, every vector `b : U → ZMod 2` expands in the singleton basis
`{[1_{u}] : u ≠ u₀}` with coefficients `b u + b u₀`. -/
theorem singleton_basis_expansion_smul {U : Type*} [Fintype U] [DecidableEq U]
    (u₀ : U) (b : U → ZMod 2) :
    quotMk (ZMod 2) U b =
      ∑ u ∈ Finset.univ.erase u₀,
        (b u + b u₀) • quotMk (ZMod 2) U (indicatorVec (ZMod 2) ({u} : Finset U)) := by
  have hsum :
      ∑ u ∈ Finset.univ.erase u₀,
          (b u + b u₀) • quotMk (ZMod 2) U (indicatorVec (ZMod 2) ({u} : Finset U)) =
        quotMk (ZMod 2) U
          (∑ u ∈ Finset.univ.erase u₀,
            (b u + b u₀) • indicatorVec (ZMod 2) ({u} : Finset U)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul]
  rw [hsum, quotMk_eq_iff]
  refine ⟨b u₀, fun v => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hv : v = u₀
  · subst hv
    have hzero :
        ∑ u ∈ Finset.univ.erase v,
          (b u + b v) * indicatorVec (ZMod 2) ({u} : Finset U) v = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      have hnot : v ∉ ({u} : Finset U) := by simp [huv.symm]
      rw [indicatorVec_of_notMem (ZMod 2) hnot, mul_zero]
    rw [hzero, sub_zero]
  · have hvmem : v ∈ Finset.univ.erase u₀ := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
    have hsingle :
        ∑ u ∈ Finset.univ.erase u₀,
          (b u + b u₀) * indicatorVec (ZMod 2) ({u} : Finset U) v = b v + b u₀ := by
      rw [Finset.sum_eq_single v]
      · rw [indicatorVec_of_mem (ZMod 2) (Finset.mem_singleton_self v), mul_one]
      · intro u _ huv
        have hnot : v ∉ ({u} : Finset U) := by simp [huv.symm]
        rw [indicatorVec_of_notMem (ZMod 2) hnot, mul_zero]
      · intro hnot
        exact absurd hvmem hnot
    rw [hsingle]
    exact zmod2_sub_add_cancel (b v) (b u₀)

/-- Filtered-sum form of the singleton basis expansion:
`[b] = ∑_{u ≠ u₀, b u + b u₀ = 1} [1_{u}]` in `QuotConst (ZMod 2) U`. -/
theorem singleton_basis_expansion {U : Type*} [Fintype U] [DecidableEq U]
    (u₀ : U) (b : U → ZMod 2) :
    quotMk (ZMod 2) U b =
      ∑ u ∈ Finset.univ.filter (fun u : U => u ≠ u₀ ∧ b u + b u₀ = 1),
        quotMk (ZMod 2) U (indicatorVec (ZMod 2) ({u} : Finset U)) := by
  rw [singleton_basis_expansion_smul u₀ b]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase u₀) (fun u => b u + b u₀ = 1)]
  have hzero :
      ∑ u ∈ (Finset.univ.erase u₀).filter (fun u => ¬ b u + b u₀ = 1),
        (b u + b u₀) • quotMk (ZMod 2) U (indicatorVec (ZMod 2) ({u} : Finset U)) = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have hne : b u + b u₀ ≠ 1 := (Finset.mem_filter.mp hu).2
    rcases zmod2_eq_zero_or_one (b u + b u₀) with h0 | h1
    · rw [h0, zero_smul]
    · exact absurd h1 hne
  rw [hzero, add_zero]
  have hfilt :
      (Finset.univ.erase u₀).filter (fun u => b u + b u₀ = 1) =
        Finset.univ.filter (fun u : U => u ≠ u₀ ∧ b u + b u₀ = 1) := by
    ext u
    simp [Finset.mem_erase]
  rw [hfilt]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [(Finset.mem_filter.mp hu).2.2, one_smul]

/-- The singleton classes `{[1_{u}] : u ≠ u₀}` are linearly independent over `ZMod 2` in
`QuotConst (ZMod 2) U`. -/
theorem singleton_linearIndependent {U : Type*} [Finite U] (u₀ : U) :
    LinearIndependent (ZMod 2)
      (fun u : {u : U // u ≠ u₀} =>
        quotMk (ZMod 2) U (indicatorVec (ZMod 2) ({u.1} : Finset U))) := by
  classical
  have := Fintype.ofFinite U
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmap :
      quotMk (ZMod 2) U
        (∑ u : {u : U // u ≠ u₀},
          c u • indicatorVec (ZMod 2) ({u.1} : Finset U)) = 0 := by
    rw [map_sum]
    simpa only [map_smul] using hc
  rcases quotMk_eq_zero_iff.mp hmap with ⟨k, hk⟩
  have hk0 : k = 0 := by
    have h0 := hk u₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
    have hsum0 :
        ∑ u : {u : U // u ≠ u₀},
          c u * indicatorVec (ZMod 2) ({u.1} : Finset U) u₀ = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have hnot : u₀ ∉ ({u.1} : Finset U) := by simp [u.2.symm]
      rw [indicatorVec_of_notMem (ZMod 2) hnot, mul_zero]
    exact h0.symm.trans hsum0
  intro w
  have hw := hk w.1
  rw [hk0] at hw
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hw
  have hsingle :
      ∑ u : {u : U // u ≠ u₀},
        c u * indicatorVec (ZMod 2) ({u.1} : Finset U) w.1 = c w := by
    rw [Finset.sum_eq_single w]
    · rw [indicatorVec_of_mem (ZMod 2) (Finset.mem_singleton_self w.1), mul_one]
    · intro u _ huw
      have hne : w.1 ≠ u.1 := fun h => huw (Subtype.ext h.symm)
      have hnot : w.1 ∉ ({u.1} : Finset U) := by simp [hne]
      rw [indicatorVec_of_notMem (ZMod 2) hnot, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ w) hnot
  exact hsingle.symm.trans hw

/-- The singleton classes `{[1_{u}] : u ≠ u₀}` span `QuotConst (ZMod 2) U`. -/
theorem singleton_span_top {U : Type*} [Finite U] (u₀ : U) :
    Submodule.span (ZMod 2)
      (Set.range (fun u : {u : U // u ≠ u₀} =>
        quotMk (ZMod 2) U (indicatorVec (ZMod 2) ({u.1} : Finset U)))) = ⊤ := by
  classical
  have := Fintype.ofFinite U
  rw [eq_top_iff]
  intro x _
  rcases Submodule.Quotient.mk_surjective _ x with ⟨b, rfl⟩
  change quotMk (ZMod 2) U b ∈ _
  rw [singleton_basis_expansion_smul u₀ b]
  refine Submodule.sum_mem _ fun u hu => ?_
  have hu' : u ≠ u₀ := (Finset.mem_erase.mp hu).1
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨u, hu'⟩, rfl⟩

/-- Basis-tail absorption: if a `q`-fold twin tail over `U ⊆ A` has the prescribed singleton
block parities relative to a distinguished vertex `u₀ ∈ U` and all remaining block traces sum to
zero in `QuotConst (ZMod 2) U`, then `U` is `2q`-modular, and regular whenever `|U| ≤ 2q`. -/
theorem basis_tail_absorption [DecidableEq V] {G : SimpleGraph V} {q d : ℕ}
    (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A) (u₀ : U)
    {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (hP : IsQFoldTwinTail G q A U P B)
    (hsing : ∀ u : U, u ≠ u₀ →
      ((Finset.univ.filter (fun i : ι => B i = ({u} : Finset U))).card : ZMod 2) =
        b u.1 + b u₀.1)
    (hrem :
      ∑ i ∈ Finset.univ.filter (fun i : ι => ∀ u : U, u ≠ u₀ → B i ≠ ({u} : Finset U)),
        quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)) = 0) :
    IsModular G (2 * q) U ∧ (U.card ≤ 2 * q → IsRegularInduced G U) := by
  classical
  refine qFold_twin_tail_absorption hq hb hUA hP ?_
  rw [singleton_basis_expansion_smul u₀ (fun u : U => b u.1)]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : ι => ∃ u : U, u ≠ u₀ ∧ B i = ({u} : Finset U))]
  have hrem_filt :
      Finset.univ.filter (fun i : ι => ¬ ∃ u : U, u ≠ u₀ ∧ B i = ({u} : Finset U)) =
        Finset.univ.filter (fun i : ι => ∀ u : U, u ≠ u₀ → B i ≠ ({u} : Finset U)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
  rw [hrem_filt, hrem, add_zero]
  have hbiUnion :
      Finset.univ.filter (fun i : ι => ∃ u : U, u ≠ u₀ ∧ B i = ({u} : Finset U)) =
        (Finset.univ.erase u₀).biUnion
          (fun u : U => Finset.univ.filter (fun i : ι => B i = ({u} : Finset U))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase]
    constructor
    · rintro ⟨u, hu, hBi⟩
      exact ⟨u, ⟨hu, trivial⟩, hBi⟩
    · rintro ⟨u, ⟨hu, _⟩, hBi⟩
      exact ⟨u, hu, hBi⟩
  have hdisj :
      Set.PairwiseDisjoint (Finset.univ.erase u₀ : Set U)
        (fun u : U => Finset.univ.filter (fun i : ι => B i = ({u} : Finset U))) := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 : B i = {u₁} := (Finset.mem_filter.mp hi₁).2
    have h2 : B i = {u₂} := (Finset.mem_filter.mp hi₂).2
    exact hne (Finset.singleton_injective (h1.symm.trans h2))
  rw [hbiUnion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u ≠ u₀ := (Finset.mem_erase.mp hu).1
  have hconst :
      ∑ i ∈ Finset.univ.filter (fun i : ι => B i = ({u} : Finset U)),
          quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)) =
        ∑ _i ∈ Finset.univ.filter (fun i : ι => B i = ({u} : Finset U)),
          quotMk (ZMod 2) U (indicatorVec (ZMod 2) ({u} : Finset U)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul (ZMod 2), hsing u hu']

/-- First-bit basis-pair absorption: specialization of `basis_tail_absorption` to `q = 2`,
yielding a `4`-modular core `U`. -/
theorem first_bit_basis_pair_absorption [DecidableEq V] {G : SimpleGraph V} {d : ℕ}
    {A U : Finset V} {b : V → ZMod 2}
    (hb : IsTopBitLabel G 2 A d b) (hUA : U ⊆ A) (u₀ : U)
    {ι : Type*} [Fintype ι] {P : ι → Finset V} {B : ι → Finset U}
    (hP : IsQFoldTwinTail G 2 A U P B)
    (hsing : ∀ u : U, u ≠ u₀ →
      ((Finset.univ.filter (fun i : ι => B i = ({u} : Finset U))).card : ZMod 2) =
        b u.1 + b u₀.1)
    (hrem :
      ∑ i ∈ Finset.univ.filter (fun i : ι => ∀ u : U, u ≠ u₀ → B i ≠ ({u} : Finset U)),
        quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)) = 0) :
    IsModular G 4 U :=
  (basis_tail_absorption (by decide : 0 < 2) hb hUA u₀ hP hsing hrem).1

/-! ### Worked example: a mod-2 to mod-4 lift (§9.2) -/

/-- Explicit 8-vertex graph realizing the mod-2 to mod-4 worked example:
- Core `U = {0, 1, 2, 3}` with matching edges `0 ~ 1` and `2 ~ 3` (`1`-regular).
- Tail `A \ U = {4, 5} ∪ {6, 7}` forming a `4`-cycle `4 ~ 5 ~ 7 ~ 6 ~ 4` with pair traces
  `{0}` for `{4, 5}` and `{2}` for `{6, 7}`.
Every vertex has odd degree (`3, 1, 3, 1, 3, 3, 3, 3`), giving `b_A|_U = (1, 0, 1, 0)`. -/
def workedExampleGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) ∨
    s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 5) ∨
    s(u, v) = s(2, 6) ∨ s(u, v) = s(2, 7) ∨
    s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6) ∨
    s(u, v) = s(5, 7) ∨ s(u, v) = s(6, 7)
  symm := ⟨fun _ _ h => by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun v h => by fin_cases v <;> simp at h⟩

lemma workedExampleGraph_def :
    workedExampleGraph.Adj = fun u v =>
      s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 5) ∨
      s(u, v) = s(2, 6) ∨ s(u, v) = s(2, 7) ∨
      s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6) ∨
      s(u, v) = s(5, 7) ∨ s(u, v) = s(6, 7) := by
  rfl

@[simp]
lemma workedExampleGraph_adj {u v : Fin 8} :
    workedExampleGraph.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) ∨
      s(u, v) = s(0, 4) ∨ s(u, v) = s(0, 5) ∨
      s(u, v) = s(2, 6) ∨ s(u, v) = s(2, 7) ∨
      s(u, v) = s(4, 5) ∨ s(u, v) = s(4, 6) ∨
      s(u, v) = s(5, 7) ∨ s(u, v) = s(6, 7) := by
  rfl

instance instDecidableRelWorkedExampleGraph : DecidableRel workedExampleGraph.Adj :=
  fun _ _ => decidable_of_iff' _ workedExampleGraph_adj

/-- The 4-vertex core `U = {0, 1, 2, 3}` of the worked example. -/
def workedExampleCore : Finset (Fin 8) := {0, 1, 2, 3}

lemma workedExampleCore_def : workedExampleCore = ({0, 1, 2, 3} : Finset (Fin 8)) := by rfl

/-- The top-bit label `b_A` on `Fin 8` restricting to `(1, 0, 1, 0)` on `{0, 1, 2, 3}`. -/
def workedExampleTopBit : Fin 8 → ZMod 2 := ![1, 0, 1, 0, 1, 1, 1, 1]

lemma workedExampleTopBit_def : workedExampleTopBit = ![1, 0, 1, 0, 1, 1, 1, 1] := by rfl

/-- The two equal-trace pairs `P₀ = {4, 5}` and `P₁ = {6, 7}` partitioning `A \ U`. -/
def workedExampleBlocks : Fin 2 → Finset (Fin 8)
  | 0 => {4, 5}
  | 1 => {6, 7}

lemma workedExampleBlocks_zero : workedExampleBlocks 0 = ({4, 5} : Finset (Fin 8)) := by rfl
lemma workedExampleBlocks_one : workedExampleBlocks 1 = ({6, 7} : Finset (Fin 8)) := by rfl

/-- The corresponding singleton traces `{0}` and `{2}` on `workedExampleCore`. -/
def workedExampleTraces : Fin 2 → Finset workedExampleCore
  | 0 => {⟨0, by simp [workedExampleCore_def]⟩}
  | 1 => {⟨2, by simp [workedExampleCore_def]⟩}

lemma workedExampleTraces_zero :
    workedExampleTraces 0 = ({⟨0, by simp [workedExampleCore_def]⟩} : Finset workedExampleCore) :=
  by rfl

lemma workedExampleTraces_one :
    workedExampleTraces 1 = ({⟨2, by simp [workedExampleCore_def]⟩} : Finset workedExampleCore) :=
  by rfl

private lemma workedExample_deg (v : Fin 8) :
    inducedDeg workedExampleGraph Finset.univ v =
      if v = 1 ∨ v = 3 then 1 else 3 := by
  rw [inducedDeg_eq_card_filter, Finset.card_filter, Fin.sum_univ_eight]
  fin_cases v <;> simp [workedExampleGraph_adj]

private lemma workedExample_trace_four :
    traceOn workedExampleGraph workedExampleCore 4 = workedExampleTraces 0 := by
  ext ⟨u, hu⟩
  rw [mem_traceOn, workedExampleTraces_zero, Finset.mem_singleton, Subtype.ext_iff]
  simp only [workedExampleCore_def, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> simp [workedExampleGraph_adj]

private lemma workedExample_trace_five :
    traceOn workedExampleGraph workedExampleCore 5 = workedExampleTraces 0 := by
  ext ⟨u, hu⟩
  rw [mem_traceOn, workedExampleTraces_zero, Finset.mem_singleton, Subtype.ext_iff]
  simp only [workedExampleCore_def, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> simp [workedExampleGraph_adj]

private lemma workedExample_trace_six :
    traceOn workedExampleGraph workedExampleCore 6 = workedExampleTraces 1 := by
  ext ⟨u, hu⟩
  rw [mem_traceOn, workedExampleTraces_one, Finset.mem_singleton, Subtype.ext_iff]
  simp only [workedExampleCore_def, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> simp [workedExampleGraph_adj]

private lemma workedExample_trace_seven :
    traceOn workedExampleGraph workedExampleCore 7 = workedExampleTraces 1 := by
  ext ⟨u, hu⟩
  rw [mem_traceOn, workedExampleTraces_one, Finset.mem_singleton, Subtype.ext_iff]
  simp only [workedExampleCore_def, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> simp [workedExampleGraph_adj]

/-- Concrete worked example of a mod-2 to mod-4 lift: on the 8-vertex `2`-modular witness
`workedExampleGraph`, the top-bit label `b_A|_U = (1, 0, 1, 0)` expands in `QuotConst (ZMod 2) U`
as `[1_{0}] + [1_{2}]`, the tail `{4, 5} ∪ {6, 7}` is a `2`-fold twin tail realizing traces
`{0}` and `{2}`, and `basis_tail_absorption` / `first_bit_basis_pair_absorption` lifts `U` to a
`4`-modular and regular (`1`-regular) induced subgraph. -/
theorem worked_example_mod2_to_mod4 :
    let u0 : workedExampleCore := ⟨0, by simp [workedExampleCore_def]⟩
    let u2 : workedExampleCore := ⟨2, by simp [workedExampleCore_def]⟩
    IsModular workedExampleGraph 2 Finset.univ ∧
    IsTopBitLabel workedExampleGraph 2 Finset.univ 1 workedExampleTopBit ∧
    quotMk (ZMod 2) workedExampleCore (fun u => workedExampleTopBit u.1) =
      quotMk (ZMod 2) workedExampleCore (indicatorVec (ZMod 2) ({u0} : Finset workedExampleCore)) +
      quotMk (ZMod 2) workedExampleCore
        (indicatorVec (ZMod 2) ({u2} : Finset workedExampleCore)) ∧
    IsQFoldTwinTail workedExampleGraph 2 Finset.univ workedExampleCore
      workedExampleBlocks workedExampleTraces ∧
    IsModular workedExampleGraph 4 workedExampleCore ∧
    IsRegularInduced workedExampleGraph workedExampleCore := by
  intro u0 u2
  let u3 : workedExampleCore := ⟨3, by simp [workedExampleCore_def]⟩
  have hsub_ne : ∀ {a b : Fin 8} (ha : a ∈ workedExampleCore) (hb : b ∈ workedExampleCore),
      a ≠ b → (⟨a, ha⟩ : workedExampleCore) ≠ ⟨b, hb⟩ :=
    fun _ _ hab h => hab (congrArg Subtype.val h)
  have hmod2 : IsModular workedExampleGraph 2 Finset.univ := by
    rw [isModular_iff]
    intro u _ v _
    rw [workedExample_deg u, workedExample_deg v]
    fin_cases u <;> fin_cases v <;> decide
  have htop : IsTopBitLabel workedExampleGraph 2 Finset.univ 1 workedExampleTopBit := by
    rw [isTopBitLabel_def]
    intro v _
    rw [workedExample_deg v, workedExampleTopBit_def]
    fin_cases v <;> decide
  have hquot :
      quotMk (ZMod 2) workedExampleCore (fun u => workedExampleTopBit u.1) =
        quotMk (ZMod 2) workedExampleCore
          (indicatorVec (ZMod 2) ({u0} : Finset workedExampleCore)) +
        quotMk (ZMod 2) workedExampleCore
          (indicatorVec (ZMod 2) ({u2} : Finset workedExampleCore)) := by
    rw [← map_add, quotMk_eq_iff]
    refine ⟨0, fun ⟨u, hu⟩ => ?_⟩
    simp only [Pi.add_apply, workedExampleTopBit_def]
    simp only [workedExampleCore_def, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · have h0 : (⟨0, hu⟩ : workedExampleCore) = u0 := rfl
      have h2 : u0 ≠ u2 := hsub_ne _ _ (by decide)
      simp [h0, h2]
    · have h0 : (⟨1, hu⟩ : workedExampleCore) ≠ u0 := hsub_ne _ _ (by decide)
      have h2 : (⟨1, hu⟩ : workedExampleCore) ≠ u2 := hsub_ne _ _ (by decide)
      simp [h0, h2]
    · have h0 : u2 ≠ u0 := hsub_ne _ _ (by decide)
      have h2 : (⟨2, hu⟩ : workedExampleCore) = u2 := rfl
      simp [h0, h2]
    · have h0 : (⟨3, hu⟩ : workedExampleCore) ≠ u0 := hsub_ne _ _ (by decide)
      have h2 : (⟨3, hu⟩ : workedExampleCore) ≠ u2 := hsub_ne _ _ (by decide)
      simp [h0, h2]
  have htail :
      IsQFoldTwinTail workedExampleGraph 2 Finset.univ workedExampleCore
        workedExampleBlocks workedExampleTraces := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [workedExampleBlocks_zero, workedExampleBlocks_one] at hij ⊢
    · ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Fin.exists_fin_two, workedExampleBlocks_zero, workedExampleBlocks_one,
        workedExampleCore_def]
      fin_cases v <;> simp
    · intro i
      fin_cases i <;> simp [workedExampleBlocks_zero, workedExampleBlocks_one]
    · intro i x hx
      fin_cases i
      · change x ∈ workedExampleBlocks 0 at hx
        rw [workedExampleBlocks_zero, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact workedExample_trace_four
        · exact workedExample_trace_five
      · change x ∈ workedExampleBlocks 1 at hx
        rw [workedExampleBlocks_one, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact workedExample_trace_six
        · exact workedExample_trace_seven
  have hsing : ∀ u : workedExampleCore, u ≠ u3 →
      ((Finset.univ.filter (fun i : Fin 2 => workedExampleTraces i = {u})).card : ZMod 2) =
        workedExampleTopBit u.1 + workedExampleTopBit u3.1 := by
    intro ⟨u, hu⟩ hne
    have hcases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
      simpa [workedExampleCore_def] using hu
    rcases hcases with rfl | rfl | rfl | rfl
    · have hf : Finset.univ.filter
          (fun i : Fin 2 => workedExampleTraces i = ({⟨0, hu⟩} : Finset workedExampleCore)) =
          {0} := by
        ext i
        fin_cases i <;>
          simp [workedExampleTraces_zero, workedExampleTraces_one, Subtype.ext_iff]
      rw [hf, Finset.card_singleton]
      simp [workedExampleTopBit_def, u3]
    · have hf : Finset.univ.filter
          (fun i : Fin 2 => workedExampleTraces i = ({⟨1, hu⟩} : Finset workedExampleCore)) =
          ∅ := by
        ext i
        fin_cases i <;>
          simp [workedExampleTraces_zero, workedExampleTraces_one, Subtype.ext_iff]
      rw [hf, Finset.card_empty]
      simp [workedExampleTopBit_def, u3]
    · have hf : Finset.univ.filter
          (fun i : Fin 2 => workedExampleTraces i = ({⟨2, hu⟩} : Finset workedExampleCore)) =
          {1} := by
        ext i
        fin_cases i <;>
          simp [workedExampleTraces_zero, workedExampleTraces_one, Subtype.ext_iff]
      rw [hf, Finset.card_singleton]
      simp [workedExampleTopBit_def, u3]
    · exact absurd rfl hne
  have hrem :
      ∑ i ∈ Finset.univ.filter
        (fun i : Fin 2 => ∀ u : workedExampleCore, u ≠ u3 → workedExampleTraces i ≠ {u}),
        quotMk (ZMod 2) workedExampleCore
          (indicatorVec (ZMod 2) (workedExampleTraces i)) = 0 := by
    have hempty :
        Finset.univ.filter
          (fun i : Fin 2 => ∀ u : workedExampleCore, u ≠ u3 → workedExampleTraces i ≠ {u}) =
        ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _ h
      fin_cases i
      · exact h u0 (hsub_ne _ _ (by decide)) rfl
      · exact h u2 (hsub_ne _ _ (by decide)) rfl
    rw [hempty, Finset.sum_empty]
  have hlift :=
    basis_tail_absorption (by decide : 0 < 2) htop (Finset.subset_univ _) u3 htail hsing hrem
  have hmod4 : IsModular workedExampleGraph 4 workedExampleCore :=
    first_bit_basis_pair_absorption htop (Finset.subset_univ _) u3 htail hsing hrem
  have hcard4 : workedExampleCore.card ≤ 2 * 2 := by simp [workedExampleCore_def]
  have hreg : IsRegularInduced workedExampleGraph workedExampleCore := hlift.2 hcard4
  exact ⟨hmod2, htop, hquot, htail, hmod4, hreg⟩

/-! ### Calibration: perfect graphs and six named subclasses (§9.3) -/

/-- Pigeonhole bound for every finite simple graph: `|V| ≤ α(G) · χ(G)`. -/
theorem card_le_indepNum_mul_chromaticNumber [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.indepNum * G.chromaticNumber.toNat := by
  classical
  set k := G.chromaticNumber.toNat
  rcases G.colorable_chromaticNumber_of_fintype with ⟨C⟩
  have hpart :
      (Finset.univ : Finset V) =
        Finset.univ.biUnion (fun i : Fin k => Finset.univ.filter (fun v : V => C v = i)) := by
    ext v
    simp
  have hdisj :
      Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k))
        (fun i : Fin k => Finset.univ.filter (fun v : V => C v = i)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
  have hcard :
      Fintype.card V =
        ∑ i : Fin k, (Finset.univ.filter (fun v : V => C v = i)).card := by
    conv_lhs => rw [← Finset.card_univ, hpart]
    rw [Finset.card_biUnion hdisj]
  have hindep : ∀ i : Fin k,
      (Finset.univ.filter (fun v : V => C v = i)).card ≤ G.indepNum := by
    intro i
    refine SimpleGraph.IsIndepSet.card_le_indepNum ?_
    intro u hu v hv _ hadj
    have hcu : C u = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hcv : C v = i := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    exact C.valid hadj (hcu.trans hcv.symm)
  calc Fintype.card V
      = ∑ i : Fin k, (Finset.univ.filter (fun v : V => C v = i)).card := hcard
    _ ≤ ∑ _i : Fin k, G.indepNum := Finset.sum_le_sum fun i _ => hindep i
    _ = k * G.indepNum := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = G.indepNum * k := mul_comm k G.indepNum

private lemma chromaticNumber_eq_cliqueNum_of_isPerfect [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : G.chromaticNumber = G.cliqueNum := by
  have hperf : (G.induce (Set.univ : Set V)).chromaticNumber =
      (G.induce (Set.univ : Set V)).cliqueNum :=
    (SimpleGraph.isPerfect_iff.mp hG) Set.finite_univ
  let e : G.induce (Set.univ : Set V) ≃g G :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, Set.mem_univ v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hchr : (G.induce (Set.univ : Set V)).chromaticNumber = G.chromaticNumber := by
    have hcol : ∀ m : ℕ, (G.induce (Set.univ : Set V)).Colorable m ↔ G.Colorable m := fun m =>
      ⟨fun ⟨C⟩ => ⟨C.comp e.symm.toHom⟩, fun ⟨C⟩ => ⟨C.comp e.toHom⟩⟩
    simp only [SimpleGraph.chromaticNumber_eq_biInf, Set.mem_ofPred, hcol]
  have hclq : (G.induce (Set.univ : Set V)).cliqueNum = G.cliqueNum :=
    SimpleGraph.cliqueNum_congr e
  rw [← hchr, ← hclq]
  exact hperf

/-- Perfect graph calibration: every perfect graph on `n` vertices satisfies `n ≤ f(G)^2` and
contains a regular induced subgraph on at least `√n` vertices. -/
theorem perfect_graph_calibration [Fintype V] {G : SimpleGraph V} (hG : G.IsPerfect) :
    Fintype.card V ≤ (maxRegularInducedSize G) ^ 2 ∧
    Real.sqrt (Fintype.card V : ℝ) ≤ (maxRegularInducedSize G : ℝ) ∧
    ∃ S : Finset V, IsRegularInduced G S ∧ Real.sqrt (Fintype.card V : ℝ) ≤ (S.card : ℝ) := by
  have hchr : G.chromaticNumber.toNat = G.cliqueNum := by
    rw [chromaticNumber_eq_cliqueNum_of_isPerfect hG, ENat.toNat_natCast]
  have hle : Fintype.card V ≤ (maxRegularInducedSize G) ^ 2 := by
    calc Fintype.card V
        ≤ G.indepNum * G.chromaticNumber.toNat := card_le_indepNum_mul_chromaticNumber G
      _ = G.indepNum * G.cliqueNum := by rw [hchr]
      _ ≤ maxRegularInducedSize G * maxRegularInducedSize G :=
          Nat.mul_le_mul (indepNum_le_maxRegularInducedSize G)
            (cliqueNum_le_maxRegularInducedSize G)
      _ = (maxRegularInducedSize G) ^ 2 := (sq _).symm
  have hsqrt : Real.sqrt (Fintype.card V : ℝ) ≤ (maxRegularInducedSize G : ℝ) := by
    have hreal : (Fintype.card V : ℝ) ≤ (maxRegularInducedSize G : ℝ) ^ 2 := by
      exact_mod_cast hle
    calc Real.sqrt (Fintype.card V : ℝ)
        ≤ Real.sqrt ((maxRegularInducedSize G : ℝ) ^ 2) := Real.sqrt_le_sqrt hreal
      _ = (maxRegularInducedSize G : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
  rcases exists_isRegularInduced_card_eq_max G with ⟨S, hSreg, hScard⟩
  exact ⟨hle, hsqrt, ⟨S, hSreg, by rwa [hScard]⟩⟩

/-- Every split graph is perfect (since every split graph is chordal). -/
theorem isSplitGraph_isPerfect {G : SimpleGraph V} (hG : G.IsSplitGraph) : G.IsPerfect := by
  rcases SimpleGraph.isSplitGraph_iff.mp hG with ⟨K, hK, hI⟩
  exact (SimpleGraph.isChordal_of_isClique_of_isIndepSet_compl hK hI).isPerfect

/-- Split graph calibration. -/
theorem split_graph_calibration [Fintype V] {G : SimpleGraph V} (hG : G.IsSplitGraph) :
    Fintype.card V ≤ (maxRegularInducedSize G) ^ 2 ∧
    Real.sqrt (Fintype.card V : ℝ) ≤ (maxRegularInducedSize G : ℝ) ∧
    ∃ S : Finset V, IsRegularInduced G S ∧ Real.sqrt (Fintype.card V : ℝ) ≤ (S.card : ℝ) :=
  perfect_graph_calibration (isSplitGraph_isPerfect hG)

/-- Threshold graph calibration. -/
theorem threshold_graph_calibration [Fintype V] {G : SimpleGraph V} (hG : G.IsThresholdGraph) :
    Fintype.card V ≤ (maxRegularInducedSize G) ^ 2 ∧
    Real.sqrt (Fintype.card V : ℝ) ≤ (maxRegularInducedSize G : ℝ) ∧
    ∃ S : Finset V, IsRegularInduced G S ∧ Real.sqrt (Fintype.card V : ℝ) ≤ (S.card : ℝ) :=
  perfect_graph_calibration hG.isPerfect

/-- Cograph calibration. -/
theorem cograph_calibration [Fintype V] {G : SimpleGraph V} (hG : G.IsCograph) :
    Fintype.card V ≤ (maxRegularInducedSize G) ^ 2 ∧
    Real.sqrt (Fintype.card V : ℝ) ≤ (maxRegularInducedSize G : ℝ) ∧
    ∃ S : Finset V, IsRegularInduced G S ∧ Real.sqrt (Fintype.card V : ℝ) ≤ (S.card : ℝ) :=
  perfect_graph_calibration hG.isPerfect

/-- Alias preserving `SimpleGraph.IsIntervalGraph` for `PaperLib.Combinatorics.IntervalGraph`. -/
abbrev _root_.SimpleGraph.IsIntervalGraph (G : SimpleGraph V) : Prop :=
  PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph G

/-- Interval graph calibration. -/
theorem interval_graph_calibration [Fintype V] {G : SimpleGraph V} (hG : G.IsIntervalGraph) :
    Fintype.card V ≤ (maxRegularInducedSize G) ^ 2 ∧
    Real.sqrt (Fintype.card V : ℝ) ≤ (maxRegularInducedSize G : ℝ) ∧
    ∃ S : Finset V, IsRegularInduced G S ∧ Real.sqrt (Fintype.card V : ℝ) ≤ (S.card : ℝ) :=
  perfect_graph_calibration
    (PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.isPerfect hG)

/-- Chordal graph calibration. -/
theorem chordal_graph_calibration [Fintype V] {G : SimpleGraph V} (hG : G.IsChordal) :
    Fintype.card V ≤ (maxRegularInducedSize G) ^ 2 ∧
    Real.sqrt (Fintype.card V : ℝ) ≤ (maxRegularInducedSize G : ℝ) ∧
    ∃ S : Finset V, IsRegularInduced G S ∧ Real.sqrt (Fintype.card V : ℝ) ≤ (S.card : ℝ) :=
  perfect_graph_calibration hG.isPerfect

/-- Every bipartite graph is perfect. -/
theorem isBipartite_isPerfect {G : SimpleGraph V} (hG : G.IsBipartite) : G.IsPerfect := by
  classical
  rw [SimpleGraph.isPerfect_iff]
  intro S hS
  have : Finite S := hS.to_subtype
  set H := G.induce S
  have hH : H.IsBipartite := by
    rcases hG with ⟨C⟩
    exact ⟨C.comp (SimpleGraph.Embedding.induce S).toHom⟩
  have hle_chr : (H.cliqueNum : ℕ∞) ≤ H.chromaticNumber := SimpleGraph.cliqueNum_le_chromaticNumber
  by_cases hbot : H = ⊥
  · rcases isEmpty_or_nonempty S with hempty | hne
    · have hchr0 : H.chromaticNumber = 0 := by
        apply le_antisymm
        · exact SimpleGraph.Colorable.chromaticNumber_le
            ⟨⟨isEmptyElim, fun {a} _ _ => isEmptyElim a⟩⟩
        · exact bot_le
      have hclq0 : H.cliqueNum = 0 := SimpleGraph.cliqueNum_of_isEmpty H
      rw [hchr0, hclq0, Nat.cast_zero]
    · have hchr1 : H.chromaticNumber ≤ 1 := by
        refine SimpleGraph.Colorable.chromaticNumber_le ⟨⟨fun _ => (0 : Fin 1), ?_⟩⟩
        intro a b hab
        rw [hbot] at hab
        exact False.elim hab
      have hclq1 : H.cliqueNum = 1 := by
        rw [hbot]
        exact SimpleGraph.cliqueNum_bot S
      rw [hclq1, Nat.cast_one] at hle_chr ⊢
      exact le_antisymm hchr1 hle_chr
  · have hchr2 : H.chromaticNumber = 2 :=
      SimpleGraph.chromaticNumber_eq_two_iff.mpr ⟨hH, hbot⟩
    have hedge : ∃ u v : S, H.Adj u v := by
      by_contra hno
      push Not at hno
      apply hbot
      ext u v
      simp [hno u v]
    rcases hedge with ⟨u, v, huv⟩
    have hclq2 : 2 ≤ H.cliqueNum := by
      have hne : u ≠ v := H.ne_of_adj huv
      have hclq : H.IsClique (({u, v} : Finset S) : Set S) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact huv
        · exact huv.symm
        · exact absurd rfl hab
      have hcard : ({u, v} : Finset S).card = 2 := Finset.card_pair hne
      simpa [hcard] using hclq.card_le_cliqueNum
    have hclq2' : (2 : ℕ∞) ≤ (H.cliqueNum : ℕ∞) := by exact_mod_cast hclq2
    rw [hchr2] at hle_chr ⊢
    exact le_antisymm hclq2' hle_chr

/-- Bipartite graph calibration. -/
theorem bipartite_graph_calibration [Fintype V] {G : SimpleGraph V} (hG : G.IsBipartite) :
    Fintype.card V ≤ (maxRegularInducedSize G) ^ 2 ∧
    Real.sqrt (Fintype.card V : ℝ) ≤ (maxRegularInducedSize G : ℝ) ∧
    ∃ S : Finset V, IsRegularInduced G S ∧ Real.sqrt (Fintype.card V : ℝ) ≤ (S.card : ℝ) :=
  perfect_graph_calibration (isBipartite_isPerfect hG)

/-! ### Bounded neighborhood diversity and hard-graph structure (§9.4) -/

/-- A graph `G` has neighborhood diversity at most `t` if its vertex set admits a partition into
at most `t` types, each a clique or an independent set, with complete or empty adjacency between
every pair of distinct types. -/
def HasNeighborhoodDiversityAtMost (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ c : V → Fin t,
    (∀ i : Fin t, G.IsClique {v | c v = i} ∨ G.IsIndepSet {v | c v = i}) ∧
    (∀ i j : Fin t, i ≠ j →
      (∀ u v, c u = i → c v = j → G.Adj u v) ∨
      (∀ u v, c u = i → c v = j → ¬ G.Adj u v))

lemma hasNeighborhoodDiversityAtMost_def (G : SimpleGraph V) (t : ℕ) :
    HasNeighborhoodDiversityAtMost G t =
      ∃ c : V → Fin t,
        (∀ i : Fin t, G.IsClique {v | c v = i} ∨ G.IsIndepSet {v | c v = i}) ∧
        (∀ i j : Fin t, i ≠ j →
          (∀ u v, c u = i → c v = j → G.Adj u v) ∨
          (∀ u v, c u = i → c v = j → ¬ G.Adj u v)) := by
  rfl

lemma hasNeighborhoodDiversityAtMost_iff (G : SimpleGraph V) (t : ℕ) :
    HasNeighborhoodDiversityAtMost G t ↔
      ∃ c : V → Fin t,
        (∀ i : Fin t, G.IsClique {v | c v = i} ∨ G.IsIndepSet {v | c v = i}) ∧
        (∀ i j : Fin t, i ≠ j →
          (∀ u v, c u = i → c v = j → G.Adj u v) ∨
          (∀ u v, c u = i → c v = j → ¬ G.Adj u v)) := by
  rfl

lemma hasNeighborhoodDiversityAtMost_mono {G : SimpleGraph V} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (h1 : HasNeighborhoodDiversityAtMost G t₁) : HasNeighborhoodDiversityAtMost G t₂ := by
  rcases (hasNeighborhoodDiversityAtMost_iff G t₁).mp h1 with ⟨c, htype, hpair⟩
  refine (hasNeighborhoodDiversityAtMost_iff G t₂).mpr ⟨fun v => Fin.castLE h (c v), ?_, ?_⟩
  · intro i
    by_cases hi : i.1 < t₁
    · let i' : Fin t₁ := ⟨i.1, hi⟩
      have hset : {v : V | Fin.castLE h (c v) = i} = {v : V | c v = i'} := by
        ext v
        simp [i', Fin.ext_iff]
      rw [hset]
      exact htype i'
    · left
      intro u hu v _ _
      exact absurd (hu ▸ (c u).isLt) hi
  · intro i j hij
    by_cases hi : i.1 < t₁
    · by_cases hj : j.1 < t₁
      · let i' : Fin t₁ := ⟨i.1, hi⟩
        let j' : Fin t₁ := ⟨j.1, hj⟩
        have hij' : i' ≠ j' :=
          fun heq => hij (Fin.ext (by simpa [i', j'] using congrArg Fin.val heq))
        rcases hpair i' j' hij' with hall | hnone
        · left
          intro u v hu hv
          exact hall u v (Fin.ext (by simpa [i'] using congrArg Fin.val hu))
            (Fin.ext (by simpa [j'] using congrArg Fin.val hv))
        · right
          intro u v hu hv
          exact hnone u v (Fin.ext (by simpa [i'] using congrArg Fin.val hu))
            (Fin.ext (by simpa [j'] using congrArg Fin.val hv))
      · right
        intro u v _ hv
        exact absurd (hv ▸ (c v).isLt) hj
    · right
      intro u v hu _
      exact absurd (hu ▸ (c u).isLt) hi

lemma hasNeighborhoodDiversityAtMost_card [Fintype V] (G : SimpleGraph V) :
    HasNeighborhoodDiversityAtMost G (Fintype.card V) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine (hasNeighborhoodDiversityAtMost_iff G (Fintype.card V)).mpr ⟨e, ?_, ?_⟩
  · intro i
    left
    intro u hu v hv huv
    have h1 : e u = i := hu
    have h2 : e v = i := hv
    exact absurd (e.injective (h1.trans h2.symm)) huv
  · intro i j _
    by_cases hadj : G.Adj (e.symm i) (e.symm j)
    · left
      intro u v hu hv
      have hu' : u = e.symm i := by rw [← hu, e.symm_apply_apply]
      have hv' : v = e.symm j := by rw [← hv, e.symm_apply_apply]
      rwa [hu', hv']
    · right
      intro u v hu hv
      have hu' : u = e.symm i := by rw [← hu, e.symm_apply_apply]
      have hv' : v = e.symm j := by rw [← hv, e.symm_apply_apply]
      rwa [hu', hv']

/-- The neighborhood diversity `nd(G)` of a simple graph `G` (finite whenever `V` is finite). -/
noncomputable def neighborhoodDiversity (G : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | HasNeighborhoodDiversityAtMost G t}

lemma neighborhoodDiversity_def (G : SimpleGraph V) :
    neighborhoodDiversity G = sInf {t : ℕ | HasNeighborhoodDiversityAtMost G t} := by
  rfl

lemma hasNeighborhoodDiversityAtMost_neighborhoodDiversity [Finite V] (G : SimpleGraph V) :
    HasNeighborhoodDiversityAtMost G (neighborhoodDiversity G) := by
  have _ : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem (s := {t : ℕ | HasNeighborhoodDiversityAtMost G t})
    ⟨Fintype.card V, hasNeighborhoodDiversityAtMost_card G⟩

lemma neighborhoodDiversity_le_iff [Finite V] {G : SimpleGraph V} {t : ℕ} :
    neighborhoodDiversity G ≤ t ↔ HasNeighborhoodDiversityAtMost G t := by
  constructor
  · intro hle
    exact hasNeighborhoodDiversityAtMost_mono hle
      (hasNeighborhoodDiversityAtMost_neighborhoodDiversity G)
  · intro h
    exact Nat.sInf_le h

lemma neighborhoodDiversity_le_card [Fintype V] (G : SimpleGraph V) :
    neighborhoodDiversity G ≤ Fintype.card V :=
  neighborhoodDiversity_le_iff.mpr (hasNeighborhoodDiversityAtMost_card G)

lemma neighborhoodDiversity_pos_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < neighborhoodDiversity G := by
  by_contra h
  have h0 : neighborhoodDiversity G = 0 := by omega
  have hnd := hasNeighborhoodDiversityAtMost_neighborhoodDiversity G
  rw [h0, hasNeighborhoodDiversityAtMost_iff] at hnd
  rcases hnd with ⟨c, _, _⟩
  exact Fin.elim0 (c (Classical.arbitrary V))

/-- Neighborhood diversity calibration: if `G` has `n` vertices and neighborhood diversity at most
`t`, then `n ≤ t · f(G)` and `G` contains a regular induced subgraph on at least `n / t`
vertices. -/
theorem neighborhood_diversity_calibration [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (hnd : HasNeighborhoodDiversityAtMost G t) :
    Fintype.card V ≤ t * maxRegularInducedSize G ∧
    (Fintype.card V : ℝ) / (t : ℝ) ≤ (maxRegularInducedSize G : ℝ) ∧
    ∃ S : Finset V, IsRegularInduced G S ∧ (Fintype.card V : ℝ) / (t : ℝ) ≤ (S.card : ℝ) := by
  classical
  rcases (hasNeighborhoodDiversityAtMost_iff G t).mp hnd with ⟨c, htype, _⟩
  have hpart :
      (Finset.univ : Finset V) =
        Finset.univ.biUnion (fun i : Fin t => Finset.univ.filter (fun v : V => c v = i)) := by
    ext v
    simp
  have hdisj :
      Set.PairwiseDisjoint ((Finset.univ : Finset (Fin t)) : Set (Fin t))
        (fun i : Fin t => Finset.univ.filter (fun v : V => c v = i)) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
  have hcard :
      Fintype.card V =
        ∑ i : Fin t, (Finset.univ.filter (fun v : V => c v = i)).card := by
    conv_lhs => rw [← Finset.card_univ, hpart]
    rw [Finset.card_biUnion hdisj]
  have hclass_le : ∀ i : Fin t,
      (Finset.univ.filter (fun v : V => c v = i)).card ≤ maxRegularInducedSize G := by
    intro i
    have hcoe : ((Finset.univ.filter (fun v : V => c v = i) : Finset V) : Set V) =
        {v : V | c v = i} := by
      ext v
      simp
    have hreg : IsRegularInduced G (Finset.univ.filter (fun v : V => c v = i)) := by
      rcases htype i with hclq | hind
      · exact isRegularInduced_of_isClique (hcoe.symm ▸ hclq)
      · exact isRegularInduced_of_isIndepSet (hcoe.symm ▸ hind)
    exact card_le_maxRegularInducedSize hreg
  have hmul : Fintype.card V ≤ t * maxRegularInducedSize G := by
    calc Fintype.card V
        = ∑ i : Fin t, (Finset.univ.filter (fun v : V => c v = i)).card := hcard
      _ ≤ ∑ _i : Fin t, maxRegularInducedSize G := Finset.sum_le_sum fun i _ => hclass_le i
      _ = t * maxRegularInducedSize G := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdiv : (Fintype.card V : ℝ) / (t : ℝ) ≤ (maxRegularInducedSize G : ℝ) := by
    by_cases ht : t = 0
    · subst ht
      simp
    · have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
      rw [div_le_iff₀ htpos]
      have hreal : (Fintype.card V : ℝ) ≤ (t : ℝ) * (maxRegularInducedSize G : ℝ) := by
        exact_mod_cast hmul
      linarith
  rcases exists_isRegularInduced_card_eq_max G with ⟨S, hSreg, hScard⟩
  exact ⟨hmul, hdiv, ⟨S, hSreg, by rwa [hScard]⟩⟩

/-- Necessary structure of hard graphs (finite form): if a nonempty `n`-vertex graph satisfies
`f(G) < k`, then `nd(G) > n / k` (equivalently `n < nd(G) · k`). -/
theorem hard_graph_neighborhood_diversity_gt [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hV : 0 < Fintype.card V) (hk : maxRegularInducedSize G < k) :
    Fintype.card V < neighborhoodDiversity G * k ∧
    (Fintype.card V : ℝ) / (k : ℝ) < (neighborhoodDiversity G : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp hV
  have hnd_pos : 0 < neighborhoodDiversity G := neighborhoodDiversity_pos_of_nonempty G
  have hcal := (neighborhood_diversity_calibration
    (hasNeighborhoodDiversityAtMost_neighborhoodDiversity G)).1
  have hlt : Fintype.card V < neighborhoodDiversity G * k :=
    lt_of_le_of_lt hcal (Nat.mul_lt_mul_of_pos_left hk hnd_pos)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hk)
  have hdiv : (Fintype.card V : ℝ) / (k : ℝ) < (neighborhoodDiversity G : ℝ) := by
    rw [div_lt_iff₀ hkpos]
    exact_mod_cast hlt
  exact ⟨hlt, hdiv⟩

/-- Necessary structure of hard graph families (asymptotic form): any family of `n`-vertex graphs
with `f(G_n) = O(log n)` must have neighborhood diversity `Ω(n / log n)`. -/
theorem hard_family_neighborhood_diversity_omega (G : (n : ℕ) → SimpleGraph (Fin n))
    (hlog : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (maxRegularInducedSize (G n) : ℝ) ≤ C * Real.log (n : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      c * ((n : ℝ) / Real.log (n : ℝ)) ≤ (neighborhoodDiversity (G n) : ℝ) := by
  rcases hlog with ⟨C, hC, N₀, hN₀⟩
  refine ⟨1 / C, by positivity, max N₀ 2, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left N₀ 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N₀ 2) hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcal := (neighborhood_diversity_calibration
    (hasNeighborhoodDiversityAtMost_neighborhoodDiversity (G n))).1
  rw [Fintype.card_fin] at hcal
  have hreal : (n : ℝ) ≤ (neighborhoodDiversity (G n) : ℝ) * (maxRegularInducedSize (G n) : ℝ) := by
    exact_mod_cast hcal
  have hupper : (n : ℝ) ≤ (neighborhoodDiversity (G n) : ℝ) * (C * Real.log (n : ℝ)) :=
    le_trans hreal (mul_le_mul_of_nonneg_left (hN₀ n hn0) (Nat.cast_nonneg _))
  have hrew : (1 / C) * ((n : ℝ) / Real.log (n : ℝ)) = (n : ℝ) / (C * Real.log (n : ℝ)) := by
    field_simp
  rw [hrew, div_le_iff₀ (mul_pos hC hlog_pos)]
  exact hupper

end

end Papers.arxiv_2604_23882
