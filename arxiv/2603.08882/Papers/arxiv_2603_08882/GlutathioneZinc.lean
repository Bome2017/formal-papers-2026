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

public import PaperLib.Dynamics.Homeostasis.BlockFactorization
public import PaperLib.Dynamics.Homeostasis.BlockIrreducibility
public import PaperLib.Dynamics.Homeostasis.CoreReduction
public import PaperLib.Dynamics.Homeostasis.CycleSeparation
public import PaperLib.Dynamics.Homeostasis.Factorization
public import Papers.arxiv_2603_08882.InputEqOutput

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases

/-!
# Glutathione Metabolism Network Classification and Nonlinear Zinc ODEs

This module formalizes Subsections 4.5 and 4.6 of Xinni Lin, Fernando Antoneli,
and Yangyang Wang, *Automated Classification of Homeostasis Structure in Input-Output Networks*
(`arXiv:2603.08882v1`), under standard Lean axioms:

1. **Section 4.5 — 34-Node Glutathione Network (`Table 6`, `Remark` L1436–1440, Figs. 16–17)**:
   - Exact 0-indexed node definitions on `Fin 34` (`glt_mthf = 0` .. `glt_glc = 33`) and visible
     vertex-category partitions (`gltNonCoreSet`, `gltCoreSet`, `glt13AppendageSet`,
     `glt13SimpleSet`, `glt13SuperSimpleSet`, `glt17SimpleSet`, `glt17AppendageSet`,
     `glt17SuperSimpleSet`).
   - General **Single-Structural-Block Collapse Theorem**
     `single_structural_block_of_two_superSimple` showing that whenever
     `Gc := coreSubnetworkSISO G ι o` has only `ιc` and `oc` as super-simple nodes and every
     appendage component violates `SatisfiesNoCycleCondition`, the homeostasis determinant
     collapses to a single `Irreducible` structural block covering all core vertices.
   - Specialization to `(glt_5mf → glt_bglu)` (`13 → 14`) and `(glt_cglu → glt_bglu)` (`17 → 14`)
     without fabricating hidden biological arrows omitted from Figs. 16–17, plus the 34-node
     mathematical consistency witness `gltConsistencyDigraph`.
2. **Section 4.6 — Nonlinear 4-Node Zinc Homeostasis ODEs (`\label{EQ:ZINC}`, `Fig. 18`)**:
   - `ZincRates` (10 rate parameters) and `zincField`, implementing `\label{EQ:ZINC}` verbatim.
   - Exact `HasStrictFDerivAt`, `spatialJacobian`, `inputSensitivity`, `IsAdmissibleSISO` on
     `zincCoreDigraph`, SCC determinant factorization
     (`zincField_admissible_and_scc_factorization`), positivity of both SCC factors on
     nonnegative equilibria for positive rates, and concrete linearly stable equilibrium witness
     `zincSample_admissible_stable_and_scc`.
-/

public section

namespace Papers.arxiv_2603_08882

open Dynamics Filter Finset Function Matrix Relation
open scoped Topology

/-! ### Part 1: Section 4.5 — 34-Node Glutathione Network and Single-Block Collapse -/

section GlutathioneNetwork

/-- Node `1` (`mthf`, tetrahydrofolate) in Table 6, 0-indexed on `Fin 34`. -/
abbrev glt_mthf : Fin 34 := 0
/-- Node `2` (`m10f`, 10-formyltetrahydrofolate) in Table 6. -/
abbrev glt_m10f : Fin 34 := 1
/-- Node `3` (`mser`, mitochondrial serine) in Table 6. -/
abbrev glt_mser : Fin 34 := 2
/-- Node `4` (`mgly`, mitochondrial glycine) in Table 6. -/
abbrev glt_mgly : Fin 34 := 3
/-- Node `5` (`m2cf`, 5-10-methylenetetrahydrofolate) in Table 6. -/
abbrev glt_m2cf : Fin 34 := 4
/-- Node `6` (`mCOO`, mitochondrial formate) in Table 6. -/
abbrev glt_mCOO : Fin 34 := 5
/-- Node `7` (`bgsg`, blood glutathione disulfide) in Table 6. -/
abbrev glt_bgsg : Fin 34 := 6
/-- Node `8` (`bgsh`, blood glutathione) in Table 6. -/
abbrev glt_bgsh : Fin 34 := 7
/-- Node `9` (`cgsg`, cytosolic glutathione disulfide) in Table 6. -/
abbrev glt_cgsg : Fin 34 := 8
/-- Node `10` (`m1cf`, 5-10-methenyltetrahydrofolate) in Table 6. -/
abbrev glt_m1cf : Fin 34 := 9
/-- Node `11` (`cthf`, tetrahydrofolate) in Table 6. -/
abbrev glt_cthf : Fin 34 := 10
/-- Node `12` (`hcy`, homocysteine) in Table 6. -/
abbrev glt_hcy : Fin 34 := 11
/-- Node `13` (`5mf`, 5-methyltetrahydrofolate, Input 1) in Table 6. -/
abbrev glt_5mf : Fin 34 := 12
/-- Node `14` (`bglu`, blood glutamate, Output) in Table 6. -/
abbrev glt_bglu : Fin 34 := 13
/-- Node `15` (`cgsh`, cytosolic glutathione) in Table 6. -/
abbrev glt_cgsh : Fin 34 := 14
/-- Node `16` (`dhf`, dihydrofolate) in Table 6. -/
abbrev glt_dhf : Fin 34 := 15
/-- Node `17` (`cglu`, cytosolic glutamate, Input 2) in Table 6. -/
abbrev glt_cglu : Fin 34 := 16
/-- Node `18` (`c10f`, 10-formyltetrahydrofolate) in Table 6. -/
abbrev glt_c10f : Fin 34 := 17
/-- Node `19` (`bcys`, blood cysteine) in Table 6. -/
abbrev glt_bcys : Fin 34 := 18
/-- Node `20` (`cCOO`, cytosolic formate) in Table 6. -/
abbrev glt_cCOO : Fin 34 := 19
/-- Node `21` (`cser`, cytosolic serine) in Table 6. -/
abbrev glt_cser : Fin 34 := 20
/-- Node `22` (`cgly`, cytosolic glycine) in Table 6. -/
abbrev glt_cgly : Fin 34 := 21
/-- Node `23` (`c2cf`, 5-10-methylenetetrahydrofolate) in Table 6. -/
abbrev glt_c2cf : Fin 34 := 22
/-- Node `24` (`ccys`, cytosolic cysteine) in Table 6. -/
abbrev glt_ccys : Fin 34 := 23
/-- Node `25` (`sam`, S-adenosylmethionine) in Table 6. -/
abbrev glt_sam : Fin 34 := 24
/-- Node `26` (`sah`, S-adenosylhomocysteine) in Table 6. -/
abbrev glt_sah : Fin 34 := 25
/-- Node `27` (`c1cf`, 5-10-methenyltetrahydrofolate) in Table 6. -/
abbrev glt_c1cf : Fin 34 := 26
/-- Node `28` (`aic`, P-ribosyl-5-amino-4-imidazole carboxamide) in Table 6. -/
abbrev glt_aic : Fin 34 := 27
/-- Node `29` (`met`, methionine) in Table 6. -/
abbrev glt_met : Fin 34 := 28
/-- Node `30` (`cyt`, cystathionine) in Table 6. -/
abbrev glt_cyt : Fin 34 := 29
/-- Node `31` (`src`, sarcosine) in Table 6. -/
abbrev glt_src : Fin 34 := 30
/-- Node `32` (`dmg`, dimethylglycine) in Table 6. -/
abbrev glt_dmg : Fin 34 := 31
/-- Node `33` (`bgly`, blood glycine) in Table 6. -/
abbrev glt_bgly : Fin 34 := 32
/-- Node `34` (`glc`, glutamyl-cysteine) in Table 6. -/
abbrev glt_glc : Fin 34 := 33

/-- Non-core nodes `{19, 31, 32}` (`{bcys, src, dmg}`) from Remark L1436–1440. -/
@[expose] def gltNonCoreSet : Set (Fin 34) := {glt_bcys, glt_src, glt_dmg}

/-- Definitional unfolding of `gltNonCoreSet`. -/
lemma gltNonCoreSet_def : gltNonCoreSet = {glt_bcys, glt_src, glt_dmg} := rfl

/-- Membership characterization for `gltNonCoreSet`. -/
@[simp, grind =] theorem mem_gltNonCoreSet_iff {v : Fin 34} :
    v ∈ gltNonCoreSet ↔ v = glt_bcys ∨ v = glt_src ∨ v = glt_dmg := .rfl

/-- The 31 core nodes `Fin 34 \ {19, 31, 32}` from Remark L1436–1440 and Figs. 16–17. -/
@[expose] def gltCoreSet : Set (Fin 34) := gltNonCoreSetᶜ

/-- Definitional unfolding of `gltCoreSet`. -/
lemma gltCoreSet_def : gltCoreSet = gltNonCoreSetᶜ := rfl

/-- Membership characterization for `gltCoreSet`. -/
@[simp, grind =] theorem mem_gltCoreSet_iff {v : Fin 34} :
    v ∈ gltCoreSet ↔ v ∉ gltNonCoreSet := .rfl

/-- Appendage nodes `{28, 33}` (`{27, 32}`) for Input `13` (`glt_5mf`) → Output `14` (`glt_bglu`).
-/
@[expose] def glt13AppendageSet : Set (Fin 34) := {glt_aic, glt_bgly}

/-- Definitional unfolding of `glt13AppendageSet`. -/
lemma glt13AppendageSet_def : glt13AppendageSet = {glt_aic, glt_bgly} := rfl

/-- Membership characterization for `glt13AppendageSet`. -/
@[simp, grind =] theorem mem_glt13AppendageSet_iff {v : Fin 34} :
    v ∈ glt13AppendageSet ↔ v = glt_aic ∨ v = glt_bgly := .rfl

/-- The 29 simple nodes `gltCoreSet \ glt13AppendageSet` for Input `13` → Output `14` in Fig. 16.
-/
@[expose] def glt13SimpleSet : Set (Fin 34) := gltCoreSet \ glt13AppendageSet

/-- Definitional unfolding of `glt13SimpleSet`. -/
lemma glt13SimpleSet_def : glt13SimpleSet = gltCoreSet \ glt13AppendageSet := rfl

/-- Membership characterization for `glt13SimpleSet`. -/
@[simp, grind =] theorem mem_glt13SimpleSet_iff {v : Fin 34} :
    v ∈ glt13SimpleSet ↔ v ∈ gltCoreSet ∧ v ∉ glt13AppendageSet := .rfl

/-- The 2 super-simple nodes `{13, 14}` (`{12, 13}`) for Input `13` → Output `14` in Fig. 16. -/
@[expose] def glt13SuperSimpleSet : Set (Fin 34) := {glt_5mf, glt_bglu}

/-- Definitional unfolding of `glt13SuperSimpleSet`. -/
lemma glt13SuperSimpleSet_def : glt13SuperSimpleSet = {glt_5mf, glt_bglu} := rfl

/-- Membership characterization for `glt13SuperSimpleSet`. -/
@[simp, grind =] theorem mem_glt13SuperSimpleSet_iff {v : Fin 34} :
    v ∈ glt13SuperSimpleSet ↔ v = glt_5mf ∨ v = glt_bglu := .rfl

/-- The 9 simple nodes `{7, 8, 9, 14, 15, 17, 22, 24, 34}` (0-indexed
`{6, 7, 8, 13, 14, 16, 21, 23, 33}`) for Input `17` (`glt_cglu`) → Output `14` (`glt_bglu`). -/
@[expose] def glt17SimpleSet : Set (Fin 34) :=
  {glt_bgsg, glt_bgsh, glt_cgsg, glt_bglu, glt_cgsh, glt_cglu, glt_cgly, glt_ccys, glt_glc}

/-- Definitional unfolding of `glt17SimpleSet`. -/
lemma glt17SimpleSet_def :
    glt17SimpleSet =
      {glt_bgsg, glt_bgsh, glt_cgsg, glt_bglu, glt_cgsh, glt_cglu, glt_cgly, glt_ccys, glt_glc} :=
  rfl

/-- Membership characterization for `glt17SimpleSet`. -/
@[simp, grind =] theorem mem_glt17SimpleSet_iff {v : Fin 34} :
    v ∈ glt17SimpleSet ↔
      v = glt_bgsg ∨ v = glt_bgsh ∨ v = glt_cgsg ∨ v = glt_bglu ∨ v = glt_cgsh ∨
        v = glt_cglu ∨ v = glt_cgly ∨ v = glt_ccys ∨ v = glt_glc := .rfl

/-- The 22 appendage nodes `gltCoreSet \ glt17SimpleSet` for Input `17` → Output `14` in Fig. 17.
-/
@[expose] def glt17AppendageSet : Set (Fin 34) := gltCoreSet \ glt17SimpleSet

/-- Definitional unfolding of `glt17AppendageSet`. -/
lemma glt17AppendageSet_def : glt17AppendageSet = gltCoreSet \ glt17SimpleSet := rfl

/-- Membership characterization for `glt17AppendageSet`. -/
@[simp, grind =] theorem mem_glt17AppendageSet_iff {v : Fin 34} :
    v ∈ glt17AppendageSet ↔ v ∈ gltCoreSet ∧ v ∉ glt17SimpleSet := .rfl

/-- The 2 super-simple nodes `{17, 14}` (`{16, 13}`) for Input `17` → Output `14` in Fig. 17. -/
@[expose] def glt17SuperSimpleSet : Set (Fin 34) := {glt_cglu, glt_bglu}

/-- Definitional unfolding of `glt17SuperSimpleSet`. -/
lemma glt17SuperSimpleSet_def : glt17SuperSimpleSet = {glt_cglu, glt_bglu} := rfl

/-- Membership characterization for `glt17SuperSimpleSet`. -/
@[simp, grind =] theorem mem_glt17SuperSimpleSet_iff {v : Fin 34} :
    v ∈ glt17SuperSimpleSet ↔ v = glt_cglu ∨ v = glt_bglu := .rfl

private instance instDecidablePredGltNonCore : DecidablePred (· ∈ gltNonCoreSet) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = glt_bcys ∨ _ = glt_src ∨ _ = glt_dmg))

private instance instDecidablePredGltCore : DecidablePred (· ∈ gltCoreSet) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∉ gltNonCoreSet))

private instance instDecidablePredGlt13App : DecidablePred (· ∈ glt13AppendageSet) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = glt_aic ∨ _ = glt_bgly))

private instance instDecidablePredGlt13Simp : DecidablePred (· ∈ glt13SimpleSet) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∈ gltCoreSet ∧ _ ∉ glt13AppendageSet))

private instance instDecidablePredGlt13SS : DecidablePred (· ∈ glt13SuperSimpleSet) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = glt_5mf ∨ _ = glt_bglu))

private instance instDecidablePredGlt17Simp : DecidablePred (· ∈ glt17SimpleSet) :=
  fun v ↦ inferInstanceAs (Decidable (
    v = glt_bgsg ∨ v = glt_bgsh ∨ v = glt_cgsg ∨ v = glt_bglu ∨ v = glt_cgsh ∨
      v = glt_cglu ∨ v = glt_cgly ∨ v = glt_ccys ∨ v = glt_glc))

private instance instDecidablePredGlt17App : DecidablePred (· ∈ glt17AppendageSet) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∈ gltCoreSet ∧ _ ∉ glt17SimpleSet))

private instance instDecidablePredGlt17SS : DecidablePred (· ∈ glt17SuperSimpleSet) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = glt_cglu ∨ _ = glt_bglu))

/-- Exact cardinalities of the Table 6 / Remark L1436–1440 / Figs. 16–17 vertex categories. -/
theorem glt_core_partition_counts :
    Nat.card gltNonCoreSet = 3 ∧ Nat.card gltCoreSet = 31 ∧
      Nat.card glt13AppendageSet = 2 ∧ Nat.card glt13SimpleSet = 29 ∧
      Nat.card glt13SuperSimpleSet = 2 ∧ Nat.card glt17SimpleSet = 9 ∧
      Nat.card glt17AppendageSet = 22 ∧ Nat.card glt17SuperSimpleSet = 2 := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- **Single-Structural-Block Collapse Theorem**: for any finite network `(G, ι, o)` with `ι ≠ o`
and `IsDownstream G ι o`, let `Gc := coreSubnetworkSISO G ι o` with core input `ιc` and core output
`oc`. If every super-simple node of `Gc` equals `ιc` or `oc` and every appendage component `K` of
`Gc` violates `SatisfiesNoCycleCondition Gc ιc oc K`, then `superSimpleOrderCount Gc ιc oc = 1`,
`superSimpleStructuralVertexSet Gc ιc oc ⟨0, _⟩ = Set.univ`, `det (sisoHomeostasisMatrix
(formalJacobian Gc) ιc oc)` equals `± det (structuralBlockMatrix Gc (formalJacobian Gc) ιc oc 0)`
(a single `Irreducible` block), and at any linearly stable SISO-admissible equilibrium `(X₀, I₀)`
with `inputSensitivity F X₀ I₀ ι ≠ 0`, infinitesimal homeostasis holds iff that single core
structural block determinant vanishes (while the non-core determinants are nonzero). -/
theorem single_structural_block_of_two_superSimple {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {ι o : V} (hne : ι ≠ o) (hdown : IsDownstream G ι o)
    (hTwoSS : ∀ v : coreVertexSet G ι o,
      IsSuperSimpleNode (coreSubnetworkSISO G ι o)
        ⟨ι, isDownstream_refl G ι, hdown⟩ ⟨o, hdown, isUpstream_refl G o⟩ v →
      v = ⟨ι, isDownstream_refl G ι, hdown⟩ ∨ v = ⟨o, hdown, isUpstream_refl G o⟩)
    (hNoNC : ∀ K : AppendageComponent (coreSubnetworkSISO G ι o)
        ⟨ι, isDownstream_refl G ι, hdown⟩ ⟨o, hdown, isUpstream_refl G o⟩,
      ¬ SatisfiesNoCycleCondition (coreSubnetworkSISO G ι o)
        ⟨ι, isDownstream_refl G ι, hdown⟩ ⟨o, hdown, isUpstream_refl G o⟩ K) :
    let Gc := coreSubnetworkSISO G ι o
    let ιc : coreVertexSet G ι o := ⟨ι, isDownstream_refl G ι, hdown⟩
    let oc : coreVertexSet G ι o := ⟨o, hdown, isUpstream_refl G o⟩
    superSimpleOrderCount Gc ιc oc = 1 ∧
      ∀ h1 : superSimpleOrderCount Gc ιc oc = 1,
        let j0 : Fin (superSimpleOrderCount Gc ιc oc) := ⟨0, h1 ▸ Nat.zero_lt_one⟩
        superSimpleStructuralVertexSet Gc ιc oc j0 = Set.univ ∧
        (∀ [Fintype {v : coreVertexSet G ι o // v ≠ ιc}]
           [Fintype {w : superSimpleStructuralVertexSet Gc ιc oc j0 //
             w ≠ superSimpleStructuralInput Gc ιc oc j0}],
          ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            (sisoHomeostasisMatrix (formalJacobian Gc) ιc oc).det =
              ε * (structuralBlockMatrix Gc (formalJacobian Gc) ιc oc j0).det) ∧
        (∀ [Fintype {w : superSimpleStructuralVertexSet Gc ιc oc j0 //
             w ≠ superSimpleStructuralInput Gc ιc oc j0}],
          Irreducible (structuralBlockMatrix Gc (formalJacobian Gc) ιc oc j0).det) ∧
        (∀ [Fintype {v : V | ¬ IsDownstream G ι v}]
           [Fintype {v : V | IsDownstream G ι v ∧ ¬ IsUpstream G o v}]
           [Fintype {w : superSimpleStructuralVertexSet Gc ιc oc j0 //
             w ≠ superSimpleStructuralInput Gc ιc oc j0}]
           {F : EuclideanSpace ℝ V × ℝ → EuclideanSpace ℝ V}
           {X₀ : EuclideanSpace ℝ V} {I₀ : ℝ} {X : ℝ → EuclideanSpace ℝ V},
          IsAdmissibleSISO G ι F X₀ I₀ → IsLinearlyStableMatrix (spatialJacobian F X₀ I₀) →
          X I₀ = X₀ → (∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) →
          DifferentiableAt ℝ X I₀ → inputSensitivity F X₀ I₀ ι ≠ 0 →
          let J := spatialJacobian F X₀ I₀
          let Jc := J.submatrix (Subtype.val : coreVertexSet G ι o → V) Subtype.val
          (J.submatrix (Subtype.val : {v : V | ¬ IsDownstream G ι v} → V) Subtype.val).det ≠ 0 ∧
          (J.submatrix (Subtype.val : {v : V | IsDownstream G ι v ∧ ¬ IsUpstream G o v} → V)
            Subtype.val).det ≠ 0 ∧
          (ExhibitsInfinitesimalHomeostasis (fun I ↦ X I o) I₀ ↔
            (structuralBlockMatrix Gc Jc ιc oc j0).det = 0)) := by
  classical
  let Gc := coreSubnetworkSISO G ι o
  let ιc : coreVertexSet G ι o := ⟨ι, isDownstream_refl G ι, hdown⟩
  let oc : coreVertexSet G ι o := ⟨o, hdown, isUpstream_refl G o⟩
  have hnec : ιc ≠ oc := fun h ↦ hne (congrArg Subtype.val h)
  have hCoreC : IsCoreSISO Gc ιc oc := isCoreSISO_coreSubnetworkSISO hdown
  have hdownc : IsDownstream Gc ιc oc := (hCoreC oc).1
  have hι_ss := isSuperSimpleNode_input hnec hdownc
  have ho_ss := isSuperSimpleNode_output hnec hdownc
  have hcardSS : Nat.card {v : coreVertexSet G ι o // IsSuperSimpleNode Gc ιc oc v} = 2 := by
    let e : Bool ≃ {v : coreVertexSet G ι o // IsSuperSimpleNode Gc ιc oc v} :=
      { toFun := fun b ↦ if b then ⟨oc, ho_ss⟩ else ⟨ιc, hι_ss⟩
        invFun := fun v ↦ decide (v.1 = oc)
        left_inv := fun b ↦ by cases b <;> simp [hnec]
        right_inv := fun ⟨v, hv⟩ ↦ by
          rcases hTwoSS v hv with h1 | h2
          · change v = ιc at h1; subst h1; simp [hnec]
          · change v = oc at h2; subst h2; simp }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  have hcount : superSimpleOrderCount Gc ιc oc = 1 := by
    rw [superSimpleOrderCount_def, hcardSS]
  refine ⟨hcount, fun h1 ↦ ?_⟩
  let j0 : Fin (superSimpleOrderCount Gc ιc oc) := ⟨0, h1 ▸ Nat.zero_lt_one⟩
  have hSubsing : Subsingleton (Fin (superSimpleOrderCount Gc ιc oc)) :=
    ⟨fun a b ↦ Fin.ext (by have := a.2; have := b.2; omega)⟩
  have : Unique (Fin (superSimpleOrderCount Gc ιc oc)) := ⟨⟨j0⟩, fun j ↦ Subsingleton.elim j j0⟩
  have hUniv : superSimpleStructuralVertexSet Gc ιc oc j0 = Set.univ := by
    have hidx0 : ∀ K : AppendageComponent Gc ιc oc,
        attachedStructuralIdx Gc ιc oc K = some j0 := fun K ↦ by
      obtain ⟨j, hj⟩ := exists_attachedStructuralIdx_eq_some hnec hdownc (hNoNC K)
      rwa [Subsingleton.elim j j0] at hj
    ext v; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    by_cases hv_ss : IsSuperSimpleNode Gc ιc oc v
    · rcases hTwoSS v hv_ss with rfl | rfl
      · left; rw [show j0.castSucc = 0 from Fin.ext rfl, superSimpleSeq_zero hnec hdownc]
      · right; left
        have hsucc : j0.succ = ⟨superSimpleOrderCount Gc ιc oc, Nat.lt_succ_self _⟩ :=
          Fin.ext h1.symm
        rw [hsucc, superSimpleSeq_last hnec hdownc]
    · have hpart := (union_appendage_structural_compl_superSimple hnec hdownc).1
      have hv_in : v ∈ {w : coreVertexSet G ι o | ¬ IsSuperSimpleNode Gc ιc oc w} := hv_ss
      rw [← hpart] at hv_in
      rcases hv_in with hv_nc | hv_st
      · obtain ⟨⟨K, hsat⟩, _⟩ := Set.mem_iUnion.mp hv_nc; exact False.elim (hNoNC K hsat)
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv_st
        rw [Subsingleton.elim j j0] at hj
        rcases hj with hj_int | hj_app
        · exact .inr (.inr (.inl hj_int))
        · obtain ⟨K, hvK⟩ := Set.mem_iUnion.mp hj_app
          exact .inr (.inr (.inr ⟨K.1, hidx0 K.1, hvK⟩))
  have hEmptyNC :
      IsEmpty {K : AppendageComponent Gc ιc oc // SatisfiesNoCycleCondition Gc ιc oc K} :=
    ⟨fun K ↦ hNoNC K.1 K.2⟩
  let _ : Fintype (coreVertexSet G ι o) := Fintype.ofFinite _
  let _ : Fintype {v : coreVertexSet G ι o // v ≠ ιc} := Fintype.ofFinite _
  let _ : Fintype {K : AppendageComponent Gc ιc oc // SatisfiesNoCycleCondition Gc ιc oc K} :=
    Fintype.ofFinite _
  let _ : ∀ K : AppendageComponent Gc ιc oc, Fintype K.vertexSet := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ j : Fin (superSimpleOrderCount Gc ιc oc),
      Fintype (superSimpleStructuralVertexSet Gc ιc oc j) := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ j : Fin (superSimpleOrderCount Gc ιc oc),
      Fintype {w : superSimpleStructuralVertexSet Gc ιc oc j //
        w ≠ superSimpleStructuralInput Gc ιc oc j} := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype {v : V | ¬ IsDownstream G ι v} := Fintype.ofFinite _
  let _ : Fintype {v : V | IsDownstream G ι v ∧ ¬ IsUpstream G o v} := Fintype.ofFinite _
  refine ⟨hUniv, ?_, ?_, ?_⟩
  · intro _ _
    obtain ⟨_, ⟨ε, hε, hFormalDet⟩, _, _⟩ :=
      whag_irreducible_factorization_formalHomeostasisMatrix hCoreC hnec
    rw [Finset.prod_eq_one (fun K _ ↦ False.elim (hEmptyNC.false K)), mul_one,
      Fintype.prod_unique] at hFormalDet
    refine ⟨ε, hε, ?_⟩; convert hFormalDet
  · intro _
    obtain ⟨_, _, _, hirr⟩ := whag_irreducible_factorization_formalHomeostasisMatrix hCoreC hnec
    convert hirr j0
  · intro _ _ _ F X₀ I₀ X hAdm hStab hX₀ hFX hDiff hSens
    let J := spatialJacobian F X₀ I₀
    let Jc := J.submatrix (Subtype.val : coreVertexSet G ι o → V)
      (Subtype.val : coreVertexSet G ι o → V)
    have hComp : IsMatrixCompatible G J := ((isAdmissibleSISO_iff G ι F X₀ I₀).mp hAdm).2.2.1
    have hJdet : J.det ≠ 0 := det_ne_zero_of_isLinearlyStableMatrix hStab
    obtain ⟨hJ_prod, _⟩ := core_reduction_det_siso G J ι o hComp
    have hV₁ : (J.submatrix (Subtype.val : {v : V | ¬ IsDownstream G ι v} → V) Subtype.val).det ≠
        0 := by
      have h := left_ne_zero_of_mul (left_ne_zero_of_mul (hJ_prod ▸ hJdet)); convert h
    have hV₃ : (J.submatrix (Subtype.val : {v : V | IsDownstream G ι v ∧ ¬ IsUpstream G o v} → V)
          Subtype.val).det ≠ 0 := by
      have h := right_ne_zero_of_mul (hJ_prod ▸ hJdet); convert h
    have hCompC : IsMatrixCompatible Gc Jc := fun u v huv hnadj ↦
      hComp u.1 v.1 (Subtype.val_injective.ne huv)
        (fun hadj ↦ hnadj (coreSubnetworkSISO_adj.mpr hadj))
    obtain ⟨εJ, hεJ, hJC⟩ :=
      det_sisoHomeostasisMatrix_eq_pm_prod_blocks Gc Jc ιc oc hnec hdownc hCompC
    rw [Finset.prod_eq_one (fun K _ ↦ False.elim (hEmptyNC.false K)), mul_one,
      Fintype.prod_unique] at hJC
    have hεJ0 : (εJ : ℝ) ≠ 0 := by rcases hεJ with rfl | rfl <;> norm_num
    refine ⟨hV₁, hV₃, ?_⟩
    rw [exhibitsInfinitesimalHomeostasis_iff_core_det_siso hAdm hStab hX₀ hFX hDiff hSens hdown,
      hJC]
    simp only [mul_eq_zero, hεJ0, false_or]
    constructor <;> intro h <;> convert h

/-- Specialization of `single_structural_block_of_two_superSimple` to the Glutathione network
with Input `13` (`glt_5mf`) → Output `14` (`glt_bglu`), matching Fig. 16 and Remark L1436–1440. -/
theorem glutathione_input13_single_structural_block {G : Digraph (Fin 34)}
    (hCore : coreVertexSet G glt_5mf glt_bglu = gltCoreSet)
    (hdown : IsDownstream G glt_5mf glt_bglu)
    (hSS : ∀ v : coreVertexSet G glt_5mf glt_bglu,
      IsSuperSimpleNode (coreSubnetworkSISO G glt_5mf glt_bglu)
        ⟨glt_5mf, isDownstream_refl G glt_5mf, hdown⟩
        ⟨glt_bglu, hdown, isUpstream_refl G glt_bglu⟩ v → v.1 ∈ glt13SuperSimpleSet)
    (hNoNC : ∀ K : AppendageComponent (coreSubnetworkSISO G glt_5mf glt_bglu)
        ⟨glt_5mf, isDownstream_refl G glt_5mf, hdown⟩
        ⟨glt_bglu, hdown, isUpstream_refl G glt_bglu⟩,
      ¬ SatisfiesNoCycleCondition (coreSubnetworkSISO G glt_5mf glt_bglu)
        ⟨glt_5mf, isDownstream_refl G glt_5mf, hdown⟩
        ⟨glt_bglu, hdown, isUpstream_refl G glt_bglu⟩ K) :
    let Gc := coreSubnetworkSISO G glt_5mf glt_bglu
    let ιc : coreVertexSet G glt_5mf glt_bglu := ⟨glt_5mf, isDownstream_refl G glt_5mf, hdown⟩
    let oc : coreVertexSet G glt_5mf glt_bglu := ⟨glt_bglu, hdown, isUpstream_refl G glt_bglu⟩
    superSimpleOrderCount Gc ιc oc = 1 ∧
      ∀ h1 : superSimpleOrderCount Gc ιc oc = 1,
        let j0 : Fin (superSimpleOrderCount Gc ιc oc) := ⟨0, h1 ▸ Nat.zero_lt_one⟩
        superSimpleStructuralVertexSet Gc ιc oc j0 = Set.univ ∧
        Subtype.val '' superSimpleStructuralVertexSet Gc ιc oc j0 = gltCoreSet ∧
        (∀ [Fintype {w : superSimpleStructuralVertexSet Gc ιc oc j0 //
             w ≠ superSimpleStructuralInput Gc ιc oc j0}],
          Irreducible (structuralBlockMatrix Gc (formalJacobian Gc) ιc oc j0).det) ∧
        (∀ [Fintype {w : superSimpleStructuralVertexSet Gc ιc oc j0 //
             w ≠ superSimpleStructuralInput Gc ιc oc j0}]
           {F : EuclideanSpace ℝ (Fin 34) × ℝ → EuclideanSpace ℝ (Fin 34)}
           {X₀ : EuclideanSpace ℝ (Fin 34)} {I₀ : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 34)},
          IsAdmissibleSISO G glt_5mf F X₀ I₀ → IsLinearlyStableMatrix (spatialJacobian F X₀ I₀) →
          X I₀ = X₀ → (∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) →
          DifferentiableAt ℝ X I₀ → inputSensitivity F X₀ I₀ glt_5mf ≠ 0 →
          let J := spatialJacobian F X₀ I₀
          let Jc := J.submatrix
            (Subtype.val : coreVertexSet G glt_5mf glt_bglu → Fin 34) Subtype.val
          ExhibitsInfinitesimalHomeostasis (fun I ↦ X I glt_bglu) I₀ ↔
            (structuralBlockMatrix Gc Jc ιc oc j0).det = 0) := by
  have hTwoSS : ∀ v : coreVertexSet G glt_5mf glt_bglu,
      IsSuperSimpleNode (coreSubnetworkSISO G glt_5mf glt_bglu)
        ⟨glt_5mf, isDownstream_refl G glt_5mf, hdown⟩
        ⟨glt_bglu, hdown, isUpstream_refl G glt_bglu⟩ v →
      v = ⟨glt_5mf, isDownstream_refl G glt_5mf, hdown⟩ ∨
        v = ⟨glt_bglu, hdown, isUpstream_refl G glt_bglu⟩ := fun v hv ↦
    (mem_glt13SuperSimpleSet_iff.mp (hSS v hv)).imp Subtype.ext Subtype.ext
  obtain ⟨hc, hblock⟩ :=
    single_structural_block_of_two_superSimple (by decide : glt_5mf ≠ glt_bglu) hdown hTwoSS hNoNC
  refine ⟨hc, fun h1 ↦ ?_⟩
  obtain ⟨hu, _, hirr, hdyn⟩ := hblock h1
  refine ⟨hu, ?_, ?_, ?_⟩
  · rw [hu, Set.image_univ, Subtype.range_coe_subtype]; exact hCore
  · intro inst; exact @hirr inst
  · intro inst _ _ _ _ hAdm hStab hX₀ hFX hDiff hSens
    exact (@hdyn (Fintype.ofFinite _) (Fintype.ofFinite _) inst _ _ _ _
      hAdm hStab hX₀ hFX hDiff hSens).2.2

/-- Specialization of `single_structural_block_of_two_superSimple` to the Glutathione network
with Input `17` (`glt_cglu`) → Output `14` (`glt_bglu`), matching Fig. 17 and Remark L1436–1440. -/
theorem glutathione_input17_single_structural_block {G : Digraph (Fin 34)}
    (hCore : coreVertexSet G glt_cglu glt_bglu = gltCoreSet)
    (hdown : IsDownstream G glt_cglu glt_bglu)
    (hSS : ∀ v : coreVertexSet G glt_cglu glt_bglu,
      IsSuperSimpleNode (coreSubnetworkSISO G glt_cglu glt_bglu)
        ⟨glt_cglu, isDownstream_refl G glt_cglu, hdown⟩
        ⟨glt_bglu, hdown, isUpstream_refl G glt_bglu⟩ v → v.1 ∈ glt17SuperSimpleSet)
    (hNoNC : ∀ K : AppendageComponent (coreSubnetworkSISO G glt_cglu glt_bglu)
        ⟨glt_cglu, isDownstream_refl G glt_cglu, hdown⟩
        ⟨glt_bglu, hdown, isUpstream_refl G glt_bglu⟩,
      ¬ SatisfiesNoCycleCondition (coreSubnetworkSISO G glt_cglu glt_bglu)
        ⟨glt_cglu, isDownstream_refl G glt_cglu, hdown⟩
        ⟨glt_bglu, hdown, isUpstream_refl G glt_bglu⟩ K) :
    let Gc := coreSubnetworkSISO G glt_cglu glt_bglu
    let ιc : coreVertexSet G glt_cglu glt_bglu := ⟨glt_cglu, isDownstream_refl G glt_cglu, hdown⟩
    let oc : coreVertexSet G glt_cglu glt_bglu := ⟨glt_bglu, hdown, isUpstream_refl G glt_bglu⟩
    superSimpleOrderCount Gc ιc oc = 1 ∧
      ∀ h1 : superSimpleOrderCount Gc ιc oc = 1,
        let j0 : Fin (superSimpleOrderCount Gc ιc oc) := ⟨0, h1 ▸ Nat.zero_lt_one⟩
        superSimpleStructuralVertexSet Gc ιc oc j0 = Set.univ ∧
        Subtype.val '' superSimpleStructuralVertexSet Gc ιc oc j0 = gltCoreSet ∧
        (∀ [Fintype {w : superSimpleStructuralVertexSet Gc ιc oc j0 //
             w ≠ superSimpleStructuralInput Gc ιc oc j0}],
          Irreducible (structuralBlockMatrix Gc (formalJacobian Gc) ιc oc j0).det) ∧
        (∀ [Fintype {w : superSimpleStructuralVertexSet Gc ιc oc j0 //
             w ≠ superSimpleStructuralInput Gc ιc oc j0}]
           {F : EuclideanSpace ℝ (Fin 34) × ℝ → EuclideanSpace ℝ (Fin 34)}
           {X₀ : EuclideanSpace ℝ (Fin 34)} {I₀ : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 34)},
          IsAdmissibleSISO G glt_cglu F X₀ I₀ → IsLinearlyStableMatrix (spatialJacobian F X₀ I₀) →
          X I₀ = X₀ → (∀ᶠ I in 𝓝 I₀, F (X I, I) = 0) →
          DifferentiableAt ℝ X I₀ → inputSensitivity F X₀ I₀ glt_cglu ≠ 0 →
          let J := spatialJacobian F X₀ I₀
          let Jc := J.submatrix
            (Subtype.val : coreVertexSet G glt_cglu glt_bglu → Fin 34) Subtype.val
          ExhibitsInfinitesimalHomeostasis (fun I ↦ X I glt_bglu) I₀ ↔
            (structuralBlockMatrix Gc Jc ιc oc j0).det = 0) := by
  have hTwoSS : ∀ v : coreVertexSet G glt_cglu glt_bglu,
      IsSuperSimpleNode (coreSubnetworkSISO G glt_cglu glt_bglu)
        ⟨glt_cglu, isDownstream_refl G glt_cglu, hdown⟩
        ⟨glt_bglu, hdown, isUpstream_refl G glt_bglu⟩ v →
      v = ⟨glt_cglu, isDownstream_refl G glt_cglu, hdown⟩ ∨
        v = ⟨glt_bglu, hdown, isUpstream_refl G glt_bglu⟩ := fun v hv ↦
    (mem_glt17SuperSimpleSet_iff.mp (hSS v hv)).imp Subtype.ext Subtype.ext
  obtain ⟨hc, hblock⟩ :=
    single_structural_block_of_two_superSimple (by decide : glt_cglu ≠ glt_bglu) hdown hTwoSS hNoNC
  refine ⟨hc, fun h1 ↦ ?_⟩
  obtain ⟨hu, _, hirr, hdyn⟩ := hblock h1
  refine ⟨hu, ?_, ?_, ?_⟩
  · rw [hu, Set.image_univ, Subtype.range_coe_subtype]; exact hCore
  · intro inst; exact @hirr inst
  · intro inst _ _ _ _ hAdm hStab hX₀ hFX hDiff hSens
    exact (@hdyn (Fintype.ofFinite _) (Fintype.ofFinite _) inst _ _ _ _
      hAdm hStab hX₀ hFX hDiff hSens).2.2

/-- The 9 simple nodes for `(glt_cglu → glt_bglu)` ordered along the witness backbone path. -/
@[expose] def gltCorePathList : List (Fin 34) :=
  [glt_cglu, glt_bgsg, glt_bgsh, glt_cgsg, glt_cgsh, glt_cgly, glt_ccys, glt_glc, glt_bglu]

/-- The 20 prefix simple nodes connecting `glt_5mf` to `glt_cglu` in the consistency witness. -/
@[expose] def glt13PrefixList : List (Fin 34) :=
  [glt_5mf, glt_mthf, glt_m10f, glt_mser, glt_mgly, glt_m2cf, glt_mCOO, glt_m1cf, glt_cthf,
    glt_hcy, glt_dhf, glt_c10f, glt_cCOO, glt_cser, glt_c2cf, glt_sam, glt_sah, glt_c1cf,
    glt_met, glt_cyt]

/-- Full 29-node simple path for `(glt_5mf → glt_bglu)` in `gltConsistencyDigraph`. -/
@[expose] def glt13FullPath : List (Fin 34) := glt13PrefixList ++ gltCorePathList

/-- 23-node cycle list covering all core non-simple nodes for `(glt_cglu → glt_bglu)`. -/
@[expose] def glt17CycleList : List (Fin 34) := [glt_cgly, glt_aic, glt_bgly] ++ glt13PrefixList

/-- Boolean adjacency predicate for the 34-node mathematical consistency witness digraph. -/
@[expose] def gltWitnessAdj (u v : Fin 34) : Bool :=
  decide ((u = glt_5mf ∧ v = glt_cglu) ∨ (u = glt_cglu ∧ v = glt_bglu) ∨
    (u = glt_bglu ∧ v = glt_5mf) ∨ (u = glt_cyt ∧ v = glt_cglu) ∨
    (u = glt_cyt ∧ v = glt_cgly) ∨ (u = glt_cgly ∧ v = glt_aic) ∨
    (u = glt_aic ∧ v = glt_bgly) ∨ (u = glt_bgly ∧ v = glt_cgly) ∨
    (u = glt_bgly ∧ v = glt_5mf)) ||
  (List.range (glt13PrefixList.length - 1)).any (fun k ↦
    decide (glt13PrefixList[k]! = u ∧ glt13PrefixList[k + 1]! = v)) ||
  (List.range (gltCorePathList.length - 1)).any (fun k ↦
    decide (gltCorePathList[k]! = u ∧ gltCorePathList[k + 1]! = v))

/-- Minimal 34-node mathematical consistency witness for the simultaneous Fig. 16 + Fig. 17 +
Remark L1436–1440 node-category hypotheses (explicitly a mathematical consistency witness, not the
omitted biological reaction network). -/
@[expose] def gltConsistencyDigraph : Digraph (Fin 34) where
  Adj u v := gltWitnessAdj u v = true

/-- Definitional unfolding of `gltConsistencyDigraph`. -/
lemma gltConsistencyDigraph_def :
    gltConsistencyDigraph = ⟨fun u v ↦ gltWitnessAdj u v = true⟩ := rfl

/-- Adjacency characterization for `gltConsistencyDigraph`. -/
@[simp, grind =] theorem gltConsistencyDigraph_adj {u v : Fin 34} :
    gltConsistencyDigraph.Adj u v ↔ gltWitnessAdj u v = true := .rfl

private instance instDecidableRelGltConsistencyAdj :
    DecidableRel gltConsistencyDigraph.Adj :=
  fun u v ↦ Bool.decEq (gltWitnessAdj u v) true

private lemma gltWitness_no_in_nc :
    ∀ u v : Fin 34, v ∈ gltNonCoreSet → ¬ gltConsistencyDigraph.Adj u v := by decide
private lemma gltWitness_27_in :
    ∀ u : Fin 34, gltConsistencyDigraph.Adj u glt_aic → u = glt_cgly := by decide
private lemma gltWitness_27_out :
    ∀ v : Fin 34, gltConsistencyDigraph.Adj glt_aic v → v = glt_bgly := by decide
private lemma gltWitness_32_in :
    ∀ u : Fin 34, gltConsistencyDigraph.Adj u glt_bgly → u = glt_aic := by decide
private lemma gltWitness_32_out :
    ∀ v : Fin 34, gltConsistencyDigraph.Adj glt_bgly v → v = glt_cgly ∨ v = glt_5mf := by decide
private lemma gltWitness_in17 :
    ∀ x y : Fin 34, x ∉ gltCorePathList → gltConsistencyDigraph.Adj x y →
      y ∉ gltCorePathList ∨ y = glt_cglu ∨ y = glt_cgly := by decide
private lemma gltWitness_out17 :
    ∀ x y : Fin 34, x ∈ gltCorePathList → gltConsistencyDigraph.Adj x y →
      y ∈ gltCorePathList ∨ (x = glt_cgly ∧ y = glt_aic) ∨
        (x = glt_bglu ∧ y = glt_5mf) := by decide

private lemma gltConsistency_chain_head_reach :
    ∀ {x : Fin 34} {xs : List (Fin 34)} {v : Fin 34},
      (x :: xs).IsChain gltConsistencyDigraph.Adj → v ∈ x :: xs →
      IsDownstream gltConsistencyDigraph x v := by
  intro x xs v hch hv
  induction xs generalizing x with
  | nil => rw [List.mem_singleton] at hv; exact hv ▸ isDownstream_refl _ _
  | cons y ys ih =>
    rw [List.isChain_cons_cons] at hch
    rcases List.mem_cons.mp hv with rfl | hvy
    · exact isDownstream_refl _ _
    · exact (isDownstream_of_adj hch.1).trans (ih hch.2 hvy)

private lemma gltConsistency_isIOPath_mem_core {ι o v : Fin 34} {P : List (Fin 34)}
    (hP : IsIOPath gltConsistencyDigraph ι o P) (hv : v ∈ P) :
    v ∈ coreVertexSet gltConsistencyDigraph ι o := by
  obtain ⟨L, R, hEq⟩ := List.mem_iff_append.mp hv
  have h1 : IsDownstream gltConsistencyDigraph ι v := by
    have hPre : (L ++ [v]).IsChain gltConsistencyDigraph.Adj :=
      ((by rw [hEq]; simp [List.append_assoc] : P = (L ++ [v]) ++ R) ▸ hP.1.1.isChain).prefix
        ⟨R, rfl⟩
    have hhd : (L ++ [v]).head? = some ι := by
      have hP' : P = (L ++ [v]) ++ R := by rw [hEq]; simp [List.append_assoc]
      rw [← hP.1.2.1, hP']; exact (List.head?_append_of_ne_nil (L ++ [v]) (by simp)).symm
    cases L with
    | nil => exact (Option.some.inj hhd) ▸ isDownstream_refl _ _
    | cons a as =>
      rw [List.cons_append] at hPre hhd
      exact (Option.some.inj hhd) ▸ gltConsistency_chain_head_reach hPre (by simp)
  have h2 : IsUpstream gltConsistencyDigraph o v := by
    have hSuf : (v :: R).IsChain gltConsistencyDigraph.Adj :=
      (List.isChain_append.mp (hEq ▸ hP.1.1.isChain)).2.1
    have hlt : (v :: R).getLast? = some o := by
      rw [← hP.1.2.2, hEq]; exact (List.getLast?_append_of_ne_nil L (List.cons_ne_nil v R)).symm
    exact gltConsistency_chain_head_reach hSuf (List.mem_of_getLast? hlt)
  exact ⟨h1, h2⟩

private lemma gltConsistency_lift_isIOPath {ι o : Fin 34}
    (hio : IsDownstream gltConsistencyDigraph ι o) {P : List (Fin 34)}
    (hP : IsIOPath gltConsistencyDigraph ι o P) :
    ∃ Q : List (coreVertexSet gltConsistencyDigraph ι o),
      IsIOPath (coreSubnetworkSISO gltConsistencyDigraph ι o)
        ⟨ι, isDownstream_refl _ _, hio⟩ ⟨o, hio, isUpstream_refl _ _⟩ Q ∧
        (∀ w ∈ P, ∃ z ∈ Q, z.1 = w) ∧ (∀ z ∈ Q, z.1 ∈ P) := by
  have hPcore : ∀ w ∈ P, w ∈ coreVertexSet gltConsistencyDigraph ι o :=
    fun w hw ↦ gltConsistency_isIOPath_mem_core hP hw
  have hmapP : (List.pmap Subtype.mk P hPcore).map Subtype.val = P := by
    clear hP; induction P with
    | nil => rfl
    | cons x xs ih => exact congrArg (x :: ·) (ih _)
  refine ⟨List.pmap Subtype.mk P hPcore, ?_,
    fun w hw ↦ ⟨⟨w, hPcore w hw⟩, List.mem_pmap.mpr ⟨w, hw, rfl⟩, rfl⟩,
    fun z hz ↦ by obtain ⟨u, hu, rfl⟩ := List.mem_pmap.mp hz; exact hu⟩
  refine ⟨⟨⟨fun h ↦ hP.1.1.ne_nil (by simpa [h] using hmapP.symm),
      (hmapP ▸ hP.1.1.nodup).of_map _, ?_⟩, ?_, ?_⟩, ?_⟩
  · have hv : ((List.pmap Subtype.mk P hPcore).map Subtype.val).IsChain
        gltConsistencyDigraph.Adj := by rw [hmapP]; exact hP.1.1.isChain
    rw [List.isChain_map] at hv; exact hv.imp fun _ _ h ↦ coreSubnetworkSISO_adj.mpr h
  · have hh := congrArg List.head? hmapP; rw [List.head?_map, hP.1.2.1] at hh
    cases hs : (List.pmap Subtype.mk P hPcore).head? <;> simp_all [Subtype.ext_iff]
  · have hl := congrArg List.getLast? hmapP; rw [List.getLast?_map, hP.1.2.2] at hl
    cases hs : (List.pmap Subtype.mk P hPcore).getLast? <;> simp_all [Subtype.ext_iff]
  · simp only [List.length_pmap]; exact hP.2

private lemma gltConsistency_not_27_32_of_isIOPath {P : List (Fin 34)}
    (hP : IsIOPath gltConsistencyDigraph glt_5mf glt_bglu P) :
    glt_aic ∉ P ∧ glt_bgly ∉ P := by
  have hPrev : ∀ {L R : List (Fin 34)} {x : Fin 34}, P = L ++ x :: R → x ≠ glt_5mf →
      ∃ u ∈ L, gltConsistencyDigraph.Adj u x := fun {L R x} hEq hx5 ↦ by
    have hL_ne : L ≠ [] := fun hnil ↦ hx5 (Option.some.inj
      ((by rw [hEq, hnil]; rfl : P.head? = some x).symm.trans hP.1.2.1))
    have hPre : (L ++ [x]).IsChain gltConsistencyDigraph.Adj :=
      ((by rw [hEq]; simp [List.append_assoc] : P = (L ++ [x]) ++ R) ▸ hP.1.1.isChain).prefix
        ⟨R, rfl⟩
    exact ⟨L.getLast hL_ne, List.getLast_mem hL_ne,
      (List.isChain_append.mp hPre).2.2 _ (List.getLast?_eq_some_getLast hL_ne) x rfl⟩
  have h32 : glt_bgly ∉ P := fun hmem ↦ by
    obtain ⟨L, R, hEq⟩ := List.mem_iff_append.mp hmem
    obtain ⟨u, huL, hux⟩ := hPrev hEq (by decide)
    obtain rfl : u = glt_aic := gltWitness_32_in u hux
    obtain ⟨L1, R1, hL1⟩ := List.mem_iff_append.mp huL
    have hEq1 : P = L1 ++ glt_aic :: (R1 ++ glt_bgly :: R) := by
      rw [hEq, hL1]; simp [List.append_assoc]
    obtain ⟨w, hwL1, hwx⟩ := hPrev hEq1 (by decide)
    obtain rfl : w = glt_cgly := gltWitness_27_in w hwx
    have h21L : glt_cgly ∈ L := hL1 ▸ List.mem_append_left _ hwL1
    have h5L : glt_5mf ∈ L := by
      have hL_ne : L ≠ [] := fun h ↦ by simp [h] at huL
      rcases L with _ | ⟨a, _⟩
      · exact absurd rfl hL_ne
      · have ha : a = glt_5mf := Option.some.inj
          ((by rw [hEq, List.cons_append]; rfl : P.head? = some a).symm.trans hP.1.2.1)
        exact ha ▸ List.mem_cons_self
    rcases R with _ | ⟨z, zs⟩
    · have hlast : P.getLast? = some glt_bgly := by
        rw [hEq]; exact List.getLast?_append_of_ne_nil L (List.cons_ne_nil _ _)
      exact absurd (Option.some.inj (hlast.symm.trans hP.1.2.2)) (by decide)
    · have hz := (List.isChain_cons_cons.mp (List.isChain_append.mp (hEq ▸ hP.1.1.isChain)).2.1).1
      rcases gltWitness_32_out z hz with rfl | rfl
      · exact (List.nodup_append.mp (hEq ▸ hP.1.1.nodup)).2.2 glt_cgly h21L glt_cgly (by simp) rfl
      · exact (List.nodup_append.mp (hEq ▸ hP.1.1.nodup)).2.2 glt_5mf h5L glt_5mf (by simp) rfl
  have h27 : glt_aic ∉ P := fun hmem ↦ by
    obtain ⟨L, R, hEq⟩ := List.mem_iff_append.mp hmem
    rcases R with _ | ⟨y, ys⟩
    · have hlast : P.getLast? = some glt_aic := by
        rw [hEq]; exact List.getLast?_append_of_ne_nil L (List.cons_ne_nil _ _)
      exact absurd (Option.some.inj (hlast.symm.trans hP.1.2.2)) (by decide)
    · have hy := (List.isChain_cons_cons.mp (List.isChain_append.mp (hEq ▸ hP.1.1.isChain)).2.1).1
      have hy32 : y = glt_bgly := gltWitness_27_out y hy
      exact h32 (hEq ▸ List.mem_append_right _ (by simp [hy32]))
  exact ⟨h27, h32⟩

private lemma gltConsistency_not_mem_corePath_of_mem_P {P : List (Fin 34)}
    (hP : IsIOPath gltConsistencyDigraph glt_cglu glt_bglu P)
    {v : Fin 34} (hv : v ∉ gltCorePathList) : v ∉ P := by
  intro hvP
  obtain ⟨L, R, hEq⟩ := List.mem_iff_append.mp hvP
  have hL_ne : L ≠ [] := fun hnil ↦ hv
    (Option.some.inj ((by rw [hEq, hnil]; rfl : P.head? = some v).symm.trans hP.1.2.1) ▸ by decide)
  have h16_L : glt_cglu ∈ L := List.mem_of_head? (by
    rw [← hP.1.2.1, hEq]; exact (List.head?_append_of_ne_nil L hL_ne).symm)
  have h16_not_R : glt_cglu ∉ v :: R := fun h ↦
    (List.nodup_append.mp (hEq ▸ hP.1.1.nodup)).2.2 glt_cglu h16_L glt_cglu h rfl
  have h13_R : glt_bglu ∈ v :: R := List.mem_of_getLast? (by
    rw [← hP.1.2.2, hEq]; exact (List.getLast?_append_of_ne_nil L (List.cons_ne_nil v R)).symm)
  have h13_not_L : glt_bglu ∉ L := fun h ↦
    (List.nodup_append.mp (hEq ▸ hP.1.1.nodup)).2.2 glt_bglu h glt_bglu h13_R rfl
  have hFwd : ∀ {w : Fin 34} {t : List (Fin 34)}, (w :: t).IsChain gltConsistencyDigraph.Adj →
      (w :: t).getLast? = some glt_bglu → w ∉ gltCorePathList → glt_cglu ∉ (w :: t) →
      glt_cgly ∈ (w :: t) := by
    intro w t hwt hlt hw hnc
    induction t generalizing w with
    | nil =>
      rw [List.getLast?_singleton] at hlt
      exact absurd ((Option.some.inj hlt) ▸ by decide) hw
    | cons y ys ih =>
      rw [List.isChain_cons_cons] at hwt
      rcases gltWitness_in17 w y hw hwt.1 with hy | rfl | rfl
      · exact List.mem_cons_of_mem w (ih hwt.2 (by simpa [List.getLast?_cons_cons] using hlt) hy
          (fun h ↦ hnc (List.mem_cons_of_mem w h)))
      · exact absurd (by simp : glt_cglu ∈ w :: glt_cglu :: ys) hnc
      · simp
  have hBwd : ∀ {xs : List (Fin 34)} {a : Fin 34}, xs ≠ [] →
      (xs ++ [v]).IsChain gltConsistencyDigraph.Adj → xs.head? = some a → a ∈ gltCorePathList →
      glt_bglu ∉ xs → glt_cgly ∈ xs := by
    intro xs; induction xs with
    | nil => intro _ hne; exact absurd rfl hne
    | cons x xs ih =>
      intro a _ hch hhd ha hno13
      have hxa : x = a := Option.some.inj hhd
      have hxC : x ∈ gltCorePathList := hxa ▸ ha
      rcases xs with _ | ⟨y, ys⟩
      · have hxv := (List.isChain_cons_cons.mp hch).1
        rcases gltWitness_out17 x v hxC hxv with hvC | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd hvC hv
        · exact List.mem_cons_self
        · exact absurd List.mem_cons_self hno13
      · have hch' : (x :: y :: (ys ++ [v])).IsChain gltConsistencyDigraph.Adj := by
          simpa [List.cons_append] using hch
        rw [List.isChain_cons_cons] at hch'
        rcases gltWitness_out17 x y hxC hch'.1 with hyC | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact List.mem_cons_of_mem x (ih (List.cons_ne_nil y ys) hch'.2 rfl hyC
            (fun h ↦ hno13 (List.mem_cons_of_mem x h)))
        · exact List.mem_cons_self
        · exact absurd List.mem_cons_self hno13
  have hPre : (L ++ [v]).IsChain gltConsistencyDigraph.Adj :=
    ((by rw [hEq]; simp [List.append_assoc] : P = (L ++ [v]) ++ R) ▸ hP.1.1.isChain).prefix ⟨R, rfl⟩
  have h21_L : glt_cgly ∈ L := hBwd hL_ne hPre
    (by rw [← hP.1.2.1, hEq]; exact (List.head?_append_of_ne_nil L hL_ne).symm)
    (by decide) h13_not_L
  have h21_R : glt_cgly ∈ v :: R := hFwd (List.isChain_append.mp (hEq ▸ hP.1.1.isChain)).2.1
    (by rw [← hP.1.2.2, hEq]; exact (List.getLast?_append_of_ne_nil L (List.cons_ne_nil v R)).symm)
    hv h16_not_R
  exact (List.nodup_append.mp (hEq ▸ hP.1.1.nodup)).2.2 glt_cgly h21_L glt_cgly h21_R rfl

private lemma gltConsistency_not_noCycle {ι o : Fin 34}
    (hne : ι ≠ o) (hio : IsDownstream gltConsistencyDigraph ι o)
    (L_cyc : List (Fin 34)) (hL_ne : L_cyc ≠ []) (hL_nd : L_cyc.Nodup)
    (hL_ch : L_cyc.IsChain gltConsistencyDigraph.Adj)
    (hL_close : gltConsistencyDigraph.Adj (L_cyc.getLast hL_ne) (L_cyc.head hL_ne))
    (hL_core : ∀ w ∈ L_cyc, w ∈ coreVertexSet gltConsistencyDigraph ι o)
    (hL_nss : ∀ w (hw : w ∈ L_cyc),
      ¬ IsSuperSimpleNode (coreSubnetworkSISO gltConsistencyDigraph ι o)
        ⟨ι, isDownstream_refl _ _, hio⟩ ⟨o, hio, isUpstream_refl _ _⟩ ⟨w, hL_core w hw⟩)
    {P0 : List (Fin 34)} (hP0 : IsIOPath gltConsistencyDigraph ι o P0)
    (hCover : ∀ x : coreVertexSet gltConsistencyDigraph ι o,
      ¬ IsSimpleNode gltConsistencyDigraph ι o x.1 → x.1 ∈ L_cyc)
    (hy_mem : glt_cgly ∈ L_cyc) (hy_P0 : glt_cgly ∈ P0) :
    ∀ K : AppendageComponent (coreSubnetworkSISO gltConsistencyDigraph ι o)
        ⟨ι, isDownstream_refl _ _, hio⟩ ⟨o, hio, isUpstream_refl _ _⟩,
      ¬ SatisfiesNoCycleCondition (coreSubnetworkSISO gltConsistencyDigraph ι o)
        ⟨ι, isDownstream_refl _ _, hio⟩ ⟨o, hio, isUpstream_refl _ _⟩ K := by
  intro K
  let Gc := coreSubnetworkSISO gltConsistencyDigraph ι o
  let ιc : coreVertexSet gltConsistencyDigraph ι o := ⟨ι, isDownstream_refl _ _, hio⟩
  let oc : coreVertexSet gltConsistencyDigraph ι o := ⟨o, hio, isUpstream_refl _ _⟩
  rw [not_satisfiesNoCycleCondition_iff (fun h ↦ hne (congrArg Subtype.val h))
    (isCoreSISO_coreSubnetworkSISO hio oc).1 K]
  obtain ⟨⟨x, hx_app⟩, hx_car⟩ := K.carrier_nonempty
  have hx_nsimpG : ¬ IsSimpleNode gltConsistencyDigraph ι o x.1 := fun ⟨P, hP, hxP⟩ ↦ by
    obtain ⟨Q, hQ, hsub, _⟩ := gltConsistency_lift_isIOPath hio hP
    obtain ⟨z, hzQ, hzx⟩ := hsub x.1 hxP
    exact isAppendageNode_iff.mp hx_app ⟨Q, hQ, Subtype.ext hzx ▸ hzQ⟩
  have hx_cyc := hCover x hx_nsimpG
  let mkC : ∀ w ∈ L_cyc,
      {z : coreVertexSet gltConsistencyDigraph ι o // ¬ IsSuperSimpleNode Gc ιc oc z} :=
    fun w hw ↦ ⟨⟨w, hL_core w hw⟩, hL_nss w hw⟩
  let C_raw := L_cyc.pmap mkC (fun _ hw ↦ hw)
  have hmapC : C_raw.map (fun z ↦ z.1.1) = L_cyc := by
    rw [List.map_pmap]; simp [mkC]
  have hC_ne : C_raw ≠ [] := fun h ↦ hL_ne (by simpa [h] using hmapC.symm)
  have hC_ch : C_raw.IsChain (Gc.induce {z | ¬ IsSuperSimpleNode Gc ιc oc z}).Adj := by
    have hv : (C_raw.map (fun z ↦ z.1.1)).IsChain gltConsistencyDigraph.Adj := by
      rw [hmapC]; exact hL_ch
    rw [List.isChain_map] at hv
    exact hv.imp fun _ _ h ↦ Digraph.induce_adj.mpr (coreSubnetworkSISO_adj.mpr h)
  have hC_close : (Gc.induce {z | ¬ IsSuperSimpleNode Gc ιc oc z}).Adj
      (C_raw.getLast hC_ne) (C_raw.head hC_ne) := by
    rw [Digraph.induce_adj, coreSubnetworkSISO_adj]
    have hl : (C_raw.getLast hC_ne).1.1 = L_cyc.getLast hL_ne := by
      simpa [List.getLast?_eq_some_getLast hC_ne, List.getLast?_eq_some_getLast hL_ne] using
        congrArg List.getLast? hmapC
    have hh : (C_raw.head hC_ne).1.1 = L_cyc.head hL_ne := by
      simpa [List.head?_eq_some_head hC_ne, List.head?_eq_some_head hL_ne] using
        congrArg List.head? hmapC
    rw [hl, hh]; exact hL_close
  have hy_not_K : (mkC glt_cgly hy_mem).1 ∉ K.vertexSet := fun hyK ↦ by
    obtain ⟨Q, hQ, hsub, _⟩ := gltConsistency_lift_isIOPath hio hP0
    obtain ⟨z, hzQ, hz21⟩ := hsub glt_cgly hy_P0
    exact isAppendageNode_iff.mp
      ((Subtype.ext hz21 : z = (mkC glt_cgly hy_mem).1) ▸ K.vertexSet_subset hyK) ⟨Q, hQ, hzQ⟩
  refine ⟨C_raw, ⟨hC_ne, (hmapC.symm ▸ hL_nd).of_map _, hC_ch, hC_close⟩,
    ⟨mkC x.1 hx_cyc, List.mem_pmap.mpr ⟨x.1, hx_cyc, rfl⟩, ?_⟩,
    ⟨mkC glt_cgly hy_mem, List.mem_pmap.mpr ⟨glt_cgly, hy_mem, rfl⟩, hy_not_K⟩⟩
  have hxeq : (mkC x.1 hx_cyc).1 = x := Subtype.ext rfl
  rw [hxeq]; exact ⟨hx_app, hx_car⟩

/-- Consistency witness verification: `gltConsistencyDigraph` simultaneously satisfies ALL visible
category and single-structural-block hypotheses of both `(glt_5mf → glt_bglu)` (Fig. 16) and
`(glt_cglu → glt_bglu)` (Fig. 17) together with Remark L1436–1440 (`coreVertexSet = gltCoreSet`). -/
theorem gltConsistencyDigraph_satisfies_both_inputs :
    coreVertexSet gltConsistencyDigraph glt_5mf glt_bglu = gltCoreSet ∧
      coreVertexSet gltConsistencyDigraph glt_cglu glt_bglu = gltCoreSet ∧
      (∀ v : Fin 34, IsSimpleNode gltConsistencyDigraph glt_5mf glt_bglu v ↔ v ∈ glt13SimpleSet) ∧
      (∀ v : Fin 34, IsSimpleNode gltConsistencyDigraph glt_cglu glt_bglu v ↔ v ∈ glt17SimpleSet) ∧
      (∃ h13 : IsDownstream gltConsistencyDigraph glt_5mf glt_bglu,
        (∀ v : coreVertexSet gltConsistencyDigraph glt_5mf glt_bglu,
          IsSuperSimpleNode (coreSubnetworkSISO gltConsistencyDigraph glt_5mf glt_bglu)
            ⟨glt_5mf, isDownstream_refl _ _, h13⟩ ⟨glt_bglu, h13, isUpstream_refl _ _⟩ v →
          v.1 ∈ glt13SuperSimpleSet) ∧
        (∀ K : AppendageComponent (coreSubnetworkSISO gltConsistencyDigraph glt_5mf glt_bglu)
            ⟨glt_5mf, isDownstream_refl _ _, h13⟩ ⟨glt_bglu, h13, isUpstream_refl _ _⟩,
          ¬ SatisfiesNoCycleCondition (coreSubnetworkSISO gltConsistencyDigraph glt_5mf glt_bglu)
            ⟨glt_5mf, isDownstream_refl _ _, h13⟩ ⟨glt_bglu, h13, isUpstream_refl _ _⟩ K)) ∧
      (∃ h17 : IsDownstream gltConsistencyDigraph glt_cglu glt_bglu,
        (∀ v : coreVertexSet gltConsistencyDigraph glt_cglu glt_bglu,
          IsSuperSimpleNode (coreSubnetworkSISO gltConsistencyDigraph glt_cglu glt_bglu)
            ⟨glt_cglu, isDownstream_refl _ _, h17⟩ ⟨glt_bglu, h17, isUpstream_refl _ _⟩ v →
          v.1 ∈ glt17SuperSimpleSet) ∧
        (∀ K : AppendageComponent (coreSubnetworkSISO gltConsistencyDigraph glt_cglu glt_bglu)
            ⟨glt_cglu, isDownstream_refl _ _, h17⟩ ⟨glt_bglu, h17, isUpstream_refl _ _⟩,
          ¬ SatisfiesNoCycleCondition (coreSubnetworkSISO gltConsistencyDigraph glt_cglu glt_bglu)
            ⟨glt_cglu, isDownstream_refl _ _, h17⟩ ⟨glt_bglu, h17, isUpstream_refl _ _⟩ K)) := by
  have hCh13 : glt13FullPath.IsChain gltConsistencyDigraph.Adj := by decide
  have hCh17 : gltCorePathList.IsChain gltConsistencyDigraph.Adj := by decide
  have h16_13 : IsDownstream gltConsistencyDigraph glt_cglu glt_bglu :=
    isDownstream_of_adj (by decide)
  have h12_13 : IsDownstream gltConsistencyDigraph glt_5mf glt_bglu :=
    (isDownstream_of_adj (by decide)).trans h16_13
  have h13_12 : IsDownstream gltConsistencyDigraph glt_bglu glt_5mf :=
    isDownstream_of_adj (by decide)
  have h21_27 : IsDownstream gltConsistencyDigraph glt_cgly glt_aic :=
    isDownstream_of_adj (by decide)
  have h27_32 : IsDownstream gltConsistencyDigraph glt_aic glt_bgly :=
    isDownstream_of_adj (by decide)
  have h32_21 : IsDownstream gltConsistencyDigraph glt_bgly glt_cgly :=
    isDownstream_of_adj (by decide)
  have hReach13 : ∀ v ∈ glt13FullPath,
      IsDownstream gltConsistencyDigraph glt_5mf v ∧
        IsDownstream gltConsistencyDigraph v glt_bglu := by
    intro v hv
    obtain ⟨L, R, hEq⟩ := List.mem_iff_append.mp hv
    have hPre : (L ++ [v]).IsChain gltConsistencyDigraph.Adj :=
      ((by rw [hEq]; simp [List.append_assoc] : glt13FullPath = (L ++ [v]) ++ R) ▸ hCh13).prefix
        ⟨R, rfl⟩
    have hhd : (L ++ [v]).head? = some glt_5mf := by
      have hEq' : glt13FullPath = (L ++ [v]) ++ R := by rw [hEq]; simp [List.append_assoc]
      have h0 : glt13FullPath.head? = some glt_5mf := by decide
      rw [← h0, hEq']; exact (List.head?_append_of_ne_nil (L ++ [v]) (by simp)).symm
    have h1 : IsDownstream gltConsistencyDigraph glt_5mf v := by
      cases L with
      | nil => exact (Option.some.inj hhd) ▸ isDownstream_refl _ _
      | cons a as =>
        rw [List.cons_append] at hPre hhd
        exact (Option.some.inj hhd) ▸ gltConsistency_chain_head_reach hPre (by simp)
    have hSuf : (v :: R).IsChain gltConsistencyDigraph.Adj :=
      (List.isChain_append.mp (hEq ▸ hCh13)).2.1
    have hlt : (v :: R).getLast? = some glt_bglu := by
      have hl : glt13FullPath.getLast? = some glt_bglu := by decide
      rw [← hl, hEq]; exact (List.getLast?_append_of_ne_nil L (List.cons_ne_nil v R)).symm
    exact ⟨h1, gltConsistency_chain_head_reach hSuf (List.mem_of_getLast? hlt)⟩
  have hCore13 : coreVertexSet gltConsistencyDigraph glt_5mf glt_bglu = gltCoreSet := by
    ext v; refine ⟨fun ⟨hd, _⟩ hnc ↦ ?_, fun hv ↦ ?_⟩
    · have hne : glt_5mf ≠ v := fun h ↦ by subst h; revert hnc; decide
      induction hd with
      | refl => exact hne rfl
      | @tail x y _ hxy _ => exact gltWitness_no_in_nc x y hnc hxy
    · by_cases hvL : v ∈ glt13FullPath
      · exact hReach13 v hvL
      · have hvApp : v = glt_aic ∨ v = glt_bgly := by revert v hv hvL; decide
        have h21 := hReach13 glt_cgly (by decide)
        rcases hvApp with rfl | rfl
        · exact ⟨h21.1.trans h21_27, (h27_32.trans h32_21).trans h21.2⟩
        · exact ⟨h21.1.trans (h21_27.trans h27_32), h32_21.trans h21.2⟩
  have hCore17 : coreVertexSet gltConsistencyDigraph glt_cglu glt_bglu = gltCoreSet := by
    ext v; refine ⟨fun ⟨hd, _⟩ hnc ↦ ?_, fun hv ↦ ?_⟩
    · have hne : glt_cglu ≠ v := fun h ↦ by subst h; revert hnc; decide
      induction hd with
      | refl => exact hne rfl
      | @tail x y _ hxy _ => exact gltWitness_no_in_nc x y hnc hxy
    · rw [← hCore13] at hv; exact ⟨(h16_13.trans h13_12).trans hv.1, hv.2⟩
  have hP13_full : IsIOPath gltConsistencyDigraph glt_5mf glt_bglu glt13FullPath :=
    ⟨⟨⟨by decide, by decide, hCh13⟩, by decide, by decide⟩, by decide⟩
  have hP13_short : IsIOPath gltConsistencyDigraph glt_5mf glt_bglu [glt_5mf, glt_cglu, glt_bglu] :=
    ⟨⟨⟨by decide, by decide, by decide⟩, rfl, rfl⟩, by decide⟩
  have hP17_full : IsIOPath gltConsistencyDigraph glt_cglu glt_bglu gltCorePathList :=
    ⟨⟨⟨by decide, by decide, hCh17⟩, by decide, by decide⟩, by decide⟩
  have hP17_short : IsIOPath gltConsistencyDigraph glt_cglu glt_bglu [glt_cglu, glt_bglu] :=
    ⟨⟨⟨by decide, by decide, by decide⟩, rfl, rfl⟩, by decide⟩
  have hSimp13 : ∀ v : Fin 34, IsSimpleNode gltConsistencyDigraph glt_5mf glt_bglu v ↔
      v ∈ glt13SimpleSet := fun v ↦
    ⟨fun ⟨P, hP, hvP⟩ ↦ ⟨hCore13 ▸ gltConsistency_isIOPath_mem_core hP hvP, fun h ↦ by
      have h2732 := gltConsistency_not_27_32_of_isIOPath hP
      rcases mem_glt13AppendageSet_iff.mp h with rfl | rfl <;> tauto⟩,
     fun hv ↦ ⟨glt13FullPath, hP13_full, by revert v hv; decide⟩⟩
  have hSimp17 : ∀ v : Fin 34, IsSimpleNode gltConsistencyDigraph glt_cglu glt_bglu v ↔
      v ∈ glt17SimpleSet := fun v ↦
    ⟨fun ⟨P, hP, hvP⟩ ↦ by
      by_contra hv_not
      exact gltConsistency_not_mem_corePath_of_mem_P hP
        ((by decide : ∀ v, v ∉ glt17SimpleSet → v ∉ gltCorePathList) v hv_not) hvP,
     fun hv ↦ ⟨gltCorePathList, hP17_full, by revert v hv; decide⟩⟩
  have hSS13 : ∀ v : coreVertexSet gltConsistencyDigraph glt_5mf glt_bglu,
      IsSuperSimpleNode (coreSubnetworkSISO gltConsistencyDigraph glt_5mf glt_bglu)
        ⟨glt_5mf, isDownstream_refl _ _, h12_13⟩
        ⟨glt_bglu, h12_13, isUpstream_refl _ _⟩ v → v.1 ∈ glt13SuperSimpleSet := fun v hv ↦ by
    obtain ⟨Q, hQ, _, hsubP⟩ := gltConsistency_lift_isIOPath h12_13 hP13_short
    rcases (by simpa using hsubP v ((isSuperSimpleNode_iff.mp hv).2 Q hQ) :
        v.1 = glt_5mf ∨ v.1 = glt_cglu ∨ v.1 = glt_bglu) with h | h | h
    · rw [h]; decide
    · exfalso
      let P13_alt := glt13PrefixList ++ [glt_cgly, glt_ccys, glt_glc, glt_bglu]
      have hP13_alt : IsIOPath gltConsistencyDigraph glt_5mf glt_bglu P13_alt :=
        ⟨⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩, by decide⟩
      obtain ⟨Q2, hQ2, _, hsubP2⟩ := gltConsistency_lift_isIOPath h12_13 hP13_alt
      have hvAlt := hsubP2 v ((isSuperSimpleNode_iff.mp hv).2 Q2 hQ2)
      rw [h] at hvAlt; exact absurd hvAlt (by decide)
    · rw [h]; decide
  have hSS17 : ∀ v : coreVertexSet gltConsistencyDigraph glt_cglu glt_bglu,
      IsSuperSimpleNode (coreSubnetworkSISO gltConsistencyDigraph glt_cglu glt_bglu)
        ⟨glt_cglu, isDownstream_refl _ _, h16_13⟩
        ⟨glt_bglu, h16_13, isUpstream_refl _ _⟩ v → v.1 ∈ glt17SuperSimpleSet := fun v hv ↦ by
    obtain ⟨Q, hQ, _, hsubP⟩ := gltConsistency_lift_isIOPath h16_13 hP17_short
    rcases (by simpa using hsubP v ((isSuperSimpleNode_iff.mp hv).2 Q hQ) :
        v.1 = glt_cglu ∨ v.1 = glt_bglu) with h | h <;> (rw [h]; decide)
  have hNoNC13 := gltConsistency_not_noCycle (by decide : glt_5mf ≠ glt_bglu) h12_13
    [glt_cgly, glt_aic, glt_bgly] (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ hCore13 ▸ (by decide : ∀ w ∈ [glt_cgly, glt_aic, glt_bgly], w ∈ gltCoreSet) w hw)
    (fun w hw hss ↦ (by decide : ∀ w ∈ [glt_cgly, glt_aic, glt_bgly], w ∉ glt13SuperSimpleSet)
      w hw (hSS13 ⟨w, hCore13 ▸
        (by decide : ∀ w ∈ [glt_cgly, glt_aic, glt_bgly], w ∈ gltCoreSet) w hw⟩ hss))
    hP13_full (fun x hx ↦ (by decide : ∀ xv, xv ∈ gltCoreSet → xv ∉ glt13SimpleSet →
      xv ∈ [glt_cgly, glt_aic, glt_bgly]) x.1 (hCore13 ▸ x.2) ((hSimp13 x.1).not.mp hx))
    (by decide) (by decide)
  have hNoNC17 := gltConsistency_not_noCycle (by decide : glt_cglu ≠ glt_bglu) h16_13
    glt17CycleList (by decide) (by decide) (by decide) (by decide)
    (fun w hw ↦ hCore17 ▸ (by decide : ∀ w ∈ glt17CycleList, w ∈ gltCoreSet) w hw)
    (fun w hw hss ↦ (by decide : ∀ w ∈ glt17CycleList, w ∉ glt17SuperSimpleSet) w hw
      (hSS17 ⟨w, hCore17 ▸ (by decide : ∀ w ∈ glt17CycleList, w ∈ gltCoreSet) w hw⟩ hss))
    hP17_full (fun x hx ↦ (by decide : ∀ xv, xv ∈ gltCoreSet → xv ∉ glt17SimpleSet →
      xv ∈ glt17CycleList) x.1 (hCore17 ▸ x.2) ((hSimp17 x.1).not.mp hx))
    (by decide) (by decide)
  exact ⟨hCore13, hCore17, hSimp13, hSimp17, ⟨h12_13, hSS13, hNoNC13⟩, ⟨h16_13, hSS17, hNoNC17⟩⟩

end GlutathioneNetwork

/-! ### Part 2: Section 4.6 — Nonlinear 4-Node Zinc Homeostasis ODEs -/

section ZincNonlinearModel

/-- Positive parameter tuple `(a₂, a₃, a₄, a₅, c₁, c₂, c₃, c₄, v₁, v₂)` for the nonlinear
4-node Zinc homeostasis system (`\label{EQ:ZINC}`, Subsection 4.6). -/
@[ext] structure ZincRates where
  /-- Rate constant `a₂` for the `x₂ * x₃` degradation term in `ẋ₂`. -/
  a₂ : ℝ
  /-- Rate constant `a₃` for the `x₁ * (v₁ - x₃)` production term in `ẋ₃`. -/
  a₃ : ℝ
  /-- Rate constant `a₄` for the `x₂^3 * (v₂ - x₄)` production term in `ẋ₄`. -/
  a₄ : ℝ
  /-- Rate constant `a₅` for the `x₂ * x₃` consumption term in `ẋ₃`. -/
  a₅ : ℝ
  /-- Linear decay rate `c₁` of `x₁`. -/
  c₁ : ℝ
  /-- Linear decay rate `c₂` of `x₂`. -/
  c₂ : ℝ
  /-- Linear decay rate `c₃` of `x₃`. -/
  c₃ : ℝ
  /-- Linear decay rate `c₄` of `x₄`. -/
  c₄ : ℝ
  /-- Saturation constant `v₁` in the `ẋ₃` equation. -/
  v₁ : ℝ
  /-- Saturation constant `v₂` in the `ẋ₄` equation. -/
  v₂ : ℝ

/-- Positivity predicate `r.IsPositive` requiring all 10 rate parameters of `ZincRates` to be
strictly positive. -/
@[expose] def ZincRates.IsPositive (r : ZincRates) : Prop :=
  0 < r.a₂ ∧ 0 < r.a₃ ∧ 0 < r.a₄ ∧ 0 < r.a₅ ∧ 0 < r.c₁ ∧ 0 < r.c₂ ∧ 0 < r.c₃ ∧ 0 < r.c₄ ∧
    0 < r.v₁ ∧ 0 < r.v₂

/-- Definitional unfolding of `ZincRates.IsPositive`. -/
lemma ZincRates.isPositive_def (r : ZincRates) :
    r.IsPositive = (0 < r.a₂ ∧ 0 < r.a₃ ∧ 0 < r.a₄ ∧ 0 < r.a₅ ∧ 0 < r.c₁ ∧ 0 < r.c₂ ∧
      0 < r.c₃ ∧ 0 < r.c₄ ∧ 0 < r.v₁ ∧ 0 < r.v₂) := rfl

/-- Characterization of `ZincRates.IsPositive`. -/
@[simp, grind =] theorem ZincRates.isPositive_iff {r : ZincRates} :
    r.IsPositive ↔ 0 < r.a₂ ∧ 0 < r.a₃ ∧ 0 < r.a₄ ∧ 0 < r.a₅ ∧ 0 < r.c₁ ∧ 0 < r.c₂ ∧
      0 < r.c₃ ∧ 0 < r.c₄ ∧ 0 < r.v₁ ∧ 0 < r.v₂ := .rfl

/-- Nonlinear 4-node Zinc uptake ODE vector field `\label{EQ:ZINC}` (`0 = x₁ = [Zn²⁺]`,
`1 = x₂ = [mRNA]`, `2 = x₃ = [ZIP]`, `3 = x₄ = [Dimer]`, with input parameter `I = p.2`):
- `ẋ₁ = I * x₄ - c₁ * x₁`
- `ẋ₂ = 1 - a₂ * x₂ * x₃ - c₂ * x₂`
- `ẋ₃ = a₃ * x₁ * (v₁ - x₃) - a₅ * x₂ * x₃ - c₃ * x₃`
- `ẋ₄ = a₄ * x₂^3 * (v₂ - x₄) - c₄ * x₄`. -/
@[expose] noncomputable def zincField (r : ZincRates) :
    EuclideanSpace ℝ (Fin 4) × ℝ → EuclideanSpace ℝ (Fin 4) :=
  fun p ↦ WithLp.toLp 2 ![
    p.2 * p.1 3 - r.c₁ * p.1 0,
    1 - r.a₂ * p.1 1 * p.1 2 - r.c₂ * p.1 1,
    r.a₃ * p.1 0 * (r.v₁ - p.1 2) - r.a₅ * p.1 1 * p.1 2 - r.c₃ * p.1 2,
    r.a₄ * p.1 1 ^ 3 * (r.v₂ - p.1 3) - r.c₄ * p.1 3]

/-- Definitional unfolding of `zincField`. -/
lemma zincField_def (r : ZincRates) :
    zincField r = fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ WithLp.toLp 2 ![
      p.2 * p.1 3 - r.c₁ * p.1 0,
      1 - r.a₂ * p.1 1 * p.1 2 - r.c₂ * p.1 1,
      r.a₃ * p.1 0 * (r.v₁ - p.1 2) - r.a₅ * p.1 1 * p.1 2 - r.c₃ * p.1 2,
      r.a₄ * p.1 1 ^ 3 * (r.v₂ - p.1 3) - r.c₄ * p.1 3] := rfl

/-- Coordinate evaluation of `zincField`. -/
@[simp, grind =] theorem zincField_apply (r : ZincRates)
    (p : EuclideanSpace ℝ (Fin 4) × ℝ) (i : Fin 4) :
    zincField r p i =
      (![p.2 * p.1 3 - r.c₁ * p.1 0,
        1 - r.a₂ * p.1 1 * p.1 2 - r.c₂ * p.1 1,
        r.a₃ * p.1 0 * (r.v₁ - p.1 2) - r.a₅ * p.1 1 * p.1 2 - r.c₃ * p.1 2,
        r.a₄ * p.1 1 ^ 3 * (r.v₂ - p.1 3) - r.c₄ * p.1 3] : Fin 4 → ℝ) i := rfl

/-- Exact Jacobian matrix `J(X₀, I₀)` of `zincField r` at `(X₀, I₀)`. -/
@[expose] def zincJacobianMatrix (r : ZincRates) (X₀ : EuclideanSpace ℝ (Fin 4)) (I₀ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![-r.c₁, 0, 0, I₀;
     0, -r.a₂ * X₀ 2 - r.c₂, -r.a₂ * X₀ 1, 0;
     r.a₃ * (r.v₁ - X₀ 2), -r.a₅ * X₀ 2, -r.a₃ * X₀ 0 - r.a₅ * X₀ 1 - r.c₃, 0;
     0, 3 * r.a₄ * X₀ 1 ^ 2 * (r.v₂ - X₀ 3), 0, -r.a₄ * X₀ 1 ^ 3 - r.c₄]

/-- Definitional unfolding of `zincJacobianMatrix`. -/
lemma zincJacobianMatrix_def (r : ZincRates) (X₀ : EuclideanSpace ℝ (Fin 4)) (I₀ : ℝ) :
    zincJacobianMatrix r X₀ I₀ =
      !![-r.c₁, 0, 0, I₀;
         0, -r.a₂ * X₀ 2 - r.c₂, -r.a₂ * X₀ 1, 0;
         r.a₃ * (r.v₁ - X₀ 2), -r.a₅ * X₀ 2, -r.a₃ * X₀ 0 - r.a₅ * X₀ 1 - r.c₃, 0;
         0, 3 * r.a₄ * X₀ 1 ^ 2 * (r.v₂ - X₀ 3), 0, -r.a₄ * X₀ 1 ^ 3 - r.c₄] := rfl

/-- The `2 × 2` regulatory block `A₁` on `{x₂, x₃}` (`{1, 2}`) of `zincJacobianMatrix r X₀ I₀`. -/
@[expose] def zincBlock12 (r : ZincRates) (X₀ : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![-r.a₂ * X₀ 2 - r.c₂, -r.a₂ * X₀ 1;
     -r.a₅ * X₀ 2, -r.a₃ * X₀ 0 - r.a₅ * X₀ 1 - r.c₃]

/-- Definitional unfolding of `zincBlock12`. -/
lemma zincBlock12_def (r : ZincRates) (X₀ : EuclideanSpace ℝ (Fin 4)) :
    zincBlock12 r X₀ =
      !![-r.a₂ * X₀ 2 - r.c₂, -r.a₂ * X₀ 1;
         -r.a₅ * X₀ 2, -r.a₃ * X₀ 0 - r.a₅ * X₀ 1 - r.c₃] := rfl

/-- Exact continuous linear Fréchet derivative of `zincField r` at `(X₀, I₀)`. -/
@[expose] noncomputable def zincFDerivCLM (r : ZincRates) (X₀ : EuclideanSpace ℝ (Fin 4))
    (I₀ : ℝ) : EuclideanSpace ℝ (Fin 4) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ({ toFun := fun p ↦ WithLp.toLp 2 ![
        I₀ * p.1 3 - r.c₁ * p.1 0 + X₀ 3 * p.2,
        (-r.a₂ * X₀ 2 - r.c₂) * p.1 1 + (-r.a₂ * X₀ 1) * p.1 2,
        r.a₃ * (r.v₁ - X₀ 2) * p.1 0 + (-r.a₅ * X₀ 2) * p.1 1 +
          (-r.a₃ * X₀ 0 - r.a₅ * X₀ 1 - r.c₃) * p.1 2,
        (3 * r.a₄ * X₀ 1 ^ 2 * (r.v₂ - X₀ 3)) * p.1 1 +
          (-r.a₄ * X₀ 1 ^ 3 - r.c₄) * p.1 3]
     map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
     map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp <;> ring } :
    (EuclideanSpace ℝ (Fin 4) × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).toContinuousLinearMap

/-- Exact `HasStrictFDerivAt`, `spatialJacobian`, and `inputSensitivity` of `zincField r` at
any `(X₀, I₀)`. -/
theorem hasStrictFDerivAt_zincField (r : ZincRates) (X₀ : EuclideanSpace ℝ (Fin 4)) (I₀ : ℝ) :
    HasStrictFDerivAt (zincField r) (zincFDerivCLM r X₀ I₀) (X₀, I₀) ∧
      spatialJacobian (zincField r) X₀ I₀ = zincJacobianMatrix r X₀ I₀ ∧
      inputSensitivity (zincField r) X₀ I₀ = ![X₀ 3, 0, 0, 0] := by
  let proj4 : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    fun i ↦ PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) i
  let xCoord : Fin 4 → EuclideanSpace ℝ (Fin 4) × ℝ →L[ℝ] ℝ :=
    fun i ↦ (proj4 i).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) ℝ)
  let iCoord := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) ℝ
  have hx : ∀ i : Fin 4, HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ p.1 i)
      (xCoord i) (X₀, I₀) := fun i ↦ (xCoord i).hasStrictFDerivAt
  have hI : HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ p.2) iCoord (X₀, I₀) :=
    iCoord.hasStrictFDerivAt
  have h0 : HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ zincField r p 0)
      (proj4 0 ∘L zincFDerivCLM r X₀ I₀) (X₀, I₀) := by
    refine ((hI.mul (hx 3)).sub
      ((hasStrictFDerivAt_const r.c₁ (X₀, I₀)).mul (hx 0))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dx, dI⟩ ↦ ?_
    simp [zincFDerivCLM, proj4, xCoord, iCoord]; ring
  have h1 : HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ zincField r p 1)
      (proj4 1 ∘L zincFDerivCLM r X₀ I₀) (X₀, I₀) := by
    refine (((hasStrictFDerivAt_const (1 : ℝ) (X₀, I₀)).sub
        (((hasStrictFDerivAt_const r.a₂ (X₀, I₀)).mul (hx 1)).mul (hx 2))).sub
      ((hasStrictFDerivAt_const r.c₂ (X₀, I₀)).mul (hx 1))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dx, dI⟩ ↦ ?_; simp [zincFDerivCLM, proj4, xCoord]; ring
  have h2 : HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ zincField r p 2)
      (proj4 2 ∘L zincFDerivCLM r X₀ I₀) (X₀, I₀) := by
    refine ((((hasStrictFDerivAt_const r.a₃ (X₀, I₀)).mul (hx 0)).mul
        ((hasStrictFDerivAt_const r.v₁ (X₀, I₀)).sub (hx 2))).sub
        (((hasStrictFDerivAt_const r.a₅ (X₀, I₀)).mul (hx 1)).mul (hx 2)) |>.sub
      ((hasStrictFDerivAt_const r.c₃ (X₀, I₀)).mul (hx 2))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dx, dI⟩ ↦ ?_; simp [zincFDerivCLM, proj4, xCoord]; ring
  have h3 : HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ zincField r p 3)
      (proj4 3 ∘L zincFDerivCLM r X₀ I₀) (X₀, I₀) := by
    have hpow : HasStrictFDerivAt (fun p : EuclideanSpace ℝ (Fin 4) × ℝ ↦ p.1 1 ^ 3)
        (((3 : ℕ) * X₀ 1 ^ 2) • xCoord 1) (X₀, I₀) := by
      simpa [Nat.cast_ofNat] using (hx 1).pow 3
    refine ((((hasStrictFDerivAt_const r.a₄ (X₀, I₀)).mul hpow).mul
        ((hasStrictFDerivAt_const r.v₂ (X₀, I₀)).sub (hx 3))).sub
      ((hasStrictFDerivAt_const r.c₄ (X₀, I₀)).mul (hx 3))).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dx, dI⟩ ↦ ?_; simp [zincFDerivCLM, proj4, xCoord]; ring
  have hStrict : HasStrictFDerivAt (zincField r) (zincFDerivCLM r X₀ I₀) (X₀, I₀) := by
    let eLp := WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)
    let cLp : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      eLp.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hPi : HasStrictFDerivAt (fun p ↦ fun i : Fin 4 ↦ zincField r p i)
        (ContinuousLinearMap.pi fun i ↦ proj4 i ∘L zincFDerivCLM r X₀ I₀) (X₀, I₀) :=
      hasStrictFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
    refine (cLp.hasStrictFDerivAt.comp (X₀, I₀) hPi).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dx, dI⟩ ↦ ?_; ext i; simp [cLp, eLp, proj4]
  have hJ : spatialJacobian (zincField r) X₀ I₀ = zincJacobianMatrix r X₀ I₀ := by
    ext i j
    have hinl : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ (x, I₀))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))).prod
          (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) X₀ :=
      (hasStrictFDerivAt_id X₀).prodMk (hasStrictFDerivAt_const I₀ X₀)
    have hc := (proj4 i).hasStrictFDerivAt.comp (f := fun x ↦ zincField r (x, I₀)) X₀
      (hStrict.comp (f := fun x : EuclideanSpace ℝ (Fin 4) ↦ (x, I₀)) X₀ hinl)
    rw [spatialJacobian_apply]
    change (fderiv ℝ (fun x ↦ proj4 i (zincField r (x, I₀))) X₀)
        (EuclideanSpace.basisFun (Fin 4) ℝ j) = zincJacobianMatrix r X₀ I₀ i j
    rw [hc.hasFDerivAt.fderiv]
    fin_cases i <;> fin_cases j <;> simp [zincFDerivCLM, zincJacobianMatrix, proj4]
  have hSens : inputSensitivity (zincField r) X₀ I₀ = ![X₀ 3, 0, 0, 0] := by
    ext i
    have hinr : HasStrictFDerivAt (fun I : ℝ ↦ (X₀, I))
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)).prod (ContinuousLinearMap.id ℝ ℝ)) I₀ :=
      (hasStrictFDerivAt_const X₀ I₀).prodMk (hasStrictFDerivAt_id I₀)
    have hc := (proj4 i).hasStrictFDerivAt.comp (f := fun I : ℝ ↦ zincField r (X₀, I)) I₀
      (hStrict.comp (f := fun I : ℝ ↦ (X₀, I)) I₀ hinr)
    rw [inputSensitivity_apply]
    change deriv (fun I ↦ proj4 i (zincField r (X₀, I))) I₀ = (![X₀ 3, 0, 0, 0] : Fin 4 → ℝ) i
    rw [hc.hasFDerivAt.hasDerivAt.deriv]; fin_cases i <;> simp [zincFDerivCLM, proj4]
  exact ⟨hStrict, hJ, hSens⟩

/-- **SISO Admissibility and Regulatory SCC Factorization of the Nonlinear Zinc System**:
At any equilibrium `zincField r (X₀, I₀) = 0`:
1. `IsAdmissibleSISO zincCoreDigraph 0 (zincField r) X₀ I₀` holds;
2. `(sisoHomeostasisMatrix (spatialJacobian (zincField r) X₀ I₀) 0 0).det` factors into
   `(zincBlock12 r X₀).det * (-r.a₄ * X₀ 1 ^ 3 - r.c₄)`; and
3. Whenever `r.IsPositive` and `0 ≤ X₀ 0, X₀ 1, X₀ 2`, both `(zincBlock12 r X₀).det` and
   `-(-r.a₄ * X₀ 1 ^ 3 - r.c₄)` are strictly positive (`> 0`). -/
theorem zincField_admissible_and_scc_factorization (r : ZincRates)
    (X₀ : EuclideanSpace ℝ (Fin 4)) (I₀ : ℝ) (hEq : zincField r (X₀, I₀) = 0) :
    IsAdmissibleSISO zincCoreDigraph 0 (zincField r) X₀ I₀ ∧
      (sisoHomeostasisMatrix (spatialJacobian (zincField r) X₀ I₀) 0 0).det =
        (zincBlock12 r X₀).det * (-r.a₄ * X₀ 1 ^ 3 - r.c₄) ∧
      (r.IsPositive → 0 ≤ X₀ 0 → 0 ≤ X₀ 1 → 0 ≤ X₀ 2 →
        0 < (zincBlock12 r X₀).det ∧ 0 < -(-r.a₄ * X₀ 1 ^ 3 - r.c₄)) := by
  obtain ⟨hStrict, hJ, hSens⟩ := hasStrictFDerivAt_zincField r X₀ I₀
  have hAdm : IsAdmissibleSISO zincCoreDigraph 0 (zincField r) X₀ I₀ := by
    rw [isAdmissibleSISO_iff]
    refine ⟨hEq, ⟨zincFDerivCLM r X₀ I₀, hStrict⟩, fun i j hij hnadj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hJ]; fin_cases i <;> fin_cases j <;> simp_all [zincJacobianMatrix]
    · rw [hSens]; fin_cases j <;> first | exact False.elim (hj rfl) | simp
  have hDetH : (sisoHomeostasisMatrix (spatialJacobian (zincField r) X₀ I₀) 0 0).det =
      (zincBlock12 r X₀).det * (-r.a₄ * X₀ 1 ^ 3 - r.c₄) := by
    let e3 : Fin 3 ≃ {v : Fin 4 // v ≠ 0} :=
      { toFun := fun k ↦ ⟨⟨k.1 + 1, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this⟩
        invFun := fun v ↦ ⟨v.1.1 - 1, by
          have h := v.2; have h1 : v.1.1 ≠ 0 := fun hz ↦ h (Fin.ext hz); omega⟩
        left_inv := fun k ↦ Fin.ext (by simp)
        right_inv := fun v ↦ Subtype.ext (Fin.ext (by
          have h := v.2; have h1 : v.1.1 ≠ 0 := fun hz ↦ h (Fin.ext hz); simp; omega)) }
    have hEqSub : ((spatialJacobian (zincField r) X₀ I₀).submatrix
        (Subtype.val : {v : Fin 4 // v ≠ 0} → Fin 4) Subtype.val).det =
        (((spatialJacobian (zincField r) X₀ I₀).submatrix
          (Subtype.val : {v : Fin 4 // v ≠ 0} → Fin 4) Subtype.val).submatrix e3 e3).det :=
      (Matrix.det_submatrix_equiv_self e3 _).symm
    have hSub : ((spatialJacobian (zincField r) X₀ I₀).submatrix
        (Subtype.val : {v : Fin 4 // v ≠ 0} → Fin 4) Subtype.val).submatrix e3 e3 =
        !![-r.a₂ * X₀ 2 - r.c₂, -r.a₂ * X₀ 1, 0;
           -r.a₅ * X₀ 2, -r.a₃ * X₀ 0 - r.a₅ * X₀ 1 - r.c₃, 0;
           3 * r.a₄ * X₀ 1 ^ 2 * (r.v₂ - X₀ 3), 0, -r.a₄ * X₀ 1 ^ 3 - r.c₄] := by
      ext a b; rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hJ]
      fin_cases a <;> fin_cases b <;> simp [e3, zincJacobianMatrix]
    have hDet3 : ∀ a b c d e f : ℝ,
        (!![a, b, (0 : ℝ); c, d, 0; e, 0, f] : Matrix (Fin 3) (Fin 3) ℝ).det =
          (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).det * f := fun a b c d e f ↦ by
      rw [Matrix.det_fin_three, Matrix.det_fin_two]
      simp; ring
    rw [sisoHomeostasisMatrix_self_eq_regulatoryJacobian, hEqSub, hSub, hDet3, zincBlock12_def]
  refine ⟨hAdm, hDetH, fun hPos hx0 hx1 hx2 ↦ ?_⟩
  obtain ⟨ha2, ha3, ha4, ha5, _, hc2, hc3, hc4, _, _⟩ := hPos
  have ht1 : 0 ≤ r.a₂ * r.a₃ * X₀ 0 * X₀ 2 := by positivity
  have ht2 : 0 ≤ r.a₂ * r.c₃ * X₀ 2 := by positivity
  have ht3 : 0 ≤ r.c₂ * r.a₃ * X₀ 0 := by positivity
  have ht4 : 0 ≤ r.c₂ * r.a₅ * X₀ 1 := by positivity
  have ht5 : 0 < r.c₂ * r.c₃ := mul_pos hc2 hc3
  have ht6 : 0 ≤ r.a₄ * X₀ 1 ^ 3 := by positivity
  have hDetPos : 0 < (zincBlock12 r X₀).det := by
    rw [zincBlock12_def, Matrix.det_fin_two]
    change 0 < (-r.a₂ * X₀ 2 - r.c₂) * (-r.a₃ * X₀ 0 - r.a₅ * X₀ 1 - r.c₃) -
      (-r.a₂ * X₀ 1) * (-r.a₅ * X₀ 2)
    nlinarith
  exact ⟨hDetPos, by linarith⟩

/-- Concrete positive rate parameters for `\label{EQ:ZINC}`:
`a₂ = a₃ = a₄ = a₅ = c₁ = c₄ = 1`, `c₂ = 1/2`, `c₃ = 2`, `v₁ = v₂ = 2`. -/
@[expose] noncomputable def zincSampleRates : ZincRates :=
  { a₂ := 1, a₃ := 1, a₄ := 1, a₅ := 1, c₁ := 1, c₂ := 1 / 2, c₃ := 2, c₄ := 1, v₁ := 2, v₂ := 2 }

/-- Concrete equilibrium `X₀ = (1, 1, 1/2, 1)` at `I₀ = 1` for `zincSampleRates`. -/
@[expose] noncomputable def zincSampleEquilibrium : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, 1, 1 / 2, 1]

/-- Positivity of `zincSampleRates`. -/
lemma zincSampleRates_isPositive : zincSampleRates.IsPositive := by
  simp [ZincRates.isPositive_iff, zincSampleRates]

/-- Equilibrium verification for `(zincSampleEquilibrium, 1)`. -/
lemma zincSampleEquilibrium_eq_zero :
    zincField zincSampleRates (zincSampleEquilibrium, 1) = 0 := by
  ext i; fin_cases i <;> simp [zincField_apply, zincSampleRates, zincSampleEquilibrium] <;> norm_num

/-- **Joint intended-domain witness on `\label{EQ:ZINC}`**: at `(zincSampleEquilibrium, 1)` with
positive rates `zincSampleRates`: `IsAdmissibleSISO`, `IsLinearlyStableMatrix` (via positive
diagonal scaling `(17/10, 1, 9/10, 8/5)`), `inputSensitivity ... 0 = 1 ≠ 0`, `det(A₁) = 7/2`, and
`det H = (7/2) * (-2) = -7 ≠ 0`. -/
theorem zincSample_admissible_stable_and_scc :
    zincSampleRates.IsPositive ∧
      IsAdmissibleSISO zincCoreDigraph 0 (zincField zincSampleRates) zincSampleEquilibrium 1 ∧
      IsLinearlyStableMatrix
        (spatialJacobian (zincField zincSampleRates) zincSampleEquilibrium 1) ∧
      inputSensitivity (zincField zincSampleRates) zincSampleEquilibrium 1 0 = 1 ∧
      (zincBlock12 zincSampleRates zincSampleEquilibrium).det = 7 / 2 ∧
      (sisoHomeostasisMatrix
        (spatialJacobian (zincField zincSampleRates) zincSampleEquilibrium 1) 0 0).det = -7 := by
  obtain ⟨_, hJ, hSens⟩ := hasStrictFDerivAt_zincField zincSampleRates zincSampleEquilibrium 1
  obtain ⟨hAdm, hDetH, _⟩ := zincField_admissible_and_scc_factorization zincSampleRates
    zincSampleEquilibrium 1 zincSampleEquilibrium_eq_zero
  have hStab : IsLinearlyStableMatrix
      (spatialJacobian (zincField zincSampleRates) zincSampleEquilibrium 1) := by
    rw [isLinearlyStableMatrix_iff]; intro μ hμ
    rw [Module.End.hasEigenvalue_iff] at hμ
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hrow : ∀ i : Fin 4,
        ∑ j : Fin 4, ((spatialJacobian (zincField zincSampleRates) zincSampleEquilibrium 1 i j :
          ℝ) : ℂ) * v j = μ * v i := fun i ↦ by
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using congrFun hv_mem i
    have hr0 : (μ + 1) * v 0 = v 3 := by
      have hr := hrow 0; rw [Fin.sum_univ_four, hJ] at hr
      simp [zincJacobianMatrix, zincSampleRates] at hr; linear_combination -hr
    have hr1 : (μ + 1) * v 1 = -v 2 := by
      have hr := hrow 1; rw [Fin.sum_univ_four, hJ] at hr
      simp [zincJacobianMatrix, zincSampleRates, zincSampleEquilibrium] at hr
      norm_num at hr; linear_combination -hr
    have hr2 : (μ + 4) * v 2 = (3 / 2 : ℂ) * v 0 - (1 / 2 : ℂ) * v 1 := by
      have hr := hrow 2; rw [Fin.sum_univ_four, hJ] at hr
      simp [zincJacobianMatrix, zincSampleRates, zincSampleEquilibrium] at hr
      norm_num at hr; linear_combination -hr
    have hr3 : (μ + 2) * v 3 = 3 * v 1 := by
      have hr := hrow 3; rw [Fin.sum_univ_four, hJ] at hr
      simp [zincJacobianMatrix, zincSampleRates, zincSampleEquilibrium] at hr
      norm_num at hr; linear_combination -hr
    let w0 := ‖v 0‖ / (17 / 10); let w1 := ‖v 1‖
    let w2 := ‖v 2‖ / (9 / 10); let w3 := ‖v 3‖ / (8 / 5)
    have hne0 : 0 < max (max w0 w1) (max w2 w3) := by
      by_contra hle; push Not at hle
      refine hv0 (funext fun i ↦ norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
      fin_cases i
      · change ‖v 0‖ ≤ 0
        have : w0 ≤ 0 := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hle)
        dsimp [w0] at this; linarith
      · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hle)
      · change ‖v 2‖ ≤ 0
        have : w2 ≤ 0 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hle)
        dsimp [w2] at this; linarith
      · change ‖v 3‖ ≤ 0
        have : w3 ≤ 0 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hle)
        dsimp [w3] at this; linarith
    have hre_le : ∀ c : ℝ, μ.re ≤ ‖μ + (c : ℂ)‖ - c := fun c ↦ by
      have h1 : μ.re + c = (μ + (c : ℂ)).re := by simp
      have h2 : (μ + (c : ℂ)).re ≤ ‖μ + (c : ℂ)‖ := Complex.re_le_norm _
      linarith
    rcases le_or_gt (max w0 w1) (max w2 w3) with h01_23 | h23_01
    · rcases le_or_gt w2 w3 with h23 | h32
      · have hw3_pos : 0 < ‖v 3‖ := by
          have : 0 < w3 := by rw [max_eq_right h01_23, max_eq_right h23] at hne0; exact hne0
          dsimp [w3] at this; linarith
        have hw1_le : ‖v 1‖ ≤ (5 / 8 : ℝ) * ‖v 3‖ := by
          have : w1 ≤ w3 := le_trans (le_max_right _ _) (h01_23.trans (by rw [max_eq_right h23]))
          dsimp [w1, w3] at this; linarith
        have hnorm : ‖μ + 2‖ * ‖v 3‖ = 3 * ‖v 1‖ := by
          calc ‖μ + 2‖ * ‖v 3‖ = ‖(μ + 2) * v 3‖ := (norm_mul _ _).symm
            _ = ‖(3 : ℂ) * v 1‖ := by rw [hr3]
            _ = 3 * ‖v 1‖ := by rw [norm_mul]; norm_num
        have hμ2 : ‖μ + 2‖ ≤ 15 / 8 := by nlinarith
        have hre := hre_le 2; norm_num at hre; linarith
      · have hw2_pos : 0 < ‖v 2‖ := by
          have : 0 < w2 := by rw [max_eq_right h01_23, max_eq_left h32.le] at hne0; exact hne0
          dsimp [w2] at this; linarith
        have hw0_le : ‖v 0‖ ≤ (17 / 9 : ℝ) * ‖v 2‖ := by
          have : w0 ≤ w2 := le_trans (le_max_left _ _) (h01_23.trans (by rw [max_eq_left h32.le]))
          dsimp [w0, w2] at this; linarith
        have hw1_le : ‖v 1‖ ≤ (10 / 9 : ℝ) * ‖v 2‖ := by
          have : w1 ≤ w2 := le_trans (le_max_right _ _) (h01_23.trans (by rw [max_eq_left h32.le]))
          dsimp [w1, w2] at this; linarith
        have hnorm : ‖μ + 4‖ * ‖v 2‖ ≤ (3 / 2 : ℝ) * ‖v 0‖ + (1 / 2 : ℝ) * ‖v 1‖ := by
          calc ‖μ + 4‖ * ‖v 2‖ = ‖(μ + 4) * v 2‖ := (norm_mul _ _).symm
            _ = ‖(3 / 2 : ℂ) * v 0 - (1 / 2 : ℂ) * v 1‖ := by rw [hr2]
            _ ≤ ‖(3 / 2 : ℂ) * v 0‖ + ‖(1 / 2 : ℂ) * v 1‖ := norm_sub_le _ _
            _ = (3 / 2 : ℝ) * ‖v 0‖ + (1 / 2 : ℝ) * ‖v 1‖ := by rw [norm_mul, norm_mul]; norm_num
        have hμ4 : ‖μ + 4‖ ≤ 61 / 18 := by nlinarith
        have hre := hre_le 4; norm_num at hre; linarith
    · rcases le_or_gt w0 w1 with h01 | h10
      · have hw1_pos : 0 < ‖v 1‖ := by
          rw [max_eq_left h23_01.le, max_eq_right h01] at hne0; exact hne0
        have hw2_le : ‖v 2‖ ≤ (9 / 10 : ℝ) * ‖v 1‖ := by
          have : w2 ≤ w1 := le_trans (le_max_left _ _)
            (h23_01.le.trans (by rw [max_eq_right h01]))
          dsimp [w1, w2] at this; linarith
        have hnorm : ‖μ + 1‖ * ‖v 1‖ = ‖v 2‖ := by
          calc ‖μ + 1‖ * ‖v 1‖ = ‖(μ + 1) * v 1‖ := (norm_mul _ _).symm
            _ = ‖-v 2‖ := by rw [hr1]
            _ = ‖v 2‖ := norm_neg _
        have hμ1 : ‖μ + 1‖ ≤ 9 / 10 := by nlinarith
        have hre := hre_le 1; norm_num at hre; linarith
      · have hw0_pos : 0 < ‖v 0‖ := by
          have : 0 < w0 := by rw [max_eq_left h23_01.le, max_eq_left h10.le] at hne0; exact hne0
          dsimp [w0] at this; linarith
        have hw3_le : ‖v 3‖ ≤ (16 / 17 : ℝ) * ‖v 0‖ := by
          have : w3 ≤ w0 := le_trans (le_max_right _ _)
            (h23_01.le.trans (by rw [max_eq_left h10.le]))
          dsimp [w0, w3] at this; linarith
        have hnorm : ‖μ + 1‖ * ‖v 0‖ = ‖v 3‖ := by
          calc ‖μ + 1‖ * ‖v 0‖ = ‖(μ + 1) * v 0‖ := (norm_mul _ _).symm
            _ = ‖v 3‖ := by rw [hr0]
        have hμ1 : ‖μ + 1‖ ≤ 16 / 17 := by nlinarith
        have hre := hre_le 1; norm_num at hre; linarith
  have hSens0 : inputSensitivity (zincField zincSampleRates) zincSampleEquilibrium 1 0 = 1 := by
    rw [hSens]; simp [zincSampleEquilibrium]
  have hDet12 : (zincBlock12 zincSampleRates zincSampleEquilibrium).det = 7 / 2 := by
    rw [zincBlock12_def, Matrix.det_fin_two]
    change (-zincSampleRates.a₂ * zincSampleEquilibrium 2 - zincSampleRates.c₂) *
        (-zincSampleRates.a₃ * zincSampleEquilibrium 0 -
          zincSampleRates.a₅ * zincSampleEquilibrium 1 - zincSampleRates.c₃) -
      (-zincSampleRates.a₂ * zincSampleEquilibrium 1) *
        (-zincSampleRates.a₅ * zincSampleEquilibrium 2) = 7 / 2
    simp only [zincSampleRates, zincSampleEquilibrium, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue]
    norm_num
  have hDetH' : (sisoHomeostasisMatrix
      (spatialJacobian (zincField zincSampleRates) zincSampleEquilibrium 1) 0 0).det = -7 := by
    rw [hDetH, hDet12]; simp [zincSampleRates, zincSampleEquilibrium]; norm_num
  exact ⟨zincSampleRates_isPositive, hAdm, hStab, hSens0, hDet12, hDetH'⟩

end ZincNonlinearModel

end Papers.arxiv_2603_08882
