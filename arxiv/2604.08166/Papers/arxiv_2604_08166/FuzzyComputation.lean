module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Perera-Lago, Alvaro Torras-Casas,
   Rocio Gonzalez-Diaz, "L-fuzzy simplicial homology", arXiv:2604.08166 (v1),
   https://arxiv.org/abs/2604.08166v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Order.PiLex
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2604_08166.FuzzyHomology
public import Papers.arxiv_2604_08166.HomologyBlocks

/-!
# Computation of $L$-Fuzzy Simplicial Homology via Constraint Systems

This module formalizes the linear-algebraic computation of $L$-fuzzy simplicial homology in
Section 7 (lines 1150–1474) of Javier Perera-Lago, Alvaro Torras-Casas, and Rocio Gonzalez-Diaz,
*L-fuzzy simplicial homology* (`arXiv:2604.08166v1`), under standard Lean axioms:

1. **Canonical lexicographic simplex basis and matrix chain-complex bridge** (`LexSimplex`,
   `simplexVertexTuple`, `simplexCard`, `simplexLexEnum`, `simplexEnum`,
   `simplicialMatrixChainComplex`, `chainCoordEquiv`, `homologyCoordEquiv`,
   `exists_simplicialChainReduction`, `simplicialHomologyEquiv`): lexicographic linear ordering on
   positively oriented $d$-simplices comparing sorted vertex tuples, canonical enumeration
   $E^\Delta_d$, matrix representation of $\mathcal{C}(\Delta)$, coordinate equivalences on chains,
   cycles, boundaries, and homology, and induced $(U \mid T \mid R \mid F)$ Smith reduction over any
   principal ideal domain.
2. **Row-restricted matrices, constraint systems, and homology well-definedness** (`rowSubmatrix`,
   `vecRestrict`, `constraintBlockMatrix`, `constraintSubmatrix`, `IsConstraintSolution`,
   `ConstraintSolvable`, `thresholdIndexSet`, `perturbedCycle`): linear Diophantine constraint
   systems $S(c, I)$, independence of solvability from the chosen cycle representative in $[h]$, and
   equivalence between solutions of $S(h, I(\ell))$ and boundary-perturbed cycles $z \in [h]$ with
   $\kappa_d(z) \ge \ell$.
3. **Solvable homology submodules $H_d(\ell)$, the functor $\mathrm{solv}(\eta_d)$, totally ordered
   simplifications, and kernel projection** (`solvableSubmodule`, `solvFunctor`,
   `solvToCutNatTrans`, `GMatrix`, `GSubmatrix`, `cycleCoordProj`): structural, lattice, value, and
   level-cut reconstruction theorems for $H_d(\ell)$, reduction-data invariance, simplification to a
   single threshold $t = \min\{s \in L(\kappa_d) \mid s \ge \ell\}$ over complete linear orders, and
   computation of $H_d(\ell)$ by projecting $\ker G_{d, I(\ell)}$ to $H_d$.

## Main declarations

- `Papers.arxiv_2604_08166.LexSimplex`, `Papers.arxiv_2604_08166.simplexVertexTuple`,
  `Papers.arxiv_2604_08166.simplexCard`, `Papers.arxiv_2604_08166.simplexLexEnum`,
  `Papers.arxiv_2604_08166.simplexEnum`, `Papers.arxiv_2604_08166.simplicialMatrixChainComplex`,
  `Papers.arxiv_2604_08166.chainCoordEquiv`, `Papers.arxiv_2604_08166.homologyCoordEquiv`,
  `Papers.arxiv_2604_08166.exists_simplicialChainReduction`,
  `Papers.arxiv_2604_08166.simplicialHomologyEquiv`.
- `Papers.arxiv_2604_08166.rowSubmatrix`, `Papers.arxiv_2604_08166.vecRestrict`,
  `Papers.arxiv_2604_08166.constraintBlockMatrix`,
  `Papers.arxiv_2604_08166.constraintSubmatrix`,
  `Papers.arxiv_2604_08166.IsConstraintSolution`, `Papers.arxiv_2604_08166.ConstraintSolvable`,
  `Papers.arxiv_2604_08166.constraintSolvable_iff_of_homologyMk_eq`,
  `Papers.arxiv_2604_08166.thresholdIndexSet`, `Papers.arxiv_2604_08166.perturbedCycle`,
  `Papers.arxiv_2604_08166.isConstraintSolution_thresholdIndexSet_iff`,
  `Papers.arxiv_2604_08166.constraintSolvable_thresholdIndexSet_iff`.
- `Papers.arxiv_2604_08166.solvableSubmodule`, `Papers.arxiv_2604_08166.solvableSubmodule_eq`,
  `Papers.arxiv_2604_08166.solvFunctor`, `Papers.arxiv_2604_08166.solvToCutNatTrans`,
  `Papers.arxiv_2604_08166.solvableSubmodule_anti`,
  `Papers.arxiv_2604_08166.solvableSubmodule_sSup_le`,
  `Papers.arxiv_2604_08166.biUnion_solvableSubmodule_subset_sInf`,
  `Papers.arxiv_2604_08166.biInter_solvableSubmodule_subset_sInf_of_nonempty`,
  `Papers.arxiv_2604_08166.fuzzyHomologyOnH_eq_sSup_solvableSubmodule`,
  `Papers.arxiv_2604_08166.solvableSubmodule_le_cutSubmodule`,
  `Papers.arxiv_2604_08166.weakCut_fuzzyHomologyOnH_eq_biUnion_biInter`,
  `Papers.arxiv_2604_08166.cutSubmodule_fuzzyHomologyOnH_eq_solvableSubmodule_sInf`,
  `Papers.arxiv_2604_08166.GMatrix`, `Papers.arxiv_2604_08166.GSubmatrix`,
  `Papers.arxiv_2604_08166.mem_solvableSubmodule_iff_ker_GSubmatrix`,
  `Papers.arxiv_2604_08166.map_solvableSubmodule_simplicialHomologyEquiv`.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2604.08166v1`):

- `\label{sec:computation}` (lines 916–929, 1088–1154): `LexSimplex`, `simplexVertexTuple`,
  `simplexCard`, `simplexLexEnum`, `simplexEnum`, `simplicialBoundaryMatrix`,
  `simplicialMatrixChainComplex`, `chainCoordEquiv`, `chainCoordEquiv_boundaryMap`,
  `chainCoordEquiv_boundaryNext`, `chainCoordEquiv_mem_cycles_iff`,
  `chainCoordEquiv_mem_boundaries_iff`, `homologyCoordEquiv`, `exists_simplicialChainReduction`,
  `simplicialHomologyEquiv`, `simplicialHomologyEquiv_mk_of_blocks`.
- `\label{def:constraint_system}` (lines 1155–1173): `rowSubmatrix`, `vecRestrict`,
  `constraintBlockMatrix`, `constraintSubmatrix`, `IsConstraintSolution`,
  `isConstraintSolution_iff_constraintSubmatrix`, `ConstraintSolvable`.
- `\label{lem:shi_welldefined}` (lines 1176–1230):
  `constraintSolvable_iff_of_sub_mem_boundarySubmodule`,
  `constraintSolvable_iff_of_homologyMk_eq`.
- `\label{lem:threshold_system}` (lines 1232–1277): `thresholdIndexSet`, `perturbedCycle`,
  `homologyMk_perturbedCycle`, `isConstraintSolution_thresholdIndexSet_iff`,
  `constraintSolvable_thresholdIndexSet_iff`.
- `\label{thm:hdl_properties}` (lines 1281–1375): `solvableSubmodule`, `solvableSubmodule_eq`,
  `solvFunctor`, `solvToCutNatTrans`, `solvableSubmodule_anti`, `solvableSubmodule_sSup_le`,
  `solvableSubmodule_subset_biInter_sSup`, `iSup_solvableSubmodule_le_sInf`,
  `biUnion_solvableSubmodule_subset_sInf`, `iInf_solvableSubmodule_le_sInf_of_nonempty`,
  `biInter_solvableSubmodule_subset_sInf_of_nonempty`,
  `not_iInf_empty_le_solvableSubmodule_sInf_empty`,
  `fuzzyHomologyOnH_eq_sSup_solvableSubmodule`, `solvableSubmodule_le_cutSubmodule`,
  `solvableSubmodule_subset_weakCut`, `weakCut_fuzzyHomologyOnH_eq_biUnion_biInter`.
- Totally ordered CDL simplification remark (lines 1376–1405): `finite_fuzzyChains_ge`,
  `nonempty_fuzzyChains_ge`, `sInf_mem_fuzzyChains_ge`,
  `weakCut_fuzzyHomologyOnH_eq_biUnion_sSup_of_completeLinearOrder`,
  `weakCut_fuzzyHomologyOnH_eq_biUnion_of_completeLinearOrder`,
  `weakCut_fuzzyHomologyOnH_eq_solvableSubmodule_sInf`,
  `cutSubmodule_fuzzyHomologyOnH_eq_solvableSubmodule_sInf`.
- `\label{prop:hdl_projection}` (lines 1407–1474): `GMatrix`, `GSubmatrix`, `utfCoordEquiv`,
  `cycleOfBlockCoords`, `cycleCoordProj`, `mem_solvableSubmodule_iff_ker_GSubmatrix`,
  `solvableSubmodule_eq_map_ker_GSubmatrix`, `map_solvableSubmodule_simplicialHomologyEquiv`,
  `mem_map_solvableSubmodule_simplicialHomologyEquiv_iff`.

## Formalization Notes

- `arXiv:2604.08166v1`, Section 7, `\label{thm:hdl_properties}` item (iv) (`\label{item:hdl_meet}`,
  line 1293 vs proof line 1342): the theorem statement writes
  $H_d(\bigwedge S) \supseteq \bigcap_{\ell \in S} H_d(\ell)$ for any subset $S$ of $L$ (with a
  minor notation typo $S \in L$ for $S \subseteq L$), whereas the proof on line 1342 deduces
  $H_d(\bigwedge S) \supseteq \bigcup_{\ell \in S} H_d(\ell)$ from antitonicity. At $S = \emptyset$,
  $\bigwedge \emptyset = \top$ while the empty intersection in $\mathrm{Sub}(H_d)$ or
  $\mathcal{P}(H_d)$ is $H_d$; on `bichromaticEdgeFuzzySubcomplex` over `ℤ` and
  `FreeDistribLattice (Fin 2)` (satisfying $\mu^* = \Delta$ and meet-primality of $\bot$),
  `not_iInf_empty_le_solvableSubmodule_sInf_empty` shows $H_0(\bigwedge \emptyset) = \{0\} \neq H_0$
  and refutes $H_0 \subseteq H_0(\bigwedge \emptyset)$ at $S = \emptyset$. Both sharp repaired forms
  are proved: `biUnion_solvableSubmodule_subset_sInf` (`iSup_solvableSubmodule_le_sInf`) for all
  $S \subseteq L$, and `biInter_solvableSubmodule_subset_sInf_of_nonempty`
  (`iInf_solvableSubmodule_le_sInf_of_nonempty`) for all non-empty $S \subseteq L$.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2604_08166

open scoped Papers.arxiv_2604_08166.Simplex

/-! ### Canonical Lexicographic Simplex Basis and Bridge to `MatrixChainComplex` -/

section LexicographicSimplexBasis

variable {V : Type*}

/-- Sorted vertex tuple `[v_0, ..., v_d]` (`v_0 < ... < v_d`) of `s : Simplex Δ d` induced by
`[LinearOrder V]`. -/
def simplexVertexTuple [LinearOrder V] {Δ : PreAbstractSimplicialComplex V} {d : ℤ}
    (s : Simplex Δ d) : Fin (d.toNat + 1) → V :=
  s.1.orderEmbOfFin (Simplex.card_eq_toNat_add_one (Simplex.nonneg_of_simplex s) s)
lemma simplexVertexTuple_def [LinearOrder V] {Δ : PreAbstractSimplicialComplex V} {d : ℤ}
    (s : Simplex Δ d) : simplexVertexTuple s =
      ⇑(s.1.orderEmbOfFin (Simplex.card_eq_toNat_add_one (Simplex.nonneg_of_simplex s) s)) := rfl
@[simp, grind =] lemma simplexVertexTuple_apply [LinearOrder V]
    {Δ : PreAbstractSimplicialComplex V} {d : ℤ} (s : Simplex Δ d) (j : Fin (d.toNat + 1)) :
    simplexVertexTuple s j =
      s.1.orderEmbOfFin (Simplex.card_eq_toNat_add_one (Simplex.nonneg_of_simplex s) s) j := rfl
theorem strictMono_simplexVertexTuple [LinearOrder V] {Δ : PreAbstractSimplicialComplex V}
    {d : ℤ} (s : Simplex Δ d) : StrictMono (simplexVertexTuple s) :=
  (s.1.orderEmbOfFin _).strictMono
theorem simplexVertexTuple_injective [LinearOrder V] {Δ : PreAbstractSimplicialComplex V}
    {d : ℤ} : Function.Injective (simplexVertexTuple (Δ := Δ) (d := d)) := by
  intro s₁ s₂ h; apply Simplex.ext
  have h₁ := Finset.image_orderEmbOfFin_univ s₁.1
    (Simplex.card_eq_toNat_add_one (Simplex.nonneg_of_simplex s₁) s₁)
  have h₂ := Finset.image_orderEmbOfFin_univ s₂.1
    (Simplex.card_eq_toNat_add_one (Simplex.nonneg_of_simplex s₂) s₂)
  rw [← h₁, ← h₂]; exact congrArg (fun f : Fin (d.toNat + 1) → V ↦ Finset.univ.image f) h

/-- Type synonym equipping `Simplex Δ d` with the canonical lexicographic linear order on sorted
vertex tuples (avoiding any `PartialOrder` diamond with subset inclusion on `Finset V`). -/
def LexSimplex (Δ : PreAbstractSimplicialComplex V) (d : ℤ) : Type _ := Simplex Δ d
/-- Canonical equivalence from `Simplex Δ d` to `LexSimplex Δ d`. -/
def toLexSimplex {Δ : PreAbstractSimplicialComplex V} {d : ℤ} :
    Simplex Δ d ≃ LexSimplex Δ d := Equiv.refl _
/-- Canonical equivalence from `LexSimplex Δ d` to `Simplex Δ d`. -/
def ofLexSimplex {Δ : PreAbstractSimplicialComplex V} {d : ℤ} :
    LexSimplex Δ d ≃ Simplex Δ d := Equiv.refl _
@[simp, grind =] lemma ofLexSimplex_toLexSimplex {Δ : PreAbstractSimplicialComplex V} {d : ℤ}
    (s : Simplex Δ d) : ofLexSimplex (toLexSimplex s) = s := rfl
@[simp, grind =] lemma toLexSimplex_ofLexSimplex {Δ : PreAbstractSimplicialComplex V} {d : ℤ}
    (s : LexSimplex Δ d) : toLexSimplex (ofLexSimplex s) = s := rfl
@[simp] lemma toLexSimplex_symm {Δ : PreAbstractSimplicialComplex V} {d : ℤ} :
    (toLexSimplex (Δ := Δ) (d := d)).symm = ofLexSimplex := rfl
@[simp] lemma ofLexSimplex_symm {Δ : PreAbstractSimplicialComplex V} {d : ℤ} :
    (ofLexSimplex (Δ := Δ) (d := d)).symm = toLexSimplex := rfl
instance instFiniteLexSimplex {Δ : PreAbstractSimplicialComplex V} [Finite Δ.faces] {d : ℤ} :
    Finite (LexSimplex Δ d) := Finite.of_equiv (Simplex Δ d) toLexSimplex

/-- Canonical lexicographic `LinearOrder` on `LexSimplex Δ d` comparing sorted vertex tuples via
`Pi.Lex` on `Fin (d.toNat + 1) → V`. -/
noncomputable instance instLinearOrderLexSimplex [LinearOrder V]
    {Δ : PreAbstractSimplicialComplex V} {d : ℤ} : LinearOrder (LexSimplex Δ d) :=
  LinearOrder.lift' (fun s ↦ toLex (simplexVertexTuple (ofLexSimplex s)))
    (toLex.injective.comp (simplexVertexTuple_injective.comp ofLexSimplex.injective))
@[simp, grind =] theorem toLexSimplex_le_iff [LinearOrder V] {Δ : PreAbstractSimplicialComplex V}
    {d : ℤ} {s₁ s₂ : Simplex Δ d} : toLexSimplex s₁ ≤ toLexSimplex s₂ ↔
      toLex (simplexVertexTuple s₁) ≤ toLex (simplexVertexTuple s₂) := Iff.rfl
@[simp, grind =] theorem toLexSimplex_lt_iff [LinearOrder V] {Δ : PreAbstractSimplicialComplex V}
    {d : ℤ} {s₁ s₂ : Simplex Δ d} : toLexSimplex s₁ < toLexSimplex s₂ ↔
      toLex (simplexVertexTuple s₁) < toLex (simplexVertexTuple s₂) := Iff.rfl

/-- Number `n_d` of $d$-simplices of `Δ` in integer degree `d`. -/
noncomputable def simplexCard (Δ : PreAbstractSimplicialComplex V) (d : ℤ) : ℕ :=
  Nat.card (Simplex Δ d)
lemma simplexCard_def (Δ : PreAbstractSimplicialComplex V) (d : ℤ) :
    simplexCard Δ d = Nat.card (Simplex Δ d) := rfl
@[simp, grind =] theorem simplexCard_eq_zero_of_neg (Δ : PreAbstractSimplicialComplex V)
    {d : ℤ} (hd : d < 0) : simplexCard Δ d = 0 :=
  Nat.card_eq_zero.mpr (Or.inl (isEmpty_simplex_of_neg hd))
theorem simplexCard_eq_zero_of_gt_complexDim {Δ : PreAbstractSimplicialComplex V}
    [Finite Δ.faces] (hne : Δ.faces.Nonempty) {d : ℤ} (hd : (complexDim Δ hne : ℤ) < d) :
    simplexCard Δ d = 0 :=
  Nat.card_eq_zero.mpr (Or.inl (isEmpty_simplex_of_gt_complexDim hne hd))
theorem simplexCard_eq_zero_of_not_nonempty {Δ : PreAbstractSimplicialComplex V}
    (hemp : ¬ Δ.faces.Nonempty) (d : ℤ) : simplexCard Δ d = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun s ↦ hemp ⟨s.1, s.2.1⟩⟩)

/-- Strictly monotone lexicographic enumeration `Fin (simplexCard Δ d) ≃o LexSimplex Δ d`. -/
noncomputable def simplexLexEnum (Δ : PreAbstractSimplicialComplex V) [LinearOrder V]
    [Finite Δ.faces] (d : ℤ) : Fin (simplexCard Δ d) ≃o LexSimplex Δ d := by
  classical
  let _ := Fintype.ofFinite (LexSimplex Δ d)
  have hcard : Fintype.card (LexSimplex Δ d) = simplexCard Δ d := by
    rw [← Nat.card_eq_fintype_card, simplexCard_def]; exact Nat.card_congr toLexSimplex.symm
  exact Fintype.orderIsoFinOfCardEq (LexSimplex Δ d) hcard

/-- Canonical lexicographically ordered enumeration `E^Δ_d` of `Simplex Δ d` by
`Fin (simplexCard Δ d)`. -/
noncomputable def simplexEnum (Δ : PreAbstractSimplicialComplex V) [LinearOrder V]
    [Finite Δ.faces] (d : ℤ) : Fin (simplexCard Δ d) ≃ Simplex Δ d :=
  (simplexLexEnum Δ d).toEquiv.trans ofLexSimplex
lemma simplexEnum_def (Δ : PreAbstractSimplicialComplex V) [LinearOrder V] [Finite Δ.faces]
    (d : ℤ) : simplexEnum Δ d = (simplexLexEnum Δ d).toEquiv.trans ofLexSimplex := rfl
@[simp, grind =] lemma toLexSimplex_simplexEnum (Δ : PreAbstractSimplicialComplex V)
    [LinearOrder V] [Finite Δ.faces] (d : ℤ) (i : Fin (simplexCard Δ d)) :
    toLexSimplex (simplexEnum Δ d i) = simplexLexEnum Δ d i := rfl
@[simp, grind =] theorem simplexEnum_lt_iff_lt (Δ : PreAbstractSimplicialComplex V)
    [LinearOrder V] [Finite Δ.faces] (d : ℤ) {i j : Fin (simplexCard Δ d)} :
    toLex (simplexVertexTuple (simplexEnum Δ d i)) <
      toLex (simplexVertexTuple (simplexEnum Δ d j)) ↔ i < j := by
  rw [← toLexSimplex_lt_iff, toLexSimplex_simplexEnum, toLexSimplex_simplexEnum]
  exact (simplexLexEnum Δ d).lt_iff_lt
@[simp, grind =] theorem simplexEnum_le_iff_le (Δ : PreAbstractSimplicialComplex V)
    [LinearOrder V] [Finite Δ.faces] (d : ℤ) {i j : Fin (simplexCard Δ d)} :
    toLex (simplexVertexTuple (simplexEnum Δ d i)) ≤
      toLex (simplexVertexTuple (simplexEnum Δ d j)) ↔ i ≤ j := by
  rw [← toLexSimplex_le_iff, toLexSimplex_simplexEnum, toLexSimplex_simplexEnum]
  exact (simplexLexEnum Δ d).le_iff_le

/-- Uniqueness characterization of `simplexEnum`: any equivalence `e : Fin k ≃ Simplex Δ d` whose
sorted vertex tuples are strictly monotone in lexicographic order satisfies `simplexCard Δ d = k`
and agrees with `simplexEnum Δ d` on every index. -/
theorem simplexCard_eq_and_simplexEnum_eq_of_strictMono {Δ : PreAbstractSimplicialComplex V}
    [LinearOrder V] [Finite Δ.faces] {d : ℤ} {k : ℕ} (e : Fin k ≃ Simplex Δ d)
    (hmono : StrictMono (fun i : Fin k ↦ toLex (simplexVertexTuple (e i)))) :
    ∃ hk : simplexCard Δ d = k, ∀ i : Fin k, simplexEnum Δ d (Fin.cast hk.symm i) = e i := by
  have hk : simplexCard Δ d = k := by rw [simplexCard_def, Nat.card_congr e.symm, Nat.card_fin]
  refine ⟨hk, fun i ↦ ?_⟩
  let eLex : Fin k ≃o LexSimplex Δ d :=
    StrictMono.orderIsoOfSurjective (fun j ↦ toLexSimplex (e j))
      (fun a b hab ↦ toLexSimplex_lt_iff.mpr (hmono hab))
      (toLexSimplex.surjective.comp e.surjective)
  let φ : Fin k ≃o Fin (simplexCard Δ d) := eLex.trans (simplexLexEnum Δ d).symm
  have hφ : φ i = Fin.cast hk.symm i := Fin.ext (Fin.coe_orderIso_apply φ i)
  rw [← hφ]; exact congrArg ofLexSimplex ((simplexLexEnum Δ d).apply_symm_apply (eLex i))

/-- Coordinate linear equivalence `C_d ≃ₗ[D] (Fin n_d → D)` with respect to the canonical
lexicographic simplex basis `E^Δ_d`, sending `c` to `fun i ↦ c (simplexEnum Δ d i)`. -/
noncomputable def chainCoordEquiv (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [Semiring D] (d : ℤ) :
    ChainModule Δ D d ≃ₗ[D] (Fin (simplexCard Δ d) → D) :=
  (Finsupp.linearEquivFunOnFinite D D (Simplex Δ d)).trans
    (LinearEquiv.funCongrLeft D D (simplexEnum Δ d))
@[simp, grind =] lemma chainCoordEquiv_apply (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [Semiring D] (d : ℤ) (c : ChainModule Δ D d)
    (i : Fin (simplexCard Δ d)) : chainCoordEquiv Δ D d c i = c (simplexEnum Δ d i) := rfl
@[simp, grind =] lemma chainCoordEquiv_symm_apply (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [Semiring D] (d : ℤ) (v : Fin (simplexCard Δ d) → D)
    (s : Simplex Δ d) : (chainCoordEquiv Δ D d).symm v s = v ((simplexEnum Δ d).symm s) := by
  have hv := congrFun ((chainCoordEquiv Δ D d).apply_symm_apply v) ((simplexEnum Δ d).symm s)
  simpa only [chainCoordEquiv_apply, Equiv.apply_symm_apply] using hv
@[simp, grind =] theorem chainCoordEquiv_single (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [Semiring D] (d : ℤ) (j : Fin (simplexCard Δ d)) (a : D) :
    chainCoordEquiv Δ D d (Finsupp.single (simplexEnum Δ d j) a) = Pi.single j a := by
  classical
  ext i; rw [chainCoordEquiv_apply, Finsupp.single_apply, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [show simplexEnum Δ d j ≠ simplexEnum Δ d i from
      fun h ↦ hij ((simplexEnum Δ d).injective h).symm, hij]
@[simp, grind =] theorem chainCoordEquiv_symm_single (Δ : PreAbstractSimplicialComplex V)
    (D : Type*) [LinearOrder V] [Finite Δ.faces] [Semiring D] (d : ℤ)
    (j : Fin (simplexCard Δ d)) (a : D) :
    (chainCoordEquiv Δ D d).symm (Pi.single j a) = Finsupp.single (simplexEnum Δ d j) a := by
  apply (chainCoordEquiv Δ D d).injective; rw [LinearEquiv.apply_symm_apply, chainCoordEquiv_single]
theorem chainCoordEquiv_chainBasis (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [Semiring D] (d : ℤ) (j : Fin (simplexCard Δ d)) :
    chainCoordEquiv Δ D d (chainBasis Δ D d (simplexEnum Δ d j)) = Pi.single j 1 := by
  rw [chainBasis_apply, chainCoordEquiv_single]

/-- Matrix `M_d ∈ D^{n_{d-1} × n_d}` representing `boundaryMap Δ D d` with respect to the
lexicographically ordered bases `E^Δ_d` and `E^Δ_{d-1}`. -/
noncomputable def simplicialBoundaryMatrix (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ) :
    Matrix (Fin (simplexCard Δ (d - 1))) (Fin (simplexCard Δ d)) D :=
  Matrix.of fun i j ↦
    chainCoordEquiv Δ D (d - 1) (boundaryMap Δ D d (Finsupp.single (simplexEnum Δ d j) 1)) i
lemma simplicialBoundaryMatrix_def (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ) :
    simplicialBoundaryMatrix Δ D d = Matrix.of fun i j ↦
      chainCoordEquiv Δ D (d - 1)
        (boundaryMap Δ D d (Finsupp.single (simplexEnum Δ d j) 1)) i := rfl
@[simp, grind =] lemma simplicialBoundaryMatrix_apply (Δ : PreAbstractSimplicialComplex V)
    (D : Type*) [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ)
    (i : Fin (simplexCard Δ (d - 1))) (j : Fin (simplexCard Δ d)) :
    simplicialBoundaryMatrix Δ D d i j =
      boundaryMap Δ D d (Finsupp.single (simplexEnum Δ d j) 1) (simplexEnum Δ (d - 1) i) := rfl

/-- `chainCoordEquiv` intertwines `boundaryMap Δ D d` with matrix-vector multiplication by
`simplicialBoundaryMatrix Δ D d`: `(∂_d c)^Δ = M_d *ᵥ c^Δ`. -/
theorem chainCoordEquiv_boundaryMap (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ) (c : ChainModule Δ D d) :
    chainCoordEquiv Δ D (d - 1) (boundaryMap Δ D d c) =
      simplicialBoundaryMatrix Δ D d *ᵥ chainCoordEquiv Δ D d c := by
  suffices (chainCoordEquiv Δ D (d - 1)).toLinearMap.comp
      ((boundaryMap Δ D d).comp (chainCoordEquiv Δ D d).symm.toLinearMap) =
      (simplicialBoundaryMatrix Δ D d).mulVecLin by
    have h := LinearMap.congr_fun this (chainCoordEquiv Δ D d c)
    simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, Matrix.mulVecLin_apply] using h
  refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_
  ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma chainCoordEquiv_chainDegreeCast (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [Semiring D] {d₁ d₂ : ℤ} (h : d₁ = d₂)
    (hfin : simplexCard Δ d₁ = simplexCard Δ d₂) (c : ChainModule Δ D d₁) :
    (LinearEquiv.funCongrLeft D D (finCongr hfin).symm) (chainCoordEquiv Δ D d₁ c) =
      chainCoordEquiv Δ D d₂ (chainDegreeCast Δ D h c) := by subst h; ext i; simp

/-- Finite `MatrixChainComplex D` encoding the simplicial chain complex `𝒞(Δ)` in the canonical
lexicographic simplex bases `E^Δ_d`. -/
noncomputable abbrev simplicialMatrixChainComplex (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [CommRing D] : MatrixChainComplex D where
  topDim := by classical exact if hne : Δ.faces.Nonempty then complexDim Δ hne else 0
  dim := simplexCard Δ
  dim_neg _ hd := simplexCard_eq_zero_of_neg Δ hd
  dim_gt d hd := by
    classical
    by_cases hne : Δ.faces.Nonempty
    · rw [dite_eq_left hne] at hd; exact simplexCard_eq_zero_of_gt_complexDim hne hd
    · exact simplexCard_eq_zero_of_not_nonempty hne d
  boundary := simplicialBoundaryMatrix Δ D
  boundary_mul_succ d := by
    refine LinearMap.ext fun v ↦ ?_
    let c : ChainModule Δ D (d + 1) := (chainCoordEquiv Δ D (d + 1)).symm v
    have hv : v = chainCoordEquiv Δ D (d + 1) c := (LinearEquiv.apply_symm_apply _ v).symm
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Matrix.mulVecLin_apply, LinearMap.zero_apply]
    rw [hv, ← chainCoordEquiv_boundaryMap Δ D (d + 1) c,
      chainCoordEquiv_chainDegreeCast Δ D (add_sub_cancel_right d 1) _,
      ← chainCoordEquiv_boundaryMap Δ D d]
    change chainCoordEquiv Δ D (d - 1) (boundaryMap Δ D d (boundaryNext Δ D d c)) = 0
    have hz := LinearMap.congr_fun (boundaryMap_comp_boundaryNext Δ D d) c
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply] at hz
    rw [hz, map_zero]
lemma simplicialMatrixChainComplex_dim (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ) :
    (simplicialMatrixChainComplex Δ D).dim d = simplexCard Δ d := rfl
lemma simplicialMatrixChainComplex_boundary (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ) :
    (simplicialMatrixChainComplex Δ D).boundary d = simplicialBoundaryMatrix Δ D d := rfl

/-- `chainCoordEquiv` intertwines `boundaryNext Δ D d` with
`(simplicialMatrixChainComplex Δ D).boundarySucc d`. -/
theorem chainCoordEquiv_boundaryNext (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ) (c : ChainModule Δ D (d + 1)) :
    chainCoordEquiv Δ D d (boundaryNext Δ D d c) =
      (simplicialMatrixChainComplex Δ D).boundarySucc d *ᵥ chainCoordEquiv Δ D (d + 1) c := by
  have hcast := chainCoordEquiv_chainDegreeCast Δ D (add_sub_cancel_right d 1)
    (by ring_nf : simplexCard Δ (d + 1 - 1) = simplexCard Δ d) (boundaryMap Δ D (d + 1) c)
  rw [boundaryNext_def, LinearMap.comp_apply, LinearEquiv.coe_coe, ← hcast,
    chainCoordEquiv_boundaryMap]
  ext i; simp [MatrixChainComplex.boundarySucc_def, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, finCongr]

/-- `chainCoordEquiv` identifies `cycleSubmodule Δ D d` with
`(simplicialMatrixChainComplex Δ D).cycles d`. -/
@[simp, grind =] theorem chainCoordEquiv_mem_cycles_iff (Δ : PreAbstractSimplicialComplex V)
    (D : Type*) [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ) (c : ChainModule Δ D d) :
    chainCoordEquiv Δ D d c ∈ (simplicialMatrixChainComplex Δ D).cycles d ↔
      c ∈ cycleSubmodule Δ D d := by
  rw [MatrixChainComplex.mem_cycles_ker_iff, mem_cycleSubmodule_iff,
    simplicialMatrixChainComplex_boundary, ← chainCoordEquiv_boundaryMap,
    LinearEquiv.map_eq_zero_iff]

@[simp] theorem map_cycleSubmodule_chainCoordEquiv (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ) :
    (cycleSubmodule Δ D d).map (chainCoordEquiv Δ D d).toLinearMap =
      (simplicialMatrixChainComplex Δ D).cycles d := by
  ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe]; constructor
  · rintro ⟨c, hc, rfl⟩; exact (chainCoordEquiv_mem_cycles_iff Δ D d c).mpr hc
  · intro hv
    refine ⟨(chainCoordEquiv Δ D d).symm v, ?_, (chainCoordEquiv Δ D d).apply_symm_apply v⟩
    rw [← chainCoordEquiv_mem_cycles_iff Δ D d, LinearEquiv.apply_symm_apply]; exact hv

/-- `chainCoordEquiv` identifies `boundarySubmodule Δ D d` with
`(simplicialMatrixChainComplex Δ D).boundaries d`. -/
@[simp, grind =] theorem chainCoordEquiv_mem_boundaries_iff (Δ : PreAbstractSimplicialComplex V)
    (D : Type*) [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ) (c : ChainModule Δ D d) :
    chainCoordEquiv Δ D d c ∈ (simplicialMatrixChainComplex Δ D).boundaries d ↔
      c ∈ boundarySubmodule Δ D d := by
  rw [MatrixChainComplex.mem_boundaries_range_iff, mem_boundarySubmodule_iff]; constructor
  · rintro ⟨w, hw⟩
    refine ⟨(chainCoordEquiv Δ D (d + 1)).symm w, (chainCoordEquiv Δ D d).injective ?_⟩
    rw [chainCoordEquiv_boundaryNext, LinearEquiv.apply_symm_apply, hw]
  · rintro ⟨a, rfl⟩
    exact ⟨chainCoordEquiv Δ D (d + 1) a, (chainCoordEquiv_boundaryNext Δ D d a).symm⟩

@[simp] theorem map_boundarySubmodule_chainCoordEquiv (Δ : PreAbstractSimplicialComplex V)
    (D : Type*) [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ) :
    (boundarySubmodule Δ D d).map (chainCoordEquiv Δ D d).toLinearMap =
      (simplicialMatrixChainComplex Δ D).boundaries d := by
  ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe]; constructor
  · rintro ⟨c, hc, rfl⟩; exact (chainCoordEquiv_mem_boundaries_iff Δ D d c).mpr hc
  · intro hv
    refine ⟨(chainCoordEquiv Δ D d).symm v, ?_, (chainCoordEquiv Δ D d).apply_symm_apply v⟩
    rw [← chainCoordEquiv_mem_boundaries_iff Δ D d, LinearEquiv.apply_symm_apply]; exact hv

/-- Linear equivalence `cycleSubmodule Δ D d ≃ₗ[D] (simplicialMatrixChainComplex Δ D).cycles d`
induced by `chainCoordEquiv`. -/
noncomputable def cycleCoordEquiv (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ) :
    cycleSubmodule Δ D d ≃ₗ[D] (simplicialMatrixChainComplex Δ D).cycles d where
  toFun z := ⟨chainCoordEquiv Δ D d z.1, (chainCoordEquiv_mem_cycles_iff Δ D d z.1).mpr z.2⟩
  invFun w := ⟨(chainCoordEquiv Δ D d).symm w.1, by
    rw [← chainCoordEquiv_mem_cycles_iff Δ D d, LinearEquiv.apply_symm_apply]; exact w.2⟩
  map_add' _ _ := by ext1; exact map_add _ _ _
  map_smul' _ _ := by ext1; exact map_smul _ _ _
  left_inv z := Subtype.ext ((chainCoordEquiv Δ D d).symm_apply_apply z.1)
  right_inv w := Subtype.ext ((chainCoordEquiv Δ D d).apply_symm_apply w.1)

@[simp, grind =] lemma cycleCoordEquiv_val (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ) (z : cycleSubmodule Δ D d) :
    (cycleCoordEquiv Δ D d z).1 = chainCoordEquiv Δ D d z.1 := rfl

/-- Canonical `D`-linear isomorphism `H_d(Δ; D) ≃ₗ[D] (simplicialMatrixChainComplex Δ D).homology d`
induced by `chainCoordEquiv`. -/
noncomputable def homologyCoordEquiv (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ) :
    HomologyModule Δ D d ≃ₗ[D] (simplicialMatrixChainComplex Δ D).homology d :=
  Submodule.Quotient.equiv
    ((boundarySubmodule Δ D d).comap (cycleSubmodule Δ D d).subtype)
    (((simplicialMatrixChainComplex Δ D).boundaries d).comap
      ((simplicialMatrixChainComplex Δ D).cycles d).subtype)
    (cycleCoordEquiv Δ D d)
    (by
      ext w; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]; constructor
      · rintro ⟨z, hz, rfl⟩; exact (chainCoordEquiv_mem_boundaries_iff Δ D d z.1).mpr hz
      · intro hw
        refine ⟨(cycleCoordEquiv Δ D d).symm w, ?_, (cycleCoordEquiv Δ D d).apply_symm_apply w⟩
        have hval : chainCoordEquiv Δ D d ((cycleCoordEquiv Δ D d).symm w).1 = w.1 :=
          congrArg Subtype.val ((cycleCoordEquiv Δ D d).apply_symm_apply w)
        rw [← chainCoordEquiv_mem_boundaries_iff Δ D d, hval]; exact hw)

@[simp, grind =] theorem homologyCoordEquiv_mk (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [CommRing D] (d : ℤ) (z : cycleSubmodule Δ D d) :
    homologyCoordEquiv Δ D d (homologyMk Δ D d z) =
      Submodule.Quotient.mk (cycleCoordEquiv Δ D d z) := rfl

/-- Over any principal ideal domain `D`, the simplicial matrix chain complex of a finite complex
`Δ` admits simultaneous downward Smith reduction data `ChainReductionData`. -/
theorem exists_simplicialChainReduction (Δ : PreAbstractSimplicialComplex V) (D : Type*)
    [LinearOrder V] [Finite Δ.faces] [CommRing D] [IsDomain D] [IsPrincipalIdealRing D] :
    Nonempty (ChainReductionData (simplicialMatrixChainComplex Δ D)) :=
  exists_chainComplexReduction (simplicialMatrixChainComplex Δ D)

/-- Explicit `D`-linear decomposition
`HomologyModule Δ D d ≃ₗ[D] (∀ i : Fin (R.nT d), D ⧸ Ideal.span {R.torsionFactors d i}) × D^{n_F}`
induced by `R : ChainReductionData (simplicialMatrixChainComplex Δ D)`. -/
noncomputable def simplicialHomologyEquiv {Δ : PreAbstractSimplicialComplex V} {D : Type*}
    [LinearOrder V] [Finite Δ.faces] [CommRing D] [IsDomain D]
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ) :
    HomologyModule Δ D d ≃ₗ[D]
      (∀ i : Fin (R.nT d), D ⧸ Ideal.span {R.torsionFactors d i}) × (Fin (R.nF d) → D) :=
  (homologyCoordEquiv Δ D d).trans (R.homologyEquiv d)

/-- Evaluating `simplicialHomologyEquiv R d` on `[z]` when `z^Δ = U_d υ + T_d τ + F_d φ` yields
`(π^d(τ), φ)`. -/
theorem simplicialHomologyEquiv_mk_of_blocks {Δ : PreAbstractSimplicialComplex V} {D : Type*}
    [LinearOrder V] [Finite Δ.faces] [CommRing D] [IsDomain D]
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ)
    (z : cycleSubmodule Δ D d) (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D)
    (φ : Fin (R.nF d) → D)
    (hz : chainCoordEquiv Δ D d z.1 = R.UBlock d *ᵥ υ + R.TBlock d *ᵥ τ + R.FBlock d *ᵥ φ) :
    simplicialHomologyEquiv R d (homologyMk Δ D d z) =
      (fun i ↦ Ideal.Quotient.mk (Ideal.span {R.torsionFactors d i}) (τ i), φ) := by
  have hpack : chainCoordEquiv Δ D d z.1 = R.equivΔOfH d (R.fourBlockEquiv d (υ, τ, 0, φ)) := by
    change chainCoordEquiv Δ D d z.1 = (R.M_DH d : Matrix _ _ D) *ᵥ R.packCoords d υ τ 0 φ
    rw [R.M_DH_mulVec_packCoords, Matrix.mulVec_zero, add_zero, hz]
  have hsymm : (R.fourBlockEquiv d).symm ((R.equivΔOfH d).symm (chainCoordEquiv Δ D d z.1)) =
      (υ, τ, 0, φ) := by rw [hpack, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  change R.homologyEquiv d (Submodule.Quotient.mk (cycleCoordEquiv Δ D d z)) = _
  change (fun i ↦ Ideal.Quotient.mk (Ideal.span {R.torsionFactors d i})
      (((R.fourBlockEquiv d).symm ((R.equivΔOfH d).symm (cycleCoordEquiv Δ D d z).1)).2.1 i),
    ((R.fourBlockEquiv d).symm ((R.equivΔOfH d).symm (cycleCoordEquiv Δ D d z).1)).2.2.2) = _
  rw [cycleCoordEquiv_val, hsymm]

end LexicographicSimplexBasis

/-! ### Row Restrictions, Constraint Systems, Homology Invariance, and Threshold Lemma -/

section ConstraintSystems

/-- Submatrix `M_I : Matrix I n α` of `M : Matrix m n α` consisting of rows in `I : Set m`. -/
def rowSubmatrix {m n α : Type*} (M : Matrix m n α) (I : Set m) : Matrix I n α :=
  M.submatrix Subtype.val id

lemma rowSubmatrix_def {m n α : Type*} (M : Matrix m n α) (I : Set m) :
    rowSubmatrix M I = M.submatrix Subtype.val id := rfl

@[simp, grind =] lemma rowSubmatrix_apply {m n α : Type*} (M : Matrix m n α) (I : Set m)
    (i : I) (j : n) : rowSubmatrix M I i j = M i.1 j := rfl

/-- Restriction `v_I : I → α` of a coordinate vector `v : m → α` to `I : Set m`. -/
def vecRestrict {m α : Type*} (v : m → α) (I : Set m) : I → α := fun i ↦ v i.1

lemma vecRestrict_def {m α : Type*} (v : m → α) (I : Set m) : vecRestrict v I = fun i ↦ v i.1 := rfl
@[simp, grind =] lemma vecRestrict_apply {m α : Type*} (v : m → α) (I : Set m) (i : I) :
    vecRestrict v I i = v i.1 := rfl
@[simp] lemma vecRestrict_zero {m α : Type*} [Zero α] (I : Set m) :
    vecRestrict (0 : m → α) I = 0 := rfl
@[simp] lemma vecRestrict_add {m α : Type*} [Add α] (v w : m → α) (I : Set m) :
    vecRestrict (v + w) I = vecRestrict v I + vecRestrict w I := rfl
@[simp] lemma vecRestrict_neg {m α : Type*} [Neg α] (v : m → α) (I : Set m) :
    vecRestrict (-v) I = -vecRestrict v I := rfl
@[simp] lemma vecRestrict_sub {m α : Type*} [Sub α] (v w : m → α) (I : Set m) :
    vecRestrict (v - w) I = vecRestrict v I - vecRestrict w I := rfl
@[simp] lemma vecRestrict_smul {m R α : Type*} [SMul R α] (a : R) (v : m → α) (I : Set m) :
    vecRestrict (a • v) I = a • vecRestrict v I := rfl

@[simp, grind =] theorem rowSubmatrix_mulVec {m n α : Type*} [Semiring α] [Fintype n]
    (M : Matrix m n α) (I : Set m) (x : n → α) :
    rowSubmatrix M I *ᵥ x = vecRestrict (M *ᵥ x) I := rfl

variable {V D L : Type*} [LinearOrder V] [CommRing D] [CompletelyDistribLattice L]
  {Δ : PreAbstractSimplicialComplex V} [Finite Δ.faces]

/-- The block matrix `(U_d | T_d A_d)` governing boundary perturbations in degree `d`. -/
noncomputable def constraintBlockMatrix (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (d : ℤ) : Matrix (Fin (simplexCard Δ d)) (Fin (R.nU d) ⊕ Fin (R.nT d)) D :=
  Matrix.fromCols (R.UBlock d) (R.TBlock d * R.torsionDiag d)
lemma constraintBlockMatrix_def (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (d : ℤ) :
    constraintBlockMatrix R d = Matrix.fromCols (R.UBlock d) (R.TBlock d * R.torsionDiag d) := rfl
@[simp, grind =] theorem constraintBlockMatrix_mulVec_sumElim
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ)
    (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) :
    constraintBlockMatrix R d *ᵥ Sum.elim υ τ =
      R.UBlock d *ᵥ υ + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ) := by
  rw [constraintBlockMatrix_def, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_mulVec]

/-- Row-restricted matrix `(U_d | T_d A_d)_I` of the constraint system `S(c, I)`. -/
noncomputable def constraintSubmatrix (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (d : ℤ) (I : Set (Fin (simplexCard Δ d))) : Matrix I (Fin (R.nU d) ⊕ Fin (R.nT d)) D :=
  rowSubmatrix (constraintBlockMatrix R d) I
lemma constraintSubmatrix_def (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (d : ℤ) (I : Set (Fin (simplexCard Δ d))) :
    constraintSubmatrix R d I = rowSubmatrix (constraintBlockMatrix R d) I := rfl
@[simp, grind =] theorem constraintSubmatrix_mulVec_sumElim
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ)
    (I : Set (Fin (simplexCard Δ d))) (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) :
    constraintSubmatrix R d I *ᵥ Sum.elim υ τ =
      vecRestrict (R.UBlock d *ᵥ υ + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ)) I := by
  rw [constraintSubmatrix_def, rowSubmatrix_mulVec, constraintBlockMatrix_mulVec_sumElim]

/-- Solution predicate for the linear Diophantine constraint system `S(c, I)`:
`(U_d | T_d A_d)_I (υ, τ)ᵀ = -c^Δ_I`. -/
def IsConstraintSolution {d : ℤ} (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (c : ChainModule Δ D d) (I : Set (Fin (simplexCard Δ d)))
    (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) : Prop :=
  vecRestrict (R.UBlock d *ᵥ υ + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ)) I =
    -vecRestrict (chainCoordEquiv Δ D d c) I
lemma isConstraintSolution_def {d : ℤ} (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (c : ChainModule Δ D d) (I : Set (Fin (simplexCard Δ d)))
    (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) : IsConstraintSolution R c I υ τ =
      (vecRestrict (R.UBlock d *ᵥ υ + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ)) I =
        -vecRestrict (chainCoordEquiv Δ D d c) I) := rfl

/-- Matrix-vector reformulation of `IsConstraintSolution` via `constraintSubmatrix`. -/
theorem isConstraintSolution_iff_constraintSubmatrix {d : ℤ}
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (c : ChainModule Δ D d)
    (I : Set (Fin (simplexCard Δ d))) (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) :
    IsConstraintSolution R c I υ τ ↔
      constraintSubmatrix R d I *ᵥ Sum.elim υ τ = -vecRestrict (chainCoordEquiv Δ D d c) I := by
  rw [isConstraintSolution_def, constraintSubmatrix_mulVec_sumElim]

/-- Pointwise coordinate characterization of `IsConstraintSolution`. -/
theorem isConstraintSolution_iff_forall {d : ℤ}
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (c : ChainModule Δ D d)
    (I : Set (Fin (simplexCard Δ d))) (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) :
    IsConstraintSolution R c I υ τ ↔
      ∀ i ∈ I, (R.UBlock d *ᵥ υ + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ)) i =
        -chainCoordEquiv Δ D d c i := by
  rw [isConstraintSolution_def, funext_iff, Subtype.forall]; rfl

/-- Solvability predicate for `S(c, I)`: existence of `υ ∈ D^{n_U}` and `τ ∈ D^{n_T}` satisfying
`IsConstraintSolution R c I υ τ`. -/
def ConstraintSolvable {d : ℤ} (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (c : ChainModule Δ D d) (I : Set (Fin (simplexCard Δ d))) : Prop :=
  ∃ (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D), IsConstraintSolution R c I υ τ
lemma constraintSolvable_def {d : ℤ} (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (c : ChainModule Δ D d) (I : Set (Fin (simplexCard Δ d))) : ConstraintSolvable R c I =
      (∃ (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D), IsConstraintSolution R c I υ τ) := rfl
@[grind =] lemma constraintSolvable_iff {d : ℤ}
    {R : ChainReductionData (simplicialMatrixChainComplex Δ D)} {c : ChainModule Δ D d}
    {I : Set (Fin (simplexCard Δ d))} : ConstraintSolvable R c I ↔
      ∃ (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D), IsConstraintSolution R c I υ τ := Iff.rfl

theorem isConstraintSolution_zero {d : ℤ}
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (I : Set (Fin (simplexCard Δ d))) :
    IsConstraintSolution R (0 : ChainModule Δ D d) I 0 0 := by
  simp [IsConstraintSolution, Matrix.mulVec_zero]
theorem isConstraintSolution_add {d : ℤ}
    {R : ChainReductionData (simplicialMatrixChainComplex Δ D)} {c₁ c₂ : ChainModule Δ D d}
    {I : Set (Fin (simplexCard Δ d))} {υ₁ υ₂ : Fin (R.nU d) → D} {τ₁ τ₂ : Fin (R.nT d) → D}
    (h₁ : IsConstraintSolution R c₁ I υ₁ τ₁) (h₂ : IsConstraintSolution R c₂ I υ₂ τ₂) :
    IsConstraintSolution R (c₁ + c₂) I (υ₁ + υ₂) (τ₁ + τ₂) := by
  rw [isConstraintSolution_def] at h₁ h₂ ⊢
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
    show R.UBlock d *ᵥ υ₁ + R.UBlock d *ᵥ υ₂ +
        (R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ₁) + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ₂)) =
      (R.UBlock d *ᵥ υ₁ + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ₁)) +
        (R.UBlock d *ᵥ υ₂ + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ₂)) by abel,
    vecRestrict_add, h₁, h₂, map_add, vecRestrict_add, neg_add]
theorem isConstraintSolution_smul {d : ℤ}
    {R : ChainReductionData (simplicialMatrixChainComplex Δ D)} (a : D) {c : ChainModule Δ D d}
    {I : Set (Fin (simplexCard Δ d))} {υ : Fin (R.nU d) → D} {τ : Fin (R.nT d) → D}
    (h : IsConstraintSolution R c I υ τ) : IsConstraintSolution R (a • c) I (a • υ) (a • τ) := by
  rw [isConstraintSolution_def] at h ⊢
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, vecRestrict_smul, h,
    map_smul, vecRestrict_smul, smul_neg]
theorem isConstraintSolution_anti_set {d : ℤ}
    {R : ChainReductionData (simplicialMatrixChainComplex Δ D)} {c : ChainModule Δ D d}
    {I₁ I₂ : Set (Fin (simplexCard Δ d))} (hsub : I₁ ⊆ I₂)
    {υ : Fin (R.nU d) → D} {τ : Fin (R.nT d) → D} (h : IsConstraintSolution R c I₂ υ τ) :
    IsConstraintSolution R c I₁ υ τ := by
  rw [isConstraintSolution_iff_forall] at h ⊢; exact fun i hi ↦ h i (hsub hi)
@[simp] theorem isConstraintSolution_empty {d : ℤ}
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (c : ChainModule Δ D d)
    (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) : IsConstraintSolution R c ∅ υ τ := by
  rw [isConstraintSolution_iff_forall]; intro _ hi; exact False.elim hi
@[simp] theorem constraintSolvable_zero {d : ℤ}
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (I : Set (Fin (simplexCard Δ d))) :
    ConstraintSolvable R (0 : ChainModule Δ D d) I := ⟨0, 0, isConstraintSolution_zero R I⟩
@[simp] theorem constraintSolvable_empty {d : ℤ}
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (c : ChainModule Δ D d) :
    ConstraintSolvable R c ∅ := ⟨0, 0, isConstraintSolution_empty R c 0 0⟩
theorem constraintSolvable_anti_set {d : ℤ}
    {R : ChainReductionData (simplicialMatrixChainComplex Δ D)} {c : ChainModule Δ D d}
    {I₁ I₂ : Set (Fin (simplexCard Δ d))} (hsub : I₁ ⊆ I₂)
    (h : ConstraintSolvable R c I₂) : ConstraintSolvable R c I₁ :=
  let ⟨υ, τ, hs⟩ := h; ⟨υ, τ, isConstraintSolution_anti_set hsub hs⟩

/-- Boundary-invariance of constraint solvability: if `c₂ - c₁ ∈ B_d`, then `S(c₁, I)` is solvable
if and only if `S(c₂, I)` is solvable. -/
theorem constraintSolvable_iff_of_sub_mem_boundarySubmodule {d : ℤ}
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    {c₁ c₂ : ChainModule Δ D d} (hb : c₂ - c₁ ∈ boundarySubmodule Δ D d)
    (I : Set (Fin (simplexCard Δ d))) :
    ConstraintSolvable R c₁ I ↔ ConstraintSolvable R c₂ I := by
  have haux : ∀ {x y : ChainModule Δ D d}, y - x ∈ boundarySubmodule Δ D d →
      ConstraintSolvable R x I → ConstraintSolvable R y I := by
    rintro x y hxy ⟨υ_x, τ_x, hx⟩
    have hb_coord : chainCoordEquiv Δ D d (y - x) ∈
        (simplicialMatrixChainComplex Δ D).boundaries d :=
      (chainCoordEquiv_mem_boundaries_iff Δ D d (y - x)).mpr hxy
    obtain ⟨υ_b, τ_b, hb_eq⟩ := (R.mem_boundaries_iff d _).mp hb_coord
    refine ⟨υ_x - υ_b, τ_x - τ_b, ?_⟩; rw [isConstraintSolution_def] at hx ⊢
    have hy_coord : chainCoordEquiv Δ D d y =
        chainCoordEquiv Δ D d x + (R.UBlock d *ᵥ υ_b + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ_b)) := by
      rw [← hb_eq, ← map_add, add_sub_cancel]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub,
      show R.UBlock d *ᵥ υ_x - R.UBlock d *ᵥ υ_b +
          (R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ_x) - R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ_b)) =
        (R.UBlock d *ᵥ υ_x + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ_x)) -
          (R.UBlock d *ᵥ υ_b + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ_b)) by abel,
      vecRestrict_sub, hx, hy_coord]
    simp only [vecRestrict_add]; abel
  exact ⟨haux hb, haux (by simpa only [neg_sub] using (boundarySubmodule Δ D d).neg_mem hb)⟩

/-- Well-definedness of constraint solvability on homology classes: if `[h] = [z]` in `H_d`, then
`S(h, I)` is solvable if and only if `S(z, I)` is solvable. -/
theorem constraintSolvable_iff_of_homologyMk_eq {d : ℤ}
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    {h z : cycleSubmodule Δ D d} (heq : homologyMk Δ D d h = homologyMk Δ D d z)
    (I : Set (Fin (simplexCard Δ d))) :
    ConstraintSolvable R h.1 I ↔ ConstraintSolvable R z.1 I :=
  constraintSolvable_iff_of_sub_mem_boundarySubmodule R (homologyMk_eq_iff.mp heq.symm) I

/-- Threshold index subset `I(ℓ) = {i ∈ Fin n_d | σ^d_i ∈ μ^{≱ ℓ}}` of simplices whose membership
grade in `μ` is not at least `ℓ`. -/
noncomputable def thresholdIndexSet (μ : LFuzzySubcomplex Δ L) (d : ℤ) (ℓ : L) :
    Set (Fin (simplexCard Δ d)) :=
  {i : Fin (simplexCard Δ d) | ¬ (ℓ ≤ μ (Simplex.toFace (simplexEnum Δ d i)))}
lemma thresholdIndexSet_def (μ : LFuzzySubcomplex Δ L) (d : ℤ) (ℓ : L) : thresholdIndexSet μ d ℓ =
    {i : Fin (simplexCard Δ d) | ¬ (ℓ ≤ μ (Simplex.toFace (simplexEnum Δ d i)))} := rfl
@[simp, grind =] lemma mem_thresholdIndexSet_iff (μ : LFuzzySubcomplex Δ L) (d : ℤ) (ℓ : L)
    (i : Fin (simplexCard Δ d)) :
    i ∈ thresholdIndexSet μ d ℓ ↔ ¬ (ℓ ≤ μ (Simplex.toFace (simplexEnum Δ d i))) := Iff.rfl
@[simp] theorem thresholdIndexSet_bot (μ : LFuzzySubcomplex Δ L) (d : ℤ) :
    thresholdIndexSet μ d ⊥ = ∅ := by ext i; simp
theorem thresholdIndexSet_mono (μ : LFuzzySubcomplex Δ L) (d : ℤ) {ℓ₁ ℓ₂ : L} (h : ℓ₁ ≤ ℓ₂) :
    thresholdIndexSet μ d ℓ₁ ⊆ thresholdIndexSet μ d ℓ₂ := fun _ hi h₂ ↦ hi (h.trans h₂)

/-- Boundary-perturbed $d$-cycle `z ≈ h + (υ, τ)` in `[h]` with coordinate vector
`h^Δ + U_d υ + T_d A_d τ`. -/
noncomputable def perturbedCycle {d : ℤ}
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (h : cycleSubmodule Δ D d)
    (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) : cycleSubmodule Δ D d :=
  ⟨h.1 + (chainCoordEquiv Δ D d).symm (R.UBlock d *ᵥ υ + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ)), by
    refine (cycleSubmodule Δ D d).add_mem h.2 (boundarySubmodule_le_cycleSubmodule Δ D d ?_)
    rw [← chainCoordEquiv_mem_boundaries_iff Δ D d, LinearEquiv.apply_symm_apply,
      R.mem_boundaries_iff]; exact ⟨υ, τ, rfl⟩⟩
@[simp, grind =] theorem chainCoordEquiv_perturbedCycle {d : ℤ}
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (h : cycleSubmodule Δ D d)
    (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) :
    chainCoordEquiv Δ D d (perturbedCycle R h υ τ).1 =
      chainCoordEquiv Δ D d h.1 + (R.UBlock d *ᵥ υ + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ)) := by
  simp [perturbedCycle]
@[simp, grind =] theorem homologyMk_perturbedCycle {d : ℤ}
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (h : cycleSubmodule Δ D d)
    (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) :
    homologyMk Δ D d (perturbedCycle R h υ τ) = homologyMk Δ D d h := by
  rw [homologyMk_eq_iff]
  change (h.1 + (chainCoordEquiv Δ D d).symm
      (R.UBlock d *ᵥ υ + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ))) - h.1 ∈ boundarySubmodule Δ D d
  rw [add_sub_cancel_left, ← chainCoordEquiv_mem_boundaries_iff Δ D d,
    LinearEquiv.apply_symm_apply, R.mem_boundaries_iff]; exact ⟨υ, τ, rfl⟩

/-- Threshold constraint characterization: `(υ, τ)` solves `S(h, I(ℓ))` if and only if the
boundary-perturbed $d$-cycle `z ≈ h + (υ, τ)` satisfies `ℓ ≤ κ_d(z)`. -/
theorem isConstraintSolution_thresholdIndexSet_iff {d : ℤ}
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (h : cycleSubmodule Δ D d) (ℓ : L) (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) :
    IsConstraintSolution R h.1 (thresholdIndexSet μ d ℓ) υ τ ↔
      ℓ ≤ fuzzyChains μ D d (perturbedCycle R h υ τ).1 := by
  rw [isConstraintSolution_iff_forall, fuzzyChains_apply]; constructor
  · intro hsol; refine le_iInf₂ fun s hs ↦ ?_; by_contra hnot
    let i : Fin (simplexCard Δ d) := (simplexEnum Δ d).symm s
    have hsi : simplexEnum Δ d i = s := (simplexEnum Δ d).apply_symm_apply s
    have hi : i ∈ thresholdIndexSet μ d ℓ := by rw [mem_thresholdIndexSet_iff, hsi]; exact hnot
    have hcoord := congrFun (chainCoordEquiv_perturbedCycle R h υ τ) i
    rw [Pi.add_apply, hsol i hi, add_neg_cancel, chainCoordEquiv_apply, hsi] at hcoord
    exact (Finsupp.mem_support_iff.mp hs) hcoord
  · intro hle i hi; rw [mem_thresholdIndexSet_iff] at hi
    have hz0 : (perturbedCycle R h υ τ).1 (simplexEnum Δ d i) = 0 := by
      by_contra hne
      exact hi (hle.trans (iInf₂_le (simplexEnum Δ d i) (Finsupp.mem_support_iff.mpr hne)))
    have hcoord := congrFun (chainCoordEquiv_perturbedCycle R h υ τ) i
    rw [Pi.add_apply, chainCoordEquiv_apply, hz0] at hcoord
    exact eq_neg_of_add_eq_zero_right hcoord.symm

/-- Existential threshold constraint characterization: `S(h, I(ℓ))` is solvable if and only if
`[h]` contains a representative $d$-cycle `z ∈ [h]` with `ℓ ≤ κ_d(z)`. -/
theorem constraintSolvable_thresholdIndexSet_iff {d : ℤ}
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (h : cycleSubmodule Δ D d) (ℓ : L) :
    ConstraintSolvable R h.1 (thresholdIndexSet μ d ℓ) ↔
      ∃ z : cycleSubmodule Δ D d,
        homologyMk Δ D d z = homologyMk Δ D d h ∧ ℓ ≤ fuzzyChains μ D d z.1 := by
  constructor
  · rintro ⟨υ, τ, hsol⟩
    exact ⟨perturbedCycle R h υ τ, homologyMk_perturbedCycle R h υ τ,
      (isConstraintSolution_thresholdIndexSet_iff R μ h ℓ υ τ).mp hsol⟩
  · rintro ⟨z, hz_eq, hle⟩
    have hb_coord : chainCoordEquiv Δ D d (z.1 - h.1) ∈
        (simplicialMatrixChainComplex Δ D).boundaries d :=
      (chainCoordEquiv_mem_boundaries_iff Δ D d (z.1 - h.1)).mpr (homologyMk_eq_iff.mp hz_eq)
    obtain ⟨υ, τ, hb_eq⟩ := (R.mem_boundaries_iff d _).mp hb_coord
    have hz_pert : z = perturbedCycle R h υ τ := by
      apply Subtype.ext; apply (chainCoordEquiv Δ D d).injective
      rw [chainCoordEquiv_perturbedCycle, ← hb_eq, ← map_add, add_sub_cancel]
    rw [hz_pert] at hle
    exact ⟨υ, τ, (isConstraintSolution_thresholdIndexSet_iff R μ h ℓ υ τ).mpr hle⟩

end ConstraintSystems

/-! ### Solvable Submodules $H_d(\ell)$, the Functor $\mathrm{solv}(\eta_d)$, and Cut Recovery -/

section SolvableSubmodules

variable {V D L : Type*} [LinearOrder V] [CommRing D] [CompletelyDistribLattice L]
  {Δ : PreAbstractSimplicialComplex V} [Finite Δ.faces]

/-- The crisp submodule `H_d(ℓ) = {[h] ∈ H_d | S(h, I(ℓ)) is solvable}` of homology classes
admitting a representative cycle whose constraint system at threshold `ℓ` is solvable. -/
noncomputable def solvableSubmodule (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (μ : LFuzzySubcomplex Δ L) (d : ℤ) (ℓ : L) : Submodule D (HomologyModule Δ D d) where
  carrier := {q : HomologyModule Δ D d |
    ∃ h : cycleSubmodule Δ D d, homologyMk Δ D d h = q ∧
      ConstraintSolvable R h.1 (thresholdIndexSet μ d ℓ)}
  zero_mem' := ⟨0, map_zero _, constraintSolvable_zero R _⟩
  add_mem' := by
    rintro _ _ ⟨h₁, rfl, υ₁, τ₁, hs₁⟩ ⟨h₂, rfl, υ₂, τ₂, hs₂⟩
    exact ⟨h₁ + h₂, map_add _ _ _, υ₁ + υ₂, τ₁ + τ₂, isConstraintSolution_add hs₁ hs₂⟩
  smul_mem' := by
    rintro a _ ⟨h, rfl, υ, τ, hs⟩
    exact ⟨a • h, map_smul _ _ _, a • υ, a • τ, isConstraintSolution_smul a hs⟩

/-- Membership of `[h]` in `solvableSubmodule R μ d ℓ` holds if and only if `S(h, I(ℓ))` is
solvable, independently of the chosen cycle representative `h`. -/
@[simp, grind =] theorem homologyMk_mem_solvableSubmodule_iff
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (ℓ : L) (h : cycleSubmodule Δ D d) :
    homologyMk Δ D d h ∈ solvableSubmodule R μ d ℓ ↔
      ConstraintSolvable R h.1 (thresholdIndexSet μ d ℓ) := by
  change (∃ z : cycleSubmodule Δ D d, homologyMk Δ D d z = homologyMk Δ D d h ∧
    ConstraintSolvable R z.1 (thresholdIndexSet μ d ℓ)) ↔ _
  exact ⟨fun ⟨z, hz, hsol⟩ ↦ (constraintSolvable_iff_of_homologyMk_eq R hz _).mp hsol,
    fun hsol ↦ ⟨h, rfl, hsol⟩⟩

/-- Basis-free cycle characterization of `solvableSubmodule`: `q ∈ H_d(ℓ)` if and only if `q` has
a representative cycle `z ∈ Z_d` with `ℓ ≤ κ_d(z)`. -/
theorem mem_solvableSubmodule_iff_exists_cycle
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (ℓ : L) (q : HomologyModule Δ D d) : q ∈ solvableSubmodule R μ d ℓ ↔
      ∃ z : cycleSubmodule Δ D d, homologyMk Δ D d z = q ∧ ℓ ≤ fuzzyChains μ D d z.1 := by
  obtain ⟨h, hh⟩ := homologyMk_surjective Δ D d q
  rw [← hh, homologyMk_mem_solvableSubmodule_iff, constraintSolvable_thresholdIndexSet_iff]

/-- Reduction-data invariance: `solvableSubmodule R μ d ℓ` is independent of `R`. -/
theorem solvableSubmodule_eq
    (R₁ R₂ : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (ℓ : L) : solvableSubmodule R₁ μ d ℓ = solvableSubmodule R₂ μ d ℓ := by
  ext q; rw [mem_solvableSubmodule_iff_exists_cycle, mem_solvableSubmodule_iff_exists_cycle]

@[simp, grind =] theorem solvableSubmodule_bot
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) : solvableSubmodule R μ d ⊥ = ⊤ := by
  rw [eq_top_iff]; intro q _; obtain ⟨h, hh⟩ := homologyMk_surjective Δ D d q
  rw [← hh, homologyMk_mem_solvableSubmodule_iff, thresholdIndexSet_bot]
  exact constraintSolvable_empty R h.1

/-- Antitonicity of solvable homology submodules: `ℓ₁ ≤ ℓ₂ → H_d(ℓ₂) ≤ H_d(ℓ₁)`. -/
theorem solvableSubmodule_anti (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (μ : LFuzzySubcomplex Δ L) (d : ℤ) : Antitone (solvableSubmodule R μ d) := by
  intro ℓ₁ ℓ₂ hle q hq; obtain ⟨h, hh⟩ := homologyMk_surjective Δ D d q
  rw [← hh, homologyMk_mem_solvableSubmodule_iff] at hq ⊢
  exact constraintSolvable_anti_set (thresholdIndexSet_mono μ d hle) hq

/-- The contravariant functor `solv(η_d) : Lᵒᵖ ⥤ Submodule D (HomologyModule Δ D d)` sending each
threshold `ℓ` to `H_d(ℓ)`. -/
noncomputable def solvFunctor (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (μ : LFuzzySubcomplex Δ L) (d : ℤ) :
    CategoryTheory.Functor Lᵒᵖ (Submodule D (HomologyModule Δ D d)) where
  obj ℓ := solvableSubmodule R μ d (Opposite.unop ℓ)
  map f := CategoryTheory.homOfLE (solvableSubmodule_anti R μ d (CategoryTheory.leOfHom f.unop))
@[simp, grind =] lemma solvFunctor_obj (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (μ : LFuzzySubcomplex Δ L) (d : ℤ) (ℓ : Lᵒᵖ) :
    (solvFunctor R μ d).obj ℓ = solvableSubmodule R μ d (Opposite.unop ℓ) := rfl

/-- Join bound for solvable submodules: `H_d(sSup S) ≤ ⨅ ℓ ∈ S, H_d(ℓ)`. -/
theorem solvableSubmodule_sSup_le (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (μ : LFuzzySubcomplex Δ L) (d : ℤ) (S : Set L) :
    solvableSubmodule R μ d (sSup S) ≤ ⨅ ℓ ∈ S, solvableSubmodule R μ d ℓ :=
  le_iInf₂ fun ℓ hℓ ↦ solvableSubmodule_anti R μ d (le_sSup (a := ℓ) hℓ)

/-- Set-level join inclusion `H_d(sSup S) ⊆ ⋂ ℓ ∈ S, H_d(ℓ)`. -/
theorem solvableSubmodule_subset_biInter_sSup
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (S : Set L) : (solvableSubmodule R μ d (sSup S) : Set (HomologyModule Δ D d)) ⊆
      ⋂ ℓ ∈ S, (solvableSubmodule R μ d ℓ : Set (HomologyModule Δ D d)) := by
  intro q hq; simp only [Set.mem_iInter, SetLike.mem_coe]
  exact fun ℓ hℓ ↦ solvableSubmodule_anti R μ d (le_sSup (a := ℓ) hℓ) hq

/-- Unconditional meet bound on submodule joins: `(⨆ ℓ ∈ S, H_d(ℓ)) ≤ H_d(sInf S)`. -/
theorem iSup_solvableSubmodule_le_sInf (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (μ : LFuzzySubcomplex Δ L) (d : ℤ) (S : Set L) :
    (⨆ ℓ ∈ S, solvableSubmodule R μ d ℓ) ≤ solvableSubmodule R μ d (sInf S) :=
  iSup₂_le fun ℓ hℓ ↦ solvableSubmodule_anti R μ d (sInf_le (a := ℓ) hℓ)

/-- Unconditional set-union inclusion `(⋃ ℓ ∈ S, H_d(ℓ)) ⊆ H_d(sInf S)` for every `S : Set L`. -/
theorem biUnion_solvableSubmodule_subset_sInf
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (S : Set L) :
    (⋃ ℓ ∈ S, (solvableSubmodule R μ d ℓ : Set (HomologyModule Δ D d))) ⊆
      (solvableSubmodule R μ d (sInf S) : Set (HomologyModule Δ D d)) := by
  rintro q hq; simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hq
  obtain ⟨ℓ, hℓ, hqℓ⟩ := hq; exact solvableSubmodule_anti R μ d (sInf_le (a := ℓ) hℓ) hqℓ

/-- Non-empty intersection meet bound: for non-empty `S : Set L`,
`(⨅ ℓ ∈ S, H_d(ℓ)) ≤ H_d(sInf S)`. -/
theorem iInf_solvableSubmodule_le_sInf_of_nonempty
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) {S : Set L} (hS : S.Nonempty) :
    (⨅ ℓ ∈ S, solvableSubmodule R μ d ℓ) ≤ solvableSubmodule R μ d (sInf S) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := hS
  exact (iInf₂_le ℓ₀ hℓ₀).trans (solvableSubmodule_anti R μ d (sInf_le (a := ℓ₀) hℓ₀))

/-- Non-empty set-intersection inclusion: for non-empty `S : Set L`,
`(⋂ ℓ ∈ S, H_d(ℓ)) ⊆ H_d(sInf S)`. -/
theorem biInter_solvableSubmodule_subset_sInf_of_nonempty
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) {S : Set L} (hS : S.Nonempty) :
    (⋂ ℓ ∈ S, (solvableSubmodule R μ d ℓ : Set (HomologyModule Δ D d))) ⊆
      (solvableSubmodule R μ d (sInf S) : Set (HomologyModule Δ D d)) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := hS; intro q hq; simp only [Set.mem_iInter, SetLike.mem_coe] at hq
  exact solvableSubmodule_anti R μ d (sInf_le (a := ℓ₀) hℓ₀) (hq ℓ₀ hℓ₀)

/-- Empty-subset counterexample on `bichromaticEdgeFuzzySubcomplex`: for `S = ∅`,
`⨅ ℓ ∈ ∅, H_0(ℓ) = ⊤` is not contained in `H_0(sInf ∅) = H_0(⊤) = ⊥` (and likewise at the
carrier-set level `⋂ ℓ ∈ ∅, H_0(ℓ) = Set.univ ⊈ H_0(sInf ∅)`). -/
theorem not_iInf_empty_le_solvableSubmodule_sInf_empty
    (R : ChainReductionData (simplicialMatrixChainComplex bichromaticEdgeComplex ℤ)) :
    ¬ ((⨅ ℓ ∈ (∅ : Set (FreeDistribLattice (Fin 2))),
          solvableSubmodule R bichromaticEdgeFuzzySubcomplex 0 ℓ) ≤
        solvableSubmodule R bichromaticEdgeFuzzySubcomplex 0
          (sInf (∅ : Set (FreeDistribLattice (Fin 2))))) ∧
    ¬ ((⋂ ℓ ∈ (∅ : Set (FreeDistribLattice (Fin 2))),
          (solvableSubmodule R bichromaticEdgeFuzzySubcomplex 0 ℓ :
            Set (HomologyModule bichromaticEdgeComplex ℤ 0))) ⊆
        (solvableSubmodule R bichromaticEdgeFuzzySubcomplex 0
          (sInf (∅ : Set (FreeDistribLattice (Fin 2)))) :
          Set (HomologyModule bichromaticEdgeComplex ℤ 0))) := by
  let q := homologyMk bichromaticEdgeComplex ℤ 0 bichromaticVertexZeroCycle
  have hnot_mem : q ∉ solvableSubmodule R bichromaticEdgeFuzzySubcomplex 0
      (sInf (∅ : Set (FreeDistribLattice (Fin 2)))) := by
    intro hmem
    have hle : (⊤ : FreeDistribLattice (Fin 2)) ≤
        FreeDistribLattice.gen (0 : Fin 2) ⊔ FreeDistribLattice.gen 1 := by
      rw [← bichromaticEdgeZeroHomology_eq.1, fuzzyHomologyOnH_apply_eq_biSup_fuzzyChains]
      rw [sInf_empty, mem_solvableSubmodule_iff_exists_cycle] at hmem
      obtain ⟨z, hz, htop⟩ := hmem
      exact htop.trans (le_iSup_of_le z (le_iSup_of_le hz le_rfl))
    exact not_le_of_gt FreeDistribLattice.covBy_sup_top_fin2.lt hle
  exact ⟨fun hle ↦ hnot_mem (hle (by simp)), fun hsub ↦ hnot_mem (hsub (by simp))⟩

/-- Finite-value formula for $L$-fuzzy simplicial homology: for every `q ∈ H_d`,
`η_d(q) = sSup {ℓ ∈ L(κ_d) | q ∈ H_d(ℓ)}`. -/
theorem fuzzyHomologyOnH_eq_sSup_solvableSubmodule
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) (q : HomologyModule Δ D d) :
    fuzzyHomologyOnH μ D d hfull h0 q =
      sSup {ℓ ∈ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet |
        q ∈ solvableSubmodule R μ d ℓ} := by
  rw [fuzzyHomologyOnH_apply_eq_biSup_fuzzyChains]; refine le_antisymm ?_ ?_
  · refine iSup_le fun z ↦ iSup_le fun hz ↦ le_sSup ⟨⟨z.1, rfl⟩, ?_⟩
    rw [mem_solvableSubmodule_iff_exists_cycle]; exact ⟨z, hz, le_rfl⟩
  · refine sSup_le ?_; rintro ℓ ⟨_, hq⟩
    rw [mem_solvableSubmodule_iff_exists_cycle] at hq; obtain ⟨z, hz, hle⟩ := hq
    exact hle.trans (le_iSup_of_le z (le_iSup_of_le hz le_rfl))

/-- Submodule containment `H_d(ℓ) ≤ η_d^{≥ ℓ}` for every threshold `ℓ : L`. -/
theorem solvableSubmodule_le_cutSubmodule
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) (ℓ : L) :
    solvableSubmodule R μ d ℓ ≤ (fuzzyHomologyOnH μ D d hfull h0).cutSubmodule ℓ := by
  intro q hq
  rw [LFuzzySubmodule.mem_cutSubmodule_iff, fuzzyHomologyOnH_apply_eq_biSup_fuzzyChains]
  rw [mem_solvableSubmodule_iff_exists_cycle] at hq; obtain ⟨z, hz, hle⟩ := hq
  exact hle.trans (le_iSup_of_le z (le_iSup_of_le hz le_rfl))

/-- Set-level containment `H_d(ℓ) ⊆ η_d^{≥ ℓ}` for every threshold `ℓ : L`. -/
theorem solvableSubmodule_subset_weakCut
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) (ℓ : L) :
    (solvableSubmodule R μ d ℓ : Set (HomologyModule Δ D d)) ⊆
      (fuzzyHomologyOnH μ D d hfull h0).toLFuzzySet.weakCut ℓ :=
  solvableSubmodule_le_cutSubmodule R μ d hfull h0 ℓ

/-- Natural transformation `solv(η_d) ⟶ cut(η_d)` witnessing `H_d(ℓ) ≤ η_d^{≥ ℓ}` across `Lᵒᵖ`. -/
noncomputable def solvToCutNatTrans
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) :
    solvFunctor R μ d ⟶ (fuzzyHomologyOnH μ D d hfull h0).cutSubmoduleFunctor where
  app ℓ := CategoryTheory.homOfLE
    (solvableSubmodule_le_cutSubmodule R μ d hfull h0 (Opposite.unop ℓ))

/-- Reconstruction of every level cut `η_d^{≥ ℓ}` from `{H_d(s) | s ∈ L(κ_d)}` via unions of
intersections over join-dominating subsets `S ⊆ L(κ_d)`. -/
theorem weakCut_fuzzyHomologyOnH_eq_biUnion_biInter
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) (ℓ : L) :
    (fuzzyHomologyOnH μ D d hfull h0).toLFuzzySet.weakCut ℓ =
      ⋃ (S : Set L)
        (_ : S ⊆ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet ∧ ℓ ≤ sSup S),
        ⋂ s ∈ S, (solvableSubmodule R μ d s : Set (HomologyModule Δ D d)) := by
  ext q
  simp only [FuzzySet.LFuzzySet.mem_weakCut_iff, Set.mem_iUnion, Set.mem_iInter, SetLike.mem_coe,
    exists_prop]
  let S_q : Set L :=
    {s ∈ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet | q ∈ solvableSubmodule R μ d s}
  constructor
  · intro hℓ
    rw [fuzzyHomologyOnH_eq_sSup_solvableSubmodule R μ d hfull h0 q] at hℓ
    exact ⟨S_q, ⟨fun _ hs ↦ hs.1, hℓ⟩, fun _ hs ↦ hs.2⟩
  · rintro ⟨S, ⟨hS_sub, hℓ_le⟩, hqS⟩
    rw [fuzzyHomologyOnH_eq_sSup_solvableSubmodule R μ d hfull h0 q]
    exact hℓ_le.trans (sSup_le_sSup fun s hs ↦ ⟨hS_sub hs, hqS s hs⟩)

end SolvableSubmodules

/-! ### Totally Ordered CDL Simplification of Level Cuts -/

section TotallyOrderedSimplification

private lemma sSup_mem_of_finite_nonempty' {L' : Type*} [CompleteLinearOrder L'] {S : Set L'}
    (hfin : S.Finite) (hne : S.Nonempty) : sSup S ∈ S := by
  classical
  suffices ∀ F : Finset L', F.Nonempty → sSup (F : Set L') ∈ (F : Set L') by
    simpa only [Set.Finite.coe_toFinset] using this hfin.toFinset (hfin.toFinset_nonempty.mpr hne)
  intro F; induction F using Finset.induction with
  | empty => intro h; exact (Finset.not_nonempty_empty h).elim
  | insert a F _ ih =>
    intro _; rcases F.eq_empty_or_nonempty with rfl | hF; · simp
    rw [Finset.coe_insert, sSup_insert]
    rcases le_total a (sSup (F : Set L')) with hle | hle
    · rw [sup_eq_right.mpr hle]; exact Set.mem_insert_of_mem a (ih hF)
    · rw [sup_eq_left.mpr hle]; exact Set.mem_insert a _

private lemma sInf_mem_of_finite_nonempty' {L' : Type*} [CompleteLinearOrder L'] {S : Set L'}
    (hfin : S.Finite) (hne : S.Nonempty) : sInf S ∈ S := by
  let S' : Set L'ᵒᵈ := OrderDual.ofDual ⁻¹' S
  exact sSup_mem_of_finite_nonempty' (S := S') hfin hne

section UnorderedChainSlices
variable {V L' : Type*} [CompleteLinearOrder L'] {Δ : PreAbstractSimplicialComplex V}

/-- The upper chain-value slice `{s ∈ L(κ_d) | ℓ ≤ s}` is always non-empty (`κ_d(0) = ⊤`). -/
theorem nonempty_fuzzyChains_ge (μ : LFuzzySubcomplex Δ L') (D : Type*) [CommRing D] (d : ℤ)
    (ℓ : L') : {s ∈ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet | ℓ ≤ s}.Nonempty :=
  ⟨⊤, ⟨0, (fuzzyChains μ D d).map_zero⟩, le_top⟩

/-- For a finite simplicial complex, `{s ∈ L(κ_d) | ℓ ≤ s}` is finite for every `ℓ : L'`. -/
theorem finite_fuzzyChains_ge [Finite Δ.faces] (μ : LFuzzySubcomplex Δ L') (D : Type*)
    [CommRing D] (d : ℤ) (ℓ : L') :
    {s ∈ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet | ℓ ≤ s}.Finite :=
  (finite_fuzzyValueSet_fuzzyChains μ D d).subset fun _ hs ↦ hs.1

/-- Over a complete linear order `L'`, `t = sInf {s ∈ L(κ_d) | ℓ ≤ s}` belongs to
`{s ∈ L(κ_d) | ℓ ≤ s}`. -/
theorem sInf_mem_fuzzyChains_ge [Finite Δ.faces] (μ : LFuzzySubcomplex Δ L') (D : Type*)
    [CommRing D] (d : ℤ) (ℓ : L') :
    sInf {s ∈ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet | ℓ ≤ s} ∈
      {s ∈ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet | ℓ ≤ s} :=
  sInf_mem_of_finite_nonempty' (finite_fuzzyChains_ge μ D d ℓ) (nonempty_fuzzyChains_ge μ D d ℓ)

end UnorderedChainSlices

section OrderedHomologySlices
variable {V D L' : Type*} [LinearOrder V] [CommRing D] [CompleteLinearOrder L']
  {Δ : PreAbstractSimplicialComplex V} [Finite Δ.faces]

/-- First totally ordered simplification of `η_d^{≥ ℓ}`:
`η_d^{≥ ℓ} = ⋃ (S ⊆ L(κ_d), ℓ ≤ sSup S), H_d(sSup S)`. -/
theorem weakCut_fuzzyHomologyOnH_eq_biUnion_sSup_of_completeLinearOrder
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L')
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L')) (ℓ : L') :
    (fuzzyHomologyOnH μ D d hfull h0).toLFuzzySet.weakCut ℓ =
      ⋃ (S : Set L') (_ : S ⊆ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet ∧ ℓ ≤ sSup S),
        (solvableSubmodule R μ d (sSup S) : Set (HomologyModule Δ D d)) := by
  rw [weakCut_fuzzyHomologyOnH_eq_biUnion_biInter R μ d hfull h0 ℓ]
  ext q; simp only [Set.mem_iUnion, Set.mem_iInter, SetLike.mem_coe, exists_prop]; constructor
  · rintro ⟨S, ⟨hS_sub, hℓ_le⟩, hqS⟩; refine ⟨S, ⟨hS_sub, hℓ_le⟩, ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [sSup_empty, solvableSubmodule_bot]; exact Submodule.mem_top
    · exact hqS (sSup S)
        (sSup_mem_of_finite_nonempty' ((finite_fuzzyValueSet_fuzzyChains μ D d).subset hS_sub) hne)
  · rintro ⟨S, hS, hq⟩
    exact ⟨S, hS, fun s hs ↦ solvableSubmodule_anti R μ d (le_sSup (a := s) hs) hq⟩

/-- Singleton reduction of `η_d^{≥ ℓ}` over a complete linear order:
`η_d^{≥ ℓ} = ⋃ (s ∈ L(κ_d)) (_ : ℓ ≤ s), H_d(s)`. -/
theorem weakCut_fuzzyHomologyOnH_eq_biUnion_of_completeLinearOrder
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L')
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L')) (ℓ : L') :
    (fuzzyHomologyOnH μ D d hfull h0).toLFuzzySet.weakCut ℓ =
      ⋃ (s ∈ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet) (_ : ℓ ≤ s),
        (solvableSubmodule R μ d s : Set (HomologyModule Δ D d)) := by
  ext q; simp only [FuzzySet.LFuzzySet.mem_weakCut_iff, Set.mem_iUnion, SetLike.mem_coe,
    exists_prop]; constructor
  · intro hℓ
    let S_q : Set L' :=
      {s ∈ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet | q ∈ solvableSubmodule R μ d s}
    obtain ⟨h, hh⟩ := homologyMk_surjective Δ D d q
    have hne : S_q.Nonempty := by
      refine ⟨fuzzyChains μ D d h.1, ⟨h.1, rfl⟩, ?_⟩
      rw [mem_solvableSubmodule_iff_exists_cycle]; exact ⟨h, hh, le_rfl⟩
    have hmem : sSup S_q ∈ S_q := sSup_mem_of_finite_nonempty'
      ((finite_fuzzyValueSet_fuzzyChains μ D d).subset fun _ hs ↦ hs.1) hne
    rw [fuzzyHomologyOnH_eq_sSup_solvableSubmodule R μ d hfull h0] at hℓ
    exact ⟨sSup S_q, hmem.1, hℓ, hmem.2⟩
  · rintro ⟨s, _, hℓs, hqs⟩
    exact hℓs.trans (solvableSubmodule_le_cutSubmodule R μ d hfull h0 s hqs)

/-- Exact single-threshold formula over a complete linear order:
`η_d^{≥ ℓ} = H_d(sInf {s ∈ L(κ_d) | ℓ ≤ s})`. -/
theorem weakCut_fuzzyHomologyOnH_eq_solvableSubmodule_sInf
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L')
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L')) (ℓ : L') :
    (fuzzyHomologyOnH μ D d hfull h0).toLFuzzySet.weakCut ℓ =
      (solvableSubmodule R μ d
        (sInf {s ∈ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet | ℓ ≤ s}) :
        Set (HomologyModule Δ D d)) := by
  rw [weakCut_fuzzyHomologyOnH_eq_biUnion_of_completeLinearOrder R μ d hfull h0 ℓ]
  let T : Set L' := {s ∈ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet | ℓ ≤ s}
  have ht_mem : sInf T ∈ T := sInf_mem_fuzzyChains_ge μ D d ℓ
  ext q; simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]
  exact ⟨fun ⟨s, hs, hℓs, hqs⟩ ↦
      solvableSubmodule_anti R μ d (sInf_le (s := T) (a := s) ⟨hs, hℓs⟩) hqs,
    fun hqt ↦ ⟨sInf T, ht_mem.1, ht_mem.2, hqt⟩⟩

/-- Submodule form of the totally ordered level-cut identity:
`(fuzzyHomologyOnH μ D d hfull h0).cutSubmodule ℓ = H_d(sInf {s ∈ L(κ_d) | ℓ ≤ s})`. -/
theorem cutSubmodule_fuzzyHomologyOnH_eq_solvableSubmodule_sInf
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L')
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L')) (ℓ : L') :
    (fuzzyHomologyOnH μ D d hfull h0).cutSubmodule ℓ =
      solvableSubmodule R μ d
        (sInf {s ∈ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet | ℓ ≤ s}) :=
  SetLike.coe_injective (weakCut_fuzzyHomologyOnH_eq_solvableSubmodule_sInf R μ d hfull h0 ℓ)

end OrderedHomologySlices
end TotallyOrderedSimplification

/-! ### Explicit Computation of $H_d(\ell)$ via Projection of $\ker G_{d, I(\ell)}$ -/

section KernelProjection
variable {V D L : Type*} [LinearOrder V] [CommRing D] [CompletelyDistribLattice L]
  {Δ : PreAbstractSimplicialComplex V} [Finite Δ.faces]

/-- Cycle-generator submatrix `G_d = (U_d | T_d | F_d)` obtained from `M_DH d` by omitting the
non-cycle block `R_d`. -/
noncomputable def GMatrix (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ) :
    Matrix (Fin (simplexCard Δ d)) (Fin (R.nU d) ⊕ Fin (R.nT d) ⊕ Fin (R.nF d)) D :=
  Matrix.fromCols (R.UBlock d) (Matrix.fromCols (R.TBlock d) (R.FBlock d))
lemma GMatrix_def (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ) :
    GMatrix R d = Matrix.fromCols (R.UBlock d) (Matrix.fromCols (R.TBlock d) (R.FBlock d)) := rfl
@[simp, grind =] theorem GMatrix_mulVec_sumElim
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ)
    (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) (φ : Fin (R.nF d) → D) :
    GMatrix R d *ᵥ Sum.elim υ (Sum.elim τ φ) =
      R.UBlock d *ᵥ υ + R.TBlock d *ᵥ τ + R.FBlock d *ᵥ φ := by
  rw [GMatrix_def, Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim, add_assoc]

/-- Row-restricted cycle-generator matrix `G_{d, I(ℓ)} = (U_d | T_d | F_d)_{I(ℓ)}`. -/
noncomputable def GSubmatrix (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (μ : LFuzzySubcomplex Δ L) (d : ℤ) (ℓ : L) :
    Matrix (thresholdIndexSet μ d ℓ) (Fin (R.nU d) ⊕ Fin (R.nT d) ⊕ Fin (R.nF d)) D :=
  rowSubmatrix (GMatrix R d) (thresholdIndexSet μ d ℓ)
lemma GSubmatrix_def (R : ChainReductionData (simplicialMatrixChainComplex Δ D))
    (μ : LFuzzySubcomplex Δ L) (d : ℤ) (ℓ : L) :
    GSubmatrix R μ d ℓ = rowSubmatrix (GMatrix R d) (thresholdIndexSet μ d ℓ) := rfl
@[simp, grind =] theorem GSubmatrix_mulVec_sumElim
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (ℓ : L) (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) (φ : Fin (R.nF d) → D) :
    GSubmatrix R μ d ℓ *ᵥ Sum.elim υ (Sum.elim τ φ) =
      vecRestrict (R.UBlock d *ᵥ υ + R.TBlock d *ᵥ τ + R.FBlock d *ᵥ φ)
        (thresholdIndexSet μ d ℓ) := by
  rw [GSubmatrix_def, rowSubmatrix_mulVec, GMatrix_mulVec_sumElim]

/-- Coordinate `D`-linear equivalence between product triples `(υ, τ, φ)` and sum-indexed vectors
on `Fin (R.nU d) ⊕ Fin (R.nT d) ⊕ Fin (R.nF d)`. -/
def utfCoordEquiv (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ) :
    ((Fin (R.nU d) → D) × (Fin (R.nT d) → D) × (Fin (R.nF d) → D)) ≃ₗ[D]
      (Fin (R.nU d) ⊕ Fin (R.nT d) ⊕ Fin (R.nF d) → D) where
  toFun p := Sum.elim p.1 (Sum.elim p.2.1 p.2.2)
  invFun ξ := (ξ ∘ Sum.inl, ξ ∘ Sum.inr ∘ Sum.inl, ξ ∘ Sum.inr ∘ Sum.inr)
  map_add' _ _ := by ext (_ | _ | _) <;> rfl
  map_smul' _ _ := by ext (_ | _ | _) <;> rfl
  left_inv _ := rfl
  right_inv _ := by ext (_ | _ | _) <;> rfl
@[simp, grind =] lemma utfCoordEquiv_apply
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ)
    (p : (Fin (R.nU d) → D) × (Fin (R.nT d) → D) × (Fin (R.nF d) → D)) :
    utfCoordEquiv R d p = Sum.elim p.1 (Sum.elim p.2.1 p.2.2) := rfl
@[simp, grind =] lemma utfCoordEquiv_symm_apply
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ)
    (ξ : Fin (R.nU d) ⊕ Fin (R.nT d) ⊕ Fin (R.nF d) → D) :
    (utfCoordEquiv R d).symm ξ = (ξ ∘ Sum.inl, ξ ∘ Sum.inr ∘ Sum.inl, ξ ∘ Sum.inr ∘ Sum.inr) := rfl

/-- Projection `(υ, τ, φ) ↦ (π^d(τ), φ)` from `(U, T, F)` cycle coordinates to homology coordinates
`(∀ i : Fin n_T, D ⧸ (a^d_i)) × (Fin n_F → D)`. -/
noncomputable def cycleCoordProj
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ) :
    ((Fin (R.nU d) → D) × (Fin (R.nT d) → D) × (Fin (R.nF d) → D)) →ₗ[D]
      (∀ i : Fin (R.nT d), D ⧸ Ideal.span {R.torsionFactors d i}) × (Fin (R.nF d) → D) where
  toFun p := (fun i ↦ Ideal.Quotient.mk (Ideal.span {R.torsionFactors d i}) (p.2.1 i), p.2.2)
  map_add' _ _ := by ext <;> simp
  map_smul' s x := by
    ext i; · dsimp; rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
    · simp
@[simp, grind =] lemma cycleCoordProj_apply
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ)
    (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) (φ : Fin (R.nF d) → D) :
    cycleCoordProj R d (υ, τ, φ) =
      (fun i ↦ Ideal.Quotient.mk (Ideal.span {R.torsionFactors d i}) (τ i), φ) := rfl

section Domain
variable [IsDomain D]

/-- Linear isomorphism `((Fin n_U → D) × (Fin n_T → D) × (Fin n_F → D)) ≃ₗ[D] cycleSubmodule Δ D d`
identifying `(υ, τ, φ)` with the $d$-cycle `z` satisfying `z^Δ = U_d υ + T_d τ + F_d φ`. -/
noncomputable def cycleOfBlockCoords
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ) :
    ((Fin (R.nU d) → D) × (Fin (R.nT d) → D) × (Fin (R.nF d) → D)) ≃ₗ[D]
      cycleSubmodule Δ D d where
  toFun p :=
    ⟨(chainCoordEquiv Δ D d).symm
        (R.UBlock d *ᵥ p.1 + R.TBlock d *ᵥ p.2.1 + R.FBlock d *ᵥ p.2.2), by
      rw [← chainCoordEquiv_mem_cycles_iff Δ D d, LinearEquiv.apply_symm_apply, R.mem_cycles_iff]
      exact ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
  invFun z :=
    let q := (R.fourBlockEquiv d).symm ((R.equivΔOfH d).symm (chainCoordEquiv Δ D d z.1))
    (q.1, q.2.1, q.2.2.2)
  map_add' p₁ p₂ := by
    ext1; dsimp; rw [← map_add]; congr 1
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]; abel
  map_smul' a p := by
    ext1; dsimp; rw [← map_smul]; congr 1
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add, smul_add]
  left_inv p := by
    rcases p with ⟨υ, τ, φ⟩
    have hpack : R.UBlock d *ᵥ υ + R.TBlock d *ᵥ τ + R.FBlock d *ᵥ φ =
        R.equivΔOfH d (R.fourBlockEquiv d (υ, τ, 0, φ)) := by
      change _ = (R.M_DH d : Matrix (Fin (simplexCard Δ d)) (Fin (simplexCard Δ d)) D) *ᵥ
        R.packCoords d υ τ 0 φ
      rw [R.M_DH_mulVec_packCoords, Matrix.mulVec_zero, add_zero]
    dsimp; rw [LinearEquiv.apply_symm_apply, hpack, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
  right_inv z := by
    have hz_mem : chainCoordEquiv Δ D d z.1 ∈ (simplicialMatrixChainComplex Δ D).cycles d :=
      (chainCoordEquiv_mem_cycles_iff Δ D d z.1).mpr z.2
    obtain ⟨υ, τ, φ, hz_eq⟩ := (R.mem_cycles_iff d _).mp hz_mem
    have hpack : chainCoordEquiv Δ D d z.1 = R.equivΔOfH d (R.fourBlockEquiv d (υ, τ, 0, φ)) := by
      change _ = (R.M_DH d : Matrix (Fin (simplexCard Δ d)) (Fin (simplexCard Δ d)) D) *ᵥ
        R.packCoords d υ τ 0 φ
      rw [R.M_DH_mulVec_packCoords, Matrix.mulVec_zero, add_zero, hz_eq]
    ext1; dsimp; rw [hpack, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    dsimp; rw [← hz_eq, LinearEquiv.symm_apply_apply]
@[simp, grind =] theorem chainCoordEquiv_cycleOfBlockCoords
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ)
    (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) (φ : Fin (R.nF d) → D) :
    chainCoordEquiv Δ D d (cycleOfBlockCoords R d (υ, τ, φ)).1 =
      R.UBlock d *ᵥ υ + R.TBlock d *ᵥ τ + R.FBlock d *ᵥ φ :=
  (chainCoordEquiv Δ D d).apply_symm_apply _
@[simp] theorem simplicialHomologyEquiv_cycleOfBlockCoords
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (d : ℤ)
    (p : (Fin (R.nU d) → D) × (Fin (R.nT d) → D) × (Fin (R.nF d) → D)) :
    simplicialHomologyEquiv R d (homologyMk Δ D d (cycleOfBlockCoords R d p)) =
      cycleCoordProj R d p :=
  simplicialHomologyEquiv_mk_of_blocks R d (cycleOfBlockCoords R d p) p.1 p.2.1 p.2.2
    (chainCoordEquiv_cycleOfBlockCoords R d p.1 p.2.1 p.2.2)

/-- Kernel projection characterization of `H_d(ℓ)`: a homology class `q ∈ H_d` belongs to
`solvableSubmodule R μ d ℓ` if and only if it is represented by a $d$-cycle `z ≈ (υ, τ, φ)` whose
coordinate vector `(υ, τ, φ)ᵀ` lies in `ker G_{d, I(ℓ)}`. -/
theorem mem_solvableSubmodule_iff_ker_GSubmatrix
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (ℓ : L) (q : HomologyModule Δ D d) :
    q ∈ solvableSubmodule R μ d ℓ ↔
      ∃ (z : cycleSubmodule Δ D d) (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D)
        (φ : Fin (R.nF d) → D), homologyMk Δ D d z = q ∧
          chainCoordEquiv Δ D d z.1 = R.UBlock d *ᵥ υ + R.TBlock d *ᵥ τ + R.FBlock d *ᵥ φ ∧
          GSubmatrix R μ d ℓ *ᵥ Sum.elim υ (Sum.elim τ φ) = 0 := by
  constructor
  · intro hq
    obtain ⟨h, rfl⟩ := homologyMk_surjective Δ D d q
    have hh_cyc : chainCoordEquiv Δ D d h.1 ∈ (simplicialMatrixChainComplex Δ D).cycles d :=
      (chainCoordEquiv_mem_cycles_iff Δ D d h.1).mpr h.2
    obtain ⟨υ, τ, φ, hh_eq⟩ := (R.mem_cycles_iff d _).mp hh_cyc
    obtain ⟨υ_h, τ_h, hsol⟩ := (homologyMk_mem_solvableSubmodule_iff R μ d ℓ h).mp hq
    let υ' : Fin (R.nU d) → D := υ + υ_h
    let τ' : Fin (R.nT d) → D := τ + R.torsionDiag d *ᵥ τ_h
    let z : cycleSubmodule Δ D d := cycleOfBlockCoords R d (υ', τ', φ)
    have hz_coord : chainCoordEquiv Δ D d z.1 =
        R.UBlock d *ᵥ υ' + R.TBlock d *ᵥ τ' + R.FBlock d *ᵥ φ :=
      chainCoordEquiv_cycleOfBlockCoords R d υ' τ' φ
    have hz_add : chainCoordEquiv Δ D d z.1 = chainCoordEquiv Δ D d h.1 +
        (R.UBlock d *ᵥ υ_h + R.TBlock d *ᵥ (R.torsionDiag d *ᵥ τ_h)) := by
      rw [hz_coord, hh_eq]; dsimp [υ', τ']; rw [Matrix.mulVec_add, Matrix.mulVec_add]; abel
    have hz_pert : z = perturbedCycle R h υ_h τ_h := by
      apply Subtype.ext; apply (chainCoordEquiv Δ D d).injective
      rw [chainCoordEquiv_perturbedCycle, hz_add]
    rw [isConstraintSolution_def] at hsol; refine ⟨z, υ', τ', φ, ?_, hz_coord, ?_⟩
    · rw [hz_pert, homologyMk_perturbedCycle]
    · rw [GSubmatrix_mulVec_sumElim, ← hz_coord, hz_add, vecRestrict_add, hsol, add_neg_cancel]
  · rintro ⟨z, υ, τ, φ, rfl, hz_coord, hker⟩
    rw [homologyMk_mem_solvableSubmodule_iff]; refine ⟨0, 0, ?_⟩
    rw [isConstraintSolution_def, hz_coord,
      (GSubmatrix_mulVec_sumElim R μ d ℓ υ τ φ).symm.trans hker]; simp [Matrix.mulVec_zero]

/-- Submodule equality expressing `solvableSubmodule R μ d ℓ` as the image of `ker G_{d, I(ℓ)}`
under the quotient cycle map `(υ, τ, φ) ↦ [z]`. -/
theorem solvableSubmodule_eq_map_ker_GSubmatrix
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (ℓ : L) : solvableSubmodule R μ d ℓ =
      (LinearMap.ker (GSubmatrix R μ d ℓ).mulVecLin).map ((homologyMk Δ D d).comp
        ((cycleOfBlockCoords R d).toLinearMap.comp (utfCoordEquiv R d).symm.toLinearMap)) := by
  ext q; rw [mem_solvableSubmodule_iff_ker_GSubmatrix, Submodule.mem_map]; constructor
  · rintro ⟨z, υ, τ, φ, rfl, hz_coord, hker⟩; refine ⟨Sum.elim υ (Sum.elim τ φ), hker, ?_⟩
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      utfCoordEquiv_symm_apply]
    have hz_eq : cycleOfBlockCoords R d (υ, τ, φ) = z := by
      apply Subtype.ext; apply (chainCoordEquiv Δ D d).injective
      rw [chainCoordEquiv_cycleOfBlockCoords, hz_coord]
    change homologyMk Δ D d (cycleOfBlockCoords R d (υ, τ, φ)) = homologyMk Δ D d z; rw [hz_eq]
  · rintro ⟨ξ, hξ, rfl⟩; let p := (utfCoordEquiv R d).symm ξ
    have hξ_eq : Sum.elim p.1 (Sum.elim p.2.1 p.2.2) = ξ := (utfCoordEquiv R d).apply_symm_apply ξ
    exact ⟨cycleOfBlockCoords R d p, p.1, p.2.1, p.2.2, rfl,
      chainCoordEquiv_cycleOfBlockCoords R d p.1 p.2.1 p.2.2, by rwa [hξ_eq]⟩

/-- Coordinate-space form of `solvableSubmodule`: under `simplicialHomologyEquiv R d`, the image of
`H_d(ℓ)` in `(∀ i : Fin n_T, D ⧸ (a^d_i)) × (Fin n_F → D)` equals the projection of
`ker G_{d, I(ℓ)}` along `(υ, τ, φ) ↦ (π^d(τ), φ)`. -/
theorem map_solvableSubmodule_simplicialHomologyEquiv
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (ℓ : L) :
    (solvableSubmodule R μ d ℓ).map (simplicialHomologyEquiv R d).toLinearMap =
      (LinearMap.ker (GSubmatrix R μ d ℓ).mulVecLin).map
        ((cycleCoordProj R d).comp (utfCoordEquiv R d).symm.toLinearMap) := by
  rw [solvableSubmodule_eq_map_ker_GSubmatrix, ← Submodule.map_comp]
  congr 1; apply LinearMap.ext; intro ξ
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    simplicialHomologyEquiv_cycleOfBlockCoords]

/-- Pointwise coordinate characterization of `(solvableSubmodule R μ d ℓ).map`: a coordinate pair
`(α, φ)` represents a class in `H_d(ℓ)` if and only if there exist `(υ, τ, φ)` in `ker G_{d, I(ℓ)}`
with `α i = Ideal.Quotient.mk (a^d_i) (τ i)`. -/
theorem mem_map_solvableSubmodule_simplicialHomologyEquiv_iff
    (R : ChainReductionData (simplicialMatrixChainComplex Δ D)) (μ : LFuzzySubcomplex Δ L)
    (d : ℤ) (ℓ : L)
    (x : (∀ i : Fin (R.nT d), D ⧸ Ideal.span {R.torsionFactors d i}) × (Fin (R.nF d) → D)) :
    x ∈ (solvableSubmodule R μ d ℓ).map (simplicialHomologyEquiv R d).toLinearMap ↔
      ∃ (υ : Fin (R.nU d) → D) (τ : Fin (R.nT d) → D) (φ : Fin (R.nF d) → D),
        GSubmatrix R μ d ℓ *ᵥ Sum.elim υ (Sum.elim τ φ) = 0 ∧
          x = (fun i ↦ Ideal.Quotient.mk (Ideal.span {R.torsionFactors d i}) (τ i), φ) := by
  rw [map_solvableSubmodule_simplicialHomologyEquiv, Submodule.mem_map]; constructor
  · rintro ⟨ξ, hξ, rfl⟩; let p := (utfCoordEquiv R d).symm ξ
    have hξ_eq : Sum.elim p.1 (Sum.elim p.2.1 p.2.2) = ξ := (utfCoordEquiv R d).apply_symm_apply ξ
    exact ⟨p.1, p.2.1, p.2.2, by rwa [hξ_eq], rfl⟩
  · rintro ⟨υ, τ, φ, hker, rfl⟩; exact ⟨Sum.elim υ (Sum.elim τ φ), hker, rfl⟩

end Domain
end KernelProjection
end Papers.arxiv_2604_08166
