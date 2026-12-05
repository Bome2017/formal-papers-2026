module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alamgir Hossain, "Study of attractors and
   fractal functions on the product spaces and Dimensional aspects", arXiv:2603.12890,
   https://arxiv.org/abs/2603.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import PaperLib.Topology.MetricSpace.BoxDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.StoppingWords
import PaperLib.Dynamics.IteratedFunctionSystem.SelfSimilarDimension

/-!
# Inhomogeneous Attractors, Orbital Sets, and Fractal Dimensions

Formalization of Sections 2.5, 2.6, and 2.9 (Theorem `doinhomoprsets`) of Alamgir Hossain,
*Study of attractors and fractal functions on the product spaces and Dimensional aspects*,
`arXiv:2603.12890v1`, under standard Lean axioms.

## Main declarations

- `condensationOp`, `condensationOp_def`, `condensationOp_apply`,
  `contractingWith_condensationOp`, `existsUnique_fixedPoint_condensationOp`: constant
  condensation operator $f_0(B) = C$ on $\mathcal{K}(Y)$ as a $0$-contraction with unique fixed
  point $C$.
- `setInhomHutchinsonOp`, `setInhomHutchinsonOp_empty_left`, `inhomHutchinsonOp`,
  `coe_inhomHutchinsonOp`, `lipschitzWith_inhomHutchinsonOp`, `contractingWith_inhomHutchinsonOp`,
  `inhomAttractor`, `inhomAttractor_eq`, `existsUnique_fixedPoint_inhomHutchinsonOp`,
  `tendsto_iterate_inhomHutchinsonOp`, `dist_iterate_inhomHutchinsonOp_le`: inhomogeneous
  Hutchinson operator $W_C(B) = C \cup \bigcup_{i \in \iota} w_i(B)$, its contractivity, and
  unique inhomogeneous attractor $F_C \in \mathcal{K}(Y)$.
- `orbitalSet`, `orbitalSet_eq_iUnion_wordMap`, `iterate_inhomHutchinsonOp_succ_coe`,
  `iterate_inhomHutchinsonOp_coe`, `isClosed_orbitalSet_union_homAttractor`,
  `inhomAttractor_eq_orbitalSet_union_homAttractor`: orbital set $O = C \cup \bigcup_{v \in
  \iota^*} w_v(C)$, inductive expansion of $W_C^n(B)$, and decomposition $F_C = O \cup
  F_{\emptyset}$.
- `dimH_inhomAttractor_eq_max`, `packingDim_inhomAttractor_eq_max`,
  `max_upperBoxDim_le_upperBoxDim_inhomAttractor`,
  `upperBoxDim_inhomAttractor_eq_max_of_isContractingSimilarity_of_pairwiseDisjoint`: Hausdorff,
  packing, and upper box-counting dimension identities for inhomogeneous attractors.

## Source correspondence

- Section 2.5 (`rbhainhatt`, `inhomconstrec`):
  - `condensationOp`, `contractingWith_condensationOp`, `existsUnique_fixedPoint_condensationOp`
  - `setInhomHutchinsonOp`, `setInhomHutchinsonOp_empty_left`, `inhomHutchinsonOp`
  - Theorem `inhomconstrec`: `contractingWith_inhomHutchinsonOp`, `inhomAttractor`,
    `inhomAttractor_eq`, `existsUnique_fixedPoint_inhomHutchinsonOp`,
    `tendsto_iterate_inhomHutchinsonOp`
- Section 2.6 (`Rbhia`):
  - `orbitalSet`, `orbitalSet_eq_iUnion_wordMap`, `iterate_inhomHutchinsonOp_succ_coe`,
    `iterate_inhomHutchinsonOp_coe`
  - Lemma `Rbhia`: `inhomAttractor_eq_orbitalSet_union_homAttractor`
- Section 2.9 (`doinhomoprsets`):
  - Theorem `doinhomoprsets` (1): `dimH_inhomAttractor_eq_max`, `packingDim_inhomAttractor_eq_max`
  - Theorem `doinhomoprsets` (2): `max_upperBoxDim_le_upperBoxDim_inhomAttractor`,
    `upperBoxDim_inhomAttractor_eq_max_of_isContractingSimilarity_of_pairwiseDisjoint`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_12890

open Bornology Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Section 1: Condensation Operator and Inhomogeneous Hutchinson Operator (Section 2.5) -/

section CondensationOperator

/-- The condensation transformation $f_0 : \mathcal{K}(Y) \to \mathcal{K}(Y)$ associated with a
nonempty compact condensation set $C \in \mathcal{K}(Y)$, defined constantly by $f_0(B) = C$ for
all $B \in \mathcal{K}(Y)$. -/
def condensationOp {Y : Type*} [TopologicalSpace Y]
    (C : NonemptyCompacts Y) (_ : NonemptyCompacts Y) : NonemptyCompacts Y :=
  C

/-- Definitional unfolding of `condensationOp`. -/
lemma condensationOp_def {Y : Type*} [TopologicalSpace Y] (C : NonemptyCompacts Y) :
    condensationOp C = fun _ ↦ C :=
  rfl

/-- Evaluation of `condensationOp` at any nonempty compact set $B \in \mathcal{K}(Y)$. -/
@[simp, grind =]
lemma condensationOp_apply {Y : Type*} [TopologicalSpace Y]
    (C B : NonemptyCompacts Y) :
    condensationOp C B = C :=
  rfl

/-- A condensation transformation $f_0(B) = C$ on $\mathcal{K}(Y)$ is a strict contraction with
contractivity factor $0$. -/
theorem contractingWith_condensationOp {Y : Type*} [EMetricSpace Y]
    (C : NonemptyCompacts Y) :
    ContractingWith 0 (condensationOp C) :=
  ⟨zero_lt_one, fun _ _ ↦ by simp⟩

/-- A condensation transformation $f_0(B) = C$ has a unique fixed point in $\mathcal{K}(Y)$, namely
the condensation set $C$ itself. -/
theorem existsUnique_fixedPoint_condensationOp {Y : Type*} [TopologicalSpace Y]
    (C : NonemptyCompacts Y) :
    ∃! B : NonemptyCompacts Y, condensationOp C B = B :=
  ⟨C, rfl, fun _ hB ↦ hB.symm⟩

end CondensationOperator

section InhomogeneousHutchinson

/-- The set-level inhomogeneous Hutchinson operator
$W_C(B) := C \cup \bigcup_{i \in \iota} w_i(B) = C \cup \mathcal{U}_w(B)$ with condensation set
$C \subseteq Y$. -/
def setInhomHutchinsonOp {ι Y : Type*} (w : ι → Y → Y) (C B : Set Y) : Set Y :=
  C ∪ Dynamics.setHutchinsonOp w B

/-- Definitional unfolding of `setInhomHutchinsonOp`. -/
lemma setInhomHutchinsonOp_def {ι Y : Type*} (w : ι → Y → Y) (C : Set Y) :
    setInhomHutchinsonOp w C = fun B ↦ C ∪ Dynamics.setHutchinsonOp w B :=
  rfl

/-- Evaluation of `setInhomHutchinsonOp`. -/
@[simp, grind =]
lemma setInhomHutchinsonOp_apply {ι Y : Type*} (w : ι → Y → Y) (C B : Set Y) :
    setInhomHutchinsonOp w C B = C ∪ Dynamics.setHutchinsonOp w B :=
  rfl

/-- When the condensation set is empty ($C = \emptyset$), `setInhomHutchinsonOp` reduces to the
homogeneous set-level Hutchinson operator `Dynamics.setHutchinsonOp`. -/
lemma setInhomHutchinsonOp_empty_left {ι Y : Type*} (w : ι → Y → Y) (B : Set Y) :
    setInhomHutchinsonOp w ∅ B = Dynamics.setHutchinsonOp w B :=
  empty_union _

/-- The inhomogeneous Hutchinson operator $W_C : \mathcal{K}(Y) \to \mathcal{K}(Y)$ associated
with a finite nonempty continuous IFS $w : \iota \to Y \to Y$ and a nonempty compact condensation
set $C \in \mathcal{K}(Y)$, sending $B \mapsto C \cup \bigcup_{i \in \iota} w_i(B)$. -/
def inhomHutchinsonOp {ι Y : Type*} [Fintype ι] [Nonempty ι] [TopologicalSpace Y]
    (w : ι → Y → Y) (hw : ∀ i, Continuous (w i))
    (C B : NonemptyCompacts Y) : NonemptyCompacts Y :=
  C ⊔ Dynamics.hutchinsonOp w hw B

/-- Definitional unfolding of `inhomHutchinsonOp`. -/
lemma inhomHutchinsonOp_def {ι Y : Type*} [Fintype ι] [Nonempty ι] [TopologicalSpace Y]
    (w : ι → Y → Y) (hw : ∀ i, Continuous (w i)) (C : NonemptyCompacts Y) :
    inhomHutchinsonOp w hw C = fun B ↦ C ⊔ Dynamics.hutchinsonOp w hw B :=
  rfl

/-- Set coercion of `inhomHutchinsonOp w hw C B`. -/
@[simp, norm_cast, grind =]
lemma coe_inhomHutchinsonOp {ι Y : Type*} [Fintype ι] [Nonempty ι] [TopologicalSpace Y]
    (w : ι → Y → Y) (hw : ∀ i, Continuous (w i)) (C B : NonemptyCompacts Y) :
    (inhomHutchinsonOp w hw C B : Set Y) = (C : Set Y) ∪ ⋃ i : ι, w i '' (B : Set Y) :=
  rfl

/-- Agreement between `inhomHutchinsonOp` coerced to `Set Y` and `setInhomHutchinsonOp`. -/
lemma coe_inhomHutchinsonOp_eq_setInhomHutchinsonOp {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Y] (w : ι → Y → Y) (hw : ∀ i, Continuous (w i))
    (C B : NonemptyCompacts Y) :
    (inhomHutchinsonOp w hw C B : Set Y) = setInhomHutchinsonOp w (C : Set Y) (B : Set Y) :=
  rfl

/-- Monotonicity of `inhomHutchinsonOp` in the compact set argument. -/
theorem mono_inhomHutchinsonOp {ι Y : Type*} [Fintype ι] [Nonempty ι] [TopologicalSpace Y]
    (w : ι → Y → Y) (hw : ∀ i, Continuous (w i)) (C : NonemptyCompacts Y) :
    Monotone (inhomHutchinsonOp w hw C) :=
  fun _ _ hAB ↦ sup_le_sup_left (Dynamics.mono_hutchinsonOp w hw hAB) C

/-- For a hyperbolic IFS with contraction factor $r < 1$, `inhomHutchinsonOp` is $r$-Lipschitz on
$\mathcal{K}(Y)$ with respect to the Hausdorff extended metric. -/
theorem lipschitzWith_inhomHutchinsonOp {ι Y : Type*} [Fintype ι] [Nonempty ι] [MetricSpace Y]
    {r : ℝ≥0} {w : ι → Y → Y} (hr : Dynamics.IsHyperbolicIFSWith r w)
    (C : NonemptyCompacts Y) :
    LipschitzWith r (inhomHutchinsonOp w hr.continuous C) := by
  intro A B
  rw [NonemptyCompacts.edist_eq, NonemptyCompacts.edist_eq,
    coe_inhomHutchinsonOp, coe_inhomHutchinsonOp]
  refine hausdorffEDist_union_le.trans ?_
  rw [hausdorffEDist_self, max_eq_right zero_le]
  exact Dynamics.lipschitzWith_hutchinsonOp hr A B

/-- For a hyperbolic IFS with contraction factor $r < 1$, `inhomHutchinsonOp` is a strict
contraction with factor $r$ on $\mathcal{K}(Y)$. -/
theorem contractingWith_inhomHutchinsonOp {ι Y : Type*} [Fintype ι] [Nonempty ι] [MetricSpace Y]
    {r : ℝ≥0} {w : ι → Y → Y} (hr : Dynamics.IsHyperbolicIFSWith r w)
    (C : NonemptyCompacts Y) :
    ContractingWith r (inhomHutchinsonOp w hr.continuous C) :=
  ⟨hr.lt_one, lipschitzWith_inhomHutchinsonOp hr C⟩

section InhomogeneousAttractor

variable {ι Y : Type*} [Fintype ι] [Nonempty ι] [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]

/-- The unique inhomogeneous attractor $F_C \in \mathcal{K}(Y)$ of a hyperbolic IFS
$w : \iota \to Y \to Y$ with condensation set $C \in \mathcal{K}(Y)$ on a nonempty complete
metric space $Y$, defined as the Banach fixed point of `inhomHutchinsonOp`. -/
noncomputable def inhomAttractor {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) : NonemptyCompacts Y :=
  ContractingWith.fixedPoint (inhomHutchinsonOp w hr.continuous C)
    (contractingWith_inhomHutchinsonOp hr C)

/-- Definitional unfolding of `inhomAttractor`. -/
lemma inhomAttractor_def {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    inhomAttractor hr C =
      ContractingWith.fixedPoint (inhomHutchinsonOp w hr.continuous C)
        (contractingWith_inhomHutchinsonOp hr C) :=
  rfl

/-- `inhomAttractor hr C` is a fixed point of `inhomHutchinsonOp w hr.continuous C`. -/
@[simp, grind =]
theorem inhomHutchinsonOp_inhomAttractor {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    inhomHutchinsonOp w hr.continuous C (inhomAttractor hr C) = inhomAttractor hr C :=
  ContractingWith.fixedPoint_isFixedPt (contractingWith_inhomHutchinsonOp hr C)

/-- Set-level self-similarity of the inhomogeneous attractor:
$F_C = C \cup \bigcup_{i \in \iota} w_i(F_C)$. -/
theorem inhomAttractor_eq {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    (inhomAttractor hr C : Set Y) = (C : Set Y) ∪ ⋃ i : ι, w i '' (inhomAttractor hr C : Set Y) :=
  (congr_arg SetLike.coe (inhomHutchinsonOp_inhomAttractor hr C)).symm

/-- Any nonempty compact set $B \in \mathcal{K}(Y)$ satisfying
$B = C \cup \bigcup_{i \in \iota} w_i(B)$ equals `inhomAttractor hr C`. -/
theorem eq_inhomAttractor_of_union_iUnion_eq {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C B : NonemptyCompacts Y)
    (hB : (B : Set Y) = (C : Set Y) ∪ ⋃ i : ι, w i '' (B : Set Y)) :
    B = inhomAttractor hr C :=
  ContractingWith.fixedPoint_unique (contractingWith_inhomHutchinsonOp hr C)
    (NonemptyCompacts.ext hB.symm)

/-- Existence and uniqueness of the fixed point of `inhomHutchinsonOp w hr.continuous C`. -/
theorem existsUnique_fixedPoint_inhomHutchinsonOp {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    ∃! F : NonemptyCompacts Y, inhomHutchinsonOp w hr.continuous C F = F :=
  ⟨inhomAttractor hr C, inhomHutchinsonOp_inhomAttractor hr C, fun _ hF ↦
    ContractingWith.fixedPoint_unique (contractingWith_inhomHutchinsonOp hr C) hF⟩

/-- For every initial nonempty compact set $B \in \mathcal{K}(Y)$, the iterates
$W_C^{[n]}(B)$ converge in the Hausdorff metric to `inhomAttractor hr C`. -/
theorem tendsto_iterate_inhomHutchinsonOp {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C B : NonemptyCompacts Y) :
    Tendsto (fun n ↦ (inhomHutchinsonOp w hr.continuous C)^[n] B) atTop
      (𝓝 (inhomAttractor hr C)) :=
  ContractingWith.tendsto_iterate_fixedPoint (contractingWith_inhomHutchinsonOp hr C) B

/-- Geometric Hausdorff convergence bound
$d_{\mathrm{H}}(W_C^{[n]}(B), F_C) \le r^n d_{\mathrm{H}}(B, F_C)$. -/
theorem dist_iterate_inhomHutchinsonOp_le {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C B : NonemptyCompacts Y) (n : ℕ) :
    dist ((inhomHutchinsonOp w hr.continuous C)^[n] B) (inhomAttractor hr C) ≤
      (r : ℝ) ^ n * dist B (inhomAttractor hr C) := by
  have hfix : (inhomHutchinsonOp w hr.continuous C)^[n] (inhomAttractor hr C) =
      inhomAttractor hr C :=
    Function.IsFixedPt.iterate (inhomHutchinsonOp_inhomAttractor hr C) n
  simpa only [hfix, NNReal.coe_pow] using
    ((lipschitzWith_inhomHutchinsonOp hr C).iterate n).dist_le_mul B (inhomAttractor hr C)

end InhomogeneousAttractor

end InhomogeneousHutchinson

/-! ### Section 2: Orbital Set and Decomposition of Inhomogeneous Attractors (Section 2.6) -/

section OrbitalSet

/-- The orbital set $O = C \cup \bigcup_{p=0}^{\infty} \bigcup_{|v| = p+1} w_v(C)$ of a set
$C \subseteq Y$ under an indexed family $w : \iota \to Y \to Y$, formed by taking the union of
$C$ with all images of $C$ under nonempty finite words $v \in \iota^*$. -/
def orbitalSet {ι Y : Type*} (w : ι → Y → Y) (C : Set Y) : Set Y :=
  C ∪ ⋃ (p : ℕ) (v : Dynamics.Word ι) (_ : v.length = p + 1), Dynamics.wordMap w v '' C

/-- Definitional unfolding of `orbitalSet`. -/
lemma orbitalSet_def {ι Y : Type*} (w : ι → Y → Y) :
    orbitalSet w = fun C ↦
      C ∪ ⋃ (p : ℕ) (v : Dynamics.Word ι) (_ : v.length = p + 1), Dynamics.wordMap w v '' C :=
  rfl

/-- Characterization of `orbitalSet w C` as the union over all finite words $v \in \iota^*$
(including the empty word) of $w_v(C)$. -/
theorem orbitalSet_eq_iUnion_wordMap {ι Y : Type*} (w : ι → Y → Y) (C : Set Y) :
    orbitalSet w C = ⋃ v : Dynamics.Word ι, Dynamics.wordMap w v '' C := by
  ext x
  simp only [orbitalSet, mem_union, mem_iUnion]
  constructor
  · rintro (hxC | ⟨p, v, _, hxv⟩)
    · exact ⟨[], by simpa using hxC⟩
    · exact ⟨v, hxv⟩
  · rintro ⟨v, hxv⟩
    cases v with
    | nil => exact Or.inl (by simpa using hxv)
    | cons i u => exact Or.inr ⟨u.length, i :: u, rfl, hxv⟩

/-- The condensation set $C$ is contained in `orbitalSet w C`. -/
lemma subset_orbitalSet {ι Y : Type*} (w : ι → Y → Y) (C : Set Y) :
    C ⊆ orbitalSet w C :=
  subset_union_left

/-- For every finite word $v \in \iota^*$, $w_v(C) \subseteq \mathrm{orbitalSet}\ w\ C$. -/
lemma wordMap_image_subset_orbitalSet {ι Y : Type*} (w : ι → Y → Y) (C : Set Y)
    (v : Dynamics.Word ι) :
    Dynamics.wordMap w v '' C ⊆ orbitalSet w C := by
  rw [orbitalSet_eq_iUnion_wordMap]
  exact subset_iUnion (fun u : Dynamics.Word ι ↦ Dynamics.wordMap w u '' C) v

private lemma setHutchinsonOp_union {ι Y : Type*} (w : ι → Y → Y) (A B : Set Y) :
    Dynamics.setHutchinsonOp w (A ∪ B) =
      Dynamics.setHutchinsonOp w A ∪ Dynamics.setHutchinsonOp w B := by
  ext x
  simp only [Dynamics.setHutchinsonOp_apply, mem_iUnion, mem_image, mem_union]
  constructor
  · rintro ⟨i, y, hyA | hyB, rfl⟩
    · exact Or.inl ⟨i, y, hyA, rfl⟩
    · exact Or.inr ⟨i, y, hyB, rfl⟩
  · rintro (⟨i, y, hyA, rfl⟩ | ⟨i, y, hyB, rfl⟩)
    · exact ⟨i, y, Or.inl hyA, rfl⟩
    · exact ⟨i, y, Or.inr hyB, rfl⟩

private lemma setHutchinsonOp_finite_word_union {ι Y : Type*} (w : ι → Y → Y) (C : Set Y)
    (n : ℕ) :
    Dynamics.setHutchinsonOp w
        (⋃ (p : ℕ) (_ : p < n) (v : Dynamics.Word ι) (_ : v.length = p + 1),
          Dynamics.wordMap w v '' C) =
      ⋃ (q : ℕ) (_ : 1 ≤ q) (_ : q < n + 1) (u : Dynamics.Word ι) (_ : u.length = q + 1),
        Dynamics.wordMap w u '' C := by
  ext x
  simp only [Dynamics.setHutchinsonOp_apply, mem_iUnion, mem_image]
  constructor
  · rintro ⟨i, _, ⟨p, hp, v, hv, c, hc, rfl⟩, rfl⟩
    refine ⟨p + 1, Nat.le_add_left 1 p, Nat.add_lt_add_right hp 1, i :: v, ?_, c, hc, rfl⟩
    simp [hv]
  · rintro ⟨q, hq1, hqn, u, hu, c, hc, rfl⟩
    cases u with
    | nil => simp at hu
    | cons i v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hu
      refine ⟨i, Dynamics.wordMap w v c, ?_, rfl⟩
      exact ⟨q - 1, by omega, v, by omega, c, hc, rfl⟩

/-- Inductive expansion of the $(n + 1)$-st iterate of `inhomHutchinsonOp`:
$W_C^{[n+1]}(B) = C \cup \left(\bigcup_{p < n} \bigcup_{|v| = p + 1} w_v(C)\right) \cup
\mathcal{H}_w^{[n+1]}(B)$. -/
theorem iterate_inhomHutchinsonOp_succ_coe {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Y] (w : ι → Y → Y) (hw : ∀ i, Continuous (w i))
    (C B : NonemptyCompacts Y) (n : ℕ) :
    (((inhomHutchinsonOp w hw C)^[n + 1] B : NonemptyCompacts Y) : Set Y) =
      (C : Set Y) ∪
        (⋃ (p : ℕ) (_ : p < n) (v : Dynamics.Word ι) (_ : v.length = p + 1),
          Dynamics.wordMap w v '' (C : Set Y)) ∪
        ((Dynamics.hutchinsonOp w hw)^[n + 1] B : Set Y) := by
  induction n with
  | zero =>
    simp [coe_inhomHutchinsonOp]
  | succ n ih =>
    rw [Function.iterate_succ_apply' (inhomHutchinsonOp w hw C),
      coe_inhomHutchinsonOp_eq_setInhomHutchinsonOp, ih,
      Function.iterate_succ_apply' (Dynamics.hutchinsonOp w hw),
      Dynamics.coe_hutchinsonOp_eq_setHutchinsonOp,
      setInhomHutchinsonOp_apply, setHutchinsonOp_union, setHutchinsonOp_union,
      setHutchinsonOp_finite_word_union]
    conv_rhs =>
      rw [Function.iterate_succ_apply' (Dynamics.hutchinsonOp w hw),
        Dynamics.coe_hutchinsonOp_eq_setHutchinsonOp,
        Function.iterate_succ_apply' (Dynamics.hutchinsonOp w hw),
        Dynamics.coe_hutchinsonOp_eq_setHutchinsonOp]
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hxC | (hx0 | ⟨q, hq1, hqn, u, hu, hxu⟩) | hxH)
      · exact Or.inl (Or.inl hxC)
      · rw [Dynamics.setHutchinsonOp_apply, mem_iUnion] at hx0
        obtain ⟨i, hxi⟩ := hx0
        exact Or.inl (Or.inr ⟨0, Nat.zero_lt_succ n, [i], rfl, hxi⟩)
      · exact Or.inl (Or.inr ⟨q, hqn, u, hu, hxu⟩)
      · exact Or.inr hxH
    · rintro ((hxC | ⟨q, hqn, u, hu, hxu⟩) | hxH)
      · exact Or.inl hxC
      · by_cases hq0 : q = 0
        · subst hq0
          cases u with
          | nil => simp at hu
          | cons i v =>
            cases v with
            | nil =>
              refine Or.inr (Or.inl (Or.inl ?_))
              rw [Dynamics.setHutchinsonOp_apply, mem_iUnion]
              exact ⟨i, hxu⟩
            | cons _ _ => simp at hu
        · exact Or.inr (Or.inl (Or.inr ⟨q, Nat.pos_of_ne_zero hq0, hqn, u, hu, hxu⟩))
      · exact Or.inr (Or.inr hxH)

/-- Inductive expansion of the $n$-th iterate ($n \ge 1$) of `inhomHutchinsonOp`:
$W_C^{[n]}(B) = C \cup \left(\bigcup_{p < n - 1} \bigcup_{|v| = p + 1} w_v(C)\right) \cup
\mathcal{H}_w^{[n]}(B)$. -/
theorem iterate_inhomHutchinsonOp_coe {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [TopologicalSpace Y] (w : ι → Y → Y) (hw : ∀ i, Continuous (w i))
    (C B : NonemptyCompacts Y) {n : ℕ} (hn : 1 ≤ n) :
    (((inhomHutchinsonOp w hw C)^[n] B : NonemptyCompacts Y) : Set Y) =
      (C : Set Y) ∪
        (⋃ (p : ℕ) (_ : p < n - 1) (v : Dynamics.Word ι) (_ : v.length = p + 1),
          Dynamics.wordMap w v '' (C : Set Y)) ∪
        ((Dynamics.hutchinsonOp w hw)^[n] B : Set Y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa using iterate_inhomHutchinsonOp_succ_coe w hw C B m

private lemma wordMap_image_subset_of_maps {ι Y : Type*} {w : ι → Y → Y} {S : Set Y}
    (hS : ∀ i : ι, w i '' S ⊆ S) (v : Dynamics.Word ι) :
    Dynamics.wordMap w v '' S ⊆ S := by
  induction v with
  | nil => simp
  | cons i u ih =>
    rw [Dynamics.wordMap_cons, image_comp]
    exact (image_mono ih).trans (hS i)

private noncomputable def finsetWordsOfLength (ι : Type*) [Fintype ι] (k : ℕ) :
    Finset (Dynamics.Word ι) := by
  classical
  exact Finset.univ.image fun f : Fin k → ι ↦ List.ofFn f

private lemma mem_finsetWordsOfLength {ι : Type*} [Fintype ι] {k : ℕ} {v : Dynamics.Word ι}
    (hv : v.length = k) :
    v ∈ finsetWordsOfLength ι k := by
  classical
  rw [finsetWordsOfLength, Finset.mem_image]
  refine ⟨fun i : Fin k ↦ v[i.1]'(hv ▸ i.2), Finset.mem_univ _, ?_⟩
  subst hv
  exact List.ofFn_getElem

/-- The union of the orbital set $O = \mathrm{orbitalSet}\ w\ C$ and the homogeneous attractor
$F_{\emptyset}$ is closed in $Y$. -/
theorem isClosed_orbitalSet_union_homAttractor {ι Y : Type*} [Finite ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    IsClosed (orbitalSet w (C : Set Y) ∪ (hr.attractor : Set Y)) := by
  cases nonempty_fintype ι
  classical
  let F₀ : Set Y := (hr.attractor : Set Y)
  let K : Set Y := orbitalSet w (C : Set Y) ∪ F₀
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hx
  by_contra hxK
  have hxF₀ : x ∉ F₀ := fun h ↦ hxK (Or.inr h)
  have hF₀_closed : IsClosed F₀ := hr.attractor.isCompact.isClosed
  have hF₀_ne : F₀.Nonempty := hr.attractor.nonempty
  have hδ_pos : 0 < Metric.infDist x F₀ :=
    (hF₀_closed.notMem_iff_infDist_pos hF₀_ne).mp hxF₀
  let M : ℝ := Metric.diam ((C : Set Y) ∪ F₀) + 1
  have hM_pos : 0 < M := by linarith [Metric.diam_nonneg (s := (C : Set Y) ∪ F₀)]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hδ_pos) hM_pos)
    (NNReal.coe_lt_coe.mpr hr.lt_one)
  let K_le : Set Y :=
    F₀ ∪ ⋃ k ∈ Finset.range (N + 1), ⋃ v ∈ finsetWordsOfLength ι k,
      Dynamics.wordMap w v '' (C : Set Y)
  have hK_le_comp : IsCompact K_le :=
    hr.attractor.isCompact.union <| Finset.isCompact_biUnion _ fun k _ ↦
      Finset.isCompact_biUnion _ fun v _ ↦
        C.isCompact.image (Dynamics.continuous_wordMap hr.continuous v)
  have hK_le_sub : K_le ⊆ K := by
    rintro y (hyF | hyO)
    · exact Or.inr hyF
    · rcases mem_iUnion₂.mp hyO with ⟨k, _, hyk⟩
      rcases mem_iUnion₂.mp hyk with ⟨v, _, hyv⟩
      exact Or.inl (wordMap_image_subset_orbitalSet w (C : Set Y) v hyv)
  have hx_not_K_le : x ∉ K_le := fun h ↦ hxK (hK_le_sub h)
  obtain ⟨η, hη_pos, hball_disj⟩ :=
    Metric.isOpen_iff.mp (isOpen_compl_iff.mpr hK_le_comp.isClosed) x hx_not_K_le
  set ε : ℝ := min η (Metric.infDist x F₀ / 2)
  have hε_pos : 0 < ε := lt_min hη_pos (half_pos hδ_pos)
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hx ε hε_pos
  have hun_K : u n ∈ K := hu n
  have hun_not_K_le : u n ∉ K_le := fun h ↦
    hball_disj (Metric.mem_ball.mpr ((hn n le_rfl).trans_le (min_le_left _ _))) h
  have hun_O : u n ∈ orbitalSet w (C : Set Y) :=
    hun_K.resolve_right fun h ↦ hun_not_K_le (Or.inl h)
  rw [orbitalSet_eq_iUnion_wordMap] at hun_O
  obtain ⟨v, c, hcC, hvc⟩ := mem_iUnion.mp hun_O
  have hv_ge : N + 1 ≤ v.length := by
    by_contra hlt
    push Not at hlt
    refine hun_not_K_le (Or.inr (mem_iUnion₂.mpr ⟨v.length, Finset.mem_range.mpr hlt, ?_⟩))
    exact mem_iUnion₂.mpr ⟨v, mem_finsetWordsOfLength rfl, ⟨c, hcC, hvc⟩⟩
  obtain ⟨z₀, hz₀⟩ := hF₀_ne
  have hmapsF₀ : ∀ i : ι, w i '' F₀ ⊆ F₀ := fun i ↦ by
    simpa [F₀, hr.attractor_eq] using Dynamics.image_attractor_subset hr.isHyperbolicIFS i
  have hvz₀ : Dynamics.wordMap w v z₀ ∈ F₀ :=
    wordMap_image_subset_of_maps hmapsF₀ v (mem_image_of_mem _ hz₀)
  have hlip := Dynamics.lipschitzWith_wordMap hr.lipschitzWith v
  have hcz₀_le : dist c z₀ ≤ M := by
    have hbdd : Bornology.IsBounded ((C : Set Y) ∪ F₀) :=
      (C.isCompact.union hr.attractor.isCompact).isBounded
    exact (Metric.dist_le_diam_of_mem hbdd (Or.inl hcC) (Or.inr hz₀)).trans (by linarith)
  have hr_pow_le : ((r : ℝ) ^ v.length) ≤ (r : ℝ) ^ N :=
    pow_le_pow_of_le_one (NNReal.coe_nonneg r) (NNReal.coe_le_coe.mpr hr.lt_one.le)
      (by omega)
  have hdist_vz : dist (u n) (Dynamics.wordMap w v z₀) < Metric.infDist x F₀ / 2 := by
    rw [← hvc]
    calc dist (Dynamics.wordMap w v c) (Dynamics.wordMap w v z₀)
        ≤ ((r ^ v.length : ℝ≥0) : ℝ) * dist c z₀ := hlip.dist_le_mul c z₀
      _ = (r : ℝ) ^ v.length * dist c z₀ := by simp
      _ ≤ (r : ℝ) ^ N * M :=
          mul_le_mul hr_pow_le hcz₀_le dist_nonneg (pow_nonneg (NNReal.coe_nonneg r) N)
      _ < (Metric.infDist x F₀ / 2 / M) * M := (mul_lt_mul_iff_left₀ hM_pos).mpr hN
      _ = Metric.infDist x F₀ / 2 := div_mul_cancel₀ _ hM_pos.ne'
  have hinf_le : Metric.infDist x F₀ ≤ dist x (Dynamics.wordMap w v z₀) :=
    Metric.infDist_le_dist_of_mem hvz₀
  have htri := dist_triangle x (u n) (Dynamics.wordMap w v z₀)
  have hxu_lt : dist (u n) x < Metric.infDist x F₀ / 2 :=
    (hn n le_rfl).trans_le (min_le_right _ _)
  rw [dist_comm] at hxu_lt
  linarith

/-- **Lemma `Rbhia` (Section 2.6)**: for a finite nonempty hyperbolic IFS $w$ on a nonempty
complete metric space $Y$ with condensation set $C \in \mathcal{K}(Y)$, the inhomogeneous
attractor $F_C$ decomposes as the union of the orbital set $O = \mathrm{orbitalSet}\ w\ C$ and
the homogeneous attractor $F_{\emptyset}$:
$$F_C = O \cup F_{\emptyset}.$$ -/
theorem inhomAttractor_eq_orbitalSet_union_homAttractor {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    ((inhomAttractor hr C : NonemptyCompacts Y) : Set Y) =
      orbitalSet w (C : Set Y) ∪ ((hr.attractor : NonemptyCompacts Y) : Set Y) := by
  let F_C : Set Y := (inhomAttractor hr C : Set Y)
  let F₀ : Set Y := (hr.attractor : Set Y)
  let K : Set Y := orbitalSet w (C : Set Y) ∪ F₀
  have hFC_eq : F_C = (C : Set Y) ∪ ⋃ i : ι, w i '' F_C := inhomAttractor_eq hr C
  have hC_sub : (C : Set Y) ⊆ F_C := hFC_eq ▸ subset_union_left
  have hmapsFC : ∀ i : ι, w i '' F_C ⊆ F_C := by
    intro i
    refine (subset_iUnion (fun j : ι ↦ w j '' F_C) i).trans ?_
    conv_rhs => rw [hFC_eq]
    exact subset_union_right
  have hO_sub : orbitalSet w (C : Set Y) ⊆ F_C := by
    rw [orbitalSet_eq_iUnion_wordMap]
    exact iUnion_subset fun v ↦ (image_mono hC_sub).trans (wordMap_image_subset_of_maps hmapsFC v)
  have hF₀_sub : F₀ ⊆ F_C := by
    dsimp only [F₀]
    rw [hr.attractor_eq]
    exact Dynamics.attractor_subset_of_mapsTo hr.isHyperbolicIFS
      (inhomAttractor hr C).isCompact.isClosed (inhomAttractor hr C).nonempty
      fun i _ hx ↦ hmapsFC i (mem_image_of_mem _ hx)
  refine Subset.antisymm (fun x hx ↦ ?_) (union_subset hO_sub hF₀_sub)
  have hK_closed : IsClosed K := isClosed_orbitalSet_union_homAttractor hr C
  rw [mem_iff_infEDist_zero_of_closed hK_closed]
  have htend0 :
      Tendsto (fun n ↦ edist ((inhomHutchinsonOp w hr.continuous C)^[n] hr.attractor)
        (inhomAttractor hr C)) atTop (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦
      (EMetric.tendsto_nhds.mp (tendsto_iterate_inhomHutchinsonOp hr C hr.attractor) ε hε).mono
        fun _ hn ↦ hn.le
  refine le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (htend0.comp (tendsto_add_atTop_nat 1))
      fun n ↦ ?_) zero_le
  have hiter_sub :
      (((inhomHutchinsonOp w hr.continuous C)^[n + 1] hr.attractor : NonemptyCompacts Y) :
        Set Y) ⊆ K := by
    rw [iterate_inhomHutchinsonOp_succ_coe]
    have hfix : (Dynamics.hutchinsonOp w hr.continuous)^[n + 1] hr.attractor = hr.attractor :=
      Function.IsFixedPt.iterate
        (show Dynamics.hutchinsonOp w hr.continuous hr.attractor = hr.attractor by simp)
        (n + 1)
    rw [hfix]
    dsimp only [K]
    refine union_subset
      (union_subset ((subset_orbitalSet w (C : Set Y)).trans subset_union_left) ?_)
      subset_union_right
    exact iUnion₂_subset fun p _ ↦ iUnion₂_subset fun v _ ↦
      (wordMap_image_subset_orbitalSet w (C : Set Y) v).trans subset_union_left
  dsimp only [Function.comp_apply]
  rw [NonemptyCompacts.edist_eq, hausdorffEDist_comm]
  exact (infEDist_anti hiter_sub).trans (infEDist_le_hausdorffEDist_of_mem hx)

/-- The orbital set $\mathrm{orbitalSet}\ w\ C$ is contained in `inhomAttractor hr C`. -/
lemma orbitalSet_subset_inhomAttractor {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    orbitalSet w (C : Set Y) ⊆ (inhomAttractor hr C : Set Y) :=
  (inhomAttractor_eq_orbitalSet_union_homAttractor hr C) ▸ subset_union_left

/-- The condensation set $C$ is contained in `inhomAttractor hr C`. -/
lemma condensation_subset_inhomAttractor {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    (C : Set Y) ⊆ (inhomAttractor hr C : Set Y) :=
  (subset_orbitalSet w (C : Set Y)).trans (orbitalSet_subset_inhomAttractor hr C)

/-- The homogeneous attractor $F_{\emptyset}$ is contained in `inhomAttractor hr C`. -/
lemma homAttractor_subset_inhomAttractor {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    (hr.attractor : Set Y) ⊆ (inhomAttractor hr C : Set Y) :=
  (inhomAttractor_eq_orbitalSet_union_homAttractor hr C) ▸ subset_union_right

end OrbitalSet

/-! ### Section 3: Dimensions of Inhomogeneous Attractors (Section 2.9, Theorem `doinhomoprsets`) -/

section Dimensions

/-- The orbital set $\mathrm{orbitalSet}\ w\ C$ of a hyperbolic IFS has the same Hausdorff
dimension as $C$. -/
theorem dimH_orbitalSet_eq {ι Y : Type*} [Finite ι] [MetricSpace Y]
    {r : ℝ≥0} {w : ι → Y → Y} (hr : Dynamics.IsHyperbolicIFSWith r w) (C : Set Y) :
    dimH (orbitalSet w C) = dimH C := by
  refine le_antisymm ?_ (dimH_mono (subset_orbitalSet w C))
  rw [orbitalSet_eq_iUnion_wordMap, dimH_iUnion]
  exact iSup_le fun v ↦ (Dynamics.lipschitzWith_wordMap hr.lipschitzWith v).dimH_image_le C

/-- **Theorem `doinhomoprsets` (1a) (Section 2.9)**: for any finite nonempty hyperbolic IFS on a
nonempty complete metric space $Y$ with condensation set $C \in \mathcal{K}(Y)$,
$$\dim_{\mathrm{H}}(F_C) = \max\{\dim_{\mathrm{H}}(F_{\emptyset}), \dim_{\mathrm{H}}(C)\}.$$ -/
theorem dimH_inhomAttractor_eq_max {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    dimH (inhomAttractor hr C : Set Y) =
      max (dimH (hr.attractor : Set Y)) (dimH (C : Set Y)) := by
  rw [inhomAttractor_eq_orbitalSet_union_homAttractor, dimH_union, dimH_orbitalSet_eq hr, max_comm]

/-- The orbital set $\mathrm{orbitalSet}\ w\ C$ of a hyperbolic IFS has the same packing
dimension as $C$. -/
theorem packingDim_orbitalSet_eq {ι Y : Type*} [Finite ι] [MetricSpace Y]
    {r : ℝ≥0} {w : ι → Y → Y} (hr : Dynamics.IsHyperbolicIFSWith r w) (C : Set Y) :
    Metric.packingDim (orbitalSet w C) = Metric.packingDim C := by
  refine le_antisymm ?_ (Metric.packingDim_mono (subset_orbitalSet w C))
  rw [orbitalSet_eq_iUnion_wordMap, Metric.packingDim_iUnion]
  exact iSup_le fun v ↦ (Dynamics.lipschitzWith_wordMap hr.lipschitzWith v).packingDim_image_le C

/-- **Theorem `doinhomoprsets` (1b) (Section 2.9)**: for any finite nonempty hyperbolic IFS on a
nonempty complete metric space $Y$ with condensation set $C \in \mathcal{K}(Y)$,
$$\dim_{\mathrm{P}}(F_C) = \max\{\dim_{\mathrm{P}}(F_{\emptyset}), \dim_{\mathrm{P}}(C)\}.$$ -/
theorem packingDim_inhomAttractor_eq_max {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    Metric.packingDim (inhomAttractor hr C : Set Y) =
      max (Metric.packingDim (hr.attractor : Set Y)) (Metric.packingDim (C : Set Y)) := by
  rw [inhomAttractor_eq_orbitalSet_union_homAttractor, Metric.packingDim_union,
    packingDim_orbitalSet_eq hr, max_comm]

/-- **Theorem `doinhomoprsets` (2, lower bound)**: unconditionally on any nonempty complete metric
space $Y$,
$$\max\{\overline{\dim}_{\mathrm{B}}(F_{\emptyset}), \overline{\dim}_{\mathrm{B}}(C)\} \le
\overline{\dim}_{\mathrm{B}}(F_C).$$ -/
theorem max_upperBoxDim_le_upperBoxDim_inhomAttractor {ι Y : Type*} [Fintype ι] [Nonempty ι]
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] {r : ℝ≥0} {w : ι → Y → Y}
    (hr : Dynamics.IsHyperbolicIFSWith r w) (C : NonemptyCompacts Y) :
    max (Metric.upperBoxDim (hr.attractor : Set Y)) (Metric.upperBoxDim (C : Set Y)) ≤
      Metric.upperBoxDim (inhomAttractor hr C : Set Y) :=
  max_le (Metric.upperBoxDim_mono (homAttractor_subset_inhomAttractor hr C))
    (Metric.upperBoxDim_mono (condensation_subset_inhomAttractor hr C))

private lemma coveringNumber_union_le {X : Type*} [PseudoMetricSpace X] (ε : ℝ≥0)
    (A B : Set X) :
    Metric.coveringNumber ε (A ∪ B) ≤ Metric.coveringNumber ε A + Metric.coveringNumber ε B := by
  by_cases hA : Metric.coveringNumber ε A = ⊤
  · simp [hA]
  by_cases hB : Metric.coveringNumber ε B = ⊤
  · simp [hB]
  have hex : ∀ S : Set X, Metric.coveringNumber ε S ≠ ⊤ →
      ∃ D : Set X, D ⊆ S ∧ Metric.IsCover ε S D ∧ D.encard ≤ Metric.coveringNumber ε S := by
    intro S hS
    have hcoe : ((Metric.coveringNumber ε S).toNat : ℕ∞) = Metric.coveringNumber ε S :=
      ENat.natCast_toNat hS
    have hlt : Metric.coveringNumber ε S < (((Metric.coveringNumber ε S).toNat + 1 : ℕ) : ℕ∞) := by
      rw [← hcoe]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
    simp only [Metric.coveringNumber, iInf_lt_iff, exists_prop] at hlt
    rcases hlt with ⟨D, hDS, hDcov, hDlt⟩
    refine ⟨D, hDS, hDcov, ?_⟩
    rw [← hcoe]
    exact Order.le_of_lt_add_one hDlt
  obtain ⟨D₁, hD₁A, hD₁cov, hD₁card⟩ := hex A hA
  obtain ⟨D₂, hD₂B, hD₂cov, hD₂card⟩ := hex B hB
  have hcov : Metric.IsCover ε (A ∪ B) (D₁ ∪ D₂) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hD₁cov hD₂cov ⊢
    rintro x (hxA | hxB)
    · rcases mem_iUnion₂.mp (hD₁cov hxA) with ⟨y, hy, hxy⟩
      exact mem_iUnion₂.mpr ⟨y, Or.inl hy, hxy⟩
    · rcases mem_iUnion₂.mp (hD₂cov hxB) with ⟨y, hy, hxy⟩
      exact mem_iUnion₂.mpr ⟨y, Or.inr hy, hxy⟩
  exact (hcov.coveringNumber_le_encard (union_subset_union hD₁A hD₂B)).trans
    ((Set.encard_union_le D₁ D₂).trans (add_le_add hD₁card hD₂card))

private lemma coveringNumber_biUnion_finset_le {α X : Type*} [PseudoMetricSpace X] (ε : ℝ≥0)
    (S : Finset α) (A : α → Set X) :
    Metric.coveringNumber ε (⋃ i ∈ S, A i) ≤ ∑ i ∈ S, Metric.coveringNumber ε (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (coveringNumber_union_le ε (A a) _).trans (add_le_add_right ih _)

private lemma exists_stoppingWords_prefix_of_wordProd_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {v : Dynamics.Word ι} (hv : Dynamics.wordProd r v ≤ u) :
    ∃ w ∈ Dynamics.stoppingWords r u, ∃ t : Dynamics.Word ι, v = w ++ t := by
  classical
  have hex : ∃ k : ℕ, k ≤ v.length ∧ Dynamics.wordProd r (v.take k) ≤ u :=
    ⟨v.length, le_rfl, by simpa using hv⟩
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : k₀ ≤ v.length ∧ Dynamics.wordProd r (v.take k₀) ≤ u := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    by_contra! h0
    have hle := hk₀_spec.2
    rw [Nat.le_zero.mp h0, List.take_zero, Dynamics.wordProd_nil] at hle
    linarith [hu.2]
  let w : Dynamics.Word ι := v.take k₀
  have hw_ne : w ≠ [] := by
    intro hnil
    have hlen : w.length = 0 := by rw [hnil]; rfl
    rw [List.length_take, Nat.min_eq_left hk₀_spec.1] at hlen
    omega
  have hw_drop : w.dropLast = v.take (k₀ - 1) := by
    dsimp [w]
    rw [List.dropLast_take]
    omega
  have hw_gt : u < Dynamics.wordProd r w.dropLast := by
    rw [hw_drop]
    by_contra! hle
    exact Nat.find_min hex (Nat.sub_lt hk₀_pos zero_lt_one) ⟨by omega, hle⟩
  refine ⟨w, (Dynamics.mem_stoppingWords_iff hr0 hr1 hu w).mpr ⟨hw_ne, hk₀_spec.2, hw_gt⟩,
    v.drop k₀, (List.take_append_drop k₀ v).symm⟩

private lemma coveringNumber_closedBall_self_le_one {X : Type*} [PseudoMetricSpace X] (x : X)
    (ε : ℝ≥0) :
    Metric.coveringNumber ε (Metric.closedBall x (ε : ℝ)) ≤ 1 := by
  have hsub : ({x} : Set X) ⊆ Metric.closedBall x (ε : ℝ) :=
    singleton_subset_iff.mpr (Metric.mem_closedBall_self (NNReal.coe_nonneg ε))
  have hcov : Metric.IsCover ε (Metric.closedBall x (ε : ℝ)) {x} :=
    Metric.isCover_iff_subset_iUnion_closedBall.mpr fun y hy ↦
      mem_iUnion₂.mpr ⟨x, mem_singleton x, hy⟩
  exact (hcov.coveringNumber_le_encard hsub).trans_eq (Set.encard_singleton x)

private lemma lipschitzWith_wordMap_of_sim {ι X : Type*} [MetricSpace X] {c : ι → ℝ}
    {w : ι → X → X} (hsim : ∀ i : ι, Dynamics.IsContractingSimilarity (c i) (w i))
    (v : Dynamics.Word ι) :
    LipschitzWith (Real.toNNReal (Dynamics.wordProd c v)) (Dynamics.wordMap w v) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [Real.coe_toNNReal _ (Dynamics.wordProd_nonneg (fun i ↦ (hsim i).pos.le) v)]
  induction v with
  | nil => simp
  | cons i u ih =>
    rw [Dynamics.wordMap_cons, Function.comp_apply, Function.comp_apply,
      (hsim i).dist_eq, Dynamics.wordProd_cons, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (hsim i).pos.le

private lemma hasBoxScaling_of_le_exp {X : Type*} [PseudoMetricSpace X] {C s t : ℝ≥0}
    {A : Set X} (h : Metric.HasBoxScaling C s A) (hst : s ≤ t) :
    Metric.HasBoxScaling C t A := by
  refine ⟨h.1, fun ε hε0 hε1 ↦ (h.2 hε0 hε1).trans (ENNReal.coe_le_coe.mpr ?_)⟩
  have h1 : (1 : ℝ≥0) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  exact mul_le_mul_of_nonneg_left
    (NNReal.rpow_le_rpow_of_exponent_le h1 (NNReal.coe_le_coe.mpr hst)) zero_le

private lemma hasBoxScaling_inhomAttractor_of_gt {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ℝ≥0} {c : ι → ℝ}
    {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hr : Dynamics.IsHyperbolicIFSWith r w)
    (hsim : ∀ i : ι, Dynamics.IsContractingSimilarity (c i) (w i))
    (C : NonemptyCompacts (EuclideanSpace ℝ (Fin d)))
    (hdisj : Pairwise fun i j : ι ↦
      Disjoint (w i '' (inhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))))
        (w j '' (inhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d)))))
    {t : ℝ≥0}
    (ht : max (Metric.upperBoxDim (hr.attractor : Set (EuclideanSpace ℝ (Fin d))))
      (Metric.upperBoxDim (C : Set (EuclideanSpace ℝ (Fin d)))) < t) :
    ∃ C_tot : ℝ≥0, Metric.HasBoxScaling C_tot t
      (inhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  let X := EuclideanSpace ℝ (Fin d)
  let F_C : Set X := (inhomAttractor hr C : Set X)
  let F₀ : Set X := (hr.attractor : Set X)
  have hdisj_hom : Pairwise fun i j : ι ↦ Disjoint (w i '' F₀) (w j '' F₀) := fun i j hij ↦
    (hdisj hij).mono (image_mono (homAttractor_subset_inhomAttractor hr C))
      (image_mono (homAttractor_subset_inhomAttractor hr C))
  have hosc : Dynamics.SatisfiesOSC w :=
    Dynamics.satisfiesOSC_of_pairwise_disjoint_attractor hr hdisj_hom
  have hdim_F₀ : Metric.upperBoxDim F₀ = ENNReal.ofReal (Dynamics.similarityDim c) := by
    have hattr : hr.attractor =
        (Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :=
      Dynamics.IsHyperbolicIFSWith.attractor_eq_attractor _ _
    dsimp only [F₀]
    rw [hattr]
    exact Dynamics.upperBoxDim_attractor_eq_similarityDim_of_satisfiesOSC hsim hosc
  have hs₀_lt_t : Dynamics.similarityDim c < (t : ℝ) := by
    have hlt1 : ENNReal.ofReal (Dynamics.similarityDim c) < (t : ℝ≥0∞) := by
      rw [← hdim_F₀]
      exact lt_of_le_of_lt (le_max_left _ _) ht
    by_contra! hle
    exact not_le.mpr hlt1
      (ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal hle))
  let ρ : ℝ := ∑ i : ι, (c i) ^ (t : ℝ)
  have hρ_pos : 0 < ρ := Finset.sum_pos
    (fun i _ ↦ Real.rpow_pos_of_pos (hsim i).pos _) Finset.univ_nonempty
  have hρ_lt_one : ρ < 1 := by
    calc ρ < ∑ i : ι, (c i) ^ Dynamics.similarityDim c :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
            Real.rpow_lt_rpow_of_exponent_gt (hsim i).pos (hsim i).lt_one hs₀_lt_t
      _ = 1 := Dynamics.sum_rpow_similarityDim_eq_one
          (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
  obtain ⟨s₁, hs₁_lt, C₁, hbox₁⟩ :=
    Metric.exists_hasBoxScaling_of_upperBoxDim_lt ((le_max_left _ _).trans_lt ht)
  obtain ⟨s₂, hs₂_lt, C₂, hbox₂⟩ :=
    Metric.exists_hasBoxScaling_of_upperBoxDim_lt ((le_max_right _ _).trans_lt ht)
  have hboxF₀ : Metric.HasBoxScaling C₁ t F₀ :=
    hasBoxScaling_of_le_exp hbox₁ (ENNReal.coe_lt_coe.mp hs₁_lt).le
  have hboxC : Metric.HasBoxScaling C₂ t (C : Set X) :=
    hasBoxScaling_of_le_exp hbox₂ (ENNReal.coe_lt_coe.mp hs₂_lt).le
  let D : ℝ := Metric.diam F_C + 2
  have hD_gt_two : 2 ≤ D := by linarith [Metric.diam_nonneg (s := F_C)]
  have hD_pos : 0 < D := by linarith
  let cmin : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hcmin_pos : 0 < cmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  let K_tot : ℝ :=
    2 ^ (t : ℝ) * ((C₁ : ℝ) + (C₂ : ℝ) * D ^ (t : ℝ) / (1 - ρ) + (D / cmin) ^ (t : ℝ))
  have hK_nonneg : 0 ≤ K_tot := by
    have h1 : 0 ≤ (C₂ : ℝ) * D ^ (t : ℝ) / (1 - ρ) :=
      div_nonneg (mul_nonneg C₂.coe_nonneg (Real.rpow_nonneg hD_pos.le _)) (by linarith)
    have h2 : 0 ≤ (D / cmin) ^ (t : ℝ) := Real.rpow_nonneg (div_nonneg hD_pos.le hcmin_pos.le) _
    exact mul_nonneg (Real.rpow_nonneg zero_le_two _) (by linarith [C₁.coe_nonneg])
  refine ⟨Real.toNNReal K_tot, (inhomAttractor hr C).isCompact.isBounded, fun ε hε0 hε1 ↦ ?_⟩
  let ε₂ : ℝ≥0 := ε / 2
  have hε₂0 : 0 < ε₂ := half_pos hε0
  have hε₂1 : ε₂ ≤ 1 := (NNReal.half_le_self ε).trans hε1
  let u : ℝ := (ε₂ : ℝ) / D
  have hu0 : 0 < u := div_pos (NNReal.coe_pos.mpr hε₂0) hD_pos
  have hu1 : u < 1 := by
    rw [div_lt_one hD_pos]
    have hε₂_le_one : (ε₂ : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hε₂1
    linarith
  have hu_Ioo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
  have hu_Ioc : u ∈ Ioc (0 : ℝ) 1 := ⟨hu0, hu1.le⟩
  let T : Finset (Dynamics.Word ι) := Dynamics.stoppingPrefixes c u
  let W : Finset (Dynamics.Word ι) := Dynamics.stoppingWords c u
  obtain ⟨x₀, hx₀⟩ := (inhomAttractor hr C).nonempty
  have hFC_sub : F_C ⊆ F₀ ∪ (⋃ v ∈ T, Dynamics.wordMap w v '' (C : Set X)) ∪
      (⋃ w₀ ∈ W, Metric.closedBall (Dynamics.wordMap w w₀ x₀) (ε₂ : ℝ)) := by
    intro x hx
    dsimp only [F_C] at hx
    rw [inhomAttractor_eq_orbitalSet_union_homAttractor, orbitalSet_eq_iUnion_wordMap] at hx
    rcases hx with hxO | hxF₀
    · obtain ⟨v, c₀, hc₀C, rfl⟩ := mem_iUnion.mp hxO
      by_cases hvT : u < Dynamics.wordProd c v
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr
          ⟨v, (Dynamics.mem_stoppingPrefixes_iff
            (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu0 v).mpr hvT,
            ⟨c₀, hc₀C, rfl⟩⟩))
      · obtain ⟨w₀, hw₀W, tail, rfl⟩ := exists_stoppingWords_prefix_of_wordProd_le
          (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu_Ioo (le_of_not_gt hvT)
        refine Or.inr (mem_iUnion₂.mpr ⟨w₀, hw₀W, Metric.mem_closedBall.mpr ?_⟩)
        have hFC_eq : F_C = (C : Set X) ∪ ⋃ i : ι, w i '' F_C := inhomAttractor_eq hr C
        have hmapsFC : ∀ i : ι, w i '' F_C ⊆ F_C := by
          intro i
          refine (subset_iUnion (fun j : ι ↦ w j '' F_C) i).trans ?_
          conv_rhs => rw [hFC_eq]
          exact subset_union_right
        have htail_mem : Dynamics.wordMap w tail c₀ ∈ F_C :=
          wordMap_image_subset_of_maps hmapsFC tail
            (mem_image_of_mem _ (condensation_subset_inhomAttractor hr C hc₀C))
        rw [Dynamics.wordMap_append, Function.comp_apply]
        have hdist_le : dist (Dynamics.wordMap w w₀ (Dynamics.wordMap w tail c₀))
            (Dynamics.wordMap w w₀ x₀) ≤
            Dynamics.wordProd c w₀ * dist (Dynamics.wordMap w tail c₀) x₀ := by
          have h1 := (lipschitzWith_wordMap_of_sim hsim w₀).dist_le_mul
            (Dynamics.wordMap w tail c₀) x₀
          rwa [Real.coe_toNNReal _ (Dynamics.wordProd_nonneg (fun i ↦ (hsim i).pos.le) w₀)] at h1
        have hw₀_le : Dynamics.wordProd c w₀ ≤ u :=
          (Dynamics.wordProd_stoppingWords_bounds
            (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu_Ioc hw₀W).2
        have hd_le : dist (Dynamics.wordMap w tail c₀) x₀ ≤ D :=
          (Metric.dist_le_diam_of_mem (inhomAttractor hr C).isCompact.isBounded htail_mem hx₀).trans
            (by linarith)
        calc dist (Dynamics.wordMap w w₀ (Dynamics.wordMap w tail c₀))
              (Dynamics.wordMap w w₀ x₀)
            ≤ Dynamics.wordProd c w₀ * dist (Dynamics.wordMap w tail c₀) x₀ := hdist_le
          _ ≤ u * D := mul_le_mul hw₀_le hd_le dist_nonneg hu0.le
          _ = (ε₂ : ℝ) := div_mul_cancel₀ _ hD_pos.ne'
    · exact Or.inl (Or.inl hxF₀)
  have htel := Dynamics.sum_stoppingPrefixes_telescoping
    (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu_Ioc
    fun v ↦ (Dynamics.wordProd c v) ^ (t : ℝ)
  have hstep : ∀ v : Dynamics.Word ι,
      ∑ i : ι, (Dynamics.wordProd c (v ++ [i])) ^ (t : ℝ) -
        (Dynamics.wordProd c v) ^ (t : ℝ) =
      -(1 - ρ) * (Dynamics.wordProd c v) ^ (t : ℝ) := by
    intro v
    simp_rw [Dynamics.wordProd_append, Dynamics.wordProd_singleton,
      Real.mul_rpow (Dynamics.wordProd_nonneg (fun j ↦ (hsim j).pos.le) v) (hsim _).pos.le,
      ← Finset.mul_sum]
    dsimp only [ρ]
    ring
  simp_rw [hstep, ← Finset.mul_sum, Dynamics.wordProd_nil, Real.one_rpow] at htel
  have hsumW_nonneg : 0 ≤ ∑ w₀ ∈ W, (Dynamics.wordProd c w₀) ^ (t : ℝ) :=
    Finset.sum_nonneg fun w₀ _ ↦
      Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun j ↦ (hsim j).pos.le) w₀) _
  have hsumT_le : ∑ v ∈ T, (Dynamics.wordProd c v) ^ (t : ℝ) ≤ 1 / (1 - ρ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsumW_le : ∑ w₀ ∈ W, (Dynamics.wordProd c w₀) ^ (t : ℝ) ≤ 1 := by
    have hsumT_nonneg : 0 ≤ ∑ v ∈ T, (Dynamics.wordProd c v) ^ (t : ℝ) :=
      Finset.sum_nonneg fun v _ ↦
        Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun j ↦ (hsim j).pos.le) v) _
    have hprod_nonneg : 0 ≤ (1 - ρ) * ∑ v ∈ T, (Dynamics.wordProd c v) ^ (t : ℝ) :=
      mul_nonneg (by linarith) hsumT_nonneg
    linarith
  have hcov_T_term : ∀ v ∈ T,
      (Metric.coveringNumber ε₂ (Dynamics.wordMap w v '' (C : Set X)) : ℝ≥0∞) ≤
        ENNReal.ofReal ((C₂ : ℝ) * D ^ (t : ℝ) *
          (Dynamics.wordProd c v) ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ)) := by
    intro v hvT
    have hrv_gt : u < Dynamics.wordProd c v :=
      (Dynamics.mem_stoppingPrefixes_iff
        (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu0 v).mp hvT
    have hrv_pos : 0 < Dynamics.wordProd c v := hu0.trans hrv_gt
    let rv : ℝ≥0 := Real.toNNReal (Dynamics.wordProd c v)
    have hrv_coe : (rv : ℝ) = Dynamics.wordProd c v := Real.coe_toNNReal _ hrv_pos.le
    have hrv_nnpos : 0 < rv := NNReal.coe_pos.mp (hrv_coe.symm ▸ hrv_pos)
    let δ : ℝ≥0 := ε₂ / rv
    have hδ_pos : 0 < δ := div_pos hε₂0 hrv_nnpos
    have hε₂_eq : ε₂ = rv * δ := (mul_div_cancel₀ ε₂ hrv_nnpos.ne').symm
    have hcov1 : Metric.coveringNumber ε₂ (Dynamics.wordMap w v '' (C : Set X)) ≤
        Metric.coveringNumber δ (C : Set X) := by
      rw [hε₂_eq]
      exact Metric.coveringNumber_image_le_of_lipschitzOnWith
        (lipschitzWith_wordMap_of_sim hsim v).lipschitzOnWith
    by_cases hδ1 : δ ≤ 1
    · refine (ENat.toENNReal_mono hcov1).trans ((hboxC.2 hδ_pos hδ1).trans ?_)
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv, NNReal.coe_div, hrv_coe, inv_div,
        div_eq_mul_inv,
        Real.mul_rpow (Dynamics.wordProd_nonneg (fun i ↦ (hsim i).pos.le) v)
          (inv_nonneg.mpr (NNReal.coe_nonneg ε₂))]
      have hD_ge_one : 1 ≤ D ^ (t : ℝ) := Real.one_le_rpow (by linarith) t.coe_nonneg
      calc (C₂ : ℝ) * ((Dynamics.wordProd c v) ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ))
          = ((C₂ : ℝ) * 1) * ((Dynamics.wordProd c v) ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ)) := by ring
        _ ≤ ((C₂ : ℝ) * D ^ (t : ℝ)) *
              ((Dynamics.wordProd c v) ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ)) := by gcongr
        _ = (C₂ : ℝ) * D ^ (t : ℝ) *
              (Dynamics.wordProd c v) ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ) := by ring
    · push Not at hδ1
      have hcov2 : Metric.coveringNumber δ (C : Set X) ≤ Metric.coveringNumber 1 (C : Set X) :=
        Metric.coveringNumber_anti hδ1.le
      refine (ENat.toENNReal_mono (hcov1.trans hcov2)).trans
        ((hboxC.2 zero_lt_one le_rfl).trans ?_)
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [inv_one, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_rpow, Real.one_rpow, mul_one]
      have h1_le : 1 ≤ D ^ (t : ℝ) * (Dynamics.wordProd c v) ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ) := by
        have hprod_ge : 1 ≤ D * (Dynamics.wordProd c v * (ε₂ : ℝ)⁻¹) := by
          have h1 : u * D ≤ Dynamics.wordProd c v * D :=
            mul_le_mul_of_nonneg_right hrv_gt.le hD_pos.le
          rw [show u * D = (ε₂ : ℝ) from div_mul_cancel₀ _ hD_pos.ne'] at h1
          have h2 : 1 ≤ Dynamics.wordProd c v * D * (ε₂ : ℝ)⁻¹ := by
            rw [← div_eq_mul_inv]
            exact (one_le_div (NNReal.coe_pos.mpr hε₂0)).mpr h1
          linarith [show Dynamics.wordProd c v * D * (ε₂ : ℝ)⁻¹ =
            D * (Dynamics.wordProd c v * (ε₂ : ℝ)⁻¹) by ring]
        calc (1 : ℝ) = (1 : ℝ) ^ (t : ℝ) := (Real.one_rpow _).symm
          _ ≤ (D * (Dynamics.wordProd c v * (ε₂ : ℝ)⁻¹)) ^ (t : ℝ) :=
              Real.rpow_le_rpow zero_le_one hprod_ge t.coe_nonneg
          _ = D ^ (t : ℝ) * ((Dynamics.wordProd c v * (ε₂ : ℝ)⁻¹) ^ (t : ℝ)) :=
              Real.mul_rpow hD_pos.le
                (mul_nonneg hrv_pos.le (inv_nonneg.mpr (NNReal.coe_nonneg ε₂)))
          _ = D ^ (t : ℝ) * (Dynamics.wordProd c v) ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ) := by
              rw [Real.mul_rpow hrv_pos.le (inv_nonneg.mpr (NNReal.coe_nonneg ε₂)), mul_assoc]
      nlinarith [C₂.coe_nonneg]
  have hW_card_le : (W.card : ℝ) ≤ (D / cmin) ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ) := by
    have hlow : ∀ w₀ ∈ W, (cmin * u) ^ (t : ℝ) ≤ (Dynamics.wordProd c w₀) ^ (t : ℝ) := by
      intro w₀ hw₀
      have hgt := (Dynamics.wordProd_stoppingWords_bounds
        (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu_Ioc hw₀).1
      exact Real.rpow_le_rpow (mul_nonneg hcmin_pos.le hu0.le) hgt.le t.coe_nonneg
    have hsum_ge : (W.card : ℝ) * (cmin * u) ^ (t : ℝ) ≤
        ∑ w₀ ∈ W, (Dynamics.wordProd c w₀) ^ (t : ℝ) := by
      simpa using Finset.sum_le_sum hlow
    have hcu_pos : 0 < cmin * u := mul_pos hcmin_pos hu0
    have hcu_rpow_pos : 0 < (cmin * u) ^ (t : ℝ) := Real.rpow_pos_of_pos hcu_pos _
    have h1 : (W.card : ℝ) ≤ ((cmin * u) ^ (t : ℝ))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hcu_rpow_pos]
      linarith
    refine h1.trans_eq ?_
    rw [← Real.inv_rpow hcu_pos.le,
      ← Real.mul_rpow (div_nonneg hD_pos.le hcmin_pos.le) (inv_nonneg.mpr (NNReal.coe_nonneg ε₂))]
    congr 1
    dsimp only [u]
    rw [mul_inv, inv_div]
    ring
  have htotal : (Metric.coveringNumber ε F_C : ℝ≥0∞) ≤
      ENNReal.ofReal (K_tot * (ε : ℝ)⁻¹ ^ (t : ℝ)) := by
    have hcov_sub : Metric.coveringNumber ε F_C ≤
        Metric.coveringNumber ε₂
          ((F₀ ∪ ⋃ v ∈ T, Dynamics.wordMap w v '' (C : Set X)) ∪
            ⋃ w₀ ∈ W, Metric.closedBall (Dynamics.wordMap w w₀ x₀) (ε₂ : ℝ)) :=
      Metric.coveringNumber_subset_le hFC_sub
    have hcov_u1 := coveringNumber_union_le ε₂
      (F₀ ∪ ⋃ v ∈ T, Dynamics.wordMap w v '' (C : Set X))
      (⋃ w₀ ∈ W, Metric.closedBall (Dynamics.wordMap w w₀ x₀) (ε₂ : ℝ))
    have hcov_u2 := coveringNumber_union_le ε₂ F₀
      (⋃ v ∈ T, Dynamics.wordMap w v '' (C : Set X))
    have hcov_T := coveringNumber_biUnion_finset_le ε₂ T
      fun v ↦ Dynamics.wordMap w v '' (C : Set X)
    have hcov_W := coveringNumber_biUnion_finset_le ε₂ W
      fun w₀ ↦ Metric.closedBall (Dynamics.wordMap w w₀ x₀) (ε₂ : ℝ)
    have hstep1 : (Metric.coveringNumber ε F_C : ℝ≥0∞) ≤
        (Metric.coveringNumber ε₂ F₀ : ℝ≥0∞) +
          (∑ v ∈ T, (Metric.coveringNumber ε₂ (Dynamics.wordMap w v '' (C : Set X)) : ℝ≥0∞)) +
          (W.card : ℝ≥0∞) := by
      have h1 := ENat.toENNReal_mono (hcov_sub.trans (hcov_u1.trans (add_le_add_left hcov_u2 _)))
      rw [ENat.toENNReal_add, ENat.toENNReal_add] at h1
      refine h1.trans (add_le_add (add_le_add_right ?_ _) ?_)
      · have hsum_T :
            (∑ v ∈ T, Metric.coveringNumber ε₂ (Dynamics.wordMap w v '' (C : Set X))).toENNReal =
            ∑ v ∈ T, (Metric.coveringNumber ε₂ (Dynamics.wordMap w v '' (C : Set X)) : ℝ≥0∞) := by
          induction T using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => simp [Finset.sum_insert ha, ENat.toENNReal_add, ih]
        exact (ENat.toENNReal_mono hcov_T).trans_eq hsum_T
      · have hsum_W : (∑ w₀ ∈ W, Metric.coveringNumber ε₂
            (Metric.closedBall (Dynamics.wordMap w w₀ x₀) (ε₂ : ℝ))).toENNReal =
            ∑ w₀ ∈ W, (Metric.coveringNumber ε₂
              (Metric.closedBall (Dynamics.wordMap w w₀ x₀) (ε₂ : ℝ)) : ℝ≥0∞) := by
          induction W using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih => simp [Finset.sum_insert ha, ENat.toENNReal_add, ih]
        have hW1 : ∑ w₀ ∈ W, (Metric.coveringNumber ε₂
            (Metric.closedBall (Dynamics.wordMap w w₀ x₀) (ε₂ : ℝ)) : ℝ≥0∞) ≤
            ∑ _w₀ ∈ W, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun w₀ _ ↦ by
            simpa using ENat.toENNReal_mono (coveringNumber_closedBall_self_le_one _ _)
        exact ((ENat.toENNReal_mono hcov_W).trans_eq hsum_W).trans (hW1.trans_eq (by simp))
    have hT_real_sum :
        (∑ v ∈ T, (Metric.coveringNumber ε₂ (Dynamics.wordMap w v '' (C : Set X)) : ℝ≥0∞)) ≤
          ENNReal.ofReal ((C₂ : ℝ) * D ^ (t : ℝ) / (1 - ρ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ)) := by
      refine (Finset.sum_le_sum hcov_T_term).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ mul_nonneg
        (mul_nonneg (mul_nonneg C₂.coe_nonneg (Real.rpow_nonneg hD_pos.le _))
          (Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun i ↦ (hsim i).pos.le) v) _))
        (Real.rpow_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg ε₂)) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfactor : ∑ v ∈ T,
          (C₂ : ℝ) * D ^ (t : ℝ) * (Dynamics.wordProd c v) ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ) =
          (C₂ : ℝ) * D ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ) *
            ∑ v ∈ T, (Dynamics.wordProd c v) ^ (t : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hfactor]
      have hpre : 0 ≤ (C₂ : ℝ) * D ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ) :=
        mul_nonneg (mul_nonneg C₂.coe_nonneg (Real.rpow_nonneg hD_pos.le _))
          (Real.rpow_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg ε₂)) _)
      calc (C₂ : ℝ) * D ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ) *
            ∑ v ∈ T, (Dynamics.wordProd c v) ^ (t : ℝ)
          ≤ (C₂ : ℝ) * D ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ) * (1 / (1 - ρ)) :=
            mul_le_mul_of_nonneg_left hsumT_le hpre
        _ = (C₂ : ℝ) * D ^ (t : ℝ) / (1 - ρ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ) := by ring
    have hF₀_bound : (Metric.coveringNumber ε₂ F₀ : ℝ≥0∞) ≤
        ENNReal.ofReal ((C₁ : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ)) := by
      refine (hboxF₀.2 hε₂0 hε₂1).trans ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      simp [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv]
    have hW_bound : (W.card : ℝ≥0∞) ≤
        ENNReal.ofReal ((D / cmin) ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ)) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hW_card_le
    have h2_scale : (ε₂ : ℝ)⁻¹ ^ (t : ℝ) = 2 ^ (t : ℝ) * (ε : ℝ)⁻¹ ^ (t : ℝ) := by
      dsimp only [ε₂]
      rw [NNReal.coe_div, NNReal.coe_ofNat, inv_div, div_eq_mul_inv,
        Real.mul_rpow zero_le_two (inv_nonneg.mpr (NNReal.coe_nonneg ε))]
    refine hstep1.trans ((add_le_add (add_le_add hF₀_bound hT_real_sum) hW_bound).trans_eq ?_)
    have hnn1 : 0 ≤ (C₁ : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ) :=
      mul_nonneg C₁.coe_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg ε₂)) _)
    have hnn2 : 0 ≤ (C₂ : ℝ) * D ^ (t : ℝ) / (1 - ρ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ) :=
      mul_nonneg
        (div_nonneg (mul_nonneg C₂.coe_nonneg (Real.rpow_nonneg hD_pos.le _)) (by linarith))
        (Real.rpow_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg ε₂)) _)
    have hnn3 : 0 ≤ (D / cmin) ^ (t : ℝ) * (ε₂ : ℝ)⁻¹ ^ (t : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg hD_pos.le hcmin_pos.le) _)
        (Real.rpow_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg ε₂)) _)
    rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3]
    congr 1
    rw [h2_scale]
    dsimp only [K_tot]
    ring
  refine htotal.trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul,
    Real.coe_toNNReal K_tot hK_nonneg, NNReal.coe_rpow, NNReal.coe_inv]

/-- Upper box-counting dimension formula for an inhomogeneous self-similar attractor $F_C$ in
$\mathbb{R}^d$ when the contracted branch images $w_i(F_C)$ are pairwise disjoint. -/
theorem upperBoxDim_inhomAttractor_eq_max_of_isContractingSimilarity_of_pairwiseDisjoint_branches
    {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] {r : ℝ≥0} {c : ι → ℝ}
    {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hr : Dynamics.IsHyperbolicIFSWith r w)
    (hsim : ∀ i : ι, Dynamics.IsContractingSimilarity (c i) (w i))
    (C : NonemptyCompacts (EuclideanSpace ℝ (Fin d)))
    (hdisj : Pairwise fun i j : ι ↦
      Disjoint (w i '' (inhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))))
        (w j '' (inhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))))) :
    Metric.upperBoxDim (inhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))) =
      max (Metric.upperBoxDim (hr.attractor : Set (EuclideanSpace ℝ (Fin d))))
        (Metric.upperBoxDim (C : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine le_antisymm ?_ (max_upperBoxDim_le_upperBoxDim_inhomAttractor hr C)
  let t₀ : ℝ≥0∞ :=
    max (Metric.upperBoxDim (hr.attractor : Set (EuclideanSpace ℝ (Fin d))))
      (Metric.upperBoxDim (C : Set (EuclideanSpace ℝ (Fin d))))
  rcases eq_top_or_lt_top t₀ with ht₀ | ht₀
  · dsimp only [t₀] at ht₀
    rw [ht₀]
    exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let s₀ : ℝ≥0 := t₀.toNNReal
    have hs₀_eq : (s₀ : ℝ≥0∞) = t₀ := ENNReal.coe_toNNReal ht₀.ne
    have ht₀_lt : t₀ < ((s₀ + δ : ℝ≥0) : ℝ≥0∞) := by
      rw [← hs₀_eq, ENNReal.coe_lt_coe]
      exact lt_add_of_pos_right s₀ hδ
    obtain ⟨C_tot, hbox⟩ := hasBoxScaling_inhomAttractor_of_gt hr hsim C hdisj ht₀_lt
    refine (Metric.upperBoxDim_le_of_hasBoxScaling hbox).trans ?_
    rw [ENNReal.coe_add, hs₀_eq]

/-- **Theorem `doinhomoprsets` (2) (Section 2.9)**: for a finite nonempty family of contracting
similarities $w : \iota \to \mathbb{R}^d \to \mathbb{R}^d$ and a nonempty compact condensation set
$C \in \mathcal{K}(\mathbb{R}^d)$ such that the pieces $f_0(F_C) = C$ and
$f_i(F_C) = w_i(F_C)$ ($i \in \iota$) are pairwise disjoint, the upper box-counting dimension of
the inhomogeneous attractor $F_C$ satisfies
$$\overline{\dim}_{\mathrm{B}}(F_C) =
\max\{\overline{\dim}_{\mathrm{B}}(F_{\emptyset}), \overline{\dim}_{\mathrm{B}}(C)\}.$$ -/
theorem upperBoxDim_inhomAttractor_eq_max_of_isContractingSimilarity_of_pairwiseDisjoint
    {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] {r : ℝ≥0} {c : ι → ℝ}
    {w : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hr : Dynamics.IsHyperbolicIFSWith r w)
    (hsim : ∀ i : ι, Dynamics.IsContractingSimilarity (c i) (w i))
    (C : NonemptyCompacts (EuclideanSpace ℝ (Fin d)))
    (hdisj : Pairwise fun i j : Option ι ↦
      Disjoint
        (Option.elim i (C : Set (EuclideanSpace ℝ (Fin d)))
          fun k ↦ w k '' (inhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))))
        (Option.elim j (C : Set (EuclideanSpace ℝ (Fin d)))
          fun k ↦ w k '' (inhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))))) :
    Metric.upperBoxDim (inhomAttractor hr C : Set (EuclideanSpace ℝ (Fin d))) =
      max (Metric.upperBoxDim (hr.attractor : Set (EuclideanSpace ℝ (Fin d))))
        (Metric.upperBoxDim (C : Set (EuclideanSpace ℝ (Fin d)))) :=
  upperBoxDim_inhomAttractor_eq_max_of_isContractingSimilarity_of_pairwiseDisjoint_branches hr hsim
    C (hdisj.comp_of_injective (Option.some_injective ι))

end Dimensions

end Papers.arxiv_2603_12890
