module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Xu, Mingdong Yang, "An Optimal
   Algorithm for Cardinality-Constrained Diameter Partitioning", arXiv:2605.03431,
   https://arxiv.org/abs/2605.03431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Cardinality-Constrained Diameter Partitioning: Core Definitions

Core definitions and basic API for `arXiv:2605.03431` (*An Optimal Algorithm for
Cardinality-Constrained Diameter Partitioning* by Chao Xu and Mingdong Yang).

## Main definitions

* `Papers.arxiv_2605_03431.colorClass`, `HasZeroCard`, `HasCard`: color classes and
  cardinality constraints of a 2-coloring `φ : V → Bool`.
* `Papers.arxiv_2605_03431.subsetDiam`, `partDiam`, `optDiam`: subset diameter, partition
  diameter, and optimal cardinality-constrained diameter (with `-∞ = ⊥` in `WithBot ℝ` and
  infeasibility `⊤` in `WithTop (WithBot ℝ)`).
* `Papers.arxiv_2605_03431.subsetDisp`, `partDisp`, `optDisp`: dual maximum-dispersion (2-MDCC)
  objectives and exact negation duality with diameter partitioning.
* `Papers.arxiv_2605_03431.thresholdGraph`, `lowerThresholdGraph`, `IsProperTwoColoring`,
  `AdmitsProperTwoColoring`: threshold graphs `G_{>λ}` / `G_{<λ}` and proper 2-colorings.
* `Papers.arxiv_2605_03431.IsMaxSpanningTree`, `treeMonoMax`, `optTreeBottleneck`:
  maximum spanning trees (bridged to `SimpleGraph.IsMST`), heaviest monochromatic tree edge `M(φ)`,
  and bottleneck tree 2-coloring optimum `M*(c)` (plus dual `treeMonoMin` / `optTreeMaxMin`).
* `Papers.arxiv_2605_03431.RootedTree`: inductive rooted trees representing `SimpleGraph.IsTree`.

## Main results

* `admitsProperTwoColoring_complete_thresholdGraph_iff_optDiam_le`: Avis's threshold equivalence
  between proper 2-colorings of `G_{>λ}` and optimal diameter `≤ λ`.
* `optDisp_eq_negWithTopWithBot_optDiam_neg`: exact equivalence of diameter partitioning and
  2-MDCC via weight negation.
* `exists_isMaxSpanningTree`: existence of a maximum spanning tree on any finite connected graph.
* `exists_rootedTree_represents`: every finite `SimpleGraph.IsTree` rooted at `r` admits an
  inductive `RootedTree` representation.
-/

public section

namespace Papers.arxiv_2605_03431

section Colorings

variable {V : Type*}

/-- The color class `φ⁻¹(b)` of a 2-coloring `φ : V → Bool`. -/
@[expose] def colorClass [Fintype V] (φ : V → Bool) (b : Bool) : Finset V :=
  Finset.univ.filter fun v => φ v = b

/-- Swapping the two colors of a 2-coloring `φ : V → Bool`. -/
@[expose] def flipColor (φ : V → Bool) : V → Bool :=
  fun v => !(φ v)

/-- `φ` puts exactly `c` vertices in color class `false` (corresponding to `|φ⁻¹(0)| = c`). -/
@[expose] def HasZeroCard [Fintype V] (φ : V → Bool) (c : ℕ) : Prop :=
  (colorClass φ false).card = c

/-- One of the two color classes of `φ` has cardinality `c`. -/
@[expose] def HasCard [Fintype V] (φ : V → Bool) (c : ℕ) : Prop :=
  (colorClass φ false).card = c ∨ (colorClass φ true).card = c

@[simp]
theorem mem_colorClass [Fintype V] {φ : V → Bool} {b : Bool} {v : V} :
    v ∈ colorClass φ b ↔ φ v = b := by
  simp [colorClass]

/-- `HasZeroCard φ c` holds iff color class `false` has cardinality `c`. -/
theorem hasZeroCard_iff [Fintype V] {φ : V → Bool} {c : ℕ} :
    HasZeroCard φ c ↔ (colorClass φ false).card = c :=
  Iff.rfl

@[simp]
theorem flipColor_apply (φ : V → Bool) (v : V) : flipColor φ v = !(φ v) :=
  rfl

@[simp]
theorem flipColor_flipColor (φ : V → Bool) : flipColor (flipColor φ) = φ := by
  funext v
  simp [flipColor]

@[simp]
theorem colorClass_flipColor [Fintype V] (φ : V → Bool) (b : Bool) :
    colorClass (flipColor φ) b = colorClass φ (!b) := by
  ext v
  cases b <;> cases h : φ v <;> simp [colorClass, flipColor, h]

/-- The two color classes of `φ` partition `V`, so their cardinalities sum to `|V|`. -/
theorem card_colorClass_add_card_colorClass [Fintype V] (φ : V → Bool) :
    (colorClass φ false).card + (colorClass φ true).card = Fintype.card V := by
  classical
  have hdisj : Disjoint (colorClass φ false) (colorClass φ true) := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    simp only [mem_colorClass] at hv0 hv1
    exact Bool.false_ne_true (hv0.symm.trans hv1)
  have hunion : colorClass φ false ∪ colorClass φ true = Finset.univ := by
    ext v
    cases h : φ v <;> simp [colorClass, h]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- Flipping colors preserves `HasCard φ c`. -/
theorem hasCard_flipColor_iff [Fintype V] (φ : V → Bool) (c : ℕ) :
    HasCard (flipColor φ) c ↔ HasCard φ c := by
  simp only [HasCard, colorClass_flipColor, Bool.not_false, Bool.not_true, or_comm]

/-- A coloring with `HasZeroCard φ c` also satisfies `HasCard φ c`. -/
theorem HasZeroCard.toHasCard [Fintype V] {φ : V → Bool} {c : ℕ} (h : HasZeroCard φ c) :
    HasCard φ c :=
  Or.inl h

/-- Any `c ≤ |V|` is realized as `|φ⁻¹(0)| = c` by some 2-coloring `φ`. -/
theorem exists_hasZeroCard_of_le [Fintype V] {c : ℕ} (hc : c ≤ Fintype.card V) :
    ∃ φ : V → Bool, HasZeroCard φ c := by
  classical
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hc)
  refine ⟨fun v => decide (v ∉ S), ?_⟩
  have hEq : colorClass (fun v => decide (v ∉ S)) false = S := by
    ext v
    simp [colorClass]
  rw [HasZeroCard, hEq]
  exact hScard

/-- If `HasZeroCard φ c`, then `c ≤ |V|`. -/
theorem HasZeroCard.le_card [Fintype V] {φ : V → Bool} {c : ℕ} (h : HasZeroCard φ c) :
    c ≤ Fintype.card V := by
  have hsum := card_colorClass_add_card_colorClass φ
  rw [HasZeroCard] at h
  omega

/-- If `HasCard φ c`, then `c ≤ |V|`. -/
theorem HasCard.le_card [Fintype V] {φ : V → Bool} {c : ℕ} (h : HasCard φ c) :
    c ≤ Fintype.card V := by
  have hsum := card_colorClass_add_card_colorClass φ
  rcases h with h0 | h1 <;> omega

end Colorings

section DiameterAndDispersion

variable {V : Type*}

/-- Diameter of a vertex subset `S` under edge weights `w : Sym2 V → ℝ`, defined as
`max_{u ≠ v ∈ S} w(uv)` in `WithBot ℝ` (equal to `⊥ = -∞` when `|S| ≤ 1`). -/
noncomputable def subsetDiam (w : Sym2 V → ℝ) (S : Finset V) : WithBot ℝ := by
  classical
  exact S.offDiag.sup fun p => (w s(p.1, p.2) : WithBot ℝ)

/-- `subsetDiam w S ≤ x` iff every distinct pair in `S` has weight at most `x`. -/
theorem subsetDiam_le_iff {w : Sym2 V → ℝ} {S : Finset V} {x : WithBot ℝ} :
    subsetDiam w S ≤ x ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (w s(u, v) : WithBot ℝ) ≤ x := by
  classical
  simp only [subsetDiam, Finset.sup_le_iff, Finset.mem_offDiag, Prod.forall]
  constructor
  · intro h u hu v hv huv
    exact h u v ⟨hu, hv, huv⟩
  · intro h u v ⟨hu, hv, huv⟩
    exact h u hu v hv huv

/-- Every distinct pair in `S` lower-bounds `subsetDiam w S`. -/
theorem le_subsetDiam {w : Sym2 V → ℝ} {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    (w s(u, v) : WithBot ℝ) ≤ subsetDiam w S :=
  subsetDiam_le_iff.mp le_rfl u hu v hv huv

/-- Monotonicity of `subsetDiam` under subset inclusion. -/
@[gcongr]
theorem subsetDiam_mono {w : Sym2 V → ℝ} {S T : Finset V} (hST : S ⊆ T) :
    subsetDiam w S ≤ subsetDiam w T :=
  subsetDiam_le_iff.mpr fun _ hu _ hv huv => le_subsetDiam (hST hu) (hST hv) huv

/-- A subset of cardinality at most `1` has diameter `⊥` (`-∞`). -/
theorem subsetDiam_eq_bot_of_card_le_one (w : Sym2 V → ℝ) {S : Finset V} (hS : S.card ≤ 1) :
    subsetDiam w S = ⊥ := by
  rw [← le_bot_iff, subsetDiam_le_iff]
  intro u hu v hv huv
  exact False.elim (huv (Finset.card_le_one.mp hS u hu v hv))

@[simp]
theorem subsetDiam_empty (w : Sym2 V → ℝ) : subsetDiam w (∅ : Finset V) = ⊥ :=
  subsetDiam_eq_bot_of_card_le_one w (by simp)

@[simp]
theorem subsetDiam_singleton (w : Sym2 V → ℝ) (v : V) : subsetDiam w ({v} : Finset V) = ⊥ :=
  subsetDiam_eq_bot_of_card_le_one w (by simp)

/-- If `subsetDiam w S ≠ ⊥`, it is attained by a pair of distinct vertices in `S`. -/
theorem exists_eq_subsetDiam {w : Sym2 V → ℝ} {S : Finset V} (h : subsetDiam w S ≠ ⊥) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ (w s(u, v) : WithBot ℝ) = subsetDiam w S := by
  classical
  have hne : S.offDiag.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact h (by simp [subsetDiam, hemp])
  obtain ⟨⟨u, v⟩, hp, heq⟩ :=
    Finset.exists_mem_eq_sup S.offDiag hne (fun p => (w s(p.1, p.2) : WithBot ℝ))
  rw [Finset.mem_offDiag] at hp
  exact ⟨u, hp.1, v, hp.2.1, hp.2.2, heq.symm⟩

/-- Partition diameter `max { diam(φ⁻¹(0)), diam(φ⁻¹(1)) }` of a 2-coloring `φ`. -/
noncomputable def partDiam [Fintype V] (w : Sym2 V → ℝ) (φ : V → Bool) : WithBot ℝ :=
  subsetDiam w (colorClass φ false) ⊔ subsetDiam w (colorClass φ true)

/-- `partDiam w φ ≤ x` iff every `φ`-monochromatic distinct pair has weight at most `x`. -/
theorem partDiam_le_iff [Fintype V] {w : Sym2 V → ℝ} {φ : V → Bool} {x : WithBot ℝ} :
    partDiam w φ ≤ x ↔ ∀ u v : V, u ≠ v → φ u = φ v → (w s(u, v) : WithBot ℝ) ≤ x := by
  simp only [partDiam, sup_le_iff, subsetDiam_le_iff, mem_colorClass]
  constructor
  · rintro ⟨h0, h1⟩ u v huv hcol
    cases hu : φ u
    · exact h0 u hu v (hcol.symm.trans hu) huv
    · exact h1 u hu v (hcol.symm.trans hu) huv
  · intro h
    exact ⟨fun u hu v hv huv => h u v huv (hu.trans hv.symm),
      fun u hu v hv huv => h u v huv (hu.trans hv.symm)⟩

/-- Every `φ`-monochromatic distinct pair lower-bounds `partDiam w φ`. -/
theorem le_partDiam [Fintype V] {w : Sym2 V → ℝ} {φ : V → Bool} {u v : V}
    (huv : u ≠ v) (hcol : φ u = φ v) :
    (w s(u, v) : WithBot ℝ) ≤ partDiam w φ :=
  partDiam_le_iff.mp le_rfl u v huv hcol

/-- Swapping colors leaves `partDiam` unchanged. -/
@[simp]
theorem partDiam_flipColor [Fintype V] (w : Sym2 V → ℝ) (φ : V → Bool) :
    partDiam w (flipColor φ) = partDiam w φ := by
  simp only [partDiam, colorClass_flipColor, Bool.not_false, Bool.not_true, sup_comm]

/-- If `partDiam w φ ≠ ⊥`, it is attained by a `φ`-monochromatic distinct pair. -/
theorem exists_eq_partDiam [Fintype V] {w : Sym2 V → ℝ} {φ : V → Bool} (h : partDiam w φ ≠ ⊥) :
    ∃ u v : V, u ≠ v ∧ φ u = φ v ∧ (w s(u, v) : WithBot ℝ) = partDiam w φ := by
  unfold partDiam at h ⊢
  rcases le_total (subsetDiam w (colorClass φ false)) (subsetDiam w (colorClass φ true)) with
    hle | hle
  · rw [sup_eq_right.mpr hle] at h ⊢
    obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_eq_subsetDiam h
    exact ⟨u, v, huv, (mem_colorClass.mp hu).trans (mem_colorClass.mp hv).symm, heq⟩
  · rw [sup_eq_left.mpr hle] at h ⊢
    obtain ⟨u, hu, v, hv, huv, heq⟩ := exists_eq_subsetDiam h
    exact ⟨u, v, huv, (mem_colorClass.mp hu).trans (mem_colorClass.mp hv).symm, heq⟩

/-- Optimal diameter partitioning value at target cardinality `c`: minimum of `partDiam w φ`
over all 2-colorings with `|φ⁻¹(0)| = c` (valued in `WithTop (WithBot ℝ)`, equal to `⊤` iff
`c > |V|`). -/
noncomputable def optDiam [Fintype V] (w : Sym2 V → ℝ) (c : ℕ) : WithTop (WithBot ℝ) := by
  classical
  exact (Finset.univ.filter fun φ : V → Bool => HasZeroCard φ c).inf fun φ =>
    ((partDiam w φ : WithBot ℝ) : WithTop (WithBot ℝ))

/-- `x ≤ optDiam w c` iff every cardinality-`c` coloring has partition diameter at least `x`. -/
theorem le_optDiam_iff [Fintype V] {w : Sym2 V → ℝ} {c : ℕ} {x : WithTop (WithBot ℝ)} :
    x ≤ optDiam w c ↔ ∀ φ : V → Bool, HasZeroCard φ c → x ≤ (partDiam w φ : WithTop (WithBot ℝ)) :=
  by
  classical
  simp only [optDiam, Finset.le_inf_iff, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Any 2-coloring with `|φ⁻¹(0)| = c` upper-bounds `optDiam w c`. -/
theorem optDiam_le_of_hasZeroCard [Fintype V] {w : Sym2 V → ℝ} {c : ℕ} {φ : V → Bool}
    (hφ : HasZeroCard φ c) :
    optDiam w c ≤ (partDiam w φ : WithTop (WithBot ℝ)) :=
  le_optDiam_iff.mp le_rfl φ hφ

/-- Any 2-coloring with `HasCard φ c` upper-bounds `optDiam w c`. -/
theorem optDiam_le_of_hasCard [Fintype V] {w : Sym2 V → ℝ} {c : ℕ} {φ : V → Bool}
    (hφ : HasCard φ c) :
    optDiam w c ≤ (partDiam w φ : WithTop (WithBot ℝ)) := by
  rcases hφ with h0 | h1
  · exact optDiam_le_of_hasZeroCard h0
  · have hflip : HasZeroCard (flipColor φ) c := by
      simpa [HasZeroCard] using h1
    simpa [partDiam_flipColor] using optDiam_le_of_hasZeroCard (w := w) hflip

/-- When `c ≤ |V|`, `optDiam w c` is attained by some 2-coloring `φ` with `|φ⁻¹(0)| = c`. -/
theorem exists_eq_optDiam [Fintype V] (w : Sym2 V → ℝ) {c : ℕ} (hc : c ≤ Fintype.card V) :
    ∃ φ : V → Bool, HasZeroCard φ c ∧ (partDiam w φ : WithTop (WithBot ℝ)) = optDiam w c := by
  classical
  obtain ⟨φ₀, hφ₀⟩ := exists_hasZeroCard_of_le (V := V) hc
  have hne : (Finset.univ.filter fun φ : V → Bool => HasZeroCard φ c).Nonempty :=
    ⟨φ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ₀⟩⟩
  obtain ⟨φ, hφ, heq⟩ := Finset.exists_mem_eq_inf _ hne
    (fun φ : V → Bool => (partDiam w φ : WithTop (WithBot ℝ)))
  exact ⟨φ, (Finset.mem_filter.mp hφ).2, heq.symm⟩

/-- `optDiam w c ≤ x` iff there exists a coloring with `HasCard φ c` and `partDiam w φ ≤ x`. -/
theorem optDiam_le_coe_iff [Fintype V] {w : Sym2 V → ℝ} {c : ℕ} {x : WithBot ℝ} :
    optDiam w c ≤ (x : WithTop (WithBot ℝ)) ↔
      ∃ φ : V → Bool, HasCard φ c ∧ partDiam w φ ≤ x := by
  constructor
  · intro h
    by_cases hc : c ≤ Fintype.card V
    · obtain ⟨φ, hφ, heq⟩ := exists_eq_optDiam w hc
      rw [← heq] at h
      exact ⟨φ, hφ.toHasCard, WithTop.coe_le_coe.mp h⟩
    · have hempty : ∀ φ : V → Bool, ¬ HasZeroCard φ c := fun φ hφ => hc hφ.le_card
      have htop : optDiam w c = ⊤ := by
        rw [← top_le_iff, le_optDiam_iff]
        intro φ hφ
        exact False.elim (hempty φ hφ)
      rw [htop] at h
      exact False.elim (not_le_of_gt (WithTop.coe_lt_top x) h)
  · rintro ⟨φ, hφ, hle⟩
    exact (optDiam_le_of_hasCard hφ).trans (WithTop.coe_le_coe.mpr hle)

/-! ### Maximum dispersion (2-MDCC) and negation duality -/

/-- Dispersion of a vertex subset `S`: minimum weight of a distinct pair in `S` in `WithTop ℝ`
(equal to `⊤ = +∞` when `|S| ≤ 1`). -/
noncomputable def subsetDisp (w : Sym2 V → ℝ) (S : Finset V) : WithTop ℝ := by
  classical
  exact S.offDiag.inf fun p => (w s(p.1, p.2) : WithTop ℝ)

/-- `x ≤ subsetDisp w S` iff every distinct pair in `S` has weight at least `x`. -/
theorem le_subsetDisp_iff {w : Sym2 V → ℝ} {S : Finset V} {x : WithTop ℝ} :
    x ≤ subsetDisp w S ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → x ≤ (w s(u, v) : WithTop ℝ) := by
  classical
  simp only [subsetDisp, Finset.le_inf_iff, Finset.mem_offDiag, Prod.forall]
  constructor
  · intro h u hu v hv huv
    exact h u v ⟨hu, hv, huv⟩
  · intro h u v ⟨hu, hv, huv⟩
    exact h u hu v hv huv

/-- Every distinct pair in `S` upper-bounds `subsetDisp w S`. -/
theorem subsetDisp_le {w : Sym2 V → ℝ} {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    subsetDisp w S ≤ (w s(u, v) : WithTop ℝ) :=
  le_subsetDisp_iff.mp le_rfl u hu v hv huv

/-- Partition dispersion `min { disp(φ⁻¹(0)), disp(φ⁻¹(1)) }` of a 2-coloring `φ`. -/
noncomputable def partDisp [Fintype V] (w : Sym2 V → ℝ) (φ : V → Bool) : WithTop ℝ :=
  subsetDisp w (colorClass φ false) ⊓ subsetDisp w (colorClass φ true)

/-- `x ≤ partDisp w φ` iff every `φ`-monochromatic distinct pair has weight at least `x`. -/
theorem le_partDisp_iff [Fintype V] {w : Sym2 V → ℝ} {φ : V → Bool} {x : WithTop ℝ} :
    x ≤ partDisp w φ ↔ ∀ u v : V, u ≠ v → φ u = φ v → x ≤ (w s(u, v) : WithTop ℝ) := by
  simp only [partDisp, le_inf_iff, le_subsetDisp_iff, mem_colorClass]
  constructor
  · rintro ⟨h0, h1⟩ u v huv hcol
    cases hu : φ u
    · exact h0 u hu v (hcol.symm.trans hu) huv
    · exact h1 u hu v (hcol.symm.trans hu) huv
  · intro h
    exact ⟨fun u hu v hv huv => h u v huv (hu.trans hv.symm),
      fun u hu v hv huv => h u v huv (hu.trans hv.symm)⟩

/-- Swapping colors leaves `partDisp` unchanged. -/
@[simp]
theorem partDisp_flipColor [Fintype V] (w : Sym2 V → ℝ) (φ : V → Bool) :
    partDisp w (flipColor φ) = partDisp w φ := by
  simp only [partDisp, colorClass_flipColor, Bool.not_false, Bool.not_true, inf_comm]

/-- Optimal 2-MDCC dispersion value at target cardinality `c`: maximum of `partDisp w φ`
over all 2-colorings with `|φ⁻¹(0)| = c` (in `WithBot (WithTop ℝ)`, equal to `⊥` iff
`c > |V|`). -/
noncomputable def optDisp [Fintype V] (w : Sym2 V → ℝ) (c : ℕ) : WithBot (WithTop ℝ) := by
  classical
  exact (Finset.univ.filter fun φ : V → Bool => HasZeroCard φ c).sup fun φ =>
    ((partDisp w φ : WithTop ℝ) : WithBot (WithTop ℝ))

/-- `optDisp w c ≤ x` iff every cardinality-`c` coloring has partition dispersion at most `x`. -/
theorem optDisp_le_iff [Fintype V] {w : Sym2 V → ℝ} {c : ℕ} {x : WithBot (WithTop ℝ)} :
    optDisp w c ≤ x ↔ ∀ φ : V → Bool, HasZeroCard φ c → (partDisp w φ : WithBot (WithTop ℝ)) ≤ x :=
  by
  classical
  simp only [optDisp, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Any 2-coloring with `|φ⁻¹(0)| = c` lower-bounds `optDisp w c`. -/
theorem le_optDisp_of_hasZeroCard [Fintype V] {w : Sym2 V → ℝ} {c : ℕ} {φ : V → Bool}
    (hφ : HasZeroCard φ c) :
    (partDisp w φ : WithBot (WithTop ℝ)) ≤ optDisp w c :=
  optDisp_le_iff.mp le_rfl φ hφ

/-- Any 2-coloring with `HasCard φ c` lower-bounds `optDisp w c`. -/
theorem le_optDisp_of_hasCard [Fintype V] {w : Sym2 V → ℝ} {c : ℕ} {φ : V → Bool}
    (hφ : HasCard φ c) :
    (partDisp w φ : WithBot (WithTop ℝ)) ≤ optDisp w c := by
  rcases hφ with h0 | h1
  · exact le_optDisp_of_hasZeroCard h0
  · have hflip : HasZeroCard (flipColor φ) c := by
      simpa [HasZeroCard] using h1
    simpa [partDisp_flipColor] using le_optDisp_of_hasZeroCard (w := w) hflip

/-- When `c ≤ |V|`, `optDisp w c` is attained by some 2-coloring `φ` with `|φ⁻¹(0)| = c`. -/
theorem exists_eq_optDisp [Fintype V] (w : Sym2 V → ℝ) {c : ℕ} (hc : c ≤ Fintype.card V) :
    ∃ φ : V → Bool, HasZeroCard φ c ∧ (partDisp w φ : WithBot (WithTop ℝ)) = optDisp w c := by
  classical
  obtain ⟨φ₀, hφ₀⟩ := exists_hasZeroCard_of_le (V := V) hc
  have hne : (Finset.univ.filter fun φ : V → Bool => HasZeroCard φ c).Nonempty :=
    ⟨φ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ₀⟩⟩
  obtain ⟨φ, hφ, heq⟩ := Finset.exists_mem_eq_sup _ hne
    (fun φ : V → Bool => (partDisp w φ : WithBot (WithTop ℝ)))
  exact ⟨φ, (Finset.mem_filter.mp hφ).2, heq.symm⟩

/-- Order-reversing negation map `WithBot ℝ → WithTop ℝ` sending `-∞ ↦ +∞` and `r ↦ -r`. -/
@[expose] def negWithBot : WithBot ℝ → WithTop ℝ
  | ⊥ => ⊤
  | (r : ℝ) => WithTop.some (-r)

/-- Order-reversing negation map `WithTop ℝ → WithBot ℝ` sending `+∞ ↦ -∞` and `r ↦ -r`. -/
@[expose] def negWithTop : WithTop ℝ → WithBot ℝ
  | ⊤ => ⊥
  | (r : ℝ) => WithBot.some (-r)

/-- Order-reversing negation `WithTop (WithBot ℝ) → WithBot (WithTop ℝ)`. -/
@[expose] def negWithTopWithBot : WithTop (WithBot ℝ) → WithBot (WithTop ℝ)
  | ⊤ => ⊥
  | (x : WithBot ℝ) => WithBot.some (negWithBot x)

@[simp]
theorem negWithBot_bot : negWithBot ⊥ = ⊤ := rfl

@[simp]
theorem negWithBot_coe (r : ℝ) : negWithBot (r : WithBot ℝ) = ((-r : ℝ) : WithTop ℝ) := rfl

@[simp]
theorem negWithTop_top : negWithTop ⊤ = ⊥ := rfl

@[simp]
theorem negWithTop_coe (r : ℝ) : negWithTop (r : WithTop ℝ) = ((-r : ℝ) : WithBot ℝ) := rfl

@[simp]
theorem negWithTop_negWithBot (x : WithBot ℝ) : negWithTop (negWithBot x) = x := by
  cases x with
  | bot => rfl
  | coe r =>
    change ((-(-r) : ℝ) : WithBot ℝ) = (r : WithBot ℝ)
    rw [neg_neg]

@[simp]
theorem negWithBot_negWithTop (x : WithTop ℝ) : negWithBot (negWithTop x) = x := by
  cases x with
  | top => rfl
  | coe r =>
    change ((-(-r) : ℝ) : WithTop ℝ) = (r : WithTop ℝ)
    rw [neg_neg]

/-- `negWithBot` reverses the linear order. -/
theorem negWithBot_le_negWithBot_iff {x y : WithBot ℝ} :
    negWithBot x ≤ negWithBot y ↔ y ≤ x := by
  cases x with
  | bot =>
    cases y with
    | bot => simp
    | coe b => simp
  | coe a =>
    cases y with
    | bot => simp
    | coe b =>
      change ((-a : ℝ) : WithTop ℝ) ≤ ((-b : ℝ) : WithTop ℝ) ↔ (b : WithBot ℝ) ≤ (a : WithBot ℝ)
      simp only [WithTop.coe_le_coe, WithBot.coe_le_coe, neg_le_neg_iff]

/-- `negWithBot` converts `⊔` into `⊓`. -/
theorem negWithBot_sup (x y : WithBot ℝ) :
    negWithBot (x ⊔ y) = negWithBot x ⊓ negWithBot y := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.mpr h, inf_eq_right.mpr (negWithBot_le_negWithBot_iff.mpr h)]
  · rw [sup_eq_left.mpr h, inf_eq_left.mpr (negWithBot_le_negWithBot_iff.mpr h)]

/-- `negWithBot` converts `Finset.sup` into `Finset.inf`. -/
theorem negWithBot_finset_sup {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    negWithBot (s.sup f) = s.inf (fun i => negWithBot (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [negWithBot]
  | insert a s _ ih => simp [Finset.sup_insert, Finset.inf_insert, negWithBot_sup, ih]

/-- `negWithTopWithBot` reverses the linear order. -/
theorem negWithTopWithBot_le_iff {x y : WithTop (WithBot ℝ)} :
    negWithTopWithBot x ≤ negWithTopWithBot y ↔ y ≤ x := by
  cases x with
  | top =>
    cases y with
    | top => simp [negWithTopWithBot]
    | coe b => simp [negWithTopWithBot]
  | coe a =>
    cases y with
    | top => simp [negWithTopWithBot]
    | coe b =>
      simp only [negWithTopWithBot, WithBot.coe_le_coe, WithTop.coe_le_coe]
      exact negWithBot_le_negWithBot_iff

/-- `negWithTopWithBot` converts `⊓` into `⊔`. -/
theorem negWithTopWithBot_inf (x y : WithTop (WithBot ℝ)) :
    negWithTopWithBot (x ⊓ y) = negWithTopWithBot x ⊔ negWithTopWithBot y := by
  rcases le_total x y with h | h
  · rw [inf_eq_left.mpr h, sup_eq_left.mpr (negWithTopWithBot_le_iff.mpr h)]
  · rw [inf_eq_right.mpr h, sup_eq_right.mpr (negWithTopWithBot_le_iff.mpr h)]

/-- `negWithTopWithBot` converts `Finset.inf` into `Finset.sup`. -/
theorem negWithTopWithBot_finset_inf {ι : Type*} (s : Finset ι) (f : ι → WithTop (WithBot ℝ)) :
    negWithTopWithBot (s.inf f) = s.sup (fun i => negWithTopWithBot (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [negWithTopWithBot]
  | insert a s _ ih => simp [Finset.inf_insert, Finset.sup_insert, negWithTopWithBot_inf, ih]

/-- Negating weights turns subset diameter into subset dispersion. -/
theorem subsetDisp_eq_negWithBot_subsetDiam_neg (w : Sym2 V → ℝ) (S : Finset V) :
    subsetDisp w S = negWithBot (subsetDiam (fun e => -w e) S) := by
  classical
  simp only [subsetDisp, subsetDiam, negWithBot_finset_sup, negWithBot_coe, neg_neg]

/-- Negating weights turns partition diameter into partition dispersion. -/
theorem partDisp_eq_negWithBot_partDiam_neg [Fintype V] (w : Sym2 V → ℝ) (φ : V → Bool) :
    partDisp w φ = negWithBot (partDiam (fun e => -w e) φ) := by
  simp only [partDisp, partDiam, negWithBot_sup, subsetDisp_eq_negWithBot_subsetDiam_neg]

/-- Negating weights turns diameter partitioning into 2-MDCC verbatim. -/
theorem optDisp_eq_negWithTopWithBot_optDiam_neg [Fintype V] (w : Sym2 V → ℝ) (c : ℕ) :
    optDisp w c = negWithTopWithBot (optDiam (fun e => -w e) c) := by
  classical
  simp only [optDisp, optDiam, negWithTopWithBot_finset_inf]
  refine Finset.sup_congr rfl fun φ _ => ?_
  simp [negWithTopWithBot, partDisp_eq_negWithBot_partDiam_neg]

end DiameterAndDispersion

section GraphsAndMST

variable {V : Type*}

/-- The upper threshold subgraph `G_{>λ}` keeping edges of `G` with weight strictly exceeding
`lam`. -/
@[expose] def thresholdGraph (G : SimpleGraph V) (w : Sym2 V → ℝ) (lam : ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ lam < w s(u, v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

/-- The lower threshold subgraph `G_{<λ}` keeping edges of `G` with weight strictly below `lam`
(used for the dual 2-MDCC formulation). -/
@[expose] def lowerThresholdGraph (G : SimpleGraph V) (w : Sym2 V → ℝ) (lam : ℝ) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ w s(u, v) < lam
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

/-- `thresholdGraph G w lam` is a subgraph of `G`. -/
theorem thresholdGraph_le (G : SimpleGraph V) (w : Sym2 V → ℝ) (lam : ℝ) :
    thresholdGraph G w lam ≤ G :=
  fun _ _ h => h.1

/-- `thresholdGraph` is antitone in the threshold `lam`. -/
theorem thresholdGraph_anti (G : SimpleGraph V) (w : Sym2 V → ℝ) {lam₁ lam₂ : ℝ}
    (h : lam₁ ≤ lam₂) :
    thresholdGraph G w lam₂ ≤ thresholdGraph G w lam₁ :=
  fun _ _ hadj => ⟨hadj.1, lt_of_le_of_lt h hadj.2⟩

/-- A 2-coloring `φ : V → Bool` is proper on `G` if adjacent vertices receive different colors. -/
@[expose] def IsProperTwoColoring (G : SimpleGraph V) (φ : V → Bool) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → φ u ≠ φ v

/-- `G` admits a proper 2-coloring of cardinality `c` if some proper 2-coloring has a color class
of size `c`. -/
@[expose] def AdmitsProperTwoColoring [Fintype V] (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ φ : V → Bool, IsProperTwoColoring G φ ∧ HasCard φ c

/-- Swapping colors preserves being a proper 2-coloring. -/
theorem isProperTwoColoring_flipColor_iff {G : SimpleGraph V} {φ : V → Bool} :
    IsProperTwoColoring G (flipColor φ) ↔ IsProperTwoColoring G φ := by
  constructor <;> intro h u v hadj <;> simpa [flipColor] using h hadj

/-- Monotonicity of `IsProperTwoColoring` under passing to a subgraph. -/
theorem IsProperTwoColoring.mono {H G : SimpleGraph V} (hle : H ≤ G) {φ : V → Bool}
    (hφ : IsProperTwoColoring G φ) : IsProperTwoColoring H φ :=
  fun _ _ hadj => hφ (hle hadj)

/-- Monotonicity of `AdmitsProperTwoColoring` under passing to a subgraph. -/
theorem AdmitsProperTwoColoring.mono [Fintype V] {H G : SimpleGraph V} (hle : H ≤ G) {c : ℕ}
    (h : AdmitsProperTwoColoring G c) : AdmitsProperTwoColoring H c :=
  let ⟨φ, hφ, hc⟩ := h
  ⟨φ, hφ.mono hle, hc⟩

/-- Admitting a proper 2-coloring with one class of size `c` is equivalent to admitting one with
`|φ⁻¹(0)| = c`. -/
theorem admitsProperTwoColoring_iff_hasZeroCard [Fintype V] {G : SimpleGraph V} {c : ℕ} :
    AdmitsProperTwoColoring G c ↔ ∃ φ : V → Bool, IsProperTwoColoring G φ ∧ HasZeroCard φ c := by
  constructor
  · rintro ⟨φ, hφ, h0 | h1⟩
    · exact ⟨φ, hφ, h0⟩
    · refine ⟨flipColor φ, isProperTwoColoring_flipColor_iff.mpr hφ, ?_⟩
      simpa [HasZeroCard] using h1
  · rintro ⟨φ, hφ, h0⟩
    exact ⟨φ, hφ, h0.toHasCard⟩

/-- A coloring `φ` properly 2-colors the complete threshold graph `⊤_{>λ}` iff `partDiam w φ ≤ λ`.
-/
theorem isProperTwoColoring_complete_thresholdGraph_iff [Fintype V] (w : Sym2 V → ℝ) (lam : ℝ)
    (φ : V → Bool) :
    IsProperTwoColoring (thresholdGraph (⊤ : SimpleGraph V) w lam) φ ↔
      partDiam w φ ≤ (lam : WithBot ℝ) := by
  rw [partDiam_le_iff]
  constructor
  · intro h u v huv hcol
    rw [WithBot.coe_le_coe]
    by_contra hlt
    push Not at hlt
    exact h ⟨huv, hlt⟩ hcol
  · intro h u v ⟨huv, hgt⟩ hcol
    have hle : w s(u, v) ≤ lam := WithBot.coe_le_coe.mp (h u v huv hcol)
    linarith

/-- **Avis's threshold characterization** (`arXiv:2605.03431`, Section 1): the complete threshold
graph `G_{>λ}` admits a proper 2-coloring of cardinality `c` iff the optimal partition diameter is
at most `λ`. -/
theorem admitsProperTwoColoring_complete_thresholdGraph_iff_optDiam_le [Fintype V]
    (w : Sym2 V → ℝ) (lam : ℝ) (c : ℕ) :
    AdmitsProperTwoColoring (thresholdGraph (⊤ : SimpleGraph V) w lam) c ↔
      optDiam w c ≤ ((lam : WithBot ℝ) : WithTop (WithBot ℝ)) := by
  rw [optDiam_le_coe_iff]
  constructor
  · rintro ⟨φ, hφ, hc⟩
    exact ⟨φ, hc, (isProperTwoColoring_complete_thresholdGraph_iff w lam φ).mp hφ⟩
  · rintro ⟨φ, hc, hle⟩
    exact ⟨φ, (isProperTwoColoring_complete_thresholdGraph_iff w lam φ).mpr hle, hc⟩

/-- Every acyclic simple graph admits a proper 2-coloring `V → Bool`. -/
theorem exists_isProperTwoColoring_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic) :
    ∃ χ : V → Bool, IsProperTwoColoring G χ := by
  let c := hG.coloringTwo
  refine ⟨fun v => decide (c v = 1), fun u v hadj => ?_⟩
  have hne : c u ≠ c v := c.valid hadj
  have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by omega
  rcases h01 (c u) with hu | hu <;> rcases h01 (c v) with hv | hv <;> simp_all

/-- On a connected graph, any two proper 2-colorings agree everywhere or are exact color swaps. -/
theorem eq_or_eq_flipColor_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {χ φ : V → Bool} (hχ : IsProperTwoColoring G χ) (hφ : IsProperTwoColoring G φ) :
    φ = χ ∨ φ = flipColor χ := by
  obtain ⟨r⟩ := hconn.nonempty
  have hwalk : ∀ {u v : V} (p : G.Walk u v), (φ u = χ u ↔ φ v = χ v) := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      have ha : φ a ≠ φ b := hφ hab
      have hb : χ a ≠ χ b := hχ hab
      have hstep : φ a = χ a ↔ φ b = χ b := by
        cases h1 : φ a <;> cases h2 : χ a <;> cases h3 : φ b <;> cases h4 : χ b <;> simp_all
      exact hstep.trans ih
  by_cases hr : φ r = χ r
  · left
    funext v
    obtain ⟨p⟩ := hconn r v
    exact (hwalk p).mp hr
  · right
    funext v
    obtain ⟨p⟩ := hconn r v
    have hne : φ v ≠ χ v := fun h => hr ((hwalk p).mpr h)
    cases h1 : φ v <;> cases h2 : χ v <;> simp_all [flipColor]

/-- `T` is a maximum spanning tree (MAX-MST) of `(G, w)` if `T` is a spanning tree of `G` whose
total edge weight is at least that of every spanning tree of `G`. -/
@[expose] def IsMaxSpanningTree (G : SimpleGraph V) (w : Sym2 V → ℝ) (T : SimpleGraph V) : Prop :=
  G.IsSpanningTree T ∧ ∀ T', G.IsSpanningTree T' →
    SimpleGraph.edgeWeightSum T' w ≤ SimpleGraph.edgeWeightSum T w

/-- `SimpleGraph.edgeWeightSum` commutes with negating weights on a finite graph. -/
theorem edgeWeightSum_neg [Finite V] (H : SimpleGraph V) (w : Sym2 V → ℝ) :
    SimpleGraph.edgeWeightSum H (fun e => -w e) = -SimpleGraph.edgeWeightSum H w := by
  classical
  have : Fintype V := Fintype.ofFinite V
  simp only [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, Finset.sum_neg_distrib]

/-- `T` is a maximum spanning tree for `w` iff `T` is a minimum spanning tree for `-w`. -/
theorem isMaxSpanningTree_iff_isMST_neg [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (T : SimpleGraph V) :
    IsMaxSpanningTree G w T ↔ G.IsMST (fun e => -w e) T := by
  simp only [IsMaxSpanningTree, SimpleGraph.IsMST, edgeWeightSum_neg, neg_le_neg_iff]

/-- Every finite connected graph admits a maximum spanning tree. -/
theorem exists_isMaxSpanningTree [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (w : Sym2 V → ℝ) :
    ∃ T : SimpleGraph V, IsMaxSpanningTree G w T := by
  obtain ⟨T, hT⟩ := SimpleGraph.exists_isMST hconn (fun e => -w e)
  exact ⟨T, (isMaxSpanningTree_iff_isMST_neg G w T).mpr hT⟩

/-- Heaviest `φ`-monochromatic edge of `T`: `M(φ) = max { w(uv) : uv ∈ E(T), φ(u) = φ(v) }`
in `WithBot ℝ` (equal to `⊥ = -∞` when `φ` is a proper 2-coloring of `T`). -/
noncomputable def treeMonoMax [Fintype V] (T : SimpleGraph V) (w : Sym2 V → ℝ)
    (φ : V → Bool) : WithBot ℝ := by
  classical
  exact (Finset.univ.filter fun p : V × V => T.Adj p.1 p.2 ∧ φ p.1 = φ p.2).sup fun p =>
    (w s(p.1, p.2) : WithBot ℝ)

/-- `treeMonoMax T w φ ≤ x` iff every `φ`-monochromatic edge of `T` has weight at most `x`. -/
theorem treeMonoMax_le_iff [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ} {φ : V → Bool}
    {x : WithBot ℝ} :
    treeMonoMax T w φ ≤ x ↔ ∀ u v : V, T.Adj u v → φ u = φ v → (w s(u, v) : WithBot ℝ) ≤ x := by
  classical
  simp only [treeMonoMax, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.forall, and_imp]

/-- Every `φ`-monochromatic edge of `T` lower-bounds `treeMonoMax T w φ`. -/
theorem le_treeMonoMax [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ} {φ : V → Bool}
    {u v : V} (hadj : T.Adj u v) (hcol : φ u = φ v) :
    (w s(u, v) : WithBot ℝ) ≤ treeMonoMax T w φ :=
  treeMonoMax_le_iff.mp le_rfl u v hadj hcol

/-- Swapping colors leaves `treeMonoMax` unchanged. -/
@[simp]
theorem treeMonoMax_flipColor [Fintype V] (T : SimpleGraph V) (w : Sym2 V → ℝ) (φ : V → Bool) :
    treeMonoMax T w (flipColor φ) = treeMonoMax T w φ := by
  apply le_antisymm <;> rw [treeMonoMax_le_iff] <;> intro u v hadj hcol
  · exact le_treeMonoMax hadj (by simpa [flipColor] using hcol)
  · exact le_treeMonoMax hadj (by simp [flipColor, hcol])

/-- `φ` properly 2-colors `T` iff `treeMonoMax T w φ = ⊥`. -/
theorem treeMonoMax_eq_bot_iff [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ} {φ : V → Bool} :
    treeMonoMax T w φ = ⊥ ↔ IsProperTwoColoring T φ := by
  rw [← le_bot_iff, treeMonoMax_le_iff]
  constructor
  · intro h u v hadj hcol
    exact absurd (h u v hadj hcol) (by simp)
  · intro h u v hadj hcol
    exact False.elim (h hadj hcol)

/-- `φ` properly 2-colors `T_{>λ}` iff `treeMonoMax T w φ ≤ λ`. -/
theorem isProperTwoColoring_thresholdGraph_iff [Fintype V] (T : SimpleGraph V) (w : Sym2 V → ℝ)
    (lam : ℝ) (φ : V → Bool) :
    IsProperTwoColoring (thresholdGraph T w lam) φ ↔ treeMonoMax T w φ ≤ (lam : WithBot ℝ) := by
  rw [treeMonoMax_le_iff]
  constructor
  · intro h u v hadj hcol
    rw [WithBot.coe_le_coe]
    by_contra hlt
    push Not at hlt
    exact h ⟨hadj, hlt⟩ hcol
  · intro h u v ⟨hadj, hgt⟩ hcol
    have hle : w s(u, v) ≤ lam := WithBot.coe_le_coe.mp (h u v hadj hcol)
    linarith

/-- If `treeMonoMax T w φ ≠ ⊥`, it is attained by some `φ`-monochromatic edge of `T`. -/
theorem exists_eq_treeMonoMax [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ} {φ : V → Bool}
    (h : treeMonoMax T w φ ≠ ⊥) :
    ∃ u v : V, T.Adj u v ∧ φ u = φ v ∧ (w s(u, v) : WithBot ℝ) = treeMonoMax T w φ := by
  classical
  let s := Finset.univ.filter fun p : V × V => T.Adj p.1 p.2 ∧ φ p.1 = φ p.2
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact h (by simp [treeMonoMax, s, hemp])
  obtain ⟨⟨u, v⟩, hp, heq⟩ := Finset.exists_mem_eq_sup s hne (fun p => (w s(p.1, p.2) : WithBot ℝ))
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact ⟨u, v, hp.1, hp.2, heq.symm⟩

/-- Bottleneck tree 2-coloring optimum `M*(c)`: minimum of `treeMonoMax T w φ` over all
2-colorings `φ` with `|φ⁻¹(0)| = c`. -/
noncomputable def optTreeBottleneck [Fintype V] (T : SimpleGraph V) (w : Sym2 V → ℝ) (c : ℕ) :
    WithTop (WithBot ℝ) := by
  classical
  exact (Finset.univ.filter fun φ : V → Bool => HasZeroCard φ c).inf fun φ =>
    ((treeMonoMax T w φ : WithBot ℝ) : WithTop (WithBot ℝ))

/-- `x ≤ optTreeBottleneck T w c` iff every cardinality-`c` coloring has `M(φ) ≥ x`. -/
theorem le_optTreeBottleneck_iff [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ} {c : ℕ}
    {x : WithTop (WithBot ℝ)} :
    x ≤ optTreeBottleneck T w c ↔
      ∀ φ : V → Bool, HasZeroCard φ c → x ≤ (treeMonoMax T w φ : WithTop (WithBot ℝ)) := by
  classical
  simp only [optTreeBottleneck, Finset.le_inf_iff, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Any coloring with `|φ⁻¹(0)| = c` upper-bounds `optTreeBottleneck T w c`. -/
theorem optTreeBottleneck_le_of_hasZeroCard [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ}
    {c : ℕ} {φ : V → Bool} (hφ : HasZeroCard φ c) :
    optTreeBottleneck T w c ≤ (treeMonoMax T w φ : WithTop (WithBot ℝ)) :=
  le_optTreeBottleneck_iff.mp le_rfl φ hφ

/-- Any coloring with `HasCard φ c` upper-bounds `optTreeBottleneck T w c`. -/
theorem optTreeBottleneck_le_of_hasCard [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ}
    {c : ℕ} {φ : V → Bool} (hφ : HasCard φ c) :
    optTreeBottleneck T w c ≤ (treeMonoMax T w φ : WithTop (WithBot ℝ)) := by
  rcases hφ with h0 | h1
  · exact optTreeBottleneck_le_of_hasZeroCard h0
  · have hflip : HasZeroCard (flipColor φ) c := by simpa [HasZeroCard] using h1
    simpa [treeMonoMax_flipColor] using optTreeBottleneck_le_of_hasZeroCard (T := T) (w := w) hflip

/-- When `c ≤ |V|`, `optTreeBottleneck T w c` is attained by some coloring with `|φ⁻¹(0)| = c`. -/
theorem exists_eq_optTreeBottleneck [Fintype V] (T : SimpleGraph V) (w : Sym2 V → ℝ) {c : ℕ}
    (hc : c ≤ Fintype.card V) :
    ∃ φ : V → Bool, HasZeroCard φ c ∧
      (treeMonoMax T w φ : WithTop (WithBot ℝ)) = optTreeBottleneck T w c := by
  classical
  obtain ⟨φ₀, hφ₀⟩ := exists_hasZeroCard_of_le (V := V) hc
  have hne : (Finset.univ.filter fun φ : V → Bool => HasZeroCard φ c).Nonempty :=
    ⟨φ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ₀⟩⟩
  obtain ⟨φ, hφ, heq⟩ := Finset.exists_mem_eq_inf _ hne
    (fun φ : V → Bool => (treeMonoMax T w φ : WithTop (WithBot ℝ)))
  exact ⟨φ, (Finset.mem_filter.mp hφ).2, heq.symm⟩

/-- `T_{>λ}` admits a proper 2-coloring of cardinality `c` iff `M*(c) ≤ λ`. -/
theorem admitsProperTwoColoring_thresholdGraph_iff_optTreeBottleneck_le [Fintype V]
    (T : SimpleGraph V) (w : Sym2 V → ℝ) (lam : ℝ) (c : ℕ) :
    AdmitsProperTwoColoring (thresholdGraph T w lam) c ↔
      optTreeBottleneck T w c ≤ ((lam : WithBot ℝ) : WithTop (WithBot ℝ)) := by
  constructor
  · rintro ⟨φ, hφ, hc⟩
    have hle := (isProperTwoColoring_thresholdGraph_iff T w lam φ).mp hφ
    exact (optTreeBottleneck_le_of_hasCard hc).trans (WithTop.coe_le_coe.mpr hle)
  · intro h
    by_cases hc : c ≤ Fintype.card V
    · obtain ⟨φ, hφ, heq⟩ := exists_eq_optTreeBottleneck T w hc
      rw [← heq] at h
      exact ⟨φ, (isProperTwoColoring_thresholdGraph_iff T w lam φ).mpr (WithTop.coe_le_coe.mp h),
        hφ.toHasCard⟩
    · have htop : optTreeBottleneck T w c = ⊤ := by
        rw [← top_le_iff, le_optTreeBottleneck_iff]
        intro φ hφ
        exact False.elim (hc hφ.le_card)
      rw [htop] at h
      exact False.elim (not_le_of_gt (WithTop.coe_lt_top _) h)

/-- Lightest `φ`-monochromatic edge of `T` (dual of `treeMonoMax` for 2-MDCC). -/
noncomputable def treeMonoMin [Fintype V] (T : SimpleGraph V) (w : Sym2 V → ℝ)
    (φ : V → Bool) : WithTop ℝ := by
  classical
  exact (Finset.univ.filter fun p : V × V => T.Adj p.1 p.2 ∧ φ p.1 = φ p.2).inf fun p =>
    (w s(p.1, p.2) : WithTop ℝ)

/-- Dual bottleneck tree 2-coloring optimum for 2-MDCC: maximum of `treeMonoMin T w φ` over
colorings with `|φ⁻¹(0)| = c`. -/
noncomputable def optTreeMaxMin [Fintype V] (T : SimpleGraph V) (w : Sym2 V → ℝ) (c : ℕ) :
    WithBot (WithTop ℝ) := by
  classical
  exact (Finset.univ.filter fun φ : V → Bool => HasZeroCard φ c).sup fun φ =>
    ((treeMonoMin T w φ : WithTop ℝ) : WithBot (WithTop ℝ))

/-- Negating weights converts `treeMonoMax` into `treeMonoMin`. -/
theorem treeMonoMin_eq_negWithBot_treeMonoMax_neg [Fintype V] (T : SimpleGraph V)
    (w : Sym2 V → ℝ) (φ : V → Bool) :
    treeMonoMin T w φ = negWithBot (treeMonoMax T (fun e => -w e) φ) := by
  classical
  simp only [treeMonoMin, treeMonoMax, negWithBot_finset_sup, negWithBot_coe, neg_neg]

/-- Negating weights converts `optTreeBottleneck` into `optTreeMaxMin`. -/
theorem optTreeMaxMin_eq_negWithTopWithBot_optTreeBottleneck_neg [Fintype V]
    (T : SimpleGraph V) (w : Sym2 V → ℝ) (c : ℕ) :
    optTreeMaxMin T w c = negWithTopWithBot (optTreeBottleneck T (fun e => -w e) c) := by
  classical
  simp only [optTreeMaxMin, optTreeBottleneck, negWithTopWithBot_finset_inf]
  refine Finset.sup_congr rfl fun φ _ => ?_
  simp [negWithTopWithBot, treeMonoMin_eq_negWithBot_treeMonoMax_neg]

end GraphsAndMST

section RootedTrees

variable {V : Type*}

/-- An inductive rooted tree whose nodes carry vertices of type `V`. -/
inductive RootedTree (V : Type*) where
  /-- A node with root vertex `root` and ordered list of child subtrees `children`. -/
  | node (root : V) (children : List (RootedTree V)) : RootedTree V

namespace RootedTree

/-- The root vertex of a rooted tree. -/
@[expose] def root : RootedTree V → V
  | .node r _ => r

/-- The immediate child subtrees of a rooted tree. -/
@[expose] def children : RootedTree V → List (RootedTree V)
  | .node _ cs => cs

/-- Pre-order list of vertices in a rooted tree. -/
@[expose] def vertices : RootedTree V → List V
  | .node r cs => r :: (cs.flatMap vertices)

/-- Number of vertices in a rooted tree. -/
@[expose] def size : RootedTree V → ℕ
  | .node _ cs => 1 + (cs.map size).sum

/-- Directed parent-to-child edges `(u, v)` of a rooted tree. -/
@[expose] def edges : RootedTree V → List (V × V)
  | .node r cs => cs.map (fun c => (r, c.root)) ++ cs.flatMap edges

@[simp]
theorem root_node (r : V) (cs : List (RootedTree V)) :
    (node r cs).root = r :=
  rfl

@[simp]
theorem vertices_node (r : V) (cs : List (RootedTree V)) :
    (node r cs).vertices = r :: cs.flatMap vertices := by
  rw [vertices]

@[simp]
theorem size_node (r : V) (cs : List (RootedTree V)) :
    (node r cs).size = 1 + (cs.map size).sum := by
  rw [size]

@[simp]
theorem edges_node (r : V) (cs : List (RootedTree V)) :
    (node r cs).edges = cs.map (fun c => (r, c.root)) ++ cs.flatMap edges := by
  rw [edges]

/-- Length of `vertices` equals `size`. -/
theorem length_vertices : ∀ t : RootedTree V, t.vertices.length = t.size
  | .node _ cs => by
    simp only [vertices_node, size_node, List.length_cons, List.length_flatMap]
    have hmap : cs.map (fun c => c.vertices.length) = cs.map size :=
      List.map_congr_left fun c _ => length_vertices c
    rw [hmap]
    omega

/-- Every rooted tree has positive size (`1 ≤ t.size`). -/
theorem one_le_size : ∀ t : RootedTree V, 1 ≤ t.size
  | .node _ cs => by simp

private theorem sum_map_add_length {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x + 1 = g x) :
    (l.map f).sum + l.length = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Number of edges in a rooted tree equals `t.size - 1`. -/
theorem length_edges_add_one : ∀ t : RootedTree V, t.edges.length + 1 = t.size
  | .node _ cs => by
    simp only [edges_node, size_node, List.length_append, List.length_map, List.length_flatMap]
    have hsum : (cs.map fun c => c.edges.length).sum + cs.length = (cs.map size).sum :=
      sum_map_add_length cs (fun c => c.edges.length) size (fun c _ => length_edges_add_one c)
    omega

/-- The root vertex belongs to `t.vertices`. -/
theorem root_mem_vertices : ∀ t : RootedTree V, t.root ∈ t.vertices
  | .node _ _ => by simp

/-- Membership in `t.vertices` for a node. -/
theorem mem_vertices_node {r : V} {cs : List (RootedTree V)} {v : V} :
    v ∈ (node r cs).vertices ↔ v = r ∨ ∃ c ∈ cs, v ∈ c.vertices := by
  simp

/-- Membership in `t.edges` for a node. -/
theorem mem_edges_node {r : V} {cs : List (RootedTree V)} {e : V × V} :
    e ∈ (node r cs).edges ↔ (∃ c ∈ cs, e = (r, c.root)) ∨ ∃ c ∈ cs, e ∈ c.edges := by
  simp [eq_comm]

/-- Both endpoints of every edge in `t.edges` belong to `t.vertices`. -/
theorem mem_vertices_of_mem_edges : ∀ {t : RootedTree V} {u v : V},
    (u, v) ∈ t.edges → u ∈ t.vertices ∧ v ∈ t.vertices
  | .node r cs, u, v, he => by
    rw [mem_edges_node] at he
    rcases he with ⟨c, hc, hpair⟩ | ⟨c, hc, hce⟩
    · injection hpair with hu hv
      subst hu; subst hv
      exact ⟨mem_vertices_node.mpr (.inl rfl),
        mem_vertices_node.mpr (.inr ⟨c, hc, c.root_mem_vertices⟩)⟩
    · obtain ⟨hu, hv⟩ := mem_vertices_of_mem_edges hce
      exact ⟨mem_vertices_node.mpr (.inr ⟨c, hc, hu⟩), mem_vertices_node.mpr (.inr ⟨c, hc, hv⟩)⟩

/-- Undirected `SimpleGraph V` induced by the edges of a rooted tree. -/
@[expose] def toSimpleGraph (t : RootedTree V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u, v) ∈ t.edges ∨ (v, u) ∈ t.edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency in `t.toSimpleGraph` holds iff `u ≠ v` and `(u, v)` or `(v, u)` is a directed edge
of `t`. -/
theorem toSimpleGraph_adj {t : RootedTree V} {u v : V} :
    t.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ((u, v) ∈ t.edges ∨ (v, u) ∈ t.edges) :=
  Iff.rfl

/-- `t` represents a finite graph `T` if its vertices list every element of `V` without duplicates
and its induced undirected graph equals `T`. -/
@[expose] def Represents (t : RootedTree V) (T : SimpleGraph V) : Prop :=
  t.vertices.Nodup ∧ (∀ v : V, v ∈ t.vertices) ∧ t.toSimpleGraph = T

/-- If `t` represents `T`, then `t.size = Fintype.card V`. -/
theorem Represents.size_eq_card [Fintype V] {t : RootedTree V} {T : SimpleGraph V}
    (h : t.Represents T) : t.size = Fintype.card V := by
  classical
  rw [← t.length_vertices, ← List.toFinset_card_of_nodup h.1]
  have huniv : t.vertices.toFinset = Finset.univ := by
    ext v
    simp [h.2.1 v]
  rw [huniv, Finset.card_univ]

/-- For any `t` representing `T`, the number of `false`-colored vertices in `t.vertices` equals
`(colorClass φ false).card`. -/
theorem Represents.count_false_eq_card_colorClass [Fintype V] {t : RootedTree V}
    {T : SimpleGraph V} (ht : t.Represents T) (φ : V → Bool) :
    (t.vertices.filter fun v => φ v = false).length = (colorClass φ false).card := by
  classical
  have hset : (t.vertices.filter fun v => φ v = false).toFinset = colorClass φ false := by
    ext v
    simp [mem_colorClass, ht.2.1 v]
  rw [← List.toFinset_card_of_nodup (ht.1.filter _), hset]

/-- If `t.vertices.Nodup`, then the vertex sets of distinct children are disjoint and avoid the
root. -/
theorem nodup_node_spec {r : V} {cs : List (RootedTree V)} (h : (node r cs).vertices.Nodup) :
    (∀ c ∈ cs, r ∉ c.vertices) ∧
      (∀ c ∈ cs, c.vertices.Nodup) ∧
      cs.Pairwise (fun c₁ c₂ => ∀ v, v ∈ c₁.vertices → v ∉ c₂.vertices) := by
  simp only [vertices, List.nodup_cons, List.mem_flatMap, not_exists, not_and] at h
  obtain ⟨hr, hflat⟩ := h
  refine ⟨hr, ?_, ?_⟩
  · intro c hc
    exact (List.nodup_flatMap.mp hflat).1 c hc
  · have hpw := (List.nodup_flatMap.mp hflat).2
    exact hpw.imp fun hdisj => fun _ hv1 => hdisj hv1

/-- Build a rooted subtree starting at vertex `u` with depth fuel `k` using the tree parent map
`SimpleGraph.IsTree.parent`. -/
private noncomputable def buildSubtree [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) : ℕ → V → RootedTree V
  | 0, u => .node u []
  | k + 1, u => by
    classical
    let cs : List V := (Finset.univ.filter fun v : V => v ≠ r ∧ hT.parent r v = u).toList
    exact .node u (cs.map (buildSubtree hT r k))

private theorem pathTo_length_lt_card [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r u : V) : (hT.pathTo r u).length < Fintype.card V := by
  have hnd : (hT.pathTo r u).support.Nodup := (hT.isPath_pathTo r u).support_nodup
  have hle : (hT.pathTo r u).support.length ≤ Fintype.card V := by
    classical
    calc (hT.pathTo r u).support.length
        = (hT.pathTo r u).support.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card V := Finset.card_univ
  have hlen : (hT.pathTo r u).support.length = (hT.pathTo r u).length + 1 :=
    SimpleGraph.Walk.length_support _
  omega

/-- Auxiliary descendant relation in a rooted tree `(T, r)`: `v` descends from `u` in `d` steps. -/
private def IsDesc [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ℕ → V → V → Prop
  | 0, u, v => v = u
  | d + 1, u, v => v ≠ r ∧ IsDesc hT r d u (hT.parent r v)

private theorem isDesc_length [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∀ {d : ℕ} {u v : V}, IsDesc hT r d u v →
      (hT.pathTo r v).length = (hT.pathTo r u).length + d
  | 0, u, v, h => by subst h; simp
  | d + 1, u, v, ⟨hvr, hsub⟩ => by
    have ih := isDesc_length hT r hsub
    have hp := hT.length_pathTo_parent r hvr
    omega

private theorem isDesc_unique_child [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∀ {d₁ d₂ : ℕ} {c₁ c₂ u v : V},
      c₁ ≠ r → hT.parent r c₁ = u → c₂ ≠ r → hT.parent r c₂ = u →
      IsDesc hT r d₁ c₁ v → IsDesc hT r d₂ c₂ v → c₁ = c₂ := by
  intro d₁
  induction d₁ with
  | zero =>
    intro d₂ c₁ c₂ u v hc₁r hp₁ hc₂r hp₂ h₁ h₂
    simp only [IsDesc] at h₁
    subst h₁
    cases d₂ with
    | zero => exact h₂
    | succ d₂ =>
      have hl₁ := isDesc_length hT r h₂
      have hp_c₁ := hT.length_pathTo_parent r hc₁r
      have hp_c₂ := hT.length_pathTo_parent r hc₂r
      rw [hp₁] at hp_c₁
      rw [hp₂] at hp_c₂
      omega
  | succ d₁ ih =>
    intro d₂ c₁ c₂ u v hc₁r hp₁ hc₂r hp₂ h₁ h₂
    cases d₂ with
    | zero =>
      simp only [IsDesc] at h₂
      subst h₂
      have hl := isDesc_length hT r h₁
      have hp_c₁ := hT.length_pathTo_parent r hc₁r
      have hp_c₂ := hT.length_pathTo_parent r hc₂r
      rw [hp₁] at hp_c₁
      rw [hp₂] at hp_c₂
      omega
    | succ d₂ =>
      exact ih hc₁r hp₁ hc₂r hp₂ h₁.2 h₂.2

private theorem exists_isDesc_root [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∀ k v, (hT.pathTo r v).length = k → IsDesc hT r k r v
  | 0, v, hlen => by
    have hnil := SimpleGraph.Walk.eq_of_length_eq_zero hlen
    exact hnil
  | k + 1, v, hlen => by
    have hvr : v ≠ r := by
      rintro rfl
      rw [hT.pathTo_self] at hlen
      simp at hlen
    refine ⟨hvr, exists_isDesc_root hT r k (hT.parent r v) ?_⟩
    have hp := hT.length_pathTo_parent r hvr
    omega

private theorem buildSubtree_spec [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∀ (k : ℕ) (u : V),
      (hT.pathTo r u).length + k + 1 ≥ Fintype.card V →
      let t := buildSubtree hT r k u
      t.root = u ∧
      t.vertices.Nodup ∧
      (∀ v, v ∈ t.vertices ↔ ∃ d, IsDesc hT r d u v) ∧
      (∀ a b, (a, b) ∈ t.edges ↔
        (∃ d, IsDesc hT r d u a) ∧ b ≠ r ∧ hT.parent r b = a) := by
  intro k
  induction k with
  | zero =>
    intro u hbound
    refine ⟨rfl, by simp [buildSubtree], ?_, ?_⟩
    · intro v
      simp only [buildSubtree, vertices, List.flatMap_nil, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨0, rfl⟩
      · rintro ⟨d, hd⟩
        cases d with
        | zero => exact hd
        | succ d =>
          have hlen := isDesc_length hT r hd
          have hlt := pathTo_length_lt_card hT r v
          omega
    · intro a b
      simp only [buildSubtree, edges, List.map_nil, List.flatMap_nil, List.append_nil,
        List.not_mem_nil, false_iff, not_and]
      rintro ⟨d, hd⟩ hbr hpar
      have hdesc : IsDesc hT r (d + 1) u b := ⟨hbr, hpar ▸ hd⟩
      have hlen := isDesc_length hT r hdesc
      have hlt := pathTo_length_lt_card hT r b
      omega
  | succ k ih =>
    intro u hbound
    classical
    let cs : List V := (Finset.univ.filter fun v : V => v ≠ r ∧ hT.parent r v = u).toList
    have hcs_nodup : cs.Nodup := Finset.nodup_toList _
    have hcs_mem : ∀ c, c ∈ cs ↔ c ≠ r ∧ hT.parent r c = u := by
      intro c
      simp [cs]
    have hchild_spec : ∀ c ∈ cs,
        let tc := buildSubtree hT r k c
        tc.root = c ∧
        tc.vertices.Nodup ∧
        (∀ v, v ∈ tc.vertices ↔ ∃ d, IsDesc hT r d c v) ∧
        (∀ a b, (a, b) ∈ tc.edges ↔
          (∃ d, IsDesc hT r d c a) ∧ b ≠ r ∧ hT.parent r b = a) := by
      intro c hc
      obtain ⟨hcr, hpar⟩ := (hcs_mem c).mp hc
      have hlp := hT.length_pathTo_parent r hcr
      rw [hpar] at hlp
      exact ih c (by omega)
    have hbuild : buildSubtree hT r (k + 1) u =
        .node u (cs.map (buildSubtree hT r k)) := by
      simp [buildSubtree, cs]
    rw [hbuild]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · -- Nodup of vertices
      simp only [vertices, List.nodup_cons, List.mem_flatMap, not_exists, not_and,
        List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨c, hc, rfl⟩ hu_in
        obtain ⟨hcr, hpar⟩ := (hcs_mem c).mp hc
        obtain ⟨d, hd⟩ := (hchild_spec c hc).2.2.1 u |>.mp hu_in
        have hlen := isDesc_length hT r hd
        have hlp := hT.length_pathTo_parent r hcr
        rw [hpar] at hlp
        omega
      · rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro tc htc
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp htc
          exact (hchild_spec c hc).2.1
        · rw [List.pairwise_map]
          have hpw : cs.Pairwise (fun c₁ c₂ => c₁ ≠ c₂ ∧ c₁ ∈ cs ∧ c₂ ∈ cs) := by
            refine List.Pairwise.imp_of_mem ?_ hcs_nodup
            intro a b ha hb hne
            exact ⟨hne, ha, hb⟩
          exact hpw.imp fun {c₁ c₂} ⟨hne, hc₁, hc₂⟩ v hv₁ hv₂ => by
            obtain ⟨d₁, hd₁⟩ := (hchild_spec c₁ hc₁).2.2.1 v |>.mp hv₁
            obtain ⟨d₂, hd₂⟩ := (hchild_spec c₂ hc₂).2.2.1 v |>.mp hv₂
            obtain ⟨hc₁r, hp₁⟩ := (hcs_mem c₁).mp hc₁
            obtain ⟨hc₂r, hp₂⟩ := (hcs_mem c₂).mp hc₂
            exact hne (isDesc_unique_child hT r hc₁r hp₁ hc₂r hp₂ hd₁ hd₂)
    · -- Vertices characterization
      intro v
      simp only [mem_vertices_node, List.mem_map]
      constructor
      · rintro (rfl | ⟨_, ⟨c, hc, rfl⟩, hv⟩)
        · exact ⟨0, rfl⟩
        · obtain ⟨d, hd⟩ := (hchild_spec c hc).2.2.1 v |>.mp hv
          obtain ⟨hcr, hpar⟩ := (hcs_mem c).mp hc
          have hlift : ∀ {m : ℕ} {x : V}, IsDesc hT r m c x → IsDesc hT r (m + 1) u x := by
            intro m
            induction m with
            | zero =>
              intro x hx
              simp only [IsDesc] at hx ⊢
              subst hx
              exact ⟨hcr, hpar⟩
            | succ m ihm =>
              intro x ⟨hxr, hsub⟩
              exact ⟨hxr, ihm hsub⟩
          exact ⟨d + 1, hlift hd⟩
      · rintro ⟨d, hd⟩
        cases d with
        | zero => exact Or.inl hd
        | succ d =>
          have hstep : ∀ {m : ℕ} {x : V}, IsDesc hT r (m + 1) u x →
              ∃ c, (c ≠ r ∧ hT.parent r c = u) ∧ IsDesc hT r m c x := by
            intro m
            induction m with
            | zero =>
              intro x ⟨hxr, hpar⟩
              exact ⟨x, ⟨hxr, hpar⟩, rfl⟩
            | succ m ihm =>
              intro x ⟨hxr, hsub⟩
              obtain ⟨c, hc, hdesc⟩ := ihm hsub
              exact ⟨c, hc, ⟨hxr, hdesc⟩⟩
          obtain ⟨c, hc, hdesc⟩ := hstep hd
          have hcmem : c ∈ cs := (hcs_mem c).mpr hc
          exact Or.inr ⟨buildSubtree hT r k c, ⟨c, hcmem, rfl⟩,
            (hchild_spec c hcmem).2.2.1 v |>.mpr ⟨d, hdesc⟩⟩
    · -- Edges characterization
      intro a b
      simp only [mem_edges_node, List.mem_map]
      constructor
      · rintro (⟨_, ⟨c, hc, rfl⟩, hpair⟩ | ⟨_, ⟨c, hc, rfl⟩, hce⟩)
        · rw [(hchild_spec c hc).1] at hpair
          injection hpair with ha hb
          subst ha; subst hb
          exact ⟨⟨0, rfl⟩, (hcs_mem b).mp hc⟩
        · obtain ⟨⟨d, hd⟩, hbr, hpar⟩ := (hchild_spec c hc).2.2.2 a b |>.mp hce
          obtain ⟨hcr, hpc⟩ := (hcs_mem c).mp hc
          have hlift : ∀ {m : ℕ} {x : V}, IsDesc hT r m c x → IsDesc hT r (m + 1) u x := by
            intro m
            induction m with
            | zero =>
              intro x hx
              simp only [IsDesc] at hx ⊢
              subst hx
              exact ⟨hcr, hpc⟩
            | succ m ihm =>
              intro x ⟨hxr, hsub⟩
              exact ⟨hxr, ihm hsub⟩
          exact ⟨⟨d + 1, hlift hd⟩, hbr, hpar⟩
      · rintro ⟨⟨d, hd⟩, hbr, hpar⟩
        cases d with
        | zero =>
          simp only [IsDesc] at hd
          subst hd
          have hbmem : b ∈ cs := (hcs_mem b).mpr ⟨hbr, hpar⟩
          refine Or.inl ⟨buildSubtree hT r k b, ⟨b, hbmem, rfl⟩, ?_⟩
          rw [(hchild_spec b hbmem).1]
        | succ d =>
          have hstep : ∀ {m : ℕ} {x : V}, IsDesc hT r (m + 1) u x →
              ∃ c, (c ≠ r ∧ hT.parent r c = u) ∧ IsDesc hT r m c x := by
            intro m
            induction m with
            | zero =>
              intro x ⟨hxr, hpx⟩
              exact ⟨x, ⟨hxr, hpx⟩, rfl⟩
            | succ m ihm =>
              intro x ⟨hxr, hsub⟩
              obtain ⟨c, hc, hdesc⟩ := ihm hsub
              exact ⟨c, hc, ⟨hxr, hdesc⟩⟩
          obtain ⟨c, hc, hdesc⟩ := hstep hd
          have hcmem : c ∈ cs := (hcs_mem c).mpr hc
          exact Or.inr ⟨buildSubtree hT r k c, ⟨c, hcmem, rfl⟩,
            (hchild_spec c hcmem).2.2.2 a b |>.mpr ⟨⟨d, hdesc⟩, hbr, hpar⟩⟩

/-- Every finite tree `T` rooted at any vertex `r` admits an inductive `RootedTree` representation.
-/
theorem exists_rootedTree_represents [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∃ t : RootedTree V, t.root = r ∧ t.Represents T := by
  let _ : Fintype V := Fintype.ofFinite V
  let t := buildSubtree hT r (Fintype.card V) r
  have hspec := buildSubtree_spec hT r (Fintype.card V) r (by omega)
  obtain ⟨hroot, hnd, hverts, hedges⟩ := hspec
  refine ⟨t, hroot, hnd, ?_, ?_⟩
  · intro v
    exact (hverts v).mpr ⟨(hT.pathTo r v).length, exists_isDesc_root hT r _ v rfl⟩
  · ext u v
    have hu : ∃ d, IsDesc hT r d r u :=
      ⟨(hT.pathTo r u).length, exists_isDesc_root hT r _ u rfl⟩
    have hv : ∃ d, IsDesc hT r d r v :=
      ⟨(hT.pathTo r v).length, exists_isDesc_root hT r _ v rfl⟩
    change (u ≠ v ∧ ((u, v) ∈ t.edges ∨ (v, u) ∈ t.edges)) ↔ T.Adj u v
    rw [hedges u v, hedges v u, hT.adj_iff_parent r]
    constructor
    · rintro ⟨_, ⟨_, hvr, hpv⟩ | ⟨_, hur, hpu⟩⟩
      · exact Or.inr ⟨hvr, hpv⟩
      · exact Or.inl ⟨hur, hpu⟩
    · rintro (⟨hur, hpu⟩ | ⟨hvr, hpv⟩)
      · refine ⟨fun h => ?_, Or.inr ⟨hv, hur, hpu⟩⟩
        have hadj := hT.adj_parent r hur
        rw [hpu, ← h] at hadj
        exact hadj.ne rfl
      · refine ⟨fun h => ?_, Or.inl ⟨hu, hvr, hpv⟩⟩
        have hadj := hT.adj_parent r hvr
        rw [hpv, h] at hadj
        exact hadj.ne rfl

end RootedTree

end RootedTrees

end Papers.arxiv_2605_03431
