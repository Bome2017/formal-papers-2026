module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Gonzalez-Carriedo, Kiko Kawamura,
   Jonathan Leung, R. Dániel Prokaj, "On the revolving structure of the Lévy dragon and its
   linear transforms", arXiv:2606.05565, https://arxiv.org/abs/2606.05565. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Revolving Structure and the Lévy Dragon Attractor

This module formalizes the general definitions of labeled directed graphs, revolving numbers,
revolving structures, and same revolving patterns, together with the Lévy dragon iterated function
system (IFS), its unique compact attractor $\Lambda$, its symbolic coding map and power series
representation, and its $8$-node labeled directed graph $\mathcal{G}_{\mathrm{L}}$.

## Main declarations

- `LabeledDigraph`, `IsRevolvingNumberWith`, `IsRevolvingNumber`,
  `HasUniformRevolvingStructure`, `HasRevolvingStructure`, `SameRevolvingPattern`: general
  digraph-based revolving number and revolving structure framework.
- `levyF0`, `levyF1`, `levyIFS`, `isContractingSimilarity_levyF0`,
  `isContractingSimilarity_levyF1`, `isHyperbolicIFSWith_levyIFS`, `isHyperbolicIFS_levyIFS`,
  `levyDragonCompact`, `levyDragon`, `levyDragon_eq_union`, `eq_levyDragon_of_isCompact_fixed`:
  the Lévy dragon IFS and its unique nonempty compact attractor $\Lambda$.
- `digitSum`, `levyProj`, `summable_levyProj_term`, `hasSum_levyProj`, `levyProj_iterate`,
  `levyProj_seqPrepend_zero`, `levyProj_seqPrepend_one`, `levyProj_one_line`,
  `isCodingMap_levyProj`: symbolic coding map $\Pi$ and its complex power series expansion.
- `LevyVertex`, `card_levyVertex`, `levyDigraph`, `levyLabel`, `levyLabeledDigraph`,
  `levyDigitSet`, `i_pow_eq_zmod_val`, `hasUniformRevolvingStructure_levyDragon`,
  `hasRevolvingStructure_levyDragon`, `levyLabel_walk_example`: the $8$-node labeled digraph
  $\mathcal{G}_{\mathrm{L}}$, the revolving structure of $\Lambda$, and the $10$-digit example.

## Source correspondence

- Section 1 (Introduction, revolving definitions): `LabeledDigraph`, `IsRevolvingNumberWith`,
  `IsRevolvingNumber`, `HasUniformRevolvingStructure`, `HasRevolvingStructure`,
  `SameRevolvingPattern`, `levyF0`, `levyF1`, `levyIFS`, `levyDragonCompact`, `levyDragon`,
  `levyDragon_eq_union`, `eq_levyDragon_of_isCompact_fixed`.
- Section 2 (Revolving structure of the Lévy dragon): `digitSum`, `levyProj`, `hasSum_levyProj`,
  `levyProj_iterate`, `levyProj_seqPrepend_zero`, `levyProj_seqPrepend_one`, `levyProj_one_line`,
  `isCodingMap_levyProj`, `LevyVertex`, `card_levyVertex`, `levyDigraph`, `levyLabel`,
  `levyLabeledDigraph`, `levyDigitSet`, `hasUniformRevolvingStructure_levyDragon`,
  `hasRevolvingStructure_levyDragon`, `levyLabel_walk_example`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_05565

section RevolvingDefinitions

/-- A complex-labeled directed graph on a vertex type `V`, consisting of an underlying `Digraph V`
and a vertex labeling `label : V → ℂ`. -/
@[ext]
structure LabeledDigraph (V : Type*) where
  /-- The underlying directed graph of vertices and directed edges. -/
  graph : Digraph V
  /-- The complex digit labeling on the vertex set `V`. -/
  label : V → ℂ

/-- Underlying graph projection of a constructed `LabeledDigraph`. -/
@[simp]
lemma LabeledDigraph.graph_mk {V : Type*} (g : Digraph V) (l : V → ℂ) :
    ({ graph := g, label := l } : LabeledDigraph V).graph = g :=
  rfl

/-- Label projection of a constructed `LabeledDigraph`. -/
@[simp]
lemma LabeledDigraph.label_mk {V : Type*} (g : Digraph V) (l : V → ℂ) :
    ({ graph := g, label := l } : LabeledDigraph V).label = l :=
  rfl

/-- A complex number $x \in \mathbb{C}$ is a revolving number with base $b \in \mathbb{C}$, digit
set $D \subseteq \mathbb{C}$, labeled directed graph $G = (V, E, L)$, and leading multiplier
$c \in \mathbb{C}$ if $b \neq 0$, every vertex label lies in $D$, and there is an infinite walk
$(v_n)_{n \ge 0}$ in $G$ whose digit labels $\delta_n = L(v_n) \in D$ satisfy
$x = c \cdot \sum_{n=0}^{\infty} b^{-(n+1)} \delta_n$. -/
def IsRevolvingNumberWith (b : ℂ) (D : Set ℂ) {V : Type*} (G : LabeledDigraph V)
    (c x : ℂ) : Prop :=
  b ≠ 0 ∧ (∀ v : V, G.label v ∈ D) ∧
    ∃ (δ : ℕ → ℂ) (v : ℕ → V) (s : ℂ),
      (∀ n, δ n ∈ D) ∧ (∀ n, G.label (v n) = δ n) ∧
      (∀ n, G.graph.Adj (v n) (v (n + 1))) ∧
      HasSum (fun n : ℕ ↦ b⁻¹ ^ (n + 1) * δ n) s ∧ x = c * s

/-- Definitional equality for `IsRevolvingNumberWith`. -/
lemma isRevolvingNumberWith_def (b : ℂ) (D : Set ℂ) {V : Type*} (G : LabeledDigraph V)
    (c x : ℂ) :
    IsRevolvingNumberWith b D G c x =
      (b ≠ 0 ∧ (∀ v : V, G.label v ∈ D) ∧
        ∃ (δ : ℕ → ℂ) (v : ℕ → V) (s : ℂ),
          (∀ n, δ n ∈ D) ∧ (∀ n, G.label (v n) = δ n) ∧
          (∀ n, G.graph.Adj (v n) (v (n + 1))) ∧
          HasSum (fun n : ℕ ↦ b⁻¹ ^ (n + 1) * δ n) s ∧ x = c * s) :=
  rfl

/-- Simp characterization of `IsRevolvingNumberWith`. -/
@[simp, grind =]
lemma isRevolvingNumberWith_iff {b : ℂ} {D : Set ℂ} {V : Type*} {G : LabeledDigraph V}
    {c x : ℂ} :
    IsRevolvingNumberWith b D G c x ↔
      b ≠ 0 ∧ (∀ v : V, G.label v ∈ D) ∧
        ∃ (δ : ℕ → ℂ) (v : ℕ → V) (s : ℂ),
          (∀ n, δ n ∈ D) ∧ (∀ n, G.label (v n) = δ n) ∧
          (∀ n, G.graph.Adj (v n) (v (n + 1))) ∧
          HasSum (fun n : ℕ ↦ b⁻¹ ^ (n + 1) * δ n) s ∧ x = c * s :=
  Iff.rfl

/-- The base of a revolving number representation is nonzero. -/
lemma IsRevolvingNumberWith.base_ne_zero {b : ℂ} {D : Set ℂ} {V : Type*}
    {G : LabeledDigraph V} {c x : ℂ} (h : IsRevolvingNumberWith b D G c x) :
    b ≠ 0 :=
  h.1

/-- Every vertex label of the digraph in a revolving representation lies in the digit set. -/
lemma IsRevolvingNumberWith.label_mem {b : ℂ} {D : Set ℂ} {V : Type*}
    {G : LabeledDigraph V} {c x : ℂ} (h : IsRevolvingNumberWith b D G c x) (v : V) :
    G.label v ∈ D :=
  h.2.1 v

/-- A complex number $x \in \mathbb{C}$ is a revolving number with base $b$, digit set $D$, and
labeled directed graph $G$ if `IsRevolvingNumberWith b D G c x` holds for some $c \in \mathbb{C}$.
-/
def IsRevolvingNumber (b : ℂ) (D : Set ℂ) {V : Type*} (G : LabeledDigraph V)
    (x : ℂ) : Prop :=
  ∃ c : ℂ, IsRevolvingNumberWith b D G c x

/-- Definitional equality for `IsRevolvingNumber`. -/
lemma isRevolvingNumber_def (b : ℂ) (D : Set ℂ) {V : Type*} (G : LabeledDigraph V)
    (x : ℂ) :
    IsRevolvingNumber b D G x = (∃ c : ℂ, IsRevolvingNumberWith b D G c x) :=
  rfl

/-- Simp characterization of `IsRevolvingNumber`. -/
@[simp, grind =]
lemma isRevolvingNumber_iff {b : ℂ} {D : Set ℂ} {V : Type*} {G : LabeledDigraph V}
    {x : ℂ} :
    IsRevolvingNumber b D G x ↔ ∃ c : ℂ, IsRevolvingNumberWith b D G c x :=
  Iff.rfl

/-- Any witness of `IsRevolvingNumberWith` yields `IsRevolvingNumber`. -/
lemma IsRevolvingNumberWith.isRevolvingNumber {b : ℂ} {D : Set ℂ} {V : Type*}
    {G : LabeledDigraph V} {c x : ℂ} (h : IsRevolvingNumberWith b D G c x) :
    IsRevolvingNumber b D G x :=
  ⟨c, h⟩

/-- A planar set $F \subseteq \mathbb{C}$ has a uniform revolving structure with parameters
$(b, D, G, c)$ if $c \neq 0$ and every $x \in F$ satisfies `IsRevolvingNumberWith b D G c x`. -/
def HasUniformRevolvingStructure (F : Set ℂ) (b : ℂ) (D : Set ℂ) {V : Type*}
    (G : LabeledDigraph V) (c : ℂ) : Prop :=
  c ≠ 0 ∧ ∀ x ∈ F, IsRevolvingNumberWith b D G c x

/-- Definitional equality for `HasUniformRevolvingStructure`. -/
lemma hasUniformRevolvingStructure_def (F : Set ℂ) (b : ℂ) (D : Set ℂ) {V : Type*}
    (G : LabeledDigraph V) (c : ℂ) :
    HasUniformRevolvingStructure F b D G c =
      (c ≠ 0 ∧ ∀ x ∈ F, IsRevolvingNumberWith b D G c x) :=
  rfl

/-- Simp characterization of `HasUniformRevolvingStructure`. -/
@[simp, grind =]
lemma hasUniformRevolvingStructure_iff {F : Set ℂ} {b : ℂ} {D : Set ℂ} {V : Type*}
    {G : LabeledDigraph V} {c : ℂ} :
    HasUniformRevolvingStructure F b D G c ↔
      c ≠ 0 ∧ ∀ x ∈ F, IsRevolvingNumberWith b D G c x :=
  Iff.rfl

/-- The uniform multiplier of `HasUniformRevolvingStructure` is nonzero. -/
lemma HasUniformRevolvingStructure.ne_zero {F : Set ℂ} {b : ℂ} {D : Set ℂ} {V : Type*}
    {G : LabeledDigraph V} {c : ℂ} (h : HasUniformRevolvingStructure F b D G c) :
    c ≠ 0 :=
  h.1

/-- Every element of a set with uniform revolving structure satisfies `IsRevolvingNumberWith`. -/
lemma HasUniformRevolvingStructure.isRevolvingNumberWith {F : Set ℂ} {b : ℂ} {D : Set ℂ}
    {V : Type*} {G : LabeledDigraph V} {c : ℂ}
    (h : HasUniformRevolvingStructure F b D G c) {x : ℂ} (hx : x ∈ F) :
    IsRevolvingNumberWith b D G c x :=
  h.2 x hx

/-- A planar set $F \subseteq \mathbb{C}$ has a revolving structure with parameters $(b, D, G)$ if
every point $x \in F$ is a revolving number with base $b$, digit set $D$, and digraph $G$. -/
def HasRevolvingStructure (F : Set ℂ) (b : ℂ) (D : Set ℂ) {V : Type*}
    (G : LabeledDigraph V) : Prop :=
  ∀ x ∈ F, IsRevolvingNumber b D G x

/-- Definitional equality for `HasRevolvingStructure`. -/
lemma hasRevolvingStructure_def (F : Set ℂ) (b : ℂ) (D : Set ℂ) {V : Type*}
    (G : LabeledDigraph V) :
    HasRevolvingStructure F b D G = (∀ x ∈ F, IsRevolvingNumber b D G x) :=
  rfl

/-- Simp characterization of `HasRevolvingStructure`. -/
@[simp, grind =]
lemma hasRevolvingStructure_iff {F : Set ℂ} {b : ℂ} {D : Set ℂ} {V : Type*}
    {G : LabeledDigraph V} :
    HasRevolvingStructure F b D G ↔ ∀ x ∈ F, IsRevolvingNumber b D G x :=
  Iff.rfl

/-- Every element of a set with a revolving structure is a revolving number. -/
lemma HasRevolvingStructure.isRevolvingNumber {F : Set ℂ} {b : ℂ} {D : Set ℂ}
    {V : Type*} {G : LabeledDigraph V} (h : HasRevolvingStructure F b D G) {x : ℂ}
    (hx : x ∈ F) :
    IsRevolvingNumber b D G x :=
  h x hx

/-- A uniform revolving structure implies `HasRevolvingStructure`. -/
theorem HasUniformRevolvingStructure.hasRevolvingStructure {F : Set ℂ} {b : ℂ} {D : Set ℂ}
    {V : Type*} {G : LabeledDigraph V} {c : ℂ}
    (h : HasUniformRevolvingStructure F b D G c) :
    HasRevolvingStructure F b D G :=
  fun _ hx ↦ (h.isRevolvingNumberWith hx).isRevolvingNumber

/-- Two planar sets $F_1$ and $F_2$ have the same revolving pattern over a common vertex type $V$
if both admit revolving structures and their underlying directed graphs coincide (`G₁.graph =
G₂.graph`), differing only in their vertex labelings, bases, or digit sets. -/
def SameRevolvingPattern {V : Type*} (F₁ : Set ℂ) (b₁ : ℂ) (D₁ : Set ℂ)
    (G₁ : LabeledDigraph V) (F₂ : Set ℂ) (b₂ : ℂ) (D₂ : Set ℂ)
    (G₂ : LabeledDigraph V) : Prop :=
  HasRevolvingStructure F₁ b₁ D₁ G₁ ∧ HasRevolvingStructure F₂ b₂ D₂ G₂ ∧
    G₁.graph = G₂.graph

/-- Definitional equality for `SameRevolvingPattern`. -/
lemma sameRevolvingPattern_def {V : Type*} (F₁ : Set ℂ) (b₁ : ℂ) (D₁ : Set ℂ)
    (G₁ : LabeledDigraph V) (F₂ : Set ℂ) (b₂ : ℂ) (D₂ : Set ℂ)
    (G₂ : LabeledDigraph V) :
    SameRevolvingPattern F₁ b₁ D₁ G₁ F₂ b₂ D₂ G₂ =
      (HasRevolvingStructure F₁ b₁ D₁ G₁ ∧ HasRevolvingStructure F₂ b₂ D₂ G₂ ∧
        G₁.graph = G₂.graph) :=
  rfl

/-- Simp characterization of `SameRevolvingPattern`. -/
@[simp, grind =]
lemma sameRevolvingPattern_iff {V : Type*} {F₁ : Set ℂ} {b₁ : ℂ} {D₁ : Set ℂ}
    {G₁ : LabeledDigraph V} {F₂ : Set ℂ} {b₂ : ℂ} {D₂ : Set ℂ}
    {G₂ : LabeledDigraph V} :
    SameRevolvingPattern F₁ b₁ D₁ G₁ F₂ b₂ D₂ G₂ ↔
      HasRevolvingStructure F₁ b₁ D₁ G₁ ∧ HasRevolvingStructure F₂ b₂ D₂ G₂ ∧
        G₁.graph = G₂.graph :=
  Iff.rfl

/-- Left revolving structure projection from `SameRevolvingPattern`. -/
lemma SameRevolvingPattern.hasRevolvingStructure_left {V : Type*} {F₁ : Set ℂ} {b₁ : ℂ}
    {D₁ : Set ℂ} {G₁ : LabeledDigraph V} {F₂ : Set ℂ} {b₂ : ℂ} {D₂ : Set ℂ}
    {G₂ : LabeledDigraph V} (h : SameRevolvingPattern F₁ b₁ D₁ G₁ F₂ b₂ D₂ G₂) :
    HasRevolvingStructure F₁ b₁ D₁ G₁ :=
  h.1

/-- Right revolving structure projection from `SameRevolvingPattern`. -/
lemma SameRevolvingPattern.hasRevolvingStructure_right {V : Type*} {F₁ : Set ℂ} {b₁ : ℂ}
    {D₁ : Set ℂ} {G₁ : LabeledDigraph V} {F₂ : Set ℂ} {b₂ : ℂ} {D₂ : Set ℂ}
    {G₂ : LabeledDigraph V} (h : SameRevolvingPattern F₁ b₁ D₁ G₁ F₂ b₂ D₂ G₂) :
    HasRevolvingStructure F₂ b₂ D₂ G₂ :=
  h.2.1

/-- Underlying digraph equality from `SameRevolvingPattern`. -/
lemma SameRevolvingPattern.graph_eq {V : Type*} {F₁ : Set ℂ} {b₁ : ℂ} {D₁ : Set ℂ}
    {G₁ : LabeledDigraph V} {F₂ : Set ℂ} {b₂ : ℂ} {D₂ : Set ℂ}
    {G₂ : LabeledDigraph V} (h : SameRevolvingPattern F₁ b₁ D₁ G₁ F₂ b₂ D₂ G₂) :
    G₁.graph = G₂.graph :=
  h.2.2

/-- Reflexivity of `SameRevolvingPattern` for any set carrying a revolving structure. -/
theorem SameRevolvingPattern.refl {V : Type*} {F : Set ℂ} {b : ℂ} {D : Set ℂ}
    {G : LabeledDigraph V} (h : HasRevolvingStructure F b D G) :
    SameRevolvingPattern F b D G F b D G :=
  ⟨h, h, rfl⟩

/-- Symmetry of `SameRevolvingPattern`. -/
theorem SameRevolvingPattern.symm {V : Type*} {F₁ : Set ℂ} {b₁ : ℂ} {D₁ : Set ℂ}
    {G₁ : LabeledDigraph V} {F₂ : Set ℂ} {b₂ : ℂ} {D₂ : Set ℂ}
    {G₂ : LabeledDigraph V} (h : SameRevolvingPattern F₁ b₁ D₁ G₁ F₂ b₂ D₂ G₂) :
    SameRevolvingPattern F₂ b₂ D₂ G₂ F₁ b₁ D₁ G₁ :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Transitivity of `SameRevolvingPattern`. -/
theorem SameRevolvingPattern.trans {V : Type*} {F₁ : Set ℂ} {b₁ : ℂ} {D₁ : Set ℂ}
    {G₁ : LabeledDigraph V} {F₂ : Set ℂ} {b₂ : ℂ} {D₂ : Set ℂ}
    {G₂ : LabeledDigraph V} {F₃ : Set ℂ} {b₃ : ℂ} {D₃ : Set ℂ}
    {G₃ : LabeledDigraph V}
    (h₁₂ : SameRevolvingPattern F₁ b₁ D₁ G₁ F₂ b₂ D₂ G₂)
    (h₂₃ : SameRevolvingPattern F₂ b₂ D₂ G₂ F₃ b₃ D₃ G₃) :
    SameRevolvingPattern F₁ b₁ D₁ G₁ F₃ b₃ D₃ G₃ :=
  ⟨h₁₂.1, h₂₃.2.1, h₁₂.2.2.trans h₂₃.2.2⟩

end RevolvingDefinitions

section LevyIFSAndAttractor

open Set TopologicalSpace
open scoped NNReal

/-- First contraction similarity $f_0(z) = \frac{1 - i}{2} z$ generating the Lévy dragon. -/
noncomputable def levyF0 (z : ℂ) : ℂ := ((1 - Complex.I) / 2) * z

/-- Definitional equality for `levyF0`. -/
lemma levyF0_def : levyF0 = fun z : ℂ ↦ ((1 - Complex.I) / 2) * z :=
  rfl

/-- Pointwise evaluation of `levyF0`. -/
@[simp, grind =]
lemma levyF0_apply (z : ℂ) : levyF0 z = ((1 - Complex.I) / 2) * z :=
  rfl

/-- Second contraction similarity $f_1(z) = \frac{1 + i}{2} z + \frac{1 - i}{2}$ generating the
Lévy dragon. -/
noncomputable def levyF1 (z : ℂ) : ℂ := ((1 + Complex.I) / 2) * z + (1 - Complex.I) / 2

/-- Definitional equality for `levyF1`. -/
lemma levyF1_def :
    levyF1 = fun z : ℂ ↦ ((1 + Complex.I) / 2) * z + (1 - Complex.I) / 2 :=
  rfl

/-- Pointwise evaluation of `levyF1`. -/
@[simp, grind =]
lemma levyF1_apply (z : ℂ) :
    levyF1 z = ((1 + Complex.I) / 2) * z + (1 - Complex.I) / 2 :=
  rfl

/-- The two-map iterated function system $\{f_0, f_1\}$ generating the Lévy dragon. -/
noncomputable def levyIFS : Fin 2 → ℂ → ℂ
  | 0 => levyF0
  | 1 => levyF1

/-- Definitional equality for `levyIFS` at index `0`. -/
@[simp, grind =]
lemma levyIFS_zero : levyIFS 0 = levyF0 :=
  rfl

/-- Definitional equality for `levyIFS` at index `1`. -/
@[simp, grind =]
lemma levyIFS_one : levyIFS 1 = levyF1 :=
  rfl

/-- The complex base $1 + i$ is nonzero. -/
lemma one_add_I_ne_zero : (1 + Complex.I : ℂ) ≠ 0 := by
  intro h
  have him := congr_arg Complex.im h
  simp at him

/-- The reciprocal $(1 + i)^{-1}$ equals $\frac{1 - i}{2}$. -/
lemma one_add_I_inv : (1 + Complex.I)⁻¹ = (1 - Complex.I) / 2 := by
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    (1 + Complex.I) * ((1 - Complex.I) / 2)
        = (1 - Complex.I ^ 2) / 2 := by ring
    _ = 1 := by simp [Complex.I_sq]

/-- Product identity $(1 + i)^{-1} i = \frac{1 + i}{2}$. -/
lemma one_add_I_inv_mul_I : (1 + Complex.I)⁻¹ * Complex.I = (1 + Complex.I) / 2 := by
  rw [one_add_I_inv]
  calc
    (1 - Complex.I) / 2 * Complex.I
        = (Complex.I - Complex.I ^ 2) / 2 := by ring
    _ = (1 + Complex.I) / 2 := by simp [Complex.I_sq]; ring

private lemma norm_one_sub_I : ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
  rw [Complex.norm_def]
  have hsq : Complex.normSq (1 - Complex.I) = 2 := by
    simp [Complex.normSq_apply]
    norm_num
  rw [hsq]

private lemma norm_one_add_I_aux : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
  rw [Complex.norm_def]
  have hsq : Complex.normSq (1 + Complex.I) = 2 := by
    simp [Complex.normSq_apply]
    norm_num
  rw [hsq]

/-- Exact modulus $\|(1 - i) / 2\| = 1 / \sqrt{2}$. -/
lemma norm_one_sub_I_div_two : ‖((1 - Complex.I) / 2 : ℂ)‖ = 1 / Real.sqrt 2 := by
  rw [norm_div, norm_one_sub_I, Complex.norm_ofNat]
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hsqrt]
  norm_num

/-- Exact modulus $\|(1 + i) / 2\| = 1 / \sqrt{2}$. -/
lemma norm_one_add_I_div_two : ‖((1 + Complex.I) / 2 : ℂ)‖ = 1 / Real.sqrt 2 := by
  rw [norm_div, norm_one_add_I_aux, Complex.norm_ofNat]
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hsqrt]
  norm_num

private lemma norm_one_add_I_inv : ‖(1 + Complex.I : ℂ)⁻¹‖ = 1 / Real.sqrt 2 := by
  rw [one_add_I_inv, norm_one_sub_I_div_two]

private lemma one_div_sqrt_two_pos : 0 < 1 / Real.sqrt 2 := by
  positivity

/-- Strict contraction inequality $1 / \sqrt{2} < 1$. -/
lemma one_div_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 := by
  rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
  exact (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2))

/-- The first branch `levyF0` is a contracting similarity on $\mathbb{C}$ with ratio
$1 / \sqrt{2}$. -/
theorem isContractingSimilarity_levyF0 :
    Dynamics.IsContractingSimilarity (1 / Real.sqrt 2) levyF0 := by
  refine ⟨one_div_sqrt_two_pos, one_div_sqrt_two_lt_one, fun x y ↦ ?_⟩
  simp only [levyF0_apply, Complex.dist_eq]
  have hsub : ((1 - Complex.I) / 2) * x - ((1 - Complex.I) / 2) * y =
      ((1 - Complex.I) / 2) * (x - y) := by
    ring
  rw [hsub, norm_mul, norm_one_sub_I_div_two]

/-- The second branch `levyF1` is a contracting similarity on $\mathbb{C}$ with ratio
$1 / \sqrt{2}$. -/
theorem isContractingSimilarity_levyF1 :
    Dynamics.IsContractingSimilarity (1 / Real.sqrt 2) levyF1 := by
  refine ⟨one_div_sqrt_two_pos, one_div_sqrt_two_lt_one, fun x y ↦ ?_⟩
  simp only [levyF1_apply, Complex.dist_eq]
  have hsub :
      (((1 + Complex.I) / 2) * x + (1 - Complex.I) / 2) -
        (((1 + Complex.I) / 2) * y + (1 - Complex.I) / 2) =
      ((1 + Complex.I) / 2) * (x - y) := by
    ring
  rw [hsub, norm_mul, norm_one_add_I_div_two]

/-- Every branch of `levyIFS` is a contracting similarity with ratio $1 / \sqrt{2}$. -/
theorem isContractingSimilarity_levyIFS (i : Fin 2) :
    Dynamics.IsContractingSimilarity (1 / Real.sqrt 2) (levyIFS i) := by
  fin_cases i
  · exact isContractingSimilarity_levyF0
  · exact isContractingSimilarity_levyF1

/-- The Lévy dragon IFS `levyIFS` is hyperbolic with contraction factor $1 / \sqrt{2}$. -/
theorem isHyperbolicIFSWith_levyIFS :
    Dynamics.IsHyperbolicIFSWith
      ⟨1 / Real.sqrt 2, div_nonneg zero_le_one (Real.sqrt_nonneg 2)⟩ levyIFS := by
  refine ⟨Subtype.mk_lt_mk.mpr one_div_sqrt_two_lt_one, fun i ↦ ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [(isContractingSimilarity_levyIFS i).dist_eq x y]
  exact le_rfl

/-- The Lévy dragon IFS `levyIFS` is hyperbolic on $\mathbb{C}$. -/
theorem isHyperbolicIFS_levyIFS : Dynamics.IsHyperbolicIFS levyIFS :=
  isHyperbolicIFSWith_levyIFS.isHyperbolicIFS

/-- The Lévy dragon $\Lambda$ as an element of `TopologicalSpace.NonemptyCompacts ℂ`. -/
noncomputable def levyDragonCompact : NonemptyCompacts ℂ :=
  isHyperbolicIFS_levyIFS.attractor

/-- Definitional equality for `levyDragonCompact`. -/
lemma levyDragonCompact_def :
    levyDragonCompact = isHyperbolicIFS_levyIFS.attractor :=
  rfl

/-- The Lévy dragon curve $\Lambda \subseteq \mathbb{C}$, defined as the unique nonempty compact
attractor of `levyIFS`. -/
noncomputable def levyDragon : Set ℂ :=
  (levyDragonCompact : Set ℂ)

/-- Definitional equality for `levyDragon`. -/
lemma levyDragon_def : levyDragon = (levyDragonCompact : Set ℂ) :=
  rfl

/-- The Lévy dragon $\Lambda$ is compact. -/
theorem isCompact_levyDragon : IsCompact levyDragon :=
  levyDragonCompact.isCompact

/-- The Lévy dragon $\Lambda$ is nonempty. -/
theorem nonempty_levyDragon : levyDragon.Nonempty :=
  levyDragonCompact.nonempty

private lemma iUnion_levyIFS_image (K : Set ℂ) :
    (⋃ i : Fin 2, levyIFS i '' K) = levyF0 '' K ∪ levyF1 '' K := by
  ext z
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hz⟩
    fin_cases i
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨0, hz⟩
    · exact ⟨1, hz⟩

/-- Self-similarity equation $\Lambda = f_0(\Lambda) \cup f_1(\Lambda)$ for the Lévy dragon. -/
theorem levyDragon_eq_union :
    levyDragon = levyF0 '' levyDragon ∪ levyF1 '' levyDragon := by
  have hfix := Dynamics.iUnion_image_attractor isHyperbolicIFS_levyIFS
  rw [iUnion_levyIFS_image] at hfix
  exact hfix.symm

/-- Uniqueness of the Lévy dragon among nonempty compact sets in $\mathbb{C}$. -/
theorem eq_levyDragonCompact_of_fixed {B : NonemptyCompacts ℂ}
    (hB : (B : Set ℂ) = levyF0 '' (B : Set ℂ) ∪ levyF1 '' (B : Set ℂ)) :
    B = levyDragonCompact := by
  refine Dynamics.eq_attractor_of_iUnion_image_eq isHyperbolicIFS_levyIFS ?_
  rw [iUnion_levyIFS_image]
  exact hB.symm

/-- Uniqueness of the Lévy dragon $\Lambda$: any nonempty compact set $K \subseteq \mathbb{C}$
satisfying $K = f_0(K) \cup f_1(K)$ coincides with $\Lambda$. -/
theorem eq_levyDragon_of_isCompact_fixed {K : Set ℂ} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (hK_fix : K = levyF0 '' K ∪ levyF1 '' K) :
    K = levyDragon :=
  congr_arg SetLike.coe (eq_levyDragonCompact_of_fixed (B := ⟨⟨K, hK_comp⟩, hK_ne⟩) hK_fix)

end LevyIFSAndAttractor

section SymbolicCodingAndSeries

open Set Filter
open scoped NNReal Topology

/-- Prefix digit sum $q_k(\omega) = \sum_{j = 0}^{k - 1} \omega_j$ for an infinite binary sequence
$\omega : \mathbb{N} \to \mathrm{Fin}\,2$. -/
def digitSum (k : ℕ) (ω : ℕ → Fin 2) : ℕ :=
  ∑ i ∈ Finset.range k, (ω i : ℕ)

/-- Definitional equality for `digitSum`. -/
lemma digitSum_def (k : ℕ) (ω : ℕ → Fin 2) :
    digitSum k ω = ∑ i ∈ Finset.range k, (ω i : ℕ) :=
  rfl

/-- At $k = 0$, the prefix digit sum vanishes. -/
@[simp, grind =]
lemma digitSum_zero (ω : ℕ → Fin 2) : digitSum 0 ω = 0 :=
  Finset.sum_range_zero _

/-- Recurrence $q_{k + 1}(\omega) = q_k(\omega) + \omega_k$ for the prefix digit sum. -/
@[simp, grind =]
lemma digitSum_succ (k : ℕ) (ω : ℕ → Fin 2) :
    digitSum (k + 1) ω = digitSum k ω + (ω k : ℕ) :=
  Finset.sum_range_succ _ k

/-- Prepending a symbol `a` shifts `digitSum` by `a`. -/
lemma digitSum_seqPrepend (a : Fin 2) (ω : ℕ → Fin 2) (k : ℕ) :
    digitSum (k + 1) (Dynamics.seqPrepend a ω) = (a : ℕ) + digitSum k ω := by
  rw [digitSum_def, Finset.sum_range_succ']
  simp [digitSum, add_comm]

/-- Prepending `0` leaves the shifted prefix digit sum unchanged. -/
lemma digitSum_seqPrepend_zero (ω : ℕ → Fin 2) (k : ℕ) :
    digitSum (k + 1) (Dynamics.seqPrepend 0 ω) = digitSum k ω := by
  rw [digitSum_seqPrepend, Fin.val_zero, zero_add]

/-- Prepending `1` increments the shifted prefix digit sum by `1`. -/
lemma digitSum_seqPrepend_one (ω : ℕ → Fin 2) (k : ℕ) :
    digitSum (k + 1) (Dynamics.seqPrepend 1 ω) = 1 + digitSum k ω := by
  rw [digitSum_seqPrepend, Fin.val_one]

/-- Splitting the prefix digit sum at $m + n$ using the $m$-fold left shift. -/
lemma digitSum_add (m n : ℕ) (ω : ℕ → Fin 2) :
    digitSum (m + n) ω = digitSum m ω + digitSum n (Dynamics.seqShift^[m] ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, digitSum_succ, ih, digitSum_succ, Dynamics.seqShift_iterate, add_assoc]
    congr 2
    rw [add_comm]

/-- Canonical projection $\Pi : (\mathbb{N} \to \mathrm{Fin}\,2) \to \mathbb{C}$ onto the Lévy
dragon via the complex power series $\sum_{n = 0}^{\infty} (1 + i)^{-(n + 1)} i^{q_n(\omega)}
\omega_n$. -/
noncomputable def levyProj (ω : ℕ → Fin 2) : ℂ :=
  ∑' n : ℕ, (1 + Complex.I)⁻¹ ^ (n + 1) * (Complex.I ^ digitSum n ω * ((ω n : ℕ) : ℂ))

/-- Definitional equality for `levyProj`. -/
lemma levyProj_def (ω : ℕ → Fin 2) :
    levyProj ω =
      ∑' n : ℕ, (1 + Complex.I)⁻¹ ^ (n + 1) * (Complex.I ^ digitSum n ω * ((ω n : ℕ) : ℂ)) :=
  rfl

private lemma norm_fin_two_le_one (a : Fin 2) : ‖((a : ℕ) : ℂ)‖ ≤ 1 := by
  fin_cases a <;> simp

private lemma norm_levyProj_term_le (ω : ℕ → Fin 2) (n : ℕ) :
    ‖(1 + Complex.I)⁻¹ ^ (n + 1) * (Complex.I ^ digitSum n ω * ((ω n : ℕ) : ℂ))‖ ≤
      (1 / Real.sqrt 2) ^ n * (1 / Real.sqrt 2) := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_pow, one_mul,
    norm_one_add_I_inv, pow_succ]
  calc
    (1 / Real.sqrt 2) ^ n * (1 / Real.sqrt 2) * ‖((ω n : ℕ) : ℂ)‖
        ≤ (1 / Real.sqrt 2) ^ n * (1 / Real.sqrt 2) * 1 := by
          gcongr
          exact norm_fin_two_le_one (ω n)
    _ = (1 / Real.sqrt 2) ^ n * (1 / Real.sqrt 2) := mul_one _

private lemma summable_levyProj_bound :
    Summable (fun n : ℕ ↦ (1 / Real.sqrt 2) ^ n * (1 / Real.sqrt 2)) :=
  (summable_geometric_of_lt_one one_div_sqrt_two_pos.le
    one_div_sqrt_two_lt_one).mul_right _

/-- The terms of the power series defining `levyProj ω` are summable in $\mathbb{C}$. -/
theorem summable_levyProj_term (ω : ℕ → Fin 2) :
    Summable (fun n : ℕ ↦
      (1 + Complex.I)⁻¹ ^ (n + 1) * (Complex.I ^ digitSum n ω * ((ω n : ℕ) : ℂ))) :=
  Summable.of_norm_bounded summable_levyProj_bound (norm_levyProj_term_le ω)

/-- Explicit `HasSum` expansion for `levyProj ω` in terms of $(1 + i)^{-(n+1)}$. -/
theorem hasSum_levyProj (ω : ℕ → Fin 2) :
    HasSum
      (fun n : ℕ ↦ (1 + Complex.I)⁻¹ ^ (n + 1) * (Complex.I ^ digitSum n ω * ((ω n : ℕ) : ℂ)))
      (levyProj ω) :=
  (summable_levyProj_term ω).hasSum

/-- Equivalent form of `levyProj ω` written with base factor $\frac{1 - i}{2}$. -/
theorem levyProj_eq_tsum_half (ω : ℕ → Fin 2) :
    levyProj ω =
      ∑' n : ℕ, ((1 - Complex.I) / 2) ^ (n + 1) *
        (Complex.I ^ digitSum n ω * ((ω n : ℕ) : ℂ)) := by
  simp only [levyProj_def, one_add_I_inv]

/-- Prepending `0` to $\omega$ corresponds to applying `levyF0` to `levyProj ω`. -/
theorem levyProj_seqPrepend_zero (ω : ℕ → Fin 2) :
    levyProj (Dynamics.seqPrepend 0 ω) = levyF0 (levyProj ω) := by
  rw [levyProj_def, (summable_levyProj_term (Dynamics.seqPrepend 0 ω)).tsum_eq_zero_add]
  simp only [digitSum_zero, pow_zero, Dynamics.seqPrepend_zero, Fin.val_zero,
    Nat.cast_zero, mul_zero, zero_add]
  rw [levyF0_apply, ← one_add_I_inv, levyProj_def, ← tsum_mul_left]
  congr 1
  ext n
  rw [digitSum_seqPrepend_zero, Dynamics.seqPrepend_succ, pow_succ' (1 + Complex.I)⁻¹ (n + 1),
    mul_assoc]

/-- Prepending `1` to $\omega$ corresponds to applying `levyF1` to `levyProj ω`. -/
theorem levyProj_seqPrepend_one (ω : ℕ → Fin 2) :
    levyProj (Dynamics.seqPrepend 1 ω) = levyF1 (levyProj ω) := by
  rw [levyProj_def, (summable_levyProj_term (Dynamics.seqPrepend 1 ω)).tsum_eq_zero_add]
  simp only [zero_add, pow_one, digitSum_zero, pow_zero, Dynamics.seqPrepend_zero, Fin.val_one,
    Nat.cast_one, mul_one]
  rw [levyF1_apply, ← one_add_I_inv, ← one_add_I_inv_mul_I, levyProj_def, ← tsum_mul_left]
  conv_rhs => rw [add_comm]
  congr 1
  congr 1
  ext n
  rw [digitSum_seqPrepend_one, Dynamics.seqPrepend_succ, pow_add, pow_one]
  ring

/-- Intertwining property $\Pi(i\omega) = f_i(\Pi(\omega))$ for both branches $i \in
\mathrm{Fin}\,2$. -/
theorem levyProj_seqPrepend (i : Fin 2) (ω : ℕ → Fin 2) :
    levyProj (Dynamics.seqPrepend i ω) = levyIFS i (levyProj ω) := by
  fin_cases i
  · exact levyProj_seqPrepend_zero ω
  · exact levyProj_seqPrepend_one ω

/-- One-line functional equation for $\Pi(\omega)$ in terms of $\omega_0$ and $\Pi(\sigma \omega)$.
-/
theorem levyProj_one_line (ω : ℕ → Fin 2) :
    levyProj ω =
      ((1 - Complex.I) / 2) ^ (1 - (ω 0 : ℕ)) * ((1 + Complex.I) / 2) ^ (ω 0 : ℕ) *
          levyProj (Dynamics.seqShift ω) +
        ((1 - Complex.I) / 2) * ((ω 0 : ℕ) : ℂ) := by
  have hsplit : levyProj ω = levyIFS (ω 0) (levyProj (Dynamics.seqShift ω)) := by
    conv_lhs => rw [← Dynamics.seqPrepend_zero_seqShift ω]
    exact levyProj_seqPrepend (ω 0) (Dynamics.seqShift ω)
  rw [hsplit]
  rcases Fin.exists_fin_two.mp ⟨ω 0, rfl⟩ with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Finite $k$-step iteration identity for `levyProj`. -/
theorem levyProj_iterate (k : ℕ) (ω : ℕ → Fin 2) :
    levyProj ω =
      ((1 - Complex.I) / 2) ^ k * Complex.I ^ digitSum k ω *
          levyProj (Dynamics.seqShift^[k] ω) +
        ∑ n ∈ Finset.range k,
          ((1 - Complex.I) / 2) ^ (n + 1) * (Complex.I ^ digitSum n ω * ((ω n : ℕ) : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, Finset.sum_range_succ, ← add_assoc]
    have hstep := levyProj_one_line (Dynamics.seqShift^[k] ω)
    rw [Dynamics.seqShift_iterate, zero_add] at hstep
    have hshift :
        Dynamics.seqShift (Dynamics.seqShift^[k] ω) = Dynamics.seqShift^[k + 1] ω :=
      (Function.iterate_succ_apply' Dynamics.seqShift k ω).symm
    rw [hshift] at hstep
    rcases Fin.exists_fin_two.mp ⟨ω k, rfl⟩ with hk | hk
    · rw [hk, Fin.val_zero, Nat.sub_zero, pow_one, pow_zero, mul_one, Nat.cast_zero,
        mul_zero, add_zero] at hstep
      rw [hstep, digitSum_succ, hk, Fin.val_zero, add_zero, Nat.cast_zero, mul_zero,
        mul_zero, add_zero, pow_succ]
      ring
    · rw [hk, Fin.val_one, Nat.sub_self, pow_zero, one_mul, pow_one, Nat.cast_one,
        mul_one] at hstep
      rw [hstep, digitSum_succ, hk, Fin.val_one, Nat.cast_one, mul_one,
        pow_add, pow_one, pow_succ]
      have hmul : ((1 - Complex.I) / 2) * Complex.I = (1 + Complex.I) / 2 := by
        calc
          ((1 - Complex.I) / 2) * Complex.I = (Complex.I - Complex.I ^ 2) / 2 := by ring
          _ = (1 + Complex.I) / 2 := by simp [Complex.I_sq]; ring
      rw [← hmul]
      ring

private lemma norm_levyProj_le (ω : ℕ → Fin 2) :
    ‖levyProj ω‖ ≤ ∑' n : ℕ, (1 / Real.sqrt 2) ^ n * (1 / Real.sqrt 2) := by
  rw [levyProj_def]
  exact norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_levyProj_term_le ω) summable_levyProj_bound) |>.trans
      ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_levyProj_term_le ω)
        summable_levyProj_bound).tsum_le_tsum (norm_levyProj_term_le ω) summable_levyProj_bound)

private lemma levyProj_seqAppendWord (w : Dynamics.Word (Fin 2)) (ω : ℕ → Fin 2) :
    levyProj (Dynamics.seqAppendWord w ω) = Dynamics.wordMap levyIFS w (levyProj ω) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [levyProj_seqPrepend, ih]

/-- `levyProj` is the unique symbolic coding map of the Lévy dragon IFS `levyIFS` onto
`levyDragon`. -/
theorem isCodingMap_levyProj : Dynamics.IsCodingMap levyIFS levyDragon levyProj := by
  rcases Dynamics.existsUnique_codingMap isHyperbolicIFSWith_levyIFS with ⟨π, hπ, _⟩
  have hKeq : (isHyperbolicIFSWith_levyIFS.attractor : Set ℂ) = levyDragon := by
    rw [isHyperbolicIFSWith_levyIFS.attractor_eq, levyDragon_def, levyDragonCompact_def]
  rw [hKeq] at hπ
  obtain ⟨R, hR⟩ := isCompact_levyDragon.isBounded.subset_closedBall (0 : ℂ)
  let C : ℝ := ∑' n : ℕ, (1 / Real.sqrt 2) ^ n * (1 / Real.sqrt 2)
  have hbound : ∀ τ : ℕ → Fin 2, dist (levyProj τ) (π τ) ≤ C + R := fun τ ↦ by
    have hπτ : ‖π τ‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (hπ.mem_attractor τ)
    calc
      dist (levyProj τ) (π τ)
          ≤ ‖levyProj τ‖ + ‖π τ‖ := dist_le_norm_add_norm (levyProj τ) (π τ)
      _ ≤ C + R := add_le_add (norm_levyProj_le τ) hπτ
  have hEq : levyProj = π := by
    funext ω
    have hdist0 : dist (levyProj ω) (π ω) ≤ 0 := by
      have htend :
          Tendsto (fun n : ℕ ↦ (1 / Real.sqrt 2) ^ n * (C + R)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one one_div_sqrt_two_pos.le
          one_div_sqrt_two_lt_one).mul_const (C + R)
      refine ge_of_tendsto' htend fun n ↦ ?_
      have hω := Dynamics.seqAppendWord_seqRestrict_seqShift ω n
      have h1 : levyProj ω =
          Dynamics.wordMap levyIFS (Dynamics.seqRestrict ω n)
            (levyProj (Dynamics.seqShift^[n] ω)) := by
        rw [← levyProj_seqAppendWord, hω]
      have h2 : π ω =
          Dynamics.wordMap levyIFS (Dynamics.seqRestrict ω n)
            (π (Dynamics.seqShift^[n] ω)) := by
        rw [← hπ.map_seqAppendWord, hω]
      have hlip := Dynamics.lipschitzWith_wordMap isHyperbolicIFSWith_levyIFS.lipschitzWith
        (Dynamics.seqRestrict ω n)
      calc
        dist (levyProj ω) (π ω)
            = dist
                (Dynamics.wordMap levyIFS (Dynamics.seqRestrict ω n)
                  (levyProj (Dynamics.seqShift^[n] ω)))
                (Dynamics.wordMap levyIFS (Dynamics.seqRestrict ω n)
                  (π (Dynamics.seqShift^[n] ω))) := by
              rw [h1, h2]
        _ ≤ (1 / Real.sqrt 2) ^ n *
              dist (levyProj (Dynamics.seqShift^[n] ω)) (π (Dynamics.seqShift^[n] ω)) := by
            have hle := hlip.dist_le_mul
              (levyProj (Dynamics.seqShift^[n] ω)) (π (Dynamics.seqShift^[n] ω))
            rw [Dynamics.length_seqRestrict] at hle
            exact hle
        _ ≤ (1 / Real.sqrt 2) ^ n * (C + R) := by
            exact mul_le_mul_of_nonneg_left (hbound _)
              (pow_nonneg one_div_sqrt_two_pos.le n)
    exact dist_le_zero.mp hdist0
  exact hEq ▸ hπ

/-- The range of `levyProj` equals the Lévy dragon `levyDragon`. -/
theorem range_levyProj_eq : Set.range levyProj = levyDragon :=
  isCodingMap_levyProj.range_eq

/-- Every symbolic sequence maps into `levyDragon` under `levyProj`. -/
theorem levyProj_mem_levyDragon (ω : ℕ → Fin 2) : levyProj ω ∈ levyDragon :=
  isCodingMap_levyProj.mem_attractor ω

/-- Every point of `levyDragon` admits a symbolic code $\omega : \mathbb{N} \to \mathrm{Fin}\,2$
with `levyProj ω = x`. -/
theorem exists_levyProj_eq_of_mem_levyDragon {x : ℂ} (hx : x ∈ levyDragon) :
    ∃ ω : ℕ → Fin 2, levyProj ω = x :=
  Set.mem_range.mp (range_levyProj_eq.symm ▸ hx)

end SymbolicCodingAndSeries

section LevyDigraphAndRevolvingStructure

/-- Vertex type $\mathrm{ZMod}\,4 \times \mathrm{Fin}\,2$ of the $8$-node digraph
$\mathcal{G}_{\mathrm{L}}$. -/
abbrev LevyVertex : Type := ZMod 4 × Fin 2

/-- The vertex set `LevyVertex` has cardinality $8$. -/
theorem card_levyVertex : Fintype.card LevyVertex = 8 := by
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]

/-- The $8$-node directed graph $\mathcal{G}_{\mathrm{L}}$ governing the revolving structure of
the Lévy dragon and its linear transforms. -/
def levyDigraph : Digraph LevyVertex where
  Adj u v := v.1 = u.1 + ((u.2 : ℕ) : ZMod 4)

/-- Definitional equality for `levyDigraph`. -/
lemma levyDigraph_def :
    levyDigraph = ⟨fun u v : LevyVertex ↦ v.1 = u.1 + ((u.2 : ℕ) : ZMod 4)⟩ :=
  rfl

/-- Adjacency characterization in `levyDigraph`. -/
@[simp, grind =]
lemma levyDigraph_adj (u v : LevyVertex) :
    levyDigraph.Adj u v ↔ v.1 = u.1 + ((u.2 : ℕ) : ZMod 4) :=
  Iff.rfl

/-- Decidability of adjacency in `levyDigraph`. -/
instance instDecidableRelLevyDigraphAdj : DecidableRel levyDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v.1 = u.1 + ((u.2 : ℕ) : ZMod 4)))

/-- A vertex `v` is adjacent from `u` iff it is one of the two outgoing targets with first
coordinate `u.1 + (u.2 : ℕ)`. -/
lemma levyDigraph_adj_iff_mem (u v : LevyVertex) :
    levyDigraph.Adj u v ↔
      v = (u.1 + ((u.2 : ℕ) : ZMod 4), 0) ∨
        v = (u.1 + ((u.2 : ℕ) : ZMod 4), 1) := by
  rcases v with ⟨k, b⟩
  rw [levyDigraph_adj]
  constructor
  · intro hk
    dsimp only at hk
    subst hk
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h) <;> cases h <;> rfl

/-- The two out-neighbors of `u` in `levyDigraph` are distinct. -/
theorem levyDigraph_outNeighbors_ne (u : LevyVertex) :
    ((u.1 + ((u.2 : ℕ) : ZMod 4), (0 : Fin 2)) : LevyVertex) ≠
      (u.1 + ((u.2 : ℕ) : ZMod 4), 1) := by
  intro h
  have h2 := congr_arg Prod.snd h
  exact (by decide : (0 : Fin 2) ≠ 1) h2

/-- The set of out-neighbors of any vertex `u` in `levyDigraph` equals the two-element set
`{(u.1 + (u.2 : ℕ), 0), (u.1 + (u.2 : ℕ), 1)}`. -/
theorem levyDigraph_outNeighbors_eq (u : LevyVertex) :
    {v : LevyVertex | levyDigraph.Adj u v} =
      {(u.1 + ((u.2 : ℕ) : ZMod 4), 0), (u.1 + ((u.2 : ℕ) : ZMod 4), 1)} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact levyDigraph_adj_iff_mem u v

/-- Every vertex `u` in `levyDigraph` has exactly $2$ out-neighbors. -/
theorem card_levyDigraph_outNeighbors (u : LevyVertex) :
    (Finset.univ.filter fun v : LevyVertex ↦ levyDigraph.Adj u v).card = 2 := by
  have hfin :
      Finset.univ.filter (fun v : LevyVertex ↦ levyDigraph.Adj u v) =
        {(u.1 + ((u.2 : ℕ) : ZMod 4), 0), (u.1 + ((u.2 : ℕ) : ZMod 4), 1)} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact levyDigraph_adj_iff_mem u v
  rw [hfin, Finset.card_pair (levyDigraph_outNeighbors_ne u)]

/-- The vertex `(0, 0)` has a self-loop in `levyDigraph`. -/
theorem levyDigraph_adj_zero_zero : levyDigraph.Adj (0, 0) (0, 0) := by
  simp

/-- The vertex `(0, 1)` does not have a self-loop in `levyDigraph`. -/
theorem not_levyDigraph_adj_zero_one : ¬ levyDigraph.Adj (0, 1) (0, 1) := by
  decide

/-- Every vertex `(k, 0)` has a self-loop in `levyDigraph`. -/
theorem levyDigraph_adj_zero_snd (k : ZMod 4) : levyDigraph.Adj (k, 0) (k, 0) := by
  simp

/-- No vertex `(k, 1)` has a self-loop in `levyDigraph`. -/
theorem not_levyDigraph_adj_one_snd (k : ZMod 4) : ¬ levyDigraph.Adj (k, 1) (k, 1) := by
  intro h
  rw [levyDigraph_adj] at h
  simp only [Fin.val_one, Nat.cast_one, left_eq_add] at h
  exact (by decide : (1 : ZMod 4) ≠ 0) h

/-- Vertex labeling of $\mathcal{G}_{\mathrm{L}}$ assigning $i^{v_1.\mathrm{val}} \cdot v_2$ to
each node $v = (v_1, v_2) \in \mathrm{ZMod}\,4 \times \mathrm{Fin}\,2$. -/
noncomputable def levyLabel (v : LevyVertex) : ℂ :=
  Complex.I ^ v.1.val * ((v.2 : ℕ) : ℂ)

/-- Definitional equality for `levyLabel`. -/
lemma levyLabel_def (v : LevyVertex) :
    levyLabel v = Complex.I ^ v.1.val * ((v.2 : ℕ) : ℂ) :=
  rfl

/-- Pointwise evaluation of `levyLabel`. -/
@[simp, grind =]
lemma levyLabel_apply (v : LevyVertex) :
    levyLabel v = Complex.I ^ v.1.val * ((v.2 : ℕ) : ℂ) :=
  rfl

/-- The labeled directed graph $\mathcal{G}_{\mathrm{L}}$ of the Lévy dragon. -/
noncomputable def levyLabeledDigraph : LabeledDigraph LevyVertex :=
  ⟨levyDigraph, levyLabel⟩

/-- Definitional equality for `levyLabeledDigraph`. -/
lemma levyLabeledDigraph_def : levyLabeledDigraph = ⟨levyDigraph, levyLabel⟩ :=
  rfl

/-- Underlying graph of `levyLabeledDigraph`. -/
@[simp]
lemma levyLabeledDigraph_graph : levyLabeledDigraph.graph = levyDigraph :=
  rfl

/-- Vertex labeling of `levyLabeledDigraph`. -/
@[simp]
lemma levyLabeledDigraph_label : levyLabeledDigraph.label = levyLabel :=
  rfl

/-- The five-element complex digit set $\{0, 1, i, -1, -i\}$ of the Lévy dragon. -/
def levyDigitSet : Set ℂ :=
  {0, 1, Complex.I, -1, -Complex.I}

/-- Definitional equality for `levyDigitSet`. -/
lemma levyDigitSet_def : levyDigitSet = {0, 1, Complex.I, -1, -Complex.I} :=
  rfl

/-- Membership characterization for `levyDigitSet`. -/
@[simp, grind =]
lemma mem_levyDigitSet_iff {z : ℂ} :
    z ∈ levyDigitSet ↔ z = 0 ∨ z = 1 ∨ z = Complex.I ∨ z = -1 ∨ z = -Complex.I :=
  Iff.rfl

/-- Period-$4$ reduction of powers of $i$: $i^m = i^{(m \bmod 4)}$ expressed via `ZMod 4`. -/
lemma i_pow_eq_zmod_val (m : ℕ) : Complex.I ^ m = Complex.I ^ ((m : ZMod 4).val) := by
  have h4 : Complex.I ^ 4 = 1 := by
    calc
      Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  rw [ZMod.val_natCast]
  calc
    Complex.I ^ m = Complex.I ^ (4 * (m / 4) + m % 4) := by rw [Nat.div_add_mod m 4]
    _ = (Complex.I ^ 4) ^ (m / 4) * Complex.I ^ (m % 4) := by rw [pow_add, pow_mul]
    _ = Complex.I ^ (m % 4) := by rw [h4, one_pow, one_mul]

/-- Every vertex label of `levyLabeledDigraph` belongs to `levyDigitSet`. -/
theorem levyLabel_mem_levyDigitSet (v : LevyVertex) : levyLabel v ∈ levyDigitSet := by
  rcases v with ⟨k, b⟩
  rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
  · simp [levyLabel]
  · have hlt : k.val < 4 := ZMod.val_lt k
    have hi3 : Complex.I ^ 3 = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]
      ring
    rw [levyLabel_apply, Fin.val_one, Nat.cast_one, mul_one, mem_levyDigitSet_iff]
    interval_cases hval : k.val
    · exact Or.inr (Or.inl (pow_zero Complex.I))
    · exact Or.inr (Or.inr (Or.inl (pow_one Complex.I)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl Complex.I_sq)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hi3)))

/-- Canonical infinite walk on `LevyVertex` induced by a binary sequence $\omega$, starting at
$(0, \omega_0)$. -/
def levyWalk (ω : ℕ → Fin 2) (n : ℕ) : LevyVertex :=
  ((digitSum n ω : ZMod 4), ω n)

/-- Definitional equality for `levyWalk`. -/
lemma levyWalk_def (ω : ℕ → Fin 2) (n : ℕ) :
    levyWalk ω n = ((digitSum n ω : ZMod 4), ω n) :=
  rfl

/-- Pointwise evaluation of `levyWalk`. -/
@[simp, grind =]
lemma levyWalk_apply (ω : ℕ → Fin 2) (n : ℕ) :
    levyWalk ω n = ((digitSum n ω : ZMod 4), ω n) :=
  rfl

/-- The canonical walk `levyWalk ω` starts at `(0, ω 0)`. -/
lemma levyWalk_zero (ω : ℕ → Fin 2) : levyWalk ω 0 = (0, ω 0) := by
  simp [levyWalk]

/-- Consecutive vertices along `levyWalk ω` form directed edges in `levyDigraph`. -/
lemma levyDigraph_adj_levyWalk (ω : ℕ → Fin 2) (n : ℕ) :
    levyDigraph.Adj (levyWalk ω n) (levyWalk ω (n + 1)) := by
  simp [levyDigraph_adj, levyWalk, digitSum_succ, Nat.cast_add]

/-- The vertex label along `levyWalk ω` at step $n$ equals $i^{q_n(\omega)} \omega_n$. -/
lemma levyLabel_levyWalk (ω : ℕ → Fin 2) (n : ℕ) :
    levyLabel (levyWalk ω n) = Complex.I ^ digitSum n ω * ((ω n : ℕ) : ℂ) := by
  rw [levyLabel_apply, levyWalk_apply, ← i_pow_eq_zmod_val]

/-- Every point `levyProj ω` admits a revolving representation with base $1 + i$, digit set
`levyDigitSet`, labeled digraph `levyLabeledDigraph`, and multiplier $1$, realized by
`levyWalk ω`. -/
theorem isRevolvingNumberWith_levyProj (ω : ℕ → Fin 2) :
    IsRevolvingNumberWith (1 + Complex.I) levyDigitSet levyLabeledDigraph 1 (levyProj ω) := by
  refine ⟨one_add_I_ne_zero, levyLabel_mem_levyDigitSet, ?_⟩
  refine ⟨fun n ↦ Complex.I ^ digitSum n ω * ((ω n : ℕ) : ℂ), levyWalk ω, levyProj ω,
    ?_, levyLabel_levyWalk ω, levyDigraph_adj_levyWalk ω, hasSum_levyProj ω, (one_mul _).symm⟩
  intro n
  dsimp only
  rw [← levyLabel_levyWalk ω n]
  exact levyLabel_mem_levyDigitSet (levyWalk ω n)

/-- The Lévy dragon $\Lambda$ has a uniform revolving structure with parameters
$(1 + i, \{0, 1, i, -1, -i\}, \mathcal{G}_{\mathrm{L}}, 1)$. -/
theorem hasUniformRevolvingStructure_levyDragon :
    HasUniformRevolvingStructure levyDragon (1 + Complex.I) levyDigitSet levyLabeledDigraph 1 := by
  refine ⟨one_ne_zero, fun x hx ↦ ?_⟩
  rcases exists_levyProj_eq_of_mem_levyDragon hx with ⟨ω, rfl⟩
  exact isRevolvingNumberWith_levyProj ω

/-- The Lévy dragon $\Lambda$ has a revolving structure with parameters
$(1 + i, \{0, 1, i, -1, -i\}, \mathcal{G}_{\mathrm{L}})$. -/
theorem hasRevolvingStructure_levyDragon :
    HasRevolvingStructure levyDragon (1 + Complex.I) levyDigitSet levyLabeledDigraph :=
  hasUniformRevolvingStructure_levyDragon.hasRevolvingStructure

/-- Concrete example of the revolving digit sequence: any binary sequence $\omega$ starting with
`[1, 0, 0, 1, 1, 0, 1, 1, 0, 0]` produces the first $10$ revolving digits
`[1, 0, 0, i, -1, 0, -i, 1, 0, 0]`. -/
theorem levyLabel_walk_example (ω : ℕ → Fin 2)
    (hω : Dynamics.seqRestrict ω 10 = [1, 0, 0, 1, 1, 0, 1, 1, 0, 0]) :
    (List.range 10).map (fun n ↦ levyLabel ((digitSum n ω : ZMod 4), ω n)) =
      [1, 0, 0, Complex.I, -1, 0, -Complex.I, 1, 0, 0] := by
  have h0 : ω 0 = 1 := by
    have := congr_arg (fun l : List (Fin 2) ↦ l[0]?) hω
    simpa using this
  have h1 : ω 1 = 0 := by
    have := congr_arg (fun l : List (Fin 2) ↦ l[1]?) hω
    simpa using this
  have h2 : ω 2 = 0 := by
    have := congr_arg (fun l : List (Fin 2) ↦ l[2]?) hω
    simpa using this
  have h3 : ω 3 = 1 := by
    have := congr_arg (fun l : List (Fin 2) ↦ l[3]?) hω
    simpa using this
  have h4 : ω 4 = 1 := by
    have := congr_arg (fun l : List (Fin 2) ↦ l[4]?) hω
    simpa using this
  have h5 : ω 5 = 0 := by
    have := congr_arg (fun l : List (Fin 2) ↦ l[5]?) hω
    simpa using this
  have h6 : ω 6 = 1 := by
    have := congr_arg (fun l : List (Fin 2) ↦ l[6]?) hω
    simpa using this
  have h7 : ω 7 = 1 := by
    have := congr_arg (fun l : List (Fin 2) ↦ l[7]?) hω
    simpa using this
  have h8 : ω 8 = 0 := by
    have := congr_arg (fun l : List (Fin 2) ↦ l[8]?) hω
    simpa using this
  have h9 : ω 9 = 0 := by
    have := congr_arg (fun l : List (Fin 2) ↦ l[9]?) hω
    simpa using this
  change [levyLabel ((digitSum 0 ω : ZMod 4), ω 0),
      levyLabel ((digitSum 1 ω : ZMod 4), ω 1),
      levyLabel ((digitSum 2 ω : ZMod 4), ω 2),
      levyLabel ((digitSum 3 ω : ZMod 4), ω 3),
      levyLabel ((digitSum 4 ω : ZMod 4), ω 4),
      levyLabel ((digitSum 5 ω : ZMod 4), ω 5),
      levyLabel ((digitSum 6 ω : ZMod 4), ω 6),
      levyLabel ((digitSum 7 ω : ZMod 4), ω 7),
      levyLabel ((digitSum 8 ω : ZMod 4), ω 8),
      levyLabel ((digitSum 9 ω : ZMod 4), ω 9)] =
    [1, 0, 0, Complex.I, -1, 0, -Complex.I, 1, 0, 0]
  have hd0 : digitSum 0 ω = 0 := digitSum_zero ω
  have hd1 : digitSum 1 ω = 1 := by rw [digitSum_succ, hd0, h0]; rfl
  have hd2 : digitSum 2 ω = 1 := by rw [digitSum_succ, hd1, h1]; rfl
  have hd3 : digitSum 3 ω = 1 := by rw [digitSum_succ, hd2, h2]; rfl
  have hd4 : digitSum 4 ω = 2 := by rw [digitSum_succ, hd3, h3]; rfl
  have hd5 : digitSum 5 ω = 3 := by rw [digitSum_succ, hd4, h4]; rfl
  have hd6 : digitSum 6 ω = 3 := by rw [digitSum_succ, hd5, h5]; rfl
  have hd7 : digitSum 7 ω = 4 := by rw [digitSum_succ, hd6, h6]; rfl
  have hd8 : digitSum 8 ω = 5 := by rw [digitSum_succ, hd7, h7]; rfl
  have hd9 : digitSum 9 ω = 5 := by rw [digitSum_succ, hd8, h8]; rfl
  simp only [levyLabel_apply, ← i_pow_eq_zmod_val]
  rw [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]
    ring
  have hi4 : Complex.I ^ 4 = 1 := by
    calc
      Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
    pow_zero, pow_one, hi2, hi3, hi4]

end LevyDigraphAndRevolvingStructure

end Papers.arxiv_2606_05565
