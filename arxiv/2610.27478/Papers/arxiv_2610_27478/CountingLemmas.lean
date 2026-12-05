module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuang Zhong, Masaki Kashima, Yaping Mao,
   "A Solution to the Kohayakawa–Prömel–Rödl Conjecture", arXiv:2610.27478,
   https://arxiv.org/abs/2610.27478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Induced Ramsey Numbers and Deterministic Cut-Norm Counting Lemmas

This module formalizes the foundational definitions and deterministic counting lemmas in Lean with
standard axioms for Chuang Zhong, Masaki Kashima, and Yaping Mao,
*"A Solution to the Kohayakawa–Prömel–Rödl Conjecture"*, `arXiv:2610.27478`:

1. **Induced Ramsey arrows and induced Ramsey numbers**: monochromatic induced copies
   `HasMonoInducedCopy`, the two-color induced Ramsey arrow `IsInducedRamsey₂`, functoriality under
   graph embeddings, isomorphisms, and palette swaps, edgeless and subsingleton target base cases,
   `inducedRamseyNumber`, `diagonalInducedRamseyNumber`, and the complete-graph identity
   `inducedRamseyNumber (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin n)) = cliqueRamsey m n`.
2. **Normalized cut norm and weighted cut estimate**: `cutNorm` on real matrices `V → V → ℝ`,
   subset-sum characterizations, and the `[0, 1]`-weighted bilinear estimate
   `abs_sum_mul_le_cutNorm_mul_sq`.
3. **Nonedge matrices, homomorphism and induced counts, and telescoping replacement**:
   `adjMatrix`, `nonedgeMatrix`, `homCount` (with `homCount G R = Nat.card (G →g R)`),
   `inducedCount`, monochromatic induced-copy extraction from `0 < inducedCount`, and the
   nonedge-replacement counting inequality `abs_inducedCount_sub_pow_mul_homCount_le`.
4. **Local edge density and homomorphism lower bounds**: `inducedEdgeCount`, the induced
   handshaking identity, large-degree vertex counting in dense induced subgraphs, and the greedy
   clique-extension lower bound `homCount_ge_of_local_density`.

## Main declarations

- `Papers.arxiv_2610_27478.HasMonoInducedCopy`, `Papers.arxiv_2610_27478.IsInducedRamsey₂`,
  `Papers.arxiv_2610_27478.inducedRamseyNumber`,
  `Papers.arxiv_2610_27478.diagonalInducedRamseyNumber`: induced Ramsey primitives.
- `Papers.arxiv_2610_27478.inducedRamseyNumber_top_top`: agreement of induced and classical
  Ramsey numbers on complete graphs.
- `Papers.arxiv_2610_27478.cutNorm`,
  `Papers.arxiv_2610_27478.abs_sum_mul_le_cutNorm_mul_sq`: normalized cut norm and `[0, 1]`
  weighted cut estimate.
- `Papers.arxiv_2610_27478.homCount`, `Papers.arxiv_2610_27478.inducedCount`,
  `Papers.arxiv_2610_27478.hasMonoInducedCopy_of_inducedCount_pos`,
  `Papers.arxiv_2610_27478.abs_inducedCount_sub_pow_mul_homCount_le`: homomorphism and induced
  embedding counts, positivity extraction, and deterministic cut-norm counting lemma.
- `Papers.arxiv_2610_27478.inducedEdgeCount`,
  `Papers.arxiv_2610_27478.ncard_large_induce_degree_ge`,
  `Papers.arxiv_2610_27478.pow_choose_mul_le_homCount_top`,
  `Papers.arxiv_2610_27478.homCount_ge_of_local_density`: local edge-density degree lower bound
  and homomorphism count lower bounds.

## Source correspondence

Corresponds to `ver_final.tex` (`arXiv:2610.27478`):
- Section 1 (lines 151–157) and Section 5 (lines 1008–1010): `HasMonoInducedCopy`,
  `IsInducedRamsey₂`, `inducedRamseyNumber`, `diagonalInducedRamseyNumber`,
  `isInducedRamsey₂_bot_of_eq_bot`, `inducedRamseyNumber_top_top`.
- Section 2, `\label{sec:counting}`:
  - Normalized cut norm and `\label{lem:weighted-cut}` (lines 213–365): `cutNorm`,
    `abs_sum_mul_le_cutNorm_mul_sq`.
  - Nonedge matrix, counts, and `\label{clm:factor-separation}`
    (lines 371–562), plus Section 5 positivity extraction (lines 1092–1110): `adjMatrix`,
    `nonedgeMatrix`, `homCount`, `inducedCount`, `hasMonoInducedCopy_of_inducedCount_pos`,
    `abs_inducedCount_sub_pow_mul_homCount_le`,
    `abs_inducedCount_sub_pow_choose_sub_mul_homCount_le`.
  - Local edge density, and `\label{clm:many-large-degree}`
    (lines 589–636): `inducedEdgeCount`, `ncard_large_induce_degree_ge`,
    `homCount_top_le_homCount`, `pow_choose_mul_le_homCount_top`,
    `pow_sq_mul_le_pow_choose_mul`, `homCount_ge_of_local_density`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_27478

/-! ### 1. Induced Ramsey Arrows and Induced Ramsey Numbers -/

section InducedRamsey

/-- An edge labeling `C` of a host graph `F` contains a monochromatic induced copy of `G` in color
`c` if some vertex subset `S` of `F` induces a subgraph isomorphic to `G` all of whose edges have
color `c`. -/
def HasMonoInducedCopy {V W κ : Type*} (F : SimpleGraph V) (C : F.EdgeLabeling κ) (c : κ)
    (G : SimpleGraph W) : Prop :=
  ∃ (S : Set V) (_ : G ≃g F.induce S),
    ∀ ⦃u v : S⦄, (F.induce S).Adj u v → (C.labelGraph c).Adj u.1 v.1

/-- Definitional unfolding of `HasMonoInducedCopy`. -/
lemma hasMonoInducedCopy_def {V W κ : Type*} (F : SimpleGraph V) (C : F.EdgeLabeling κ) (c : κ)
    (G : SimpleGraph W) :
    HasMonoInducedCopy F C c G = ∃ (S : Set V) (_ : G ≃g F.induce S),
      ∀ ⦃u v : S⦄, (F.induce S).Adj u v → (C.labelGraph c).Adj u.1 v.1 := by rfl

/-- Characterization of `HasMonoInducedCopy` via graph embeddings `G ↪g F` sending every edge of
`G` into `C.labelGraph c`. -/
@[simp, grind =]
theorem hasMonoInducedCopy_iff_embedding {V W κ : Type*} {F : SimpleGraph V}
    {C : F.EdgeLabeling κ} {c : κ} {G : SimpleGraph W} :
    HasMonoInducedCopy F C c G ↔
      ∃ f : G ↪g F, ∀ ⦃u v : W⦄, G.Adj u v → (C.labelGraph c).Adj (f u) (f v) := by
  refine ⟨fun ⟨S, φ, hφ⟩ ↦ ⟨(SimpleGraph.Embedding.induce S).comp φ.toEmbedding,
    fun _ _ hadj ↦ hφ (φ.map_adj_iff.mpr hadj)⟩, fun ⟨f, hf⟩ ↦ ?_⟩
  refine ⟨Set.range f, f.isoInduceRange, fun u v huv ↦ ?_⟩
  have hu := congrArg Subtype.val (f.isoInduceRange.apply_symm_apply u)
  have hv := congrArg Subtype.val (f.isoInduceRange.apply_symm_apply v)
  have hval : ∀ w, (f.isoInduceRange w).1 = f w := fun _ ↦ by
    simp [SimpleGraph.Embedding.isoInduceRange]
  rw [← hu, ← hv, hval, hval]
  exact hf (f.isoInduceRange.symm.map_adj_iff.mpr huv)

private lemma hasMonoInducedCopy_of_pullback {V V' W κ : Type*} {F : SimpleGraph V}
    {F' : SimpleGraph V'} {G : SimpleGraph W} (e : F ↪g F') (C : F'.EdgeLabeling κ) (c : κ)
    (h : HasMonoInducedCopy F (C.pullback e.toHom) c G) : HasMonoInducedCopy F' C c G := by
  obtain ⟨f, hf⟩ := hasMonoInducedCopy_iff_embedding.mp h
  refine hasMonoInducedCopy_iff_embedding.mpr ⟨e.comp f, fun u v hadj ↦ ?_⟩
  obtain ⟨hadjF, hcol⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj (f u) (f v)).mp (hf hadj)
  exact (SimpleGraph.EdgeLabeling.labelGraph_adj (e (f u)) (e (f v))).mpr
    ⟨e.toHom.map_adj hadjF, hcol⟩

private lemma hasMonoInducedCopy_congr_target {V W W' κ : Type*} {F : SimpleGraph V}
    {C : F.EdgeLabeling κ} {c : κ} {G : SimpleGraph W} {G' : SimpleGraph W'} (e : G ≃g G') :
    HasMonoInducedCopy F C c G ↔ HasMonoInducedCopy F C c G' := by
  simp only [hasMonoInducedCopy_iff_embedding]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f.comp e.symm.toEmbedding, fun _ _ h ↦ hf (e.symm.map_adj_iff.mpr h)⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.comp e.toEmbedding, fun _ _ h ↦ hf (e.map_adj_iff.mpr h)⟩⟩

/-- Two-color induced Ramsey arrow predicate `F →_ind (G, H)`: every `Fin 2`-edge-labeling of `F`
yields a color-`0` (red) induced copy of `G` or a color-`1` (blue) induced copy of `H`. -/
def IsInducedRamsey₂ {V W₀ W₁ : Type*} (F : SimpleGraph V) (G : SimpleGraph W₀)
    (H : SimpleGraph W₁) : Prop :=
  ∀ C : F.EdgeLabeling (Fin 2), HasMonoInducedCopy F C 0 G ∨ HasMonoInducedCopy F C 1 H

/-- Definitional unfolding of `IsInducedRamsey₂`. -/
lemma isInducedRamsey₂_def {V W₀ W₁ : Type*} (F : SimpleGraph V) (G : SimpleGraph W₀)
    (H : SimpleGraph W₁) : IsInducedRamsey₂ F G H =
      (∀ C : F.EdgeLabeling (Fin 2),
        HasMonoInducedCopy F C 0 G ∨ HasMonoInducedCopy F C 1 H) := by rfl

/-- Characterization of `IsInducedRamsey₂` via color-`0` or color-`1` monochromatic induced
copies. -/
@[simp, grind =]
theorem isInducedRamsey₂_iff {V W₀ W₁ : Type*} {F : SimpleGraph V} {G : SimpleGraph W₀}
    {H : SimpleGraph W₁} : IsInducedRamsey₂ F G H ↔
      ∀ C : F.EdgeLabeling (Fin 2),
        HasMonoInducedCopy F C 0 G ∨ HasMonoInducedCopy F C 1 H := by rfl

/-- Symmetry of `IsInducedRamsey₂` under swapping target graphs and swapping colors `0` and `1`. -/
theorem IsInducedRamsey₂.symm {V W₀ W₁ : Type*} {F : SimpleGraph V} {G : SimpleGraph W₀}
    {H : SimpleGraph W₁} (h : IsInducedRamsey₂ F G H) : IsInducedRamsey₂ F H G := fun C ↦ by
  let s : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have hs0 : (C.compRight s).labelGraph 0 = C.labelGraph 1 := by
    simpa [s] using C.labelGraph_compRight_of_injective s.injective 1
  have hs1 : (C.compRight s).labelGraph 1 = C.labelGraph 0 := by
    simpa [s] using C.labelGraph_compRight_of_injective s.injective 0
  rcases h (C.compRight s) with h0 | h1
  · obtain ⟨f, hf⟩ := hasMonoInducedCopy_iff_embedding.mp h0
    exact Or.inr (hasMonoInducedCopy_iff_embedding.mpr ⟨f, fun _ _ huv ↦ hs0 ▸ hf huv⟩)
  · obtain ⟨f, hf⟩ := hasMonoInducedCopy_iff_embedding.mp h1
    exact Or.inl (hasMonoInducedCopy_iff_embedding.mpr ⟨f, fun _ _ huv ↦ hs1 ▸ hf huv⟩)

/-- Commutativity equivalence for `IsInducedRamsey₂`. -/
theorem isInducedRamsey₂_comm {V W₀ W₁ : Type*} {F : SimpleGraph V} {G : SimpleGraph W₀}
    {H : SimpleGraph W₁} : IsInducedRamsey₂ F G H ↔ IsInducedRamsey₂ F H G :=
  ⟨IsInducedRamsey₂.symm, IsInducedRamsey₂.symm⟩

/-- Upward monotonicity of `IsInducedRamsey₂` in the host graph along `F ↪g F'`. -/
theorem Embedding.isInducedRamsey₂ {V V' W₀ W₁ : Type*} {F : SimpleGraph V}
    {F' : SimpleGraph V'} {G : SimpleGraph W₀} {H : SimpleGraph W₁}
    (e : F ↪g F') (h : IsInducedRamsey₂ F G H) : IsInducedRamsey₂ F' G H := fun C ↦
  (h (C.pullback e.toHom)).imp (hasMonoInducedCopy_of_pullback e C 0)
    (hasMonoInducedCopy_of_pullback e C 1)

/-- Invariance of `IsInducedRamsey₂` under graph isomorphism of the host graph. -/
theorem Iso.isInducedRamsey₂_iff {V V' W₀ W₁ : Type*} {F : SimpleGraph V}
    {F' : SimpleGraph V'} {G : SimpleGraph W₀} {H : SimpleGraph W₁} (e : F ≃g F') :
    IsInducedRamsey₂ F G H ↔ IsInducedRamsey₂ F' G H :=
  ⟨Embedding.isInducedRamsey₂ e.toEmbedding, Embedding.isInducedRamsey₂ e.symm.toEmbedding⟩

/-- Invariance of `IsInducedRamsey₂` under graph isomorphisms of both target graphs. -/
theorem isInducedRamsey₂_congr {V W₀ W₀' W₁ W₁' : Type*} {F : SimpleGraph V}
    {G : SimpleGraph W₀} {G' : SimpleGraph W₀'} {H : SimpleGraph W₁} {H' : SimpleGraph W₁'}
    (eG : G ≃g G') (eH : H ≃g H') : IsInducedRamsey₂ F G H ↔ IsInducedRamsey₂ F G' H' := by
  simp only [isInducedRamsey₂_iff, hasMonoInducedCopy_congr_target eG,
    hasMonoInducedCopy_congr_target eH]

/-- If `H` is edgeless (`H = ⊥`) and `W₁` embeds into `V`, then the edgeless graph on `V`
satisfies `IsInducedRamsey₂ (⊥ : SimpleGraph V) G H`. -/
theorem isInducedRamsey₂_bot_of_eq_bot {V W₀ W₁ : Type*} (G : SimpleGraph W₀)
    {H : SimpleGraph W₁} (hH : H = ⊥) (hemb : Nonempty (W₁ ↪ V)) :
    IsInducedRamsey₂ (⊥ : SimpleGraph V) G H := by
  obtain ⟨emb⟩ := hemb; subst hH
  exact fun _ ↦ Or.inr (hasMonoInducedCopy_iff_embedding.mpr ⟨⟨emb, by simp⟩, fun _ _ h ↦ h.elim⟩)

/-- Symmetric left edgeless target base case: if `G = ⊥` and `W₀` embeds into `V`, then
`IsInducedRamsey₂ (⊥ : SimpleGraph V) G H`. -/
theorem isInducedRamsey₂_bot_of_left_eq_bot {V W₀ W₁ : Type*} {G : SimpleGraph W₀}
    (H : SimpleGraph W₁) (hG : G = ⊥) (hemb : Nonempty (W₀ ↪ V)) :
    IsInducedRamsey₂ (⊥ : SimpleGraph V) G H :=
  (isInducedRamsey₂_bot_of_eq_bot H hG hemb).symm

/-- Empty left target base case: if `W₀` is empty, every `F` satisfies `IsInducedRamsey₂ F G H`. -/
theorem isInducedRamsey₂_of_isEmpty_left {V W₀ W₁ : Type*} [IsEmpty W₀] (F : SimpleGraph V)
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) : IsInducedRamsey₂ F G H := fun _ ↦
  Or.inl (hasMonoInducedCopy_iff_embedding.mpr
    ⟨⟨⟨isEmptyElim, fun {u} ↦ isEmptyElim u⟩, fun {u} ↦ isEmptyElim u⟩, fun u ↦ isEmptyElim u⟩)

/-- Empty right target base case: if `W₁` is empty, every `F` satisfies `IsInducedRamsey₂ F G H`. -/
theorem isInducedRamsey₂_of_isEmpty_right {V W₀ W₁ : Type*} [IsEmpty W₁] (F : SimpleGraph V)
    (G : SimpleGraph W₀) (H : SimpleGraph W₁) : IsInducedRamsey₂ F G H :=
  (isInducedRamsey₂_of_isEmpty_left F H G).symm

/-- Subsingleton left target base case: any target graph on at most one vertex embeds as an induced
subgraph into every nonempty host graph. -/
theorem isInducedRamsey₂_of_subsingleton_left {V W₀ W₁ : Type*} [Nonempty V] [Subsingleton W₀]
    (F : SimpleGraph V) (G : SimpleGraph W₀) (H : SimpleGraph W₁) : IsInducedRamsey₂ F G H := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine fun _ ↦ Or.inl (hasMonoInducedCopy_iff_embedding.mpr
    ⟨⟨⟨fun _ ↦ v₀, fun x y _ ↦ Subsingleton.elim x y⟩, fun {x y} ↦
      ⟨fun h ↦ (F.loopless.irrefl v₀ h).elim,
        fun h ↦ (G.ne_of_adj h (Subsingleton.elim x y)).elim⟩⟩,
      fun u v huv ↦ (G.ne_of_adj huv (Subsingleton.elim u v)).elim⟩)

/-- Subsingleton right target base case on a nonempty host vertex type. -/
theorem isInducedRamsey₂_of_subsingleton_right {V W₀ W₁ : Type*} [Nonempty V] [Subsingleton W₁]
    (F : SimpleGraph V) (G : SimpleGraph W₀) (H : SimpleGraph W₁) : IsInducedRamsey₂ F G H :=
  (isInducedRamsey₂_of_subsingleton_left F H G).symm

/-- General vertex-count lower bound: any finite host graph `F` satisfying `IsInducedRamsey₂ F G H`
has at least `min (Fintype.card W₀) (Fintype.card W₁)` vertices. -/
theorem min_card_le_card_of_isInducedRamsey₂ {V W₀ W₁ : Type*} [Fintype V] [Fintype W₀]
    [Fintype W₁] {F : SimpleGraph V} {G : SimpleGraph W₀} {H : SimpleGraph W₁}
    (h : IsInducedRamsey₂ F G H) : min (Fintype.card W₀) (Fintype.card W₁) ≤ Fintype.card V := by
  rcases h (fun _ ↦ 0) with h0 | h1
  · obtain ⟨f, -⟩ := hasMonoInducedCopy_iff_embedding.mp h0
    exact le_trans (min_le_left _ _) (Fintype.card_le_of_injective f f.injective)
  · obtain ⟨f, -⟩ := hasMonoInducedCopy_iff_embedding.mp h1
    exact le_trans (min_le_right _ _) (Fintype.card_le_of_injective f f.injective)

/-- The two-color induced Ramsey number `r_ind(G, H)`, defined as the minimum `n : ℕ` for which
there exists a simple graph `F` on `Fin n` satisfying `IsInducedRamsey₂ F G H`. -/
noncomputable def inducedRamseyNumber {W₀ W₁ : Type*} (G : SimpleGraph W₀)
    (H : SimpleGraph W₁) : ℕ :=
  sInf {n : ℕ | ∃ F : SimpleGraph (Fin n), IsInducedRamsey₂ F G H}

/-- Definitional unfolding of `inducedRamseyNumber`. -/
lemma inducedRamseyNumber_def {W₀ W₁ : Type*} (G : SimpleGraph W₀) (H : SimpleGraph W₁) :
    inducedRamseyNumber G H =
      sInf {n : ℕ | ∃ F : SimpleGraph (Fin n), IsInducedRamsey₂ F G H} := by rfl

/-- The diagonal induced Ramsey number `r_ind(G) = r_ind(G, G)`. -/
noncomputable def diagonalInducedRamseyNumber {W : Type*} (G : SimpleGraph W) : ℕ :=
  inducedRamseyNumber G G

/-- Definitional unfolding of `diagonalInducedRamseyNumber`. -/
lemma diagonalInducedRamseyNumber_def {W : Type*} (G : SimpleGraph W) :
    diagonalInducedRamseyNumber G = inducedRamseyNumber G G := by rfl

/-- Any finite host graph `F` satisfying `IsInducedRamsey₂ F G H` witnesses nonemptiness of the
defining `sInf` set for `inducedRamseyNumber G H`. -/
theorem nonempty_setOf_isInducedRamsey₂_of_isInducedRamsey₂ {V W₀ W₁ : Type*} [Finite V]
    {F : SimpleGraph V} {G : SimpleGraph W₀} {H : SimpleGraph W₁} (h : IsInducedRamsey₂ F G H) :
    {n : ℕ | ∃ F' : SimpleGraph (Fin n), IsInducedRamsey₂ F' G H}.Nonempty := by
  cases nonempty_fintype V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  exact ⟨Fintype.card V, F.comap e.symm, (Iso.isInducedRamsey₂_iff ⟨e.symm, Iff.rfl⟩).mpr h⟩

/-- Upper-bound criterion: if a finite graph `F` on `V` satisfies `IsInducedRamsey₂ F G H`, then
`inducedRamseyNumber G H ≤ Fintype.card V`. -/
theorem inducedRamseyNumber_le_card_of_isInducedRamsey₂ {V W₀ W₁ : Type*} [Fintype V]
    {F : SimpleGraph V} {G : SimpleGraph W₀} {H : SimpleGraph W₁} (h : IsInducedRamsey₂ F G H) :
    inducedRamseyNumber G H ≤ Fintype.card V := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  exact Nat.sInf_le ⟨F.comap e.symm, (Iso.isInducedRamsey₂_iff ⟨e.symm, Iff.rfl⟩).mpr h⟩

/-- Symmetry of `inducedRamseyNumber`: `inducedRamseyNumber G H = inducedRamseyNumber H G`. -/
theorem inducedRamseyNumber_comm {W₀ W₁ : Type*} (G : SimpleGraph W₀) (H : SimpleGraph W₁) :
    inducedRamseyNumber G H = inducedRamseyNumber H G := by
  rw [inducedRamseyNumber_def, inducedRamseyNumber_def]
  congr 1; ext n; exact exists_congr fun _ ↦ isInducedRamsey₂_comm

/-- Isomorphism invariance of `inducedRamseyNumber` in both target arguments. -/
theorem inducedRamseyNumber_congr {W₀ W₀' W₁ W₁' : Type*} {G : SimpleGraph W₀}
    {G' : SimpleGraph W₀'} {H : SimpleGraph W₁} {H' : SimpleGraph W₁'}
    (eG : G ≃g G') (eH : H ≃g H') : inducedRamseyNumber G H = inducedRamseyNumber G' H' := by
  rw [inducedRamseyNumber_def, inducedRamseyNumber_def]
  congr 1; ext n; exact exists_congr fun _ ↦ isInducedRamsey₂_congr eG eH

/-- Complete-graph induced Ramsey identity: for all `m n : ℕ`, the induced Ramsey number of
`K_m` and `K_n` equals the classical clique Ramsey number `SimpleGraph.cliqueRamsey m n`. -/
theorem inducedRamseyNumber_top_top (m n : ℕ) :
    inducedRamseyNumber (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin n)) =
      SimpleGraph.cliqueRamsey m n := by
  rw [inducedRamseyNumber_def, SimpleGraph.cliqueRamsey_def, SimpleGraph.edgeRamseyNumber₂_def]
  congr 1; ext N; simp only [Set.mem_ofPred_eq]
  have hpull {k : ℕ} {F : SimpleGraph (Fin N)} (C : SimpleGraph.TopEdgeLabeling (Fin N) (Fin 2))
      (c : Fin 2) (h : HasMonoInducedCopy F
        (SimpleGraph.EdgeLabeling.pullback C (SimpleGraph.Hom.ofLE le_top)) c
        (⊤ : SimpleGraph (Fin k))) :
      SimpleGraph.IsContained (⊤ : SimpleGraph (Fin k)) (C.labelGraph c) := by
    obtain ⟨f, hf⟩ := hasMonoInducedCopy_iff_embedding.mp h
    refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, f.injective⟩⟩
    obtain ⟨hadjF, hcol⟩ := (SimpleGraph.EdgeLabeling.labelGraph_adj (f u) (f v)).mp (hf huv)
    exact (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f u) (f v)).mpr ⟨hadjF.ne, hcol⟩
  have hpush {k : ℕ} (C : SimpleGraph.TopEdgeLabeling (Fin N) (Fin 2)) (c : Fin 2)
      (h : SimpleGraph.IsContained (⊤ : SimpleGraph (Fin k)) (C.labelGraph c)) :
      HasMonoInducedCopy (⊤ : SimpleGraph (Fin N)) C c (⊤ : SimpleGraph (Fin k)) := by
    obtain ⟨g⟩ := h
    exact hasMonoInducedCopy_iff_embedding.mpr
      ⟨SimpleGraph.Embedding.completeGraph ⟨g, g.injective⟩, fun _ _ huv ↦ g.toHom.map_adj huv⟩
  exact ⟨fun ⟨F, hF⟩ ↦ SimpleGraph.isEdgeRamsey₂_iff.mpr fun C ↦
    (hF (SimpleGraph.EdgeLabeling.pullback C (SimpleGraph.Hom.ofLE le_top))).imp
      (hpull C 0) (hpull C 1),
    fun hN ↦ ⟨⊤, fun C ↦ (SimpleGraph.isEdgeRamsey₂_iff.mp hN C).imp (hpush C 0) (hpush C 1)⟩⟩

end InducedRamsey

/-! ### 2. Normalized Cut Norm and Weighted Cut Estimate -/

section CutNorm

/-- The normalized cut norm `‖A‖_□` of a real matrix `A : V → V → ℝ` on a finite vertex set `V`,
defined as `(max_{S, T ⊆ V} |∑_{x ∈ S, y ∈ T} A x y|) / |V| ^ 2`. -/
noncomputable def cutNorm {V : Type*} [Fintype V] (A : V → V → ℝ) : ℝ :=
  ((Finset.univ : Finset (Finset V × Finset V)).sup' Finset.univ_nonempty
    fun ST ↦ |∑ x ∈ ST.1, ∑ y ∈ ST.2, A x y|) / (Fintype.card V : ℝ) ^ 2

/-- Definitional unfolding of `cutNorm`. -/
lemma cutNorm_def {V : Type*} [Fintype V] (A : V → V → ℝ) : cutNorm A =
    ((Finset.univ : Finset (Finset V × Finset V)).sup' Finset.univ_nonempty
      fun ST ↦ |∑ x ∈ ST.1, ∑ y ∈ ST.2, A x y|) / (Fintype.card V : ℝ) ^ 2 := by rfl

/-- Nonnegativity of the normalized cut norm `cutNorm A`. -/
theorem cutNorm_nonneg {V : Type*} [Fintype V] (A : V → V → ℝ) : 0 ≤ cutNorm A := by
  rw [cutNorm_def]
  refine div_nonneg ?_ (sq_nonneg _)
  have hle := Finset.le_sup' (f := fun ST : Finset V × Finset V ↦
    |∑ x ∈ ST.1, ∑ y ∈ ST.2, A x y|) (Finset.mem_univ ((∅, ∅) : Finset V × Finset V))
  exact (by simp : (0 : ℝ) ≤ |∑ x ∈ (∅ : Finset V), ∑ y ∈ (∅ : Finset V), A x y|).trans hle

/-- Subset-rectangle bound: for all `S T : Finset V`,
`|∑ x ∈ S, ∑ y ∈ T, A x y| ≤ cutNorm A * (Fintype.card V : ℝ) ^ 2`. -/
theorem abs_sum_le_cutNorm_mul_sq {V : Type*} [Fintype V] (A : V → V → ℝ) (S T : Finset V) :
    |∑ x ∈ S, ∑ y ∈ T, A x y| ≤ cutNorm A * (Fintype.card V : ℝ) ^ 2 := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    rw [Subsingleton.elim S ∅, Subsingleton.elim T ∅, hV]; simp
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
      have : 0 < Fintype.card V := Nat.pos_of_ne_zero hV; positivity
    rw [cutNorm_def, div_mul_cancel₀ _ hpos.ne']
    exact Finset.le_sup'
      (f := fun ST : Finset V × Finset V ↦ |∑ x ∈ ST.1, ∑ y ∈ ST.2, A x y|)
      (Finset.mem_univ (S, T))

/-- Upper-bound characterization of `cutNorm` on a nonempty finite set `V`. -/
theorem cutNorm_le_iff {V : Type*} [Fintype V] [Nonempty V] {A : V → V → ℝ} {ε : ℝ} :
    cutNorm A ≤ ε ↔
      ∀ S T : Finset V, |∑ x ∈ S, ∑ y ∈ T, A x y| ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
    have : 0 < Fintype.card V := Fintype.card_pos; positivity
  rw [cutNorm_def, div_le_iff₀ hpos, Finset.sup'_le_iff]
  exact ⟨fun h S T ↦ h (S, T) (Finset.mem_univ _), fun h ST _ ↦ h ST.1 ST.2⟩

/-- Sufficient condition for `cutNorm A ≤ ε` without nonemptiness when `0 ≤ ε`. -/
theorem cutNorm_le_of_forall_finset {V : Type*} [Fintype V] {A : V → V → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ S T : Finset V, |∑ x ∈ S, ∑ y ∈ T, A x y| ≤ ε * (Fintype.card V : ℝ) ^ 2) :
    cutNorm A ≤ ε := by
  by_cases hne : Nonempty V
  · exact cutNorm_le_iff.mpr h
  · rw [not_nonempty_iff] at hne; simpa [cutNorm_def, Fintype.card_eq_zero] using hε

/-- Strict lower-bound characterization of `cutNorm` on a nonempty finite set `V`. -/
theorem cutNorm_gt_iff {V : Type*} [Fintype V] [Nonempty V] {A : V → V → ℝ} {ε : ℝ} :
    ε < cutNorm A ↔
      ∃ S T : Finset V, ε * (Fintype.card V : ℝ) ^ 2 < |∑ x ∈ S, ∑ y ∈ T, A x y| := by
  rw [← not_le, cutNorm_le_iff]; push Not; rfl

private lemma exists_finset_sum_mul_le {V : Type*} [Fintype V] (w : V → ℝ) {f : V → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : ∃ S : Finset V, ∑ x : V, f x * w x ≤ |∑ x ∈ S, w x| := by
  classical
  let S : Finset V := Finset.univ.filter (0 ≤ w ·)
  have hle : ∑ x : V, f x * w x ≤ ∑ x : V, if x ∈ S then w x else 0 :=
    Finset.sum_le_sum fun x _ ↦ by
      split_ifs with hx
      · exact mul_le_of_le_one_left (Finset.mem_filter.mp hx).2 (hf x).2
      · exact mul_nonpos_of_nonneg_of_nonpos (hf x).1
          (le_of_not_ge fun hw ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))
  have hsumS : (∑ x : V, if x ∈ S then w x else 0) = ∑ x ∈ S, w x := by
    rw [← Finset.sum_filter]; congr 1; ext x; simp
  exact ⟨S, hle.trans (hsumS.le.trans (le_abs_self _))⟩

private lemma exists_finset_abs_sum_mul_le {V : Type*} [Fintype V] (w : V → ℝ) {f : V → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ S : Finset V, |∑ x : V, f x * w x| ≤ |∑ x ∈ S, w x| := by
  rcases le_or_gt 0 (∑ x : V, f x * w x) with hnonneg | hneg
  · obtain ⟨S, hS⟩ := exists_finset_sum_mul_le w hf
    exact ⟨S, (abs_of_nonneg hnonneg).trans_le hS⟩
  · obtain ⟨S, hS⟩ := exists_finset_sum_mul_le (fun x ↦ -w x) hf
    refine ⟨S, ?_⟩
    have hneg_eq : |∑ x : V, f x * w x| = ∑ x : V, f x * (-w x) := by
      rw [abs_of_neg hneg]; simp [mul_neg, Finset.sum_neg_distrib]
    rw [hneg_eq, ← abs_neg (∑ x ∈ S, w x), ← Finset.sum_neg_distrib]
    exact hS

/-- Weighted cut-norm estimate: for any matrix `A : V → V → ℝ` on a finite set `V` and functions
`f, g : V → ℝ` taking values in `[0, 1]`,
`|∑ x, ∑ y, A x y * f x * g y| ≤ cutNorm A * (Fintype.card V : ℝ) ^ 2`. -/
theorem abs_sum_mul_le_cutNorm_mul_sq {V : Type*} [Fintype V] (A : V → V → ℝ)
    {f g : V → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) :
    |∑ x : V, ∑ y : V, A x y * f x * g y| ≤ cutNorm A * (Fintype.card V : ℝ) ^ 2 := by
  have h1 : (∑ x : V, ∑ y : V, A x y * f x * g y) =
      ∑ x : V, f x * (∑ y : V, g y * A x y) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  obtain ⟨S, hS⟩ := exists_finset_abs_sum_mul_le (fun x ↦ ∑ y : V, g y * A x y) hf
  have h2 : (∑ x ∈ S, ∑ y : V, g y * A x y) = ∑ y : V, g y * (∑ x ∈ S, A x y) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ ↦
      (Finset.mul_sum S (fun x ↦ A x y) (g y)).symm)
  obtain ⟨T, hT⟩ := exists_finset_abs_sum_mul_le (fun y ↦ ∑ x ∈ S, A x y) hg
  rw [h1]
  exact hS.trans ((congrArg abs h2).le.trans
    (hT.trans ((congrArg abs Finset.sum_comm).le.trans (abs_sum_le_cutNorm_mul_sq A S T))))

end CutNorm

/-! ### 3. Nonedge Matrix, Homomorphism & Induced Counts, and Counting Lemma -/

section MixedCount

/-- Real `{0, 1}`-valued adjacency matrix of a simple graph `R` on `V`. -/
noncomputable def adjMatrix {V : Type*} (R : SimpleGraph V) (x y : V) : ℝ := by
  classical exact if R.Adj x y then 1 else 0

/-- Unfolding of `adjMatrix` under any `DecidableRel R.Adj` instance. -/
lemma adjMatrix_def {V : Type*} (R : SimpleGraph V) [DecidableRel R.Adj] (x y : V) :
    adjMatrix R x y = if R.Adj x y then 1 else 0 := by
  unfold adjMatrix; by_cases h : R.Adj x y <;> simp [h]

/-- Zero diagonal of `adjMatrix`. -/
@[simp, grind =]
theorem adjMatrix_self {V : Type*} (R : SimpleGraph V) (x : V) : adjMatrix R x x = 0 := by
  classical simp [adjMatrix_def]

/-- Symmetry of `adjMatrix`. -/
theorem adjMatrix_symm {V : Type*} (R : SimpleGraph V) (x y : V) :
    adjMatrix R x y = adjMatrix R y x := by classical simp [adjMatrix_def, R.adj_comm]

/-- Every entry of `adjMatrix R` lies in `[0, 1]`. -/
theorem adjMatrix_mem_Icc {V : Type*} (R : SimpleGraph V) (x y : V) :
    adjMatrix R x y ∈ Set.Icc (0 : ℝ) 1 := by classical rw [adjMatrix_def]; split_ifs <;> simp

/-- Characterization of `adjMatrix R x y = 1`. -/
theorem adjMatrix_eq_one_iff {V : Type*} {R : SimpleGraph V} {x y : V} :
    adjMatrix R x y = 1 ↔ R.Adj x y := by
  classical rw [adjMatrix_def]; split_ifs with h <;> simp [h]

/-- Characterization of `adjMatrix R x y = 0`. -/
theorem adjMatrix_eq_zero_iff {V : Type*} {R : SimpleGraph V} {x y : V} :
    adjMatrix R x y = 0 ↔ ¬ R.Adj x y := by
  classical rw [adjMatrix_def]; split_ifs with h <;> simp [h]

/-- Real `{0, 1}`-valued nonedge matrix `Z_Γ` of a simple graph `Γ` on `V`, equal to `1` on
distinct nonadjacent pairs and `0` on edges and on the diagonal. -/
noncomputable def nonedgeMatrix {V : Type*} (Γ : SimpleGraph V) (x y : V) : ℝ := by
  classical exact if x ≠ y ∧ ¬ Γ.Adj x y then 1 else 0

/-- Unfolding of `nonedgeMatrix` under any `DecidableEq V` and `DecidableRel Γ.Adj` instances. -/
lemma nonedgeMatrix_def {V : Type*} (Γ : SimpleGraph V) [DecidableEq V] [DecidableRel Γ.Adj]
    (x y : V) : nonedgeMatrix Γ x y = if x ≠ y ∧ ¬ Γ.Adj x y then 1 else 0 := by
  unfold nonedgeMatrix; by_cases h : x ≠ y ∧ ¬ Γ.Adj x y <;> simp [h]

/-- Agreement of `nonedgeMatrix Γ` with the adjacency matrix of the complement graph `Γᶜ`. -/
theorem nonedgeMatrix_eq_adjMatrix_compl {V : Type*} (Γ : SimpleGraph V) (x y : V) :
    nonedgeMatrix Γ x y = adjMatrix Γᶜ x y := by
  classical simp [nonedgeMatrix_def, adjMatrix_def, SimpleGraph.compl_adj]

/-- Zero diagonal of `nonedgeMatrix`. -/
@[simp, grind =]
theorem nonedgeMatrix_self {V : Type*} (Γ : SimpleGraph V) (x : V) : nonedgeMatrix Γ x x = 0 := by
  rw [nonedgeMatrix_eq_adjMatrix_compl, adjMatrix_self]

/-- Symmetry of `nonedgeMatrix`. -/
theorem nonedgeMatrix_symm {V : Type*} (Γ : SimpleGraph V) (x y : V) :
    nonedgeMatrix Γ x y = nonedgeMatrix Γ y x := by
  rw [nonedgeMatrix_eq_adjMatrix_compl, nonedgeMatrix_eq_adjMatrix_compl, adjMatrix_symm]

/-- Every entry of `nonedgeMatrix Γ` lies in `[0, 1]`. -/
theorem nonedgeMatrix_mem_Icc {V : Type*} (Γ : SimpleGraph V) (x y : V) :
    nonedgeMatrix Γ x y ∈ Set.Icc (0 : ℝ) 1 :=
  nonedgeMatrix_eq_adjMatrix_compl Γ x y ▸ adjMatrix_mem_Icc Γᶜ x y

/-- Characterization of `nonedgeMatrix Γ x y = 1`. -/
theorem nonedgeMatrix_eq_one_iff {V : Type*} {Γ : SimpleGraph V} {x y : V} :
    nonedgeMatrix Γ x y = 1 ↔ x ≠ y ∧ ¬ Γ.Adj x y := by
  rw [nonedgeMatrix_eq_adjMatrix_compl, adjMatrix_eq_one_iff, SimpleGraph.compl_adj]

/-- Lift of a symmetric matrix `M : V → V → ℝ` to unordered pairs `Sym2 V`. -/
def sym2Factor {V : Type*} (M : V → V → ℝ) (hM : ∀ u v, M u v = M v u) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨M, hM⟩ e

/-- Definitional unfolding of `sym2Factor`. -/
lemma sym2Factor_def {V : Type*} (M : V → V → ℝ) (hM : ∀ u v, M u v = M v u) (e : Sym2 V) :
    sym2Factor M hM e = Sym2.lift ⟨M, hM⟩ e := by rfl

/-- Evaluation of `sym2Factor` on `s(u, v)`. -/
@[simp, grind =]
theorem sym2Factor_mk {V : Type*} (M : V → V → ℝ) (hM : ∀ u v, M u v = M v u) (u v : V) :
    sym2Factor M hM s(u, v) = M u v := by rfl

/-- Real-valued homomorphism count `\mathrm{hom}(G, R)` from `G` into `R`, defined as the sum over
all vertex maps `x : W → V` of the product of `adjMatrix R` across `G.edgeFinset`. -/
noncomputable def homCount {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph W) (R : SimpleGraph V) : ℝ := by
  classical
  exact ∑ x : W → V, ∏ e ∈ G.edgeFinset, sym2Factor (adjMatrix R) (adjMatrix_symm R) (e.map x)

/-- Unfolding of `homCount` under any `DecidableEq W` and `Fintype G.edgeSet` instances. -/
lemma homCount_def {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V]
    (G : SimpleGraph W) [Fintype G.edgeSet] (R : SimpleGraph V) :
    homCount G R = ∑ x : W → V, ∏ e ∈ G.edgeFinset,
      sym2Factor (adjMatrix R) (adjMatrix_symm R) (e.map x) := by
  unfold homCount; congr 1
  · ext x; simp [@Finset.mem_univ]
  · funext x; congr 1; ext e; simp [@SimpleGraph.mem_edgeFinset]

/-- Nonnegativity of `homCount G R`. -/
theorem homCount_nonneg {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph W) (R : SimpleGraph V) : 0 ≤ homCount G R := by
  classical rw [homCount_def]
  refine Finset.sum_nonneg fun x _ ↦ Finset.prod_nonneg fun e _ ↦ ?_
  induction e using Sym2.inductionOn with | hf u v => exact (adjMatrix_mem_Icc R (x u) (x v)).1

/-- Exact identity between the polynomial sum `homCount G R` and `Nat.card (G →g R)`. -/
theorem homCount_eq_card_hom {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph W) (R : SimpleGraph V) : homCount G R = (Nat.card (G →g R) : ℝ) := by
  classical
  rw [homCount_def]
  let isHom : (W → V) → Prop := fun x ↦ ∀ u v : W, G.Adj u v → R.Adj (x u) (x v)
  have hterm : ∀ x : W → V,
      (∏ e ∈ G.edgeFinset, sym2Factor (adjMatrix R) (adjMatrix_symm R) (e.map x)) =
      if isHom x then 1 else 0 := fun x ↦ by
    split_ifs with hx
    · refine Finset.prod_eq_one fun e he ↦ ?_
      induction e using Sym2.inductionOn with
      | hf u v => exact adjMatrix_eq_one_iff.mpr (hx u v (by simpa using he))
    · simp only [isHom] at hx; push Not at hx; obtain ⟨u, v, huv, hnadj⟩ := hx
      have he : s(u, v) ∈ G.edgeFinset := by simpa using huv
      exact Finset.prod_eq_zero he (adjMatrix_eq_zero_iff.mpr hnadj)
  simp_rw [hterm, Finset.sum_boole]; norm_cast
  let equivHom : {x : W → V // x ∈ Finset.univ.filter isHom} ≃ (G →g R) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, fun {u v} h ↦ (Finset.mem_filter.mp hx).2 u v h⟩
      invFun := fun f ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v h ↦ f.map_adj h⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr equivHom, Nat.card_eq_fintype_card]

/-- Real-valued induced embedding count `I_G(R, Z_Γ)` of `G` into `Γ` with edges in `R`, summing
over `x : W → V` the product of `adjMatrix R` over edges of `G` times `nonedgeMatrix Γ` over edges
of `Gᶜ`. -/
noncomputable def inducedCount {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph W) (R Γ : SimpleGraph V) : ℝ := by
  classical
  exact ∑ x : W → V,
    (∏ e ∈ G.edgeFinset, sym2Factor (adjMatrix R) (adjMatrix_symm R) (e.map x)) *
    (∏ e ∈ Gᶜ.edgeFinset, sym2Factor (nonedgeMatrix Γ) (nonedgeMatrix_symm Γ) (e.map x))

/-- Unfolding of `inducedCount` under any `DecidableEq W`, `Fintype G.edgeSet`, and
`Fintype Gᶜ.edgeSet` instances. -/
lemma inducedCount_def {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V]
    (G : SimpleGraph W) [Fintype G.edgeSet] [Fintype Gᶜ.edgeSet] (R Γ : SimpleGraph V) :
    inducedCount G R Γ = ∑ x : W → V,
      (∏ e ∈ G.edgeFinset, sym2Factor (adjMatrix R) (adjMatrix_symm R) (e.map x)) *
      (∏ e ∈ Gᶜ.edgeFinset, sym2Factor (nonedgeMatrix Γ) (nonedgeMatrix_symm Γ) (e.map x)) := by
  unfold inducedCount; congr 1
  · ext x; simp [@Finset.mem_univ]
  · funext x; congr 2 <;> { ext e; simp [@SimpleGraph.mem_edgeFinset] }

/-- Nonnegativity of `inducedCount G R Γ`. -/
theorem inducedCount_nonneg {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph W) (R Γ : SimpleGraph V) : 0 ≤ inducedCount G R Γ := by
  classical rw [inducedCount_def]
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (Finset.prod_nonneg fun e _ ↦ ?_)
    (Finset.prod_nonneg fun e _ ↦ ?_)
  · induction e using Sym2.inductionOn with | hf u v => exact (adjMatrix_mem_Icc R (x u) (x v)).1
  · induction e using Sym2.inductionOn with
    | hf u v => exact (nonedgeMatrix_mem_Icc Γ (x u) (x v)).1

/-- Extraction of a monochromatic induced copy of `G` in color `c` from strict positivity of the
induced embedding count `inducedCount G (C.labelGraph c) Γ`. -/
theorem hasMonoInducedCopy_of_inducedCount_pos {W V κ : Type*} [Fintype W] [Fintype V]
    {G : SimpleGraph W} {Γ : SimpleGraph V} {C : Γ.EdgeLabeling κ} {c : κ}
    (hpos : 0 < inducedCount G (C.labelGraph c) Γ) : HasMonoInducedCopy Γ C c G := by
  classical
  rw [inducedCount_def] at hpos
  obtain ⟨x, -, hx⟩ : ∃ x ∈ (Finset.univ : Finset (W → V)),
      0 < (∏ e ∈ G.edgeFinset,
          sym2Factor (adjMatrix (C.labelGraph c)) (adjMatrix_symm _) (e.map x)) *
        (∏ e ∈ Gᶜ.edgeFinset, sym2Factor (nonedgeMatrix Γ) (nonedgeMatrix_symm Γ) (e.map x)) := by
    by_contra! hle; exact (lt_of_lt_of_le hpos (Finset.sum_nonpos hle)).false
  have hedge : ∀ ⦃u v : W⦄, G.Adj u v → (C.labelGraph c).Adj (x u) (x v) := fun u v huv ↦ by
    have h1 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hx.ne') s(u, v) (by simpa using huv)
    change adjMatrix (C.labelGraph c) (x u) (x v) ≠ 0 at h1
    exact by_contra fun hn ↦ h1 (adjMatrix_eq_zero_iff.mpr hn)
  have hnonedge : ∀ ⦃u v : W⦄, u ≠ v → ¬ G.Adj u v → x u ≠ x v ∧ ¬ Γ.Adj (x u) (x v) :=
    fun u v hne hnG ↦ by
      have hcAdj : Gᶜ.Adj u v := ⟨hne, hnG⟩
      have h2 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx.ne') s(u, v)
        (by simpa using hcAdj)
      change nonedgeMatrix Γ (x u) (x v) ≠ 0 at h2; rw [nonedgeMatrix_def] at h2
      split_ifs at h2 with hcond; exacts [hcond, (h2 rfl).elim]
  have hinj : Function.Injective x := fun u v hxy ↦ by
    by_contra hne; by_cases hG : G.Adj u v
    · exact ((C.labelGraph c).ne_of_adj (hedge hG)) hxy
    · exact (hnonedge hne hG).1 hxy
  exact hasMonoInducedCopy_iff_embedding.mpr ⟨⟨⟨x, hinj⟩, fun {u v} ↦
    ⟨fun hΓ ↦ by_contra fun hnG ↦ (hnonedge (ne_of_apply_ne x (Γ.ne_of_adj hΓ)) hnG).2 hΓ,
      fun hG ↦ C.labelGraph_le (hedge hG)⟩⟩, hedge⟩

private lemma disjoint_edgeFinset_compl {W : Type*}
    (G : SimpleGraph W) [Fintype G.edgeSet] [Fintype Gᶜ.edgeSet] :
    Disjoint G.edgeFinset Gᶜ.edgeFinset := by
  rw [Finset.disjoint_left]; intro e heG heGc
  induction e using Sym2.inductionOn with
  | hf u v => exact (by simpa using heGc : Gᶜ.Adj u v).2 (by simpa using heG)

/-- The number of nonedges `Nat.card Gᶜ.edgeSet` of a finite graph `G` on `W` equals
`(Fintype.card W).choose 2 - Nat.card G.edgeSet`. -/
theorem card_compl_edgeSet_eq_choose_sub {W : Type*} [Fintype W] (G : SimpleGraph W) :
    Nat.card Gᶜ.edgeSet = (Fintype.card W).choose 2 - Nat.card G.edgeSet := by
  classical
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph W).edgeFinset := by
    ext e; induction e using Sym2.inductionOn with | hf u v =>
    simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.compl_adj, SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.elim G.ne_of_adj And.left,
      fun hne ↦ if hG : G.Adj u v then Or.inl hG else Or.inr ⟨hne, hG⟩⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint (disjoint_edgeFinset_compl G),
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, SimpleGraph.edgeFinset_card,
    SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hcard
  omega

private lemma mul_mem_Icc_zero_one {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : a * b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

private lemma prod_mem_Icc_zero_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc (0 : ℝ) 1) : (∏ i ∈ s, f i) ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_mem_Icc_zero_one (hf a (Finset.mem_insert_self a s'))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def mkTuple {W V : Type*} [DecidableEq W] {a b : W} (va vb : V)
    (y : {r : W // r ≠ a ∧ r ≠ b} → V) (r : W) : V :=
  if hra : r = a then va else if hrb : r = b then vb else y ⟨r, hra, hrb⟩

private def equivSplitTuple {W V : Type*} [DecidableEq W] {a b : W} (hab : a ≠ b) :
    (({r : W // r ≠ a ∧ r ≠ b} → V) × V × V) ≃ (W → V) where
  toFun p := mkTuple p.2.1 p.2.2 p.1
  invFun x := (fun r ↦ x r.1, x a, x b)
  left_inv := fun ⟨y, va, vb⟩ ↦ by
    ext
    · rename_i r; simp [mkTuple, r.2.1, r.2.2]
    · simp [mkTuple]
    · simp [mkTuple, hab.symm]
  right_inv x := by
    funext r; simp only [mkTuple]; split_ifs with hra hrb <;> [subst hra; subst hrb; skip] <;> rfl

private lemma map_mkTuple_of_mem_left {W V : Type*} [DecidableEq W] {a b : W}
    {e : Sym2 W} (hne : e ≠ s(a, b)) (ha : a ∈ e) (va vb v₀ : V)
    (y : {r : W // r ≠ a ∧ r ≠ b} → V) :
    e.map (mkTuple va vb y) = e.map (mkTuple va v₀ y) := by
  induction e using Sym2.inductionOn with | hf u w =>
  rcases Sym2.mem_iff.mp ha with rfl | rfl
  · have hwb : w ≠ b := fun h ↦ hne (h ▸ rfl); simp [mkTuple, hwb]
  · have hub : u ≠ b := fun h ↦ hne (by rw [h, Sym2.eq_swap]); simp [mkTuple, hub]

private lemma map_mkTuple_of_notMem_left {W V : Type*} [DecidableEq W] {a b : W}
    {e : Sym2 W} (ha : a ∉ e) (va vb v₀ : V) (y : {r : W // r ≠ a ∧ r ≠ b} → V) :
    e.map (mkTuple va vb y) = e.map (mkTuple v₀ vb y) := by
  induction e using Sym2.inductionOn with | hf u w =>
  have hua : u ≠ a := fun h ↦ ha (h ▸ Sym2.mem_mk_left u w)
  have hwa : w ≠ a := fun h ↦ ha (h ▸ Sym2.mem_mk_right u w)
  simp [mkTuple, hua, hwa]

private lemma single_nonedge_replacement_le {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V]
    (G : SimpleGraph W) [Fintype G.edgeSet] (R Γ : SimpleGraph V) {σ ε : ℝ}
    (hcut : cutNorm (fun x y ↦ nonedgeMatrix Γ x y - σ) ≤ ε)
    {a b : W} (hab : a ≠ b) (habG : s(a, b) ∉ G.edgeFinset)
    {S' : Finset (Sym2 W)} (habS' : s(a, b) ∉ S') :
    |∑ x : W → V, (nonedgeMatrix Γ (x a) (x b) - σ) *
      ((∏ e ∈ G.edgeFinset, sym2Factor (adjMatrix R) (adjMatrix_symm R) (e.map x)) *
      (∏ e ∈ S', sym2Factor (nonedgeMatrix Γ) (nonedgeMatrix_symm Γ) (e.map x)))| ≤
      ε * (Fintype.card V : ℝ) ^ Fintype.card W := by
  have hε0 : 0 ≤ ε := (cutNorm_nonneg _).trans hcut
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    let W_rest := {r : W // r ≠ a ∧ r ≠ b}
    let rF := sym2Factor (adjMatrix R) (adjMatrix_symm R)
    let zF := sym2Factor (nonedgeMatrix Γ) (nonedgeMatrix_symm Γ)
    let term : (W → V) → ℝ := fun x ↦ (nonedgeMatrix Γ (x a) (x b) - σ) *
      ((∏ e ∈ G.edgeFinset, rF (e.map x)) * (∏ e ∈ S', zF (e.map x)))
    have hsum_equiv : (∑ x : W → V, term x) =
        ∑ y : W_rest → V, ∑ va : V, ∑ vb : V, term (mkTuple va vb y) := by
      rw [(Fintype.sum_equiv (equivSplitTuple (V := V) hab)
        (fun p ↦ term (mkTuple p.2.1 p.2.2 p.1)) term (fun _ ↦ rfl)).symm]
      simp_rw [Fintype.sum_prod_type]; rfl
    change |∑ x : W → V, term x| ≤ ε * (Fintype.card V : ℝ) ^ Fintype.card W
    rw [hsum_equiv]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hy_bound : ∀ y : W_rest → V,
        |∑ va : V, ∑ vb : V, term (mkTuple va vb y)| ≤ ε * (Fintype.card V : ℝ) ^ 2 := fun y ↦ by
      let f : V → ℝ := fun va ↦
        (∏ e ∈ G.edgeFinset.filter (a ∈ ·), rF (e.map (mkTuple va v₀ y))) *
        (∏ e ∈ S'.filter (a ∈ ·), zF (e.map (mkTuple va v₀ y)))
      let g : V → ℝ := fun vb ↦
        (∏ e ∈ G.edgeFinset.filter (a ∉ ·), rF (e.map (mkTuple v₀ vb y))) *
        (∏ e ∈ S'.filter (a ∉ ·), zF (e.map (mkTuple v₀ vb y)))
      have hsep : ∀ va vb : V,
          term (mkTuple va vb y) = (nonedgeMatrix Γ va vb - σ) * f va * g vb := fun va vb ↦ by
        dsimp only [term, f, g]
        have hma : mkTuple va vb y a = va := by simp [mkTuple]
        have hmb : mkTuple va vb y b = vb := by simp [mkTuple, hab.symm]
        rw [hma, hmb, ← Finset.prod_filter_mul_prod_filter_not G.edgeFinset (a ∈ ·),
          ← Finset.prod_filter_mul_prod_filter_not S' (a ∈ ·),
          Finset.prod_congr rfl fun e he ↦ congrArg rF (map_mkTuple_of_mem_left
            (fun h ↦ habG (h ▸ (Finset.mem_filter.mp he).1))
            (Finset.mem_filter.mp he).2 va vb v₀ y),
          Finset.prod_congr rfl fun e he ↦ congrArg rF
            (map_mkTuple_of_notMem_left (Finset.mem_filter.mp he).2 va vb v₀ y),
          Finset.prod_congr rfl fun e he ↦ congrArg zF (map_mkTuple_of_mem_left
            (fun h ↦ habS' (h ▸ (Finset.mem_filter.mp he).1))
            (Finset.mem_filter.mp he).2 va vb v₀ y),
          Finset.prod_congr rfl fun e he ↦ congrArg zF
            (map_mkTuple_of_notMem_left (Finset.mem_filter.mp he).2 va vb v₀ y)]
        ring
      simp_rw [hsep]
      have hr_mem : ∀ q : Sym2 V, rF q ∈ Set.Icc (0 : ℝ) 1 := fun q ↦ by
        induction q using Sym2.inductionOn with | hf u w => exact adjMatrix_mem_Icc R u w
      have hz_mem : ∀ q : Sym2 V, zF q ∈ Set.Icc (0 : ℝ) 1 := fun q ↦ by
        induction q using Sym2.inductionOn with | hf u w => exact nonedgeMatrix_mem_Icc Γ u w
      have hf : ∀ va, f va ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦
        mul_mem_Icc_zero_one (prod_mem_Icc_zero_one _ _ fun _ _ ↦ hr_mem _)
          (prod_mem_Icc_zero_one _ _ fun _ _ ↦ hz_mem _)
      have hg : ∀ vb, g vb ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦
        mul_mem_Icc_zero_one (prod_mem_Icc_zero_one _ _ fun _ _ ↦ hr_mem _)
          (prod_mem_Icc_zero_one _ _ fun _ _ ↦ hz_mem _)
      exact (abs_sum_mul_le_cutNorm_mul_sq _ hf hg).trans
        (mul_le_mul_of_nonneg_right hcut (sq_nonneg _))
    have hcard_fun : (Fintype.card (W_rest → V) : ℝ) * (Fintype.card V : ℝ) ^ 2 =
        (Fintype.card V : ℝ) ^ Fintype.card W := by
      have hc : Fintype.card (W_rest → V) * Fintype.card V ^ 2 =
          Fintype.card V ^ Fintype.card W := by
        have h1 := Fintype.card_congr (equivSplitTuple (V := V) hab)
        rw [Fintype.card_prod, Fintype.card_prod] at h1
        rw [sq, ← Fintype.card_fun, ← h1]
      exact_mod_cast hc
    calc ∑ y : W_rest → V, |∑ va : V, ∑ vb : V, term (mkTuple va vb y)|
        ≤ ∑ _y : W_rest → V, ε * (Fintype.card V : ℝ) ^ 2 :=
          Finset.sum_le_sum fun y _ ↦ hy_bound y
      _ = ε * ((Fintype.card (W_rest → V) : ℝ) * (Fintype.card V : ℝ) ^ 2) := by simp; ring
      _ = ε * (Fintype.card V : ℝ) ^ Fintype.card W := by rw [hcard_fun]
  · rw [not_nonempty_iff] at hV
    have : Nonempty W := ⟨a⟩
    have : IsEmpty (W → V) := ⟨fun x ↦ isEmptyElim (x a)⟩
    simp [Fintype.card_eq_zero, zero_pow Fintype.card_ne_zero]

/-- **Deterministic nonedge-replacement counting lemma.** For finite graphs `Γ, R` on `V` and `G`
on `W`, if `0 ≤ σ ≤ 1` and `cutNorm (fun x y ↦ nonedgeMatrix Γ x y - σ) ≤ ε`, then
`|inducedCount G R Γ - σ ^ (Nat.card Gᶜ.edgeSet) * homCount G R| ≤
  (Nat.card Gᶜ.edgeSet : ℝ) * ε * (Fintype.card V : ℝ) ^ Fintype.card W`. -/
theorem abs_inducedCount_sub_pow_mul_homCount_le {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph W) (R Γ : SimpleGraph V) {σ ε : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hcut : cutNorm (fun x y ↦ nonedgeMatrix Γ x y - σ) ≤ ε) :
    |inducedCount G R Γ - σ ^ (Nat.card Gᶜ.edgeSet) * homCount G R| ≤
      (Nat.card Gᶜ.edgeSet : ℝ) * ε * (Fintype.card V : ℝ) ^ Fintype.card W := by
  classical
  rw [inducedCount_def, homCount_def]
  let rF := sym2Factor (adjMatrix R) (adjMatrix_symm R)
  let zF := sym2Factor (nonedgeMatrix Γ) (nonedgeMatrix_symm Γ)
  suffices hgen : ∀ S : Finset (Sym2 W),
      (∀ e ∈ S, ¬ e.IsDiag) → Disjoint S G.edgeFinset →
      |∑ x : W → V, (∏ e ∈ G.edgeFinset, rF (e.map x)) * (∏ e ∈ S, zF (e.map x)) -
        σ ^ S.card * ∑ x : W → V, ∏ e ∈ G.edgeFinset, rF (e.map x)| ≤
      (S.card : ℝ) * ε * (Fintype.card V : ℝ) ^ Fintype.card W by
    have hcard : Gᶜ.edgeFinset.card = Nat.card Gᶜ.edgeSet := by
      rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
    have hnd : ∀ e ∈ Gᶜ.edgeFinset, ¬ e.IsDiag := fun e he ↦
      Gᶜ.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
    simpa [rF, zF, hcard] using hgen Gᶜ.edgeFinset hnd (disjoint_edgeFinset_compl G).symm
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert e₀ S' he₀ ih =>
    intro hnd hdisj
    have he₀_nd : ¬ e₀.IsDiag := hnd e₀ (Finset.mem_insert_self _ _)
    have hnd' : ∀ e ∈ S', ¬ e.IsDiag := fun e he ↦ hnd e (Finset.mem_insert_of_mem he)
    have he₀_G : e₀ ∉ G.edgeFinset := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)
    have hdisj' : Disjoint S' G.edgeFinset := hdisj.mono_left (Finset.subset_insert e₀ S')
    induction e₀ using Sym2.inductionOn with | hf a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp he₀_nd
    let rProd (x : W → V) : ℝ := ∏ e ∈ G.edgeFinset, rF (e.map x)
    let zProd (x : W → V) : ℝ := ∏ e ∈ S', zF (e.map x)
    have hU0 : (∑ x : W → V, rProd x * ∏ e ∈ insert s(a, b) S', zF (e.map x)) =
        ∑ x : W → V, rProd x * (nonedgeMatrix Γ (x a) (x b) * zProd x) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [Finset.prod_insert he₀]; rfl
    rw [Finset.card_insert_of_notMem he₀, pow_succ', Nat.cast_add, Nat.cast_one]
    change |∑ x : W → V, rProd x * (∏ e ∈ insert s(a, b) S', zF (e.map x)) -
        σ * σ ^ S'.card * ∑ x : W → V, rProd x| ≤
      ((S'.card : ℝ) + 1) * ε * (Fintype.card V : ℝ) ^ Fintype.card W
    rw [hU0]
    let diff1 := ∑ x : W → V, (nonedgeMatrix Γ (x a) (x b) - σ) * (rProd x * zProd x)
    let diff2 := σ * (∑ x : W → V, rProd x * zProd x - σ ^ S'.card * ∑ x : W → V, rProd x)
    have hsplit : (∑ x : W → V, rProd x * (nonedgeMatrix Γ (x a) (x b) * zProd x) -
        σ * σ ^ S'.card * ∑ x : W → V, rProd x) = diff1 + diff2 := by
      dsimp only [diff1, diff2]
      have hterm : ∀ x : W → V, (nonedgeMatrix Γ (x a) (x b) - σ) * (rProd x * zProd x) =
          rProd x * (nonedgeMatrix Γ (x a) (x b) * zProd x) - σ * (rProd x * zProd x) :=
        fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    have hstep1 : |diff1| ≤ ε * (Fintype.card V : ℝ) ^ Fintype.card W :=
      single_nonedge_replacement_le G R Γ hcut hab he₀_G he₀
    have hstep2 : |diff2| ≤ (S'.card : ℝ) * ε * (Fintype.card V : ℝ) ^ Fintype.card W := by
      dsimp only [diff2]; rw [abs_mul, abs_of_nonneg hσ0]
      exact (mul_le_mul hσ1 (ih hnd' hdisj') (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add hstep1 hstep2).trans_eq (by ring))

/-- Counting lemma in binomial-minus-edges form: with
`m = (Fintype.card W).choose 2 - Nat.card G.edgeSet`, if `0 ≤ σ ≤ 1` and
`cutNorm (fun x y ↦ nonedgeMatrix Γ x y - σ) ≤ ε`, then
`|inducedCount G R Γ - σ ^ m * homCount G R| ≤
  (m : ℝ) * ε * (Fintype.card V : ℝ) ^ Fintype.card W`. -/
theorem abs_inducedCount_sub_pow_choose_sub_mul_homCount_le {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph W) (R Γ : SimpleGraph V) {σ ε : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hcut : cutNorm (fun x y ↦ nonedgeMatrix Γ x y - σ) ≤ ε) :
    let m := (Fintype.card W).choose 2 - Nat.card G.edgeSet
    |inducedCount G R Γ - σ ^ m * homCount G R| ≤
      (m : ℝ) * ε * (Fintype.card V : ℝ) ^ Fintype.card W := by
  dsimp only; rw [← card_compl_edgeSet_eq_choose_sub G]
  exact abs_inducedCount_sub_pow_mul_homCount_le G R Γ hσ0 hσ1 hcut

end MixedCount

/-! ### 4. Local Edge Density and Homomorphism Count Lower Bounds -/

section LocalDensity

/-- The number of edges `e_R(U) = |E(R[U])|` of the induced subgraph `R.induce U`. -/
noncomputable def inducedEdgeCount {V : Type*} (R : SimpleGraph V) (U : Set V) : ℕ :=
  Nat.card (R.induce U).edgeSet

/-- Definitional unfolding of `inducedEdgeCount`. -/
lemma inducedEdgeCount_def {V : Type*} (R : SimpleGraph V) (U : Set V) :
    inducedEdgeCount R U = Nat.card (R.induce U).edgeSet := by rfl

/-- Agreement between the degree of `v ∈ U` in `R.induce U` and `(U ∩ R.neighborSet v).ncard`. -/
theorem card_neighborSet_induce_eq_ncard_inter {V : Type*} (R : SimpleGraph V) (U : Set V)
    {v : V} (hv : v ∈ U) :
    Nat.card ((R.induce U).neighborSet ⟨v, hv⟩) = (U ∩ R.neighborSet v).ncard := by
  rw [Set.ncard_def]
  exact Nat.card_congr
    { toFun := fun ⟨⟨w, hwU⟩, hadj⟩ ↦ ⟨w, hwU, hadj⟩
      invFun := fun ⟨w, hwU, hadj⟩ ↦ ⟨⟨w, hwU⟩, hadj⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma sum_indicator_eq_sum_toFinset {V : Type*} [Fintype V] (U : Set V)
    [Fintype U] (g : V → ℕ) : (∑ v : V, U.indicator g v) = ∑ v ∈ U.toFinset, g v := by
  classical
  calc ∑ v : V, U.indicator g v
      = ∑ v ∈ Finset.univ, if v ∈ U.toFinset then g v else 0 :=
          Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ∈ U <;> simp [Set.indicator, hv]
    _ = ∑ v ∈ U.toFinset, g v := by rw [← Finset.sum_filter]; congr 1; ext v; simp

/-- Handshaking identity on an induced subgraph `R.induce U` over a finite vertex set `V`. -/
theorem two_mul_inducedEdgeCount_eq_sum {V : Type*} [Fintype V] (R : SimpleGraph V) (U : Set V) :
    2 * inducedEdgeCount R U =
      ∑ v : V, U.indicator (fun w ↦ (U ∩ R.neighborSet w).ncard) v := by
  classical
  have hhand := (R.induce U).sum_degrees_eq_twice_card_edges
  have hedge : (R.induce U).edgeFinset.card = inducedEdgeCount R U := by
    rw [inducedEdgeCount_def, SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  have hdeg : ∀ u : U, (R.induce U).degree u = (U ∩ R.neighborSet u.1).ncard := fun u ↦ by
    rw [← (R.induce U).card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      card_neighborSet_induce_eq_ncard_inter]
  rw [← hedge, ← hhand, sum_indicator_eq_sum_toFinset]; simp_rw [hdeg]
  exact Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ Set.mem_toFinset.mpr u.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, Set.mem_toFinset.mp hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Strict large-degree vertex lower bound in a nonempty dense induced subgraph `R.induce W`: if
`0 ≤ ρ` and `ρ * (W.ncard : ℝ) ^ 2 ≤ inducedEdgeCount R W`, then strictly more than `ρ * W.ncard`
vertices of `W` have induced degree at least `ρ * W.ncard`. -/
theorem ncard_large_induce_degree_gt_of_nonempty {V : Type*} [Finite V] (R : SimpleGraph V)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) {W : Set V} (hW : W.Nonempty)
    (he : ρ * (W.ncard : ℝ) ^ 2 ≤ (inducedEdgeCount R W : ℝ)) :
    ρ * (W.ncard : ℝ) <
      ({v : V | v ∈ W ∧ ρ * (W.ncard : ℝ) ≤ ((W ∩ R.neighborSet v).ncard : ℝ)}.ncard : ℝ) := by
  classical
  cases nonempty_fintype V
  let W₀ : Finset V := W.toFinset
  let D₀ : Finset V := W₀.filter fun v ↦ ρ * (W.ncard : ℝ) ≤ ((W ∩ R.neighborSet v).ncard : ℝ)
  have hW_card : W.ncard = W₀.card := Set.ncard_eq_toFinset_card' W
  have hD_card : {v : V | v ∈ W ∧
      ρ * (W.ncard : ℝ) ≤ ((W ∩ R.neighborSet v).ncard : ℝ)}.ncard = D₀.card := by
    have hD_coe : (D₀ : Set V) =
        {v : V | v ∈ W ∧ ρ * (W.ncard : ℝ) ≤ ((W ∩ R.neighborSet v).ncard : ℝ)} := by
      ext v; simp [D₀, W₀]
    rw [← hD_coe, Set.ncard_coe_finset]
  have hWpos : 0 < W.ncard := hW_card ▸ Finset.card_pos.mpr (Set.toFinset_nonempty.mpr hW)
  have hWposR : (0 : ℝ) < (W.ncard : ℝ) := Nat.cast_pos.mpr hWpos
  have hhand : 2 * (inducedEdgeCount R W : ℝ) =
      ∑ v ∈ W₀, ((W ∩ R.neighborSet v).ncard : ℝ) := by
    have hnat := two_mul_inducedEdgeCount_eq_sum R W
    rw [sum_indicator_eq_sum_toFinset] at hnat; exact_mod_cast hnat
  have hsum_lt : (∑ v ∈ W₀, ((W ∩ R.neighborSet v).ncard : ℝ)) <
      ∑ v ∈ W₀, (ρ * (W.ncard : ℝ) + if v ∈ D₀ then (W.ncard : ℝ) else 0) :=
    Finset.sum_lt_sum_of_nonempty (Set.toFinset_nonempty.mpr hW) fun v hv ↦ by
      have hvW : v ∈ W := Set.mem_toFinset.mp hv
      split_ifs with hvD
      · have hsub : W ∩ R.neighborSet v ⊆ W \ {v} := fun u ⟨huW, hadj⟩ ↦
          ⟨huW, fun huv ↦ R.loopless.irrefl v (huv ▸ hadj)⟩
        have hlt : (W ∩ R.neighborSet v).ncard < W.ncard := by
          have hle := Set.ncard_le_ncard hsub
          rw [Set.ncard_sdiff_singleton_of_mem hvW] at hle; omega
        have hltR : ((W ∩ R.neighborSet v).ncard : ℝ) < (W.ncard : ℝ) := by exact_mod_cast hlt
        have hnonneg : 0 ≤ ρ * (W.ncard : ℝ) := by positivity
        linarith
      · simpa [D₀, hv] using hvD
  have hfilter_eq : W₀.filter (· ∈ D₀) = D₀ := by
    ext v; simp only [Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨(Finset.mem_filter.mp h).1, h⟩⟩
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter, hfilter_eq,
    Finset.sum_const, nsmul_eq_mul, ← hW_card] at hsum_lt
  rw [hD_card]
  have hmul : (ρ * (W.ncard : ℝ)) * (W.ncard : ℝ) < (D₀.card : ℝ) * (W.ncard : ℝ) := by nlinarith
  exact lt_of_mul_lt_mul_right hmul hWposR.le

/-- Large-degree vertex lower bound in a dense induced subgraph `R.induce W`: if `0 ≤ ρ` and
`ρ * (W.ncard : ℝ) ^ 2 ≤ inducedEdgeCount R W`, then at least `ρ * W.ncard` vertices of `W` have
induced degree at least `ρ * W.ncard` in `R.induce W`. -/
theorem ncard_large_induce_degree_ge {V : Type*} [Finite V] (R : SimpleGraph V)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) {W : Set V}
    (he : ρ * (W.ncard : ℝ) ^ 2 ≤ (inducedEdgeCount R W : ℝ)) :
    ρ * (W.ncard : ℝ) ≤
      ({v : V | v ∈ W ∧ ρ * (W.ncard : ℝ) ≤ ((W ∩ R.neighborSet v).ncard : ℝ)}.ncard : ℝ) := by
  by_cases hW : W.Nonempty
  · exact (ncard_large_induce_degree_gt_of_nonempty R hρ0 hW he).le
  · rw [Set.not_nonempty_iff_eq_empty] at hW; subst hW; simp

/-- Invariance of `homCount G R` under graph isomorphism of the source graph `G`. -/
theorem homCount_congr_left {W W' V : Type*} [Fintype W] [Fintype W'] [Fintype V]
    {G : SimpleGraph W} {G' : SimpleGraph W'} (e : G ≃g G') (R : SimpleGraph V) :
    homCount G R = homCount G' R := by
  rw [homCount_eq_card_hom, homCount_eq_card_hom]; congr 1
  exact Nat.card_congr
    { toFun := fun f ↦ f.comp e.symm.toHom, invFun := fun g ↦ g.comp e.toHom
      left_inv := fun f ↦ by ext w; simp
      right_inv := fun g ↦ by ext w'; simp }

/-- Antitonicity of `homCount` in the source graph: if `G₁ ≤ G₂`, then
`homCount G₂ R ≤ homCount G₁ R`. -/
theorem homCount_anti_left {W V : Type*} [Fintype W] [Fintype V] {G₁ G₂ : SimpleGraph W}
    (h : G₁ ≤ G₂) (R : SimpleGraph V) : homCount G₂ R ≤ homCount G₁ R := by
  rw [homCount_eq_card_hom, homCount_eq_card_hom]
  exact_mod_cast Nat.card_le_card_of_injective
    (fun f : G₂ →g R ↦ f.comp (SimpleGraph.Hom.ofLE h))
    (fun f₁ f₂ hf ↦ by ext w; exact DFunLike.congr_fun hf w)

/-- Every graph `G` on `k = Fintype.card W` vertices admits at least as many homomorphisms into `R`
as the `k`-vertex complete graph `⊤ : SimpleGraph (Fin (Fintype.card W))`. -/
theorem homCount_top_le_homCount {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph W) (R : SimpleGraph V) :
    homCount (⊤ : SimpleGraph (Fin (Fintype.card W))) R ≤ homCount G R := by
  rw [homCount_congr_left (SimpleGraph.Iso.completeGraph (Fintype.equivFin W).symm) R]
  exact homCount_anti_left le_top R

/-- Clique homomorphism lower bound under local edge density: if `0 < ρ ≤ 1 / 2` and every subset
`U ⊆ V` of size at least `ρ ^ (k - 1) * |V|` spans at least `ρ * |U| ^ 2` edges in `R`, then
`ρ ^ (k * (k + 1) / 2) * |V| ^ k ≤ homCount (⊤ : SimpleGraph (Fin k)) R`. -/
theorem pow_choose_mul_le_homCount_top {V : Type*} [Fintype V] (R : SimpleGraph V)
    {k : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hdens : ∀ U : Set V, ρ ^ (k - 1) * (Fintype.card V : ℝ) ≤ (U.ncard : ℝ) →
      ρ * (U.ncard : ℝ) ^ 2 ≤ (inducedEdgeCount R U : ℝ)) :
    ρ ^ (k * (k + 1) / 2) * (Fintype.card V : ℝ) ^ k ≤
      homCount (⊤ : SimpleGraph (Fin k)) R := by
  classical
  let commonNbr {j : ℕ} (x : Fin j → V) : Set V := {v : V | ∀ i : Fin j, R.Adj (x i) v}
  let goodTuple (j : ℕ) : Finset (Fin j → V) := Finset.univ.filter fun x ↦
    (∀ a b : Fin j, a ≠ b → R.Adj (x a) (x b)) ∧
      ρ ^ j * (Fintype.card V : ℝ) ≤ ((commonNbr x).ncard : ℝ)
  have hgood : ∀ j : ℕ, j ≤ k →
      ρ ^ (j * (j + 1) / 2) * (Fintype.card V : ℝ) ^ j ≤ ((goodTuple j).card : ℝ) := by
    intro j; induction j with
    | zero =>
      intro _
      have hmem : (Fin.elim0 : Fin 0 → V) ∈ goodTuple 0 := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun a ↦ Fin.elim0 a, ?_⟩
        have huniv : commonNbr (Fin.elim0 : Fin 0 → V) = Set.univ := by ext v; simp [commonNbr]
        rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]; simp
      simpa using (by exact_mod_cast Finset.card_pos.mpr ⟨Fin.elim0, hmem⟩ :
        (1 : ℝ) ≤ ((goodTuple 0).card : ℝ))
    | succ j ih =>
      intro hjk
      let extSet (x : Fin j → V) : Finset V :=
        {v : V | v ∈ commonNbr x ∧
          ρ * ((commonNbr x).ncard : ℝ) ≤ ((commonNbr x ∩ R.neighborSet v).ncard : ℝ)}.toFinset
      have hext_card : ∀ x ∈ goodTuple j,
          ρ ^ (j + 1) * (Fintype.card V : ℝ) ≤ ((extSet x).card : ℝ) := fun x hx ↦ by
        have hxj := (Finset.mem_filter.mp hx).2.2
        have hk_le : ρ ^ (k - 1) * (Fintype.card V : ℝ) ≤ ((commonNbr x).ncard : ℝ) :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0.le (by linarith) (by omega))
            (Nat.cast_nonneg _)).trans hxj
        have hclaim := ncard_large_induce_degree_ge R hρ0.le (hdens (commonNbr x) hk_le)
        have hncard_eq : (extSet x).card = {v : V | v ∈ commonNbr x ∧
            ρ * ((commonNbr x).ncard : ℝ) ≤ ((commonNbr x ∩ R.neighborSet v).ncard : ℝ)}.ncard :=
          (Set.ncard_eq_toFinset_card' _).symm
        rw [pow_succ', mul_assoc]
        exact (mul_le_mul_of_nonneg_left hxj hρ0.le).trans
          (hclaim.trans_eq (by exact_mod_cast hncard_eq.symm))
      let stepMap : (x : Fin j → V) × V → (Fin (j + 1) → V) := fun p ↦ Fin.cons p.2 p.1
      have hinj : Set.InjOn stepMap ↑((goodTuple j).sigma extSet) := by
        rintro ⟨x₁, v₁⟩ _ ⟨x₂, v₂⟩ _ h
        have hv : v₁ = v₂ := by simpa [stepMap] using congrFun h 0
        have hx : x₁ = x₂ := by simpa [stepMap] using congrArg Fin.tail h
        subst hv hx; rfl
      have hmaps : ((goodTuple j).sigma extSet).image stepMap ⊆ goodTuple (j + 1) := by
        intro y hy; obtain ⟨⟨x, v⟩, hp, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hx, hv⟩ := Finset.mem_sigma.mp hp
        have hx_clq := (Finset.mem_filter.mp hx).2.1
        have hx_nbr := (Finset.mem_filter.mp hx).2.2
        rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · refine Fin.cases (Fin.cases (fun h00 ↦ (h00 rfl).elim) fun b' _ ↦ (hv.1 b').symm)
            fun a' ↦ Fin.cases (fun _ ↦ hv.1 a') fun b' hne ↦
              hx_clq a' b' fun hab ↦ hne (congrArg Fin.succ hab)
        · have hcn : commonNbr (Fin.cons v x) = commonNbr x ∩ R.neighborSet v := by
            ext u; simp only [commonNbr, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
              Fin.cons_succ, Set.mem_inter_iff, SimpleGraph.mem_neighborSet, and_comm]
          rw [hcn, pow_succ', mul_assoc]
          exact (mul_le_mul_of_nonneg_left hx_nbr hρ0.le).trans hv.2
      have hcard_sigma : ∑ x ∈ goodTuple j, (extSet x).card ≤ (goodTuple (j + 1)).card := by
        rw [← Finset.card_sigma, ← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hmaps
      have hexp : j * (j + 1) / 2 + (j + 1) = (j + 1) * (j + 2) / 2 := by
        obtain ⟨m, hm⟩ := Nat.even_mul_succ_self j
        have h1 : j * (j + 1) / 2 = m := by omega
        have h2 : (j + 1) * (j + 2) / 2 = m + (j + 1) :=
          Nat.div_eq_of_eq_mul_left (by decide : 0 < 2) (by nlinarith)
        omega
      have hprod_ring :
          ρ ^ ((j + 1) * (j + 1 + 1) / 2) * (Fintype.card V : ℝ) ^ (j + 1) =
          (ρ ^ (j * (j + 1) / 2) * (Fintype.card V : ℝ) ^ j) * (ρ ^ (j + 1) * Fintype.card V) := by
        rw [← hexp, pow_add, pow_succ (Fintype.card V : ℝ)]; ring
      rw [hprod_ring]
      refine (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans ?_
      refine (by simp : ((goodTuple j).card : ℝ) * (ρ ^ (j + 1) * Fintype.card V) =
        ∑ _x ∈ goodTuple j, (ρ ^ (j + 1) * (Fintype.card V : ℝ))).le.trans ?_
      exact (Finset.sum_le_sum hext_card).trans (by exact_mod_cast hcard_sigma)
  have hsub_hom : ((goodTuple k).card : ℝ) ≤ homCount (⊤ : SimpleGraph (Fin k)) R := by
    rw [homCount_eq_card_hom, Nat.card_eq_fintype_card]
    let toHomMap : {x : Fin k → V // x ∈ goodTuple k} → ((⊤ : SimpleGraph (Fin k)) →g R) :=
      fun ⟨x, hx⟩ ↦ ⟨x, fun {a b} hab ↦ (Finset.mem_filter.mp hx).2.1 a b hab⟩
    have hle := Fintype.card_le_of_injective toHomMap fun ⟨x₁, _⟩ ⟨x₂, _⟩ h ↦
      Subtype.ext (funext fun i ↦ DFunLike.congr_fun h i)
    rw [Fintype.card_coe] at hle; exact_mod_cast hle
  exact (hgood k le_rfl).trans hsub_hom

/-- Exponent comparison inequality for `2 ≤ k` and `0 < ρ ≤ 1 / 2`:
`ρ ^ (k ^ 2) * N ^ k ≤ ρ ^ (k * (k + 1) / 2) * N ^ k`. -/
theorem pow_sq_mul_le_pow_choose_mul {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    ρ ^ (k ^ 2) * (Fintype.card V : ℝ) ^ k ≤
      ρ ^ (k * (k + 1) / 2) * (Fintype.card V : ℝ) ^ k := by
  have hexp : k * (k + 1) / 2 ≤ k ^ 2 := by
    have : k * (k + 1) ≤ 2 * k ^ 2 := by nlinarith
    omega
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0.le (by linarith) hexp) (by positivity)

/-- **Local-density homomorphism lower bound.** For any finite graph `R` on `V` and any `k`-vertex
graph `G` on `W` with `2 ≤ k = Fintype.card W`, if `0 < ρ ≤ 1 / 2` and every subset `U ⊆ V` of
size at least `ρ ^ (k - 1) * |V|` spans at least `ρ * |U| ^ 2` edges in `R`, then
`ρ ^ (k ^ 2) * |V| ^ k ≤ homCount G R`. -/
theorem homCount_ge_of_local_density {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph W) (R : SimpleGraph V) (hk : 2 ≤ Fintype.card W)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hdens : ∀ U : Set V,
      ρ ^ (Fintype.card W - 1) * (Fintype.card V : ℝ) ≤ (U.ncard : ℝ) →
        ρ * (U.ncard : ℝ) ^ 2 ≤ (inducedEdgeCount R U : ℝ)) :
    ρ ^ (Fintype.card W ^ 2) * (Fintype.card V : ℝ) ^ Fintype.card W ≤ homCount G R :=
  (pow_sq_mul_le_pow_choose_mul (V := V) hk hρ0 hρ1).trans
    ((pow_choose_mul_le_homCount_top R hρ0 hρ1 hdens).trans (homCount_top_le_homCount G R))

end LocalDensity

end Papers.arxiv_2610_27478
