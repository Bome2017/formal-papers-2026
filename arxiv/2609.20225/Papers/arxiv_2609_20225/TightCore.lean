module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongtao Li, Lele Liu, and Bo Ning, "The spectral Erdős book theorem: sharp bounds and stability",
arXiv:2609.20225, https://arxiv.org/abs/2609.20225. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import PaperLib.Combinatorics.SpectralGraph.BipartiteExtremal
import PaperLib.Combinatorics.SpectralGraph.Hofmeister

/-!
# Tight Graphs, Graph Blow-Ups, and Triangle Lifts (`arxiv-2609.20225`)

Formalizes the theory of tight graphs, graph blow-ups, and unbalanced triangle lifts from Sections
3.1 and 3.3 of Yongtao Li, Lele Liu, and Bo Ning, *The spectral Erdős book theorem: sharp bounds
and stability* (`arXiv:2609.20225`).

## Main declarations

- **Graph blow-ups**: `SimpleGraph.SpectralBook.blowUp`, `SimpleGraph.SpectralBook.blowUp_def`,
  `SimpleGraph.SpectralBook.blowUp_adj`, `SimpleGraph.SpectralBook.balancedBlowUp`,
  `SimpleGraph.SpectralBook.balancedBlowUp_def`, `SimpleGraph.SpectralBook.balancedBlowUp_adj`,
  `SimpleGraph.SpectralBook.card_blowUp`, `SimpleGraph.SpectralBook.degree_blowUp`,
  `SimpleGraph.SpectralBook.card_inter_neighborFinset_blowUp`,
  `SimpleGraph.SpectralBook.two_mul_card_edgeFinset_blowUp`,
  `SimpleGraph.SpectralBook.degree_balancedBlowUp`,
  `SimpleGraph.SpectralBook.card_inter_neighborFinset_balancedBlowUp`,
  `SimpleGraph.SpectralBook.card_edgeFinset_balancedBlowUp`,
  `SimpleGraph.SpectralBook.card_cliqueFinset_three_balancedBlowUp`,
  `SimpleGraph.SpectralBook.bookSize_balancedBlowUp`.
- **Tight graphs (Section 3.1)**: `SimpleGraph.SpectralBook.IsTight`,
  `SimpleGraph.SpectralBook.isTight_def`, `SimpleGraph.SpectralBook.Iso.isTight_iff`,
  `SimpleGraph.SpectralBook.IsTight.six_dvd_card`,
  `SimpleGraph.SpectralBook.IsTight.isRegularOfDegree_half`,
  `SimpleGraph.SpectralBook.IsTight.four_mul_card_edgeFinset`,
  `SimpleGraph.SpectralBook.IsTight.adjSpectralRadius_eq`,
  `SimpleGraph.SpectralBook.IsTight.not_iso_turanGraph_two`,
  `SimpleGraph.SpectralBook.isTight_balancedBlowUp`,
  `SimpleGraph.SpectralBook.card_le_two_mul_sum_triangle_codegree`,
  `SimpleGraph.SpectralBook.sum_triangle_codegree_eq_iff`,
  `SimpleGraph.SpectralBook.card_le_six_mul_bookSize_of_half_regular`,
  `SimpleGraph.SpectralBook.six_mul_bookSize_eq_card_iff_isTight`,
  `SimpleGraph.SpectralBook.IsTight.adj_count_one_or_two_of_triangle`,
  `SimpleGraph.SpectralBook.IsTight.cliqueFree_four`,
  `SimpleGraph.SpectralBook.IsTight.commonNeighbors_and_nonNeighbors`,
  `SimpleGraph.SpectralBook.IsTight.twelve_dvd_card_of_forall_edge_triangle`.
- **Unbalanced triangle lifts (Section 3.3)**:
  `SimpleGraph.SpectralBook.triangleLiftWeight`, `SimpleGraph.SpectralBook.triangleLiftWeight_def`,
  `SimpleGraph.SpectralBook.triangleLift`, `SimpleGraph.SpectralBook.triangleLift_def`,
  `SimpleGraph.SpectralBook.triangleLift_adj`, `SimpleGraph.SpectralBook.triangleLift_properties`.

## Source correspondence

Corresponds to `Sharp_spectral_booksize-9-16.tex`:
- Section 3.1: `\label{def:tight}`, `\label{lem:parity}`.
- Section 3.2 (blow-up definition): `blowUp`, `balancedBlowUp`, `isTight_balancedBlowUp`.
- Section 3.3: `\label{prop:triangle-lift}` (`triangleLiftWeight`,
  `triangleLift`, `triangleLift_properties`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SimpleGraph.SpectralBook

/-! ### 1. Graph Blow-Up and Balanced Blow-Up API -/

section BlowUp

variable {V : Type*}

/-- The blow-up of a simple graph `F` with vertex weights `w : V → ℕ`, obtained by replacing each
vertex `v` with an independent set `Fin (w v)` and joining two vertices iff their base vertices are
adjacent in `F`. -/
def blowUp (F : SimpleGraph V) (w : V → ℕ) : SimpleGraph ((v : V) × Fin (w v)) where
  Adj x y := F.Adj x.1 y.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ F.loopless.irrefl x.1 h⟩

/-- Definitional unfolding of `SimpleGraph.SpectralBook.blowUp`. -/
theorem blowUp_def (F : SimpleGraph V) (w : V → ℕ) :
    blowUp F w = {
      Adj := fun x y ↦ F.Adj x.1 y.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ F.loopless.irrefl x.1 h⟩
    } :=
  rfl

/-- Decidability of adjacency in `blowUp F w`. -/
instance instDecidableRelBlowUpAdj (F : SimpleGraph V) [DecidableRel F.Adj] (w : V → ℕ) :
    DecidableRel (blowUp F w).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (F.Adj x.1 y.1))

/-- Adjacency in `blowUp F w` holds iff the base vertices are adjacent in `F`. -/
@[simp, grind =]
theorem blowUp_adj {F : SimpleGraph V} {w : V → ℕ} {x y : (v : V) × Fin (w v)} :
    (blowUp F w).Adj x y ↔ F.Adj x.1 y.1 :=
  Iff.rfl

/-- The balanced `t`-blow-up of a simple graph `F` on `V × Fin t`, replacing every vertex with an
independent set of size `t`. -/
def balancedBlowUp (F : SimpleGraph V) (t : ℕ) : SimpleGraph (V × Fin t) where
  Adj x y := F.Adj x.1 y.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ F.loopless.irrefl x.1 h⟩

/-- Definitional unfolding of `SimpleGraph.SpectralBook.balancedBlowUp`. -/
theorem balancedBlowUp_def (F : SimpleGraph V) (t : ℕ) :
    balancedBlowUp F t = {
      Adj := fun x y ↦ F.Adj x.1 y.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ F.loopless.irrefl x.1 h⟩
    } :=
  rfl

/-- Decidability of adjacency in `balancedBlowUp F t`. -/
instance instDecidableRelBalancedBlowUpAdj (F : SimpleGraph V) [DecidableRel F.Adj] (t : ℕ) :
    DecidableRel (balancedBlowUp F t).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (F.Adj x.1 y.1))

/-- Adjacency in `balancedBlowUp F t` holds iff the first coordinates are adjacent in `F`. -/
@[simp, grind =]
theorem balancedBlowUp_adj {F : SimpleGraph V} {t : ℕ} {x y : V × Fin t} :
    (balancedBlowUp F t).Adj x y ↔ F.Adj x.1 y.1 :=
  Iff.rfl

/-- The number of vertices in a blow-up with weight function `w` equals `∑ v, w v`. -/
theorem card_blowUp [Fintype V] (w : V → ℕ) :
    Fintype.card ((v : V) × Fin (w v)) = ∑ v : V, w v := by
  simp [Fintype.card_sigma]

/-- The degree of a vertex `x` in `blowUp F w` equals `∑ u ∈ F.neighborFinset x.1, w u`. -/
theorem degree_blowUp [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] (w : V → ℕ)
    (x : (v : V) × Fin (w v)) :
    (blowUp F w).degree x = ∑ u ∈ F.neighborFinset x.1, w u := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
    Fintype.sum_sigma]
  have hrow : ∀ u : V, (∑ i : Fin (w u), if (blowUp F w).Adj x ⟨u, i⟩ then 1 else 0) =
      if u ∈ F.neighborFinset x.1 then w u else 0 := fun u ↦ by
    by_cases hu : F.Adj x.1 u
    · simp [hu, mem_neighborFinset]
    · simp [hu, mem_neighborFinset]
  rw [Finset.sum_congr rfl fun u _ ↦ hrow u, Finset.sum_ite_mem, Finset.univ_inter]

/-- The number of common neighbors of `x` and `y` in `blowUp F w` equals
`∑ u ∈ F.neighborFinset x.1 ∩ F.neighborFinset y.1, w u`. -/
theorem card_inter_neighborFinset_blowUp [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (w : V → ℕ) (x y : (v : V) × Fin (w v)) :
    #((blowUp F w).neighborFinset x ∩ (blowUp F w).neighborFinset y) =
      ∑ u ∈ F.neighborFinset x.1 ∩ F.neighborFinset y.1, w u := by
  have hinter : (blowUp F w).neighborFinset x ∩ (blowUp F w).neighborFinset y =
      Finset.univ.filter fun z : (v : V) × Fin (w v) ↦ F.Adj x.1 z.1 ∧ F.Adj y.1 z.1 := by
    ext z
    simp [mem_neighborFinset]
  rw [hinter, Finset.card_filter, Fintype.sum_sigma]
  have hrow : ∀ u : V, (∑ _ : Fin (w u), if F.Adj x.1 u ∧ F.Adj y.1 u then 1 else 0) =
      if u ∈ F.neighborFinset x.1 ∩ F.neighborFinset y.1 then w u else 0 := fun u ↦ by
    by_cases hu : F.Adj x.1 u ∧ F.Adj y.1 u
    · simp [hu, mem_neighborFinset]
    · simp [hu, mem_neighborFinset]
  rw [Finset.sum_congr rfl fun u _ ↦ hrow u, Finset.sum_ite_mem, Finset.univ_inter]

/-- Twice the number of edges of `blowUp F w` equals `∑ u, w u * ∑ v ∈ F.neighborFinset u, w v`. -/
theorem two_mul_card_edgeFinset_blowUp [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (w : V → ℕ) :
    2 * #(blowUp F w).edgeFinset = ∑ u : V, w u * ∑ v ∈ F.neighborFinset u, w v := by
  rw [← (blowUp F w).sum_degrees_eq_twice_card_edges, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hdeg : ∀ i : Fin (w u), (blowUp F w).degree ⟨u, i⟩ = ∑ v ∈ F.neighborFinset u, w v :=
    fun i ↦ degree_blowUp F w ⟨u, i⟩
  rw [Finset.sum_congr rfl fun i _ ↦ hdeg i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- The degree of `(u, i)` in `balancedBlowUp F t` equals `t * F.degree u`. -/
theorem degree_balancedBlowUp [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj] (t : ℕ)
    (x : V × Fin t) :
    (balancedBlowUp F t).degree x = t * F.degree x.1 := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
    Fintype.sum_prod_type]
  have hrow : ∀ u : V, (∑ i : Fin t, if (balancedBlowUp F t).Adj x (u, i) then 1 else 0) =
      if F.Adj x.1 u then t else 0 := fun u ↦ by
    by_cases hu : F.Adj x.1 u
    · simp [hu]
    · simp [hu]
  rw [Finset.sum_congr rfl fun u _ ↦ hrow u]
  simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm _ t,
    ← card_neighborFinset_eq_degree]
  congr 2
  ext u
  simp [mem_neighborFinset]

/-- The number of common neighbors of `x` and `y` in `balancedBlowUp F t` equals
`t * #(F.neighborFinset x.1 ∩ F.neighborFinset y.1)`. -/
theorem card_inter_neighborFinset_balancedBlowUp [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (t : ℕ) (x y : V × Fin t) :
    #((balancedBlowUp F t).neighborFinset x ∩ (balancedBlowUp F t).neighborFinset y) =
      t * #(F.neighborFinset x.1 ∩ F.neighborFinset y.1) := by
  have hinter : (balancedBlowUp F t).neighborFinset x ∩ (balancedBlowUp F t).neighborFinset y =
      Finset.univ.filter fun z : V × Fin t ↦ F.Adj x.1 z.1 ∧ F.Adj y.1 z.1 := by
    ext z
    simp [mem_neighborFinset]
  rw [hinter, Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ u : V, (∑ _ : Fin t, if F.Adj x.1 u ∧ F.Adj y.1 u then 1 else 0) =
      if u ∈ F.neighborFinset x.1 ∩ F.neighborFinset y.1 then t else 0 := fun u ↦ by
    by_cases hu : F.Adj x.1 u ∧ F.Adj y.1 u
    · simp [hu, mem_neighborFinset]
    · simp [hu, mem_neighborFinset]
  rw [Finset.sum_congr rfl fun u _ ↦ hrow u, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- The number of edges of `balancedBlowUp F t` equals `t ^ 2 * #F.edgeFinset`. -/
theorem card_edgeFinset_balancedBlowUp [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (t : ℕ) :
    #(balancedBlowUp F t).edgeFinset = t ^ 2 * #F.edgeFinset := by
  have h2 := (balancedBlowUp F t).sum_degrees_eq_twice_card_edges
  have hsum : ∑ x : V × Fin t, (balancedBlowUp F t).degree x = 2 * (t ^ 2 * #F.edgeFinset) := by
    rw [Fintype.sum_prod_type]
    have hdeg : ∀ (u : V) (i : Fin t), (balancedBlowUp F t).degree (u, i) = t * F.degree u :=
      fun u i ↦ degree_balancedBlowUp F t (u, i)
    have hrow : ∀ u : V, (∑ i : Fin t, (balancedBlowUp F t).degree (u, i)) = t * (t * F.degree u) :=
      fun u ↦ by
        rw [Finset.sum_congr rfl fun i _ ↦ hdeg u i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_congr rfl fun u _ ↦ hrow u, ← Finset.mul_sum, ← Finset.mul_sum,
      F.sum_degrees_eq_twice_card_edges]
    ring
  omega

/-- The number of triangles in `balancedBlowUp F t` equals `t ^ 3 * #(F.cliqueFinset 3)`. -/
theorem card_cliqueFinset_three_balancedBlowUp [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (t : ℕ) :
    #((balancedBlowUp F t).cliqueFinset 3) = t ^ 3 * #(F.cliqueFinset 3) := by
  classical
  have hinj_fst : ∀ {K : Finset (V × Fin t)}, K ∈ (balancedBlowUp F t).cliqueFinset 3 →
      Set.InjOn Prod.fst (K : Set (V × Fin t)) := by
    intro K hK x hx y hy heq
    have hKcl := mem_cliqueFinset_iff.mp hK
    by_contra hne
    have hadj : F.Adj x.1 y.1 := balancedBlowUp_adj.mp (hKcl.isClique hx hy hne)
    rw [heq] at hadj
    exact F.loopless.irrefl y.1 hadj
  have hmap : ∀ K ∈ (balancedBlowUp F t).cliqueFinset 3,
      K.image Prod.fst ∈ F.cliqueFinset 3 := by
    intro K hK
    have hKcl := mem_cliqueFinset_iff.mp hK
    refine mem_cliqueFinset_iff.mpr ⟨fun u hu v hv huv ↦ ?_, ?_⟩
    · rw [coe_image, Set.mem_image] at hu hv
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      exact balancedBlowUp_adj.mp (hKcl.isClique hx hy fun hxy ↦ huv (by rw [hxy]))
    · rw [Finset.card_image_of_injOn (hinj_fst hK), hKcl.card_eq]
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  have hfib : ∀ T ∈ F.cliqueFinset 3,
      #(((balancedBlowUp F t).cliqueFinset 3).filter fun K ↦ K.image Prod.fst = T) = t ^ 3 := by
    intro T hT
    have hTcl := mem_cliqueFinset_iff.mp hT
    let φ : (↥T → Fin t) → Finset (V × Fin t) := fun f ↦
      (Finset.univ : Finset ↥T).image fun u ↦ (u.1, f u)
    have hcard_fn : #((Finset.univ : Finset (↥T → Fin t))) = t ^ 3 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hTcl.card_eq]
    rw [← hcard_fn]
    refine (Finset.card_nbij φ ?_ ?_ ?_).symm
    · intro f _
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩)
      · intro x hx y hy hxy
        simp only [φ, coe_image, Set.mem_image, mem_coe, mem_univ, true_and] at hx hy
        obtain ⟨u, rfl⟩ := hx
        obtain ⟨v, rfl⟩ := hy
        have huv : u.1 ≠ v.1 := fun heq ↦ hxy (by rw [Subtype.ext heq])
        exact balancedBlowUp_adj.mpr (hTcl.isClique u.2 v.2 huv)
      · have hinj_u : Function.Injective (fun u : ↥T ↦ (u.1, f u)) :=
          fun u v h ↦ Subtype.ext (congrArg Prod.fst h)
        rw [Finset.card_image_of_injective _ hinj_u, Finset.card_univ, Fintype.card_coe,
          hTcl.card_eq]
      · ext a
        simp only [φ, mem_image, mem_univ, true_and]
        exact ⟨fun ⟨_, ⟨u, hu⟩, ha⟩ ↦ ha ▸ hu ▸ u.2,
          fun ha ↦ ⟨(a, f ⟨a, ha⟩), ⟨⟨a, ha⟩, rfl⟩, rfl⟩⟩
    · intro f₁ _ f₂ _ heq
      funext u
      have hu : (u.1, f₁ u) ∈ φ f₂ := heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u)
      obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hu
      have huv : v = u := Subtype.ext (congrArg Prod.fst hv)
      simpa [huv] using (congrArg Prod.snd hv).symm
    · intro K hK
      obtain ⟨hKmem, hKimg⟩ := mem_filter.mp (mem_coe.mp hK)
      have hKcl := mem_cliqueFinset_iff.mp hKmem
      have hhex : ∀ u : ↥T, ∃ i : Fin t, (u.1, i) ∈ K := fun u ↦ by
        have hu : u.1 ∈ K.image Prod.fst := hKimg.symm ▸ u.2
        obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp hu
        exact ⟨x.2, hxu ▸ hx⟩
      let f : ↥T → Fin t := fun u ↦ (hhex u).choose
      have hf : ∀ u : ↥T, (u.1, f u) ∈ K := fun u ↦ (hhex u).choose_spec
      refine ⟨f, mem_coe.mpr (mem_univ f), ?_⟩
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
        exact hf u
      · have hxT : x.1 ∈ T := hKimg ▸ Finset.mem_image_of_mem Prod.fst hx
        have hfx : (x.1, f ⟨x.1, hxT⟩) ∈ K := hf ⟨x.1, hxT⟩
        have heq := hinj_fst hKmem hx hfx rfl
        rw [heq]
        exact Finset.mem_image_of_mem (fun u : ↥T ↦ (u.1, f u)) (Finset.mem_univ ⟨x.1, hxT⟩)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- For `1 ≤ t`, the book size of `balancedBlowUp F t` equals `t * F.bookSize`. -/
theorem bookSize_balancedBlowUp [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {t : ℕ} (ht : 1 ≤ t) :
    (balancedBlowUp F t).bookSize = t * F.bookSize := by
  refine le_antisymm ?_ ?_
  · rw [bookSize_def]
    refine Finset.sup_le fun p hp ↦ ?_
    have hadj : F.Adj p.1.1 p.2.1 := balancedBlowUp_adj.mp (mem_filter.mp hp).2
    rw [card_inter_neighborFinset_balancedBlowUp]
    exact Nat.mul_le_mul_left t (card_inter_neighborFinset_le_bookSize hadj)
  · set edges := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ F.Adj p.1 p.2
    rcases edges.eq_empty_or_nonempty with hemp | hne
    · rw [bookSize_def]
      change t * edges.sup (fun p : V × V ↦ #(F.neighborFinset p.1 ∩ F.neighborFinset p.2)) ≤ _
      rw [hemp, Finset.sup_empty]
      simp
    · obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup edges hne
        (fun p : V × V ↦ #(F.neighborFinset p.1 ∩ F.neighborFinset p.2))
      have hbook : F.bookSize = #(F.neighborFinset p.1 ∩ F.neighborFinset p.2) := by
        rw [bookSize_def]; exact hmax
      let i₀ : Fin t := ⟨0, ht⟩
      have hadj : (balancedBlowUp F t).Adj (p.1, i₀) (p.2, i₀) :=
        balancedBlowUp_adj.mpr (mem_filter.mp hp).2
      have hle := card_inter_neighborFinset_le_bookSize hadj
      rw [card_inter_neighborFinset_balancedBlowUp, ← hbook] at hle
      exact hle

end BlowUp

/-! ### 2. Tight Graphs and Structural Lemmas (Section 3.1) -/

section TightGraphs

/-- A finite simple graph `G` on `n` vertices is **tight** if `G` is `(n / 2)`-regular
(`2 * G.degree v = n` for all `v`), contains a triangle (`¬ G.CliqueFree 3`), and every edge lies
in either `0` or `n / 6` triangles. -/
def IsTight {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  (∀ v : V, 2 * G.degree v = Fintype.card V) ∧ ¬ G.CliqueFree 3 ∧
    ∀ u v : V, G.Adj u v →
      #(G.neighborFinset u ∩ G.neighborFinset v) = 0 ∨
        6 * #(G.neighborFinset u ∩ G.neighborFinset v) = Fintype.card V

/-- Definitional unfolding of `SimpleGraph.SpectralBook.IsTight`. -/
theorem isTight_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsTight G ↔
      (∀ v : V, 2 * G.degree v = Fintype.card V) ∧ ¬ G.CliqueFree 3 ∧
        ∀ u v : V, G.Adj u v →
          #(G.neighborFinset u ∩ G.neighborFinset v) = 0 ∨
            6 * #(G.neighborFinset u ∩ G.neighborFinset v) = Fintype.card V :=
  Iff.rfl

private lemma isTight_imp_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) (hG : IsTight G) : IsTight H := by
  obtain ⟨hdeg, htri, hcodeg⟩ := hG
  refine ⟨fun w ↦ ?_, fun hcf ↦ ?_, fun u v huv ↦ ?_⟩
  · have hdeg_w : H.degree w = G.degree (e.symm w) := (e.symm.degree_eq w).symm
    rw [hdeg_w, hdeg (e.symm w), Fintype.card_congr e.toEquiv]
  · exact htri (hcf.comap e.toCopy.isContained)
  · have huv' : G.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
    have hcard : #(G.neighborFinset (e.symm u) ∩ G.neighborFinset (e.symm v)) =
        #(H.neighborFinset u ∩ H.neighborFinset v) :=
      Finset.card_nbij e
        (fun z hz ↦ by
          obtain ⟨hzu, hzv⟩ := mem_inter.mp (mem_coe.mp hz)
          rw [mem_neighborFinset] at hzu hzv
          exact mem_coe.mpr (mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr (by
              simpa using e.map_rel_iff.mpr hzu),
            (mem_neighborFinset _ _ _).mpr (by simpa using e.map_rel_iff.mpr hzv)⟩))
        (fun _ _ _ _ h ↦ e.injective h)
        (fun z hz ↦ by
          obtain ⟨hzu, hzv⟩ := mem_inter.mp (mem_coe.mp hz)
          rw [mem_neighborFinset] at hzu hzv
          exact ⟨e.symm z, mem_coe.mpr (mem_inter.mpr
            ⟨(mem_neighborFinset _ _ _).mpr (e.symm.map_rel_iff.mpr hzu),
              (mem_neighborFinset _ _ _).mpr (e.symm.map_rel_iff.mpr hzv)⟩),
            e.apply_symm_apply z⟩)
    rw [← hcard, ← Fintype.card_congr e.toEquiv]
    exact hcodeg (e.symm u) (e.symm v) huv'

/-- Tightness is invariant under graph isomorphism. -/
theorem Iso.isTight_iff {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    IsTight G ↔ IsTight H :=
  ⟨isTight_imp_of_iso e, isTight_imp_of_iso e.symm⟩

private lemma exists_triangle_vertices {V : Type*} {G : SimpleGraph V} (htri : ¬ G.CliqueFree 3) :
    ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w := by
  classical
  have hne : ∃ T : Finset V, G.IsNClique 3 T := by
    by_contra h
    push Not at h
    exact htri h
  obtain ⟨T, hT⟩ := hne
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hT.card_eq
  exact ⟨u, v, w,
    hT.isClique (by simp) (by simp) huv,
    hT.isClique (by simp) (by simp) huw,
    hT.isClique (by simp) (by simp) hvw⟩

/-- Every tight graph has order divisible by `6`. -/
theorem IsTight.six_dvd_card {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsTight G) :
    6 ∣ Fintype.card V := by
  obtain ⟨u, v, w, huv, huw, hvw⟩ := exists_triangle_vertices hG.2.1
  have hw : w ∈ G.neighborFinset u ∩ G.neighborFinset v :=
    mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr huw, (mem_neighborFinset _ _ _).mpr hvw⟩
  have hpos : #(G.neighborFinset u ∩ G.neighborFinset v) ≠ 0 :=
    (Finset.card_pos.mpr ⟨w, hw⟩).ne'
  obtain h0 | h6 := hG.2.2 u v huv
  · exact absurd h0 hpos
  · exact ⟨#(G.neighborFinset u ∩ G.neighborFinset v), h6.symm⟩

/-- Every tight graph on `n` vertices is `(n / 2)`-regular. -/
theorem IsTight.isRegularOfDegree_half {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsTight G) :
    G.IsRegularOfDegree (Fintype.card V / 2) :=
  fun v ↦ by have hv := hG.1 v; omega

/-- Every tight graph on `n` vertices satisfies `4 * #G.edgeFinset = n ^ 2`. -/
theorem IsTight.four_mul_card_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTight G) :
    4 * #G.edgeFinset = Fintype.card V ^ 2 := by
  have h2 : 2 * (2 * #G.edgeFinset) = 2 * ∑ v : V, G.degree v := by
    rw [G.sum_degrees_eq_twice_card_edges]
  have hsum : 2 * ∑ v : V, G.degree v = Fintype.card V ^ 2 := by
    rw [Finset.mul_sum]
    have hpt : ∀ v : V, 2 * G.degree v = Fintype.card V := hG.1
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, smul_eq_mul, sq]
  omega

/-- Every tight graph on `n` vertices has adjacency spectral radius `n / 2`. -/
theorem IsTight.adjSpectralRadius_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTight G) :
    G.adjSpectralRadius = (Fintype.card V : ℝ) / 2 := by
  obtain ⟨u, _, _, _, _, _⟩ := exists_triangle_vertices hG.2.1
  have : Nonempty V := ⟨u⟩
  rw [hG.isRegularOfDegree_half.adjSpectralRadius_eq]
  obtain ⟨k, hk⟩ := hG.six_dvd_card
  have hdiv : Fintype.card V / 2 = 3 * k := by omega
  rw [hdiv, hk]
  push_cast
  ring

/-- No tight graph on `n` vertices is isomorphic to `turanGraph n 2`. -/
theorem IsTight.not_iso_turanGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTight G) :
    ¬ Nonempty (G ≃g turanGraph (Fintype.card V) 2) := by
  rintro ⟨e⟩
  have hcf : G.CliqueFree 3 :=
    (turanGraph_cliqueFree (n := Fintype.card V) (r := 2) zero_lt_two).comap e.toCopy.isContained
  exact hG.2.1 hcf

/-- Every balanced `t`-blow-up (`1 ≤ t`) of a tight graph is tight. -/
theorem isTight_balancedBlowUp {V : Type*} [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    [DecidableRel F.Adj] (hF : IsTight F) {t : ℕ} (ht : 1 ≤ t) :
    IsTight (balancedBlowUp F t) := by
  obtain ⟨hdeg, htri, hcodeg⟩ := hF
  refine ⟨fun x ↦ ?_, fun hcf ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [degree_balancedBlowUp, Fintype.card_prod, Fintype.card_fin]
    have hx := hdeg x.1
    nlinarith
  · have hpos : 0 < #((balancedBlowUp F t).cliqueFinset 3) := by
      rw [card_cliqueFinset_three_balancedBlowUp]
      have htri_pos : 0 < #(F.cliqueFinset 3) :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
          (by simpa [cliqueFinset_eq_empty_iff] using htri))
      exact Nat.mul_pos (pow_pos ht 3) htri_pos
    obtain ⟨T, hT⟩ := Finset.card_pos.mp hpos
    exact hcf T (mem_cliqueFinset_iff.mp hT)
  · have hxy' : F.Adj x.1 y.1 := balancedBlowUp_adj.mp hxy
    rw [card_inter_neighborFinset_balancedBlowUp, Fintype.card_prod, Fintype.card_fin]
    rcases hcodeg x.1 y.1 hxy' with h0 | h6
    · left; simp [h0]
    · right; nlinarith

private lemma card_sameAdj_eq_two_mul_codegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ z : V, 2 * G.degree z = Fintype.card V) (x y : V) :
    #(Finset.univ.filter fun z : V ↦ G.Adj x z ↔ G.Adj y z) =
      2 * #(G.neighborFinset x ∩ G.neighborFinset y) := by
  have hpt : ∀ z : V,
      (if (G.Adj x z ↔ G.Adj y z) then 1 else 0) +
        (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) =
      2 * (if G.Adj x z ∧ G.Adj y z then 1 else 0) + 1 := fun z ↦ by
    by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;> simp [hx, hy]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun z _ ↦ hpt z
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] at hsum
  have hdeg : ∀ a : V, (∑ z : V, if G.Adj a z then 1 else 0) = G.degree a := fun a ↦ by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
  have hinter : (∑ z : V, if G.Adj x z ∧ G.Adj y z then 1 else 0) =
      #(G.neighborFinset x ∩ G.neighborFinset y) := by
    rw [← Finset.card_filter]
    congr 1
    ext z
    simp [mem_neighborFinset]
  rw [← Finset.card_filter, hdeg x, hdeg y, hinter] at hsum
  have hx := hreg x
  have hy := hreg y
  omega

private lemma triangle_agree_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ z : V, 2 * G.degree z = Fintype.card V) (u v w : V) :
    ∑ z : V, ((if (G.Adj u z ↔ G.Adj v z) then 1 else 0) +
        (if (G.Adj u z ↔ G.Adj w z) then 1 else 0) +
        (if (G.Adj v z ↔ G.Adj w z) then 1 else 0)) =
      2 * (#(G.neighborFinset u ∩ G.neighborFinset v) +
        #(G.neighborFinset u ∩ G.neighborFinset w) +
        #(G.neighborFinset v ∩ G.neighborFinset w)) := by
  simp only [Finset.sum_add_distrib, ← Finset.card_filter,
    card_sameAdj_eq_two_mul_codegree hreg]
  ring

private lemma card_inter_triple_neighborFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) (z : V) :
    #({u, v, w} ∩ G.neighborFinset z) =
      (if G.Adj u z then 1 else 0) + (if G.Adj v z then 1 else 0) +
        (if G.Adj w z then 1 else 0) := by
  have huv_ne : u ≠ v := huv.ne
  have huw_ne : u ≠ w := huw.ne
  have hvw_ne : v ≠ w := hvw.ne
  have h1 : #({u, v, w} ∩ G.neighborFinset z) =
      ∑ x ∈ ({u, v, w} : Finset V), if G.Adj x z then 1 else 0 := by
    have hflt : {u, v, w} ∩ G.neighborFinset z = ({u, v, w} : Finset V).filter (G.Adj · z) := by
      ext x; simp [mem_neighborFinset, G.adj_comm]
    rw [hflt, Finset.card_filter]
  rw [h1, Finset.sum_insert (by simp [huv_ne, huw_ne]), Finset.sum_pair hvw_ne]
  ring

/-- **Codegree triangle bound**: in an `(n / 2)`-regular graph on `n` vertices, any triangle
`u, v, w` satisfies `n ≤ 2 * (t_{uv} + t_{uw} + t_{vw})`. -/
theorem card_le_two_mul_sum_triangle_codegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x : V, 2 * G.degree x = Fintype.card V)
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    Fintype.card V ≤
      2 * (#(G.neighborFinset u ∩ G.neighborFinset v) +
        #(G.neighborFinset u ∩ G.neighborFinset w) +
        #(G.neighborFinset v ∩ G.neighborFinset w)) := by
  have hpt : ∀ z : V, 1 ≤
      (if (G.Adj u z ↔ G.Adj v z) then 1 else 0) +
        (if (G.Adj u z ↔ G.Adj w z) then 1 else 0) +
        (if (G.Adj v z ↔ G.Adj w z) then 1 else 0) := fun z ↦ by
    by_cases hz : z ∈ ({u, v, w} : Finset V)
    · simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · simp [huv.symm, huw.symm]
      · simp [huv, hvw.symm]
      · simp [huw, hvw]
    · by_cases h1 : G.Adj u z <;> by_cases h2 : G.Adj v z <;> by_cases h3 : G.Adj w z <;>
        simp [h1, h2, h3]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun z _ ↦ hpt z
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    triangle_agree_sum_eq hreg u v w] at hsum
  exact hsum

/-- **Equality condition in the codegree triangle bound**: equality holds in
`card_le_two_mul_sum_triangle_codegree` iff every vertex outside `{u, v, w}` is adjacent to
exactly `1` or `2` of `u, v, w`. -/
theorem sum_triangle_codegree_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ x : V, 2 * G.degree x = Fintype.card V)
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    2 * (#(G.neighborFinset u ∩ G.neighborFinset v) +
        #(G.neighborFinset u ∩ G.neighborFinset w) +
        #(G.neighborFinset v ∩ G.neighborFinset w)) = Fintype.card V ↔
      ∀ z ∉ ({u, v, w} : Finset V),
        #({u, v, w} ∩ G.neighborFinset z) = 1 ∨
          #({u, v, w} ∩ G.neighborFinset z) = 2 := by
  let agree (z : V) : ℕ :=
    (if (G.Adj u z ↔ G.Adj v z) then 1 else 0) +
      (if (G.Adj u z ↔ G.Adj w z) then 1 else 0) +
      (if (G.Adj v z ↔ G.Adj w z) then 1 else 0)
  have hge : ∀ z : V, 1 ≤ agree z := fun z ↦ by
    dsimp only [agree]
    by_cases h1 : G.Adj u z <;> by_cases h2 : G.Adj v z <;> by_cases h3 : G.Adj w z <;>
      simp [h1, h2, h3]
  have hagree_iff : ∀ z : V, agree z = 1 ↔
      #({u, v, w} ∩ G.neighborFinset z) = 1 ∨ #({u, v, w} ∩ G.neighborFinset z) = 2 := fun z ↦ by
    rw [card_inter_triple_neighborFinset_eq huv huw hvw z]
    dsimp only [agree]
    by_cases h1 : G.Adj u z <;> by_cases h2 : G.Adj v z <;> by_cases h3 : G.Adj w z <;>
      simp [h1, h2, h3]
  have htri_mem : ∀ z ∈ ({u, v, w} : Finset V), agree z = 1 := fun z hz ↦ by
    simp only [mem_insert, mem_singleton] at hz
    dsimp only [agree]
    rcases hz with rfl | rfl | rfl
    · simp [huv.symm, huw.symm]
    · simp [huv, hvw.symm]
    · simp [huw, hvw]
  have hsum_eq : ∑ z : V, agree z = 2 * (#(G.neighborFinset u ∩ G.neighborFinset v) +
      #(G.neighborFinset u ∩ G.neighborFinset w) +
      #(G.neighborFinset v ∩ G.neighborFinset w)) := triangle_agree_sum_eq hreg u v w
  have hcard : Fintype.card V = ∑ _ : V, (1 : ℕ) := by simp
  rw [← hsum_eq, hcard, eq_comm, Finset.sum_eq_sum_iff_of_le (fun z _ ↦ hge z)]
  refine ⟨fun h z _ ↦ (hagree_iff z).mp (h z (mem_univ z)).symm, fun h z _ ↦ ?_⟩
  by_cases hz : z ∈ ({u, v, w} : Finset V)
  · exact (htri_mem z hz).symm
  · exact ((hagree_iff z).mpr (h z hz)).symm

/-- Every `(n / 2)`-regular graph on `n` vertices containing a triangle satisfies
`n ≤ 6 * G.bookSize`. -/
theorem card_le_six_mul_bookSize_of_half_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ v : V, 2 * G.degree v = Fintype.card V) (htri : ¬ G.CliqueFree 3) :
    Fintype.card V ≤ 6 * G.bookSize := by
  obtain ⟨u, v, w, huv, huw, hvw⟩ := exists_triangle_vertices htri
  have hsum := card_le_two_mul_sum_triangle_codegree hreg huv huw hvw
  have h1 := card_inter_neighborFinset_le_bookSize huv
  have h2 := card_inter_neighborFinset_le_bookSize huw
  have h3 := card_inter_neighborFinset_le_bookSize hvw
  omega

/-- An `(n / 2)`-regular graph on `n` vertices containing a triangle satisfies `6 * bk(G) = n` if
and only if `G` is tight. -/
theorem six_mul_bookSize_eq_card_iff_isTight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : ∀ v : V, 2 * G.degree v = Fintype.card V) (htri : ¬ G.CliqueFree 3) :
    6 * G.bookSize = Fintype.card V ↔ IsTight G := by
  refine ⟨fun hbk ↦ ⟨hreg, htri, fun u v huv ↦ ?_⟩, fun hG ↦ ?_⟩
  · by_cases h0 : #(G.neighborFinset u ∩ G.neighborFinset v) = 0
    · exact Or.inl h0
    · right
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨huw, hvw⟩ := mem_inter.mp hw
      rw [mem_neighborFinset] at huw hvw
      have hsum := card_le_two_mul_sum_triangle_codegree hreg huv huw hvw
      have h1 := card_inter_neighborFinset_le_bookSize huv
      have h2 := card_inter_neighborFinset_le_bookSize huw
      have h3 := card_inter_neighborFinset_le_bookSize hvw
      omega
  · have hle : Fintype.card V ≤ 6 * G.bookSize :=
      card_le_six_mul_bookSize_of_half_regular hreg htri
    obtain ⟨k, hk⟩ := hG.six_dvd_card
    have hbk_le : G.bookSize ≤ k := by
      rw [bookSize_def]
      refine Finset.sup_le fun p hp ↦ ?_
      rcases hG.2.2 p.1 p.2 (mem_filter.mp hp).2 with h0 | h6
      · rw [h0]; exact Nat.zero_le k
      · omega
    omega

/-- **Triangle attachment dichotomy**: in a tight graph, every vertex outside a triangle
`{u, v, w}` is adjacent to `1` or `2` vertices of the triangle. -/
theorem IsTight.adj_count_one_or_two_of_triangle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTight G) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    ∀ z ∉ ({u, v, w} : Finset V),
      #({u, v, w} ∩ G.neighborFinset z) = 1 ∨ #({u, v, w} ∩ G.neighborFinset z) = 2 := by
  obtain ⟨k, hk⟩ := hG.six_dvd_card
  have hcodeg : ∀ x y : V, G.Adj x y → G.Adj x y →
      #(G.neighborFinset x ∩ G.neighborFinset y) ≠ 0 →
      #(G.neighborFinset x ∩ G.neighborFinset y) = k := fun x y hxy _ hne ↦ by
    rcases hG.2.2 x y hxy with h0 | h6
    · exact absurd h0 hne
    · omega
  have hw_ne : #(G.neighborFinset u ∩ G.neighborFinset v) ≠ 0 :=
    (Finset.card_pos.mpr ⟨w, mem_inter.mpr
      ⟨(mem_neighborFinset _ _ _).mpr huw, (mem_neighborFinset _ _ _).mpr hvw⟩⟩).ne'
  have hv_ne : #(G.neighborFinset u ∩ G.neighborFinset w) ≠ 0 :=
    (Finset.card_pos.mpr ⟨v, mem_inter.mpr
      ⟨(mem_neighborFinset _ _ _).mpr huv, (mem_neighborFinset _ _ _).mpr hvw.symm⟩⟩).ne'
  have hu_ne : #(G.neighborFinset v ∩ G.neighborFinset w) ≠ 0 :=
    (Finset.card_pos.mpr ⟨u, mem_inter.mpr
      ⟨(mem_neighborFinset _ _ _).mpr huv.symm, (mem_neighborFinset _ _ _).mpr huw.symm⟩⟩).ne'
  have heq : 2 * (#(G.neighborFinset u ∩ G.neighborFinset v) +
      #(G.neighborFinset u ∩ G.neighborFinset w) +
      #(G.neighborFinset v ∩ G.neighborFinset w)) = Fintype.card V := by
    rw [hcodeg u v huv huv hw_ne, hcodeg u w huw huw hv_ne, hcodeg v w hvw hvw hu_ne, hk]
    ring
  exact (sum_triangle_codegree_eq_iff hG.1 huv huw hvw).mp heq

/-- Every tight graph is `K₄`-free. -/
theorem IsTight.cliqueFree_four {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsTight G) :
    G.CliqueFree 4 := by
  intro T hT
  have hne : T.Nonempty := Finset.card_pos.mp (by rw [hT.card_eq]; omega)
  obtain ⟨z, hzT⟩ := hne
  have hcard3 : #(T.erase z) = 3 := by rw [card_erase_of_mem hzT, hT.card_eq]
  obtain ⟨u, v, w, huv, huw, hvw, hTer⟩ := Finset.card_eq_three.mp hcard3
  have hu_mem : u ∈ T := mem_of_mem_erase (by rw [hTer]; simp)
  have hv_mem : v ∈ T := mem_of_mem_erase (by rw [hTer]; simp)
  have hw_mem : w ∈ T := mem_of_mem_erase (by rw [hTer]; simp)
  have hzu_ne : z ≠ u := (ne_of_mem_erase (by rw [hTer]; simp)).symm
  have hzv_ne : z ≠ v := (ne_of_mem_erase (by rw [hTer]; simp)).symm
  have hzw_ne : z ≠ w := (ne_of_mem_erase (by rw [hTer]; simp)).symm
  have hz_not : z ∉ ({u, v, w} : Finset V) := by simp [hzu_ne, hzv_ne, hzw_ne]
  have hadj_uv := hT.isClique hu_mem hv_mem huv
  have hadj_uw := hT.isClique hu_mem hw_mem huw
  have hadj_vw := hT.isClique hv_mem hw_mem hvw
  have hcnt := hG.adj_count_one_or_two_of_triangle hadj_uv hadj_uw hadj_vw z hz_not
  have hfull : {u, v, w} ∩ G.neighborFinset z = {u, v, w} := by
    refine Finset.inter_eq_left.mpr fun x hx ↦ ?_
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (mem_neighborFinset _ _ _).mpr (hT.isClique hzT hu_mem hzu_ne)
    · exact (mem_neighborFinset _ _ _).mpr (hT.isClique hzT hv_mem hzv_ne)
    · exact (mem_neighborFinset _ _ _).mpr (hT.isClique hzT hw_mem hzw_ne)
  rw [hfull, card_insert_of_notMem (by simp [huv, huw]), card_pair hvw] at hcnt
  omega

/-- **Common neighbors and common non-neighbors**: for a tight graph `G` on `n = 6β` vertices and
a triangle `u, v, w`, `W = N(v) ∩ N(w)` and `R = V \ (N(v) ∪ N(w))` satisfy `6 * #W = n`,
`6 * #R = n`, `u ∈ W`, and every vertex in `R` is adjacent to every vertex in `W`. -/
theorem IsTight.commonNeighbors_and_nonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTight G) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    6 * #(G.neighborFinset v ∩ G.neighborFinset w) = Fintype.card V ∧
      6 * #(Finset.univ \ (G.neighborFinset v ∪ G.neighborFinset w)) = Fintype.card V ∧
      u ∈ G.neighborFinset v ∩ G.neighborFinset w ∧
      ∀ r ∈ Finset.univ \ (G.neighborFinset v ∪ G.neighborFinset w),
        ∀ u' ∈ G.neighborFinset v ∩ G.neighborFinset w, G.Adj r u' := by
  have huW : u ∈ G.neighborFinset v ∩ G.neighborFinset w :=
    mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr huv.symm,
      (mem_neighborFinset _ _ _).mpr huw.symm⟩
  have hW_ne : #(G.neighborFinset v ∩ G.neighborFinset w) ≠ 0 :=
    (Finset.card_pos.mpr ⟨u, huW⟩).ne'
  have hW6 : 6 * #(G.neighborFinset v ∩ G.neighborFinset w) = Fintype.card V :=
    (hG.2.2 v w hvw).resolve_left hW_ne
  have hR_card : #(Finset.univ \ (G.neighborFinset v ∪ G.neighborFinset w)) =
      #(G.neighborFinset v ∩ G.neighborFinset w) := by
    have hunion : #(G.neighborFinset v ∪ G.neighborFinset w) +
        #(G.neighborFinset v ∩ G.neighborFinset w) = Fintype.card V := by
      rw [Finset.card_union_add_card_inter, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree]
      have hv := hG.1 v
      have hw := hG.1 w
      omega
    have hsdiff : #(Finset.univ \ (G.neighborFinset v ∪ G.neighborFinset w)) +
        #(G.neighborFinset v ∪ G.neighborFinset w) = Fintype.card V := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have hle := Finset.card_le_univ (G.neighborFinset v ∪ G.neighborFinset w)
      omega
    omega
  refine ⟨hW6, by rw [hR_card, hW6], huW, fun r hr u' hu' ↦ ?_⟩
  obtain ⟨-, hr_not⟩ := mem_sdiff.mp hr
  rw [mem_union, mem_neighborFinset, mem_neighborFinset, not_or] at hr_not
  obtain ⟨hvr, hwr⟩ := hr_not
  obtain ⟨hu'v, hu'w⟩ := mem_inter.mp hu'
  rw [mem_neighborFinset] at hu'v hu'w
  have hru' : r ≠ u' := fun h ↦ hvr (h ▸ hu'v)
  have hrv : r ≠ v := fun h ↦ hwr (h ▸ hvw.symm)
  have hrw : r ≠ w := fun h ↦ hvr (h ▸ hvw)
  have hr_not_tri : r ∉ ({u', v, w} : Finset V) := by simp [hru', hrv, hrw]
  have hcnt := hG.adj_count_one_or_two_of_triangle hu'v.symm hu'w.symm hvw r hr_not_tri
  have hsub : {u', v, w} ∩ G.neighborFinset r ⊆ {u'} := fun z hz ↦ by
    obtain ⟨hz1, hz2⟩ := mem_inter.mp hz
    rw [mem_neighborFinset] at hz2
    simp only [mem_insert, mem_singleton] at hz1 ⊢
    rcases hz1 with rfl | rfl | rfl
    · rfl
    · exact absurd hz2.symm hvr
    · exact absurd hz2.symm hwr
  by_contra hnru'
  have hemp : {u', v, w} ∩ G.neighborFinset r = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    have hzu' : z = u' := mem_singleton.mp (hsub hz)
    exact hnru' (hzu' ▸ (mem_neighborFinset _ _ _).mp (mem_inter.mp hz).2)
  rw [hemp, Finset.card_empty] at hcnt
  omega

private noncomputable def ySet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b c : V) : Finset V :=
  Finset.univ \ (G.neighborFinset b ∪ G.neighborFinset c)

private noncomputable def xSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b c : V) : Finset V :=
  (G.neighborFinset b ∩ G.neighborFinset c).erase a

private def crossEdgeCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ∑ a ∈ A, #(B ∩ G.neighborFinset a)

private lemma crossEdgeCount_symm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    crossEdgeCount G A B = crossEdgeCount G B A := by
  simp only [crossEdgeCount]
  have hL : ∀ a : V, #(B ∩ G.neighborFinset a) = ∑ b ∈ B, if G.Adj a b then 1 else 0 := fun a ↦ by
    rw [← Finset.card_filter]
    congr 1; ext b; simp [mem_neighborFinset]
  have hR : ∀ b : V, #(A ∩ G.neighborFinset b) = ∑ a ∈ A, if G.Adj a b then 1 else 0 := fun b ↦ by
    rw [← Finset.card_filter]
    congr 1; ext a; simp [mem_neighborFinset, G.adj_comm]
  simp_rw [hL, hR]
  exact Finset.sum_comm

private lemma ySet_comm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b c : V) :
    ySet G b c = ySet G c b := by
  simp [ySet, Finset.union_comm]

private lemma triangle_ySet_edge_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTight G)
    (hall : ∀ x y : V, G.Adj x y → 0 < #(G.neighborFinset x ∩ G.neighborFinset y))
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    crossEdgeCount G (ySet G b c) (ySet G a c) + crossEdgeCount G (ySet G b c) (ySet G a b) =
      (Fintype.card V / 6) ^ 2 := by
  set β := Fintype.card V / 6
  obtain ⟨hW6, hR6, haW, hRW⟩ := hG.commonNeighbors_and_nonNeighbors hab hac hbc
  have hYa_card : #(ySet G b c) = β := by dsimp only [ySet]; omega
  have hXa_card : #(xSet G a b c) = β - 1 := by
    dsimp only [xSet]
    rw [card_erase_of_mem haW]
    omega
  have hβ_pos : 1 ≤ β := by
    have : 0 < #(G.neighborFinset b ∩ G.neighborFinset c) := Finset.card_pos.mpr ⟨a, haW⟩
    omega
  have hYb_adj_b : ∀ z ∈ ySet G a c, G.Adj z b := fun z hz ↦ by
    have h := (hG.commonNeighbors_and_nonNeighbors hab.symm hbc hac).2.2.2 z hz b
      (hG.commonNeighbors_and_nonNeighbors hab.symm hbc hac).2.2.1
    exact h
  have hYc_adj_c : ∀ z ∈ ySet G a b, G.Adj z c := fun z hz ↦ by
    have h := (hG.commonNeighbors_and_nonNeighbors hac.symm hbc.symm hab).2.2.2 z hz c
      (hG.commonNeighbors_and_nonNeighbors hac.symm hbc.symm hab).2.2.1
    exact h
  have hstep : ∀ y ∈ ySet G b c,
      #(ySet G a c ∩ G.neighborFinset y) + #(ySet G a b ∩ G.neighborFinset y) = β := by
    intro y hy
    have hyn_b : ¬ G.Adj b y := by
      have hm := (mem_sdiff.mp hy).2
      rw [mem_union, mem_neighborFinset, mem_neighborFinset, not_or] at hm
      exact hm.1
    have hyn_c : ¬ G.Adj c y := by
      have hm := (mem_sdiff.mp hy).2
      rw [mem_union, mem_neighborFinset, mem_neighborFinset, not_or] at hm
      exact hm.2
    have hya : G.Adj y a := hRW y hy a haW
    have hyXa : xSet G a b c ⊆ G.neighborFinset y := fun x hx ↦
      (mem_neighborFinset _ _ _).mpr (hRW y hy x (mem_of_mem_erase hx))
    have hNay_card : #(G.neighborFinset a ∩ G.neighborFinset y) = β := by
      have hpos := hall a y hya.symm
      rcases hG.2.2 a y hya.symm with h0 | h6
      · omega
      · omega
    have hpart : G.neighborFinset y =
        insert a (xSet G a b c) ∪ (G.neighborFinset a ∩ G.neighborFinset y) ∪
          ((ySet G a c ∩ G.neighborFinset y) ∪ (ySet G a b ∩ G.neighborFinset y)) := by
      ext z
      simp only [mem_union, mem_insert, mem_inter, mem_neighborFinset]
      refine ⟨fun hyz ↦ ?_, ?_⟩
      · by_cases hza : z = a
        · exact Or.inl (Or.inl (Or.inl hza))
        · by_cases haz : G.Adj a z
          · exact Or.inl (Or.inr ⟨haz, hyz⟩)
          · by_cases hx : z ∈ xSet G a b c
            · exact Or.inl (Or.inl (Or.inr hx))
            · have hzb : z ≠ b := fun h ↦ hyn_b (h ▸ hyz.symm)
              have hzc : z ≠ c := fun h ↦ hyn_c (h ▸ hyz.symm)
              have hz_not : z ∉ ({a, b, c} : Finset V) := by simp [hza, hzb, hzc]
              have hcnt := hG.adj_count_one_or_two_of_triangle hab hac hbc z hz_not
              rw [card_inter_triple_neighborFinset_eq hab hac hbc z] at hcnt
              have h0a : (if G.Adj a z then 1 else 0) = 0 := by simp [haz]
              rw [h0a, zero_add] at hcnt
              by_cases hbz : G.Adj b z
              · by_cases hcz : G.Adj c z
                · exact absurd (mem_erase.mpr ⟨hza, mem_inter.mpr
                    ⟨(mem_neighborFinset _ _ _).mpr hbz, (mem_neighborFinset _ _ _).mpr hcz⟩⟩) hx
                · right; left
                  exact ⟨mem_sdiff.mpr ⟨mem_univ z, by simp [mem_neighborFinset, haz, hcz]⟩, hyz⟩
              · by_cases hcz : G.Adj c z
                · right; right
                  exact ⟨mem_sdiff.mpr ⟨mem_univ z, by simp [mem_neighborFinset, haz, hbz]⟩, hyz⟩
                · simp [hbz, hcz] at hcnt
      · rintro (((rfl | hx) | ⟨-, hyz⟩) | ⟨-, hyz⟩ | ⟨-, hyz⟩)
        · exact hya
        · exact (mem_neighborFinset _ _ _).mp (hyXa hx)
        · exact hyz
        · exact hyz
        · exact hyz
    have ha_not_Xa : a ∉ xSet G a b c := notMem_erase a _
    have hdisj1 : Disjoint (insert a (xSet G a b c)) (G.neighborFinset a ∩ G.neighborFinset y) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨haz, _⟩ := mem_inter.mp hz2
      rw [mem_neighborFinset] at haz
      rcases mem_insert.mp hz1 with rfl | hzXa
      · exact G.loopless.irrefl z haz
      · have hzbc := mem_inter.mp (mem_of_mem_erase hzXa)
        have hza : z ≠ a := ne_of_mem_erase hzXa
        have hbz : G.Adj b z := (mem_neighborFinset G b z).mp hzbc.1
        have hcz : G.Adj c z := (mem_neighborFinset G c z).mp hzbc.2
        have hzb : z ≠ b := fun h ↦ G.loopless.irrefl b (h ▸ hbz)
        have hzc : z ≠ c := fun h ↦ G.loopless.irrefl c (h ▸ hcz)
        have hcnt :=
          hG.adj_count_one_or_two_of_triangle hab hac hbc z (by simp [hza, hzb, hzc])
        rw [card_inter_triple_neighborFinset_eq hab hac hbc z] at hcnt
        simp [haz, hbz, hcz] at hcnt
    have hdisj2 : Disjoint (insert a (xSet G a b c) ∪ (G.neighborFinset a ∩ G.neighborFinset y))
        ((ySet G a c ∩ G.neighborFinset y) ∪ (ySet G a b ∩ G.neighborFinset y)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hzn_a : ¬ G.Adj a z := by
        rcases mem_union.mp hz2 with hzYb | hzYc
        · have hm := (mem_sdiff.mp (mem_inter.mp hzYb).1).2
          rw [mem_union, mem_neighborFinset, mem_neighborFinset, not_or] at hm
          exact hm.1
        · have hm := (mem_sdiff.mp (mem_inter.mp hzYc).1).2
          rw [mem_union, mem_neighborFinset, mem_neighborFinset, not_or] at hm
          exact hm.1
      rcases mem_union.mp hz1 with hz1' | hz2'
      · rcases mem_insert.mp hz1' with rfl | hzXa
        · rcases mem_union.mp hz2 with hzYb | hzYc
          · have hm := (mem_sdiff.mp (mem_inter.mp hzYb).1).2
            rw [mem_union, mem_neighborFinset, mem_neighborFinset, not_or] at hm
            exact hm.2 hac.symm
          · have hm := (mem_sdiff.mp (mem_inter.mp hzYc).1).2
            rw [mem_union, mem_neighborFinset, mem_neighborFinset, not_or] at hm
            exact hm.2 hab.symm
        · have hzbc := mem_inter.mp (mem_of_mem_erase hzXa)
          rw [mem_neighborFinset, mem_neighborFinset] at hzbc
          rcases mem_union.mp hz2 with hzYb | hzYc
          · have hm := (mem_sdiff.mp (mem_inter.mp hzYb).1).2
            rw [mem_union, mem_neighborFinset, mem_neighborFinset, not_or] at hm
            exact hm.2 hzbc.2
          · have hm := (mem_sdiff.mp (mem_inter.mp hzYc).1).2
            rw [mem_union, mem_neighborFinset, mem_neighborFinset, not_or] at hm
            exact hm.2 hzbc.1
      · exact hzn_a ((mem_neighborFinset _ _ _).mp (mem_inter.mp hz2').1)
    have hdisj3 : Disjoint (ySet G a c ∩ G.neighborFinset y) (ySet G a b ∩ G.neighborFinset y) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hzb : G.Adj z b := hYb_adj_b z (mem_inter.mp hz1).1
      have hm := (mem_sdiff.mp (mem_inter.mp hz2).1).2
      rw [mem_union, mem_neighborFinset, mem_neighborFinset, not_or] at hm
      exact hm.2 hzb.symm
    have hcard_y : #(G.neighborFinset y) = 3 * β := by
      rw [card_neighborFinset_eq_degree]
      have hy_deg := hG.1 y
      omega
    have hsum_y := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_union_of_disjoint hdisj3, card_insert_of_notMem ha_not_Xa,
      hXa_card, hNay_card, hcard_y] at hsum_y
    omega
  rw [crossEdgeCount, crossEdgeCount, ← Finset.sum_add_distrib, Finset.sum_congr rfl hstep,
    Finset.sum_const, hYa_card, smul_eq_mul, sq]

/-- **Parity lemma**: if `G` is tight and every edge lies in at least one triangle, then
`12 ∣ Fintype.card V`. -/
theorem IsTight.twelve_dvd_card_of_forall_edge_triangle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTight G)
    (hall : ∀ u v : V, G.Adj u v → 0 < #(G.neighborFinset u ∩ G.neighborFinset v)) :
    12 ∣ Fintype.card V := by
  obtain ⟨u, v, w, huv, huw, hvw⟩ := exists_triangle_vertices hG.2.1
  have eq1 := triangle_ySet_edge_sum hG hall huv huw hvw
  have eq2 := triangle_ySet_edge_sum hG hall huv.symm hvw huw
  have eq3 := triangle_ySet_edge_sum hG hall huw.symm hvw.symm huv
  rw [ySet_comm G v u] at eq2
  rw [ySet_comm G w v, ySet_comm G w u] at eq3
  rw [crossEdgeCount_symm G (ySet G u w) (ySet G v w)] at eq2
  rw [crossEdgeCount_symm G (ySet G u v) (ySet G v w),
    crossEdgeCount_symm G (ySet G u v) (ySet G u w)] at eq3
  set β := Fintype.card V / 6
  have h2dvd_sq : 2 ∣ β ^ 2 := by
    refine ⟨crossEdgeCount G (ySet G v w) (ySet G u w), ?_⟩
    omega
  have h2dvd : 2 ∣ β := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd_sq
  obtain ⟨k, hk⟩ := h2dvd
  obtain ⟨m, hm⟩ := hG.six_dvd_card
  refine ⟨k, ?_⟩
  omega

end TightGraphs

/-! ### 3. Unbalanced Triangle Lifts (Section 3.3, Proposition `\label{prop:triangle-lift}`) -/

section TriangleLift

variable {V : Type*}

/-- Vertex weight function for the unbalanced triangle lift along a triangle `T`: weight `t + 1` on
`T` and `t` off `T`. -/
def triangleLiftWeight [DecidableEq V] (T : Finset V) (t : ℕ) (v : V) : ℕ :=
  if v ∈ T then t + 1 else t

/-- Definitional unfolding of `SimpleGraph.SpectralBook.triangleLiftWeight`. -/
theorem triangleLiftWeight_def [DecidableEq V] (T : Finset V) (t : ℕ) (v : V) :
    triangleLiftWeight T t v = if v ∈ T then t + 1 else t :=
  rfl

/-- Evaluation of `triangleLiftWeight` on a vertex inside `T`. -/
@[simp, grind =]
theorem triangleLiftWeight_of_mem [DecidableEq V] {T : Finset V} {t : ℕ} {v : V} (hv : v ∈ T) :
    triangleLiftWeight T t v = t + 1 := by
  simp [triangleLiftWeight_def, hv]

/-- Evaluation of `triangleLiftWeight` on a vertex outside `T`. -/
@[simp, grind =]
theorem triangleLiftWeight_of_notMem [DecidableEq V] {T : Finset V} {t : ℕ} {v : V} (hv : v ∉ T) :
    triangleLiftWeight T t v = t := by
  simp [triangleLiftWeight_def, hv]

/-- The unbalanced triangle lift of `F` along `T` with parameter `t`, blowing up `T` by `t + 1`
and all other vertices by `t`. -/
def triangleLift [DecidableEq V] (F : SimpleGraph V) (T : Finset V) (t : ℕ) :
    SimpleGraph ((v : V) × Fin (triangleLiftWeight T t v)) :=
  blowUp F (triangleLiftWeight T t)

/-- Definitional unfolding of `SimpleGraph.SpectralBook.triangleLift`. -/
theorem triangleLift_def [DecidableEq V] (F : SimpleGraph V) (T : Finset V) (t : ℕ) :
    triangleLift F T t = blowUp F (triangleLiftWeight T t) :=
  rfl

/-- Decidability of adjacency in `triangleLift F T t`. -/
instance instDecidableRelTriangleLiftAdj [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (T : Finset V) (t : ℕ) :
    DecidableRel (triangleLift F T t).Adj :=
  instDecidableRelBlowUpAdj F (triangleLiftWeight T t)

/-- Adjacency in `triangleLift F T t` holds iff the base vertices are adjacent in `F`. -/
@[simp, grind =]
theorem triangleLift_adj [DecidableEq V] {F : SimpleGraph V} {T : Finset V} {t : ℕ}
    {x y : (v : V) × Fin (triangleLiftWeight T t v)} :
    (triangleLift F T t).Adj x y ↔ F.Adj x.1 y.1 :=
  Iff.rfl

private lemma turanGraph_two_isBipartite (n : ℕ) : (turanGraph n 2).IsBipartite := by
  refine ⟨Coloring.mk (fun v ↦ ⟨v.1 % 2, Nat.mod_lt v.1 zero_lt_two⟩) ?_⟩
  intro u v huv heq
  exact huv (congrArg Fin.val heq)

private lemma adjSpectralRadius_turanGraph_two_le (n : ℕ) :
    (turanGraph n 2).adjSpectralRadius ≤ (n : ℝ) / 2 := by
  have hbip := (turanGraph_two_isBipartite n).adjSpectralRadius_le_sqrt_div_two_mul
  rw [Fintype.card_fin] at hbip
  have hmul : 4 * ((n / 2) * ((n + 1) / 2)) ≤ n ^ 2 := by
    have hrem : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases hrem with h0 | h1
    · have h1' : (n + 1) / 2 = n / 2 := by omega
      have h2' : n = 2 * (n / 2) := by omega
      rw [h1']
      nlinarith
    · have h1' : (n + 1) / 2 = n / 2 + 1 := by omega
      have h2' : n = 2 * (n / 2) + 1 := by omega
      rw [h1']
      nlinarith
  have hreal : ((n / 2 : ℕ) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ ((n : ℝ) / 2) ^ 2 := by
    have hm : (4 : ℝ) * (((n / 2 : ℕ) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast hmul
    linarith
  exact hbip.trans ((Real.sqrt_le_sqrt hreal).trans_eq (Real.sqrt_sq (by positivity)))

private lemma dotProduct_adjMatrix_mulVec_one_eq_two_mul_edges {W : Type*} [Fintype W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    (1 : W → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (1 : W → ℝ)) = (2 * #G.edgeFinset : ℝ) := by
  have hrow : ∀ x : W, (G.adjMatrix ℝ *ᵥ (1 : W → ℝ)) x = (G.degree x : ℝ) := fun x ↦ by
    rw [adjMatrix_mulVec_apply]
    simp [card_neighborFinset_eq_degree]
  simp only [dotProduct, Pi.one_apply, one_mul, hrow]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma sum_triangleLiftWeight_over {V : Type*} [DecidableEq V] (s T : Finset V) (t : ℕ) :
    ∑ u ∈ s, triangleLiftWeight T t u = t * #s + #(s ∩ T) := by
  have hpt : ∀ u : V, triangleLiftWeight T t u = t + if u ∈ T then 1 else 0 := fun u ↦ by
    by_cases hu : u ∈ T <;> simp [hu]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm _ t]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1

private lemma card_inter_neighborFinset_triangleLift {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (T : Finset V) (t : ℕ)
    (x y : (v : V) × Fin (triangleLiftWeight T t v)) :
    #((triangleLift F T t).neighborFinset x ∩ (triangleLift F T t).neighborFinset y) =
      ∑ u ∈ F.neighborFinset x.1 ∩ F.neighborFinset y.1, triangleLiftWeight T t u :=
  card_inter_neighborFinset_blowUp F (triangleLiftWeight T t) x y

private lemma card_edgeFinset_triangleLift {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : IsTight F) {T : Finset V}
    (hT : F.IsNClique 3 T) (t : ℕ) :
    #(triangleLift F T t).edgeFinset =
      Fintype.card ((v : V) × Fin (triangleLiftWeight T t v)) ^ 2 / 4 + 1 := by
  set n := Fintype.card ((v : V) × Fin (triangleLiftWeight T t v))
  set N := Fintype.card V
  obtain ⟨β, hN⟩ := hF.six_dvd_card
  have hT_card : #T = 3 := hT.card_eq
  have hdeg_eq : ∀ v : V, F.degree v = 3 * β := fun v ↦ by have hv := hF.1 v; omega
  have hF_edges : #F.edgeFinset = 9 * β ^ 2 := by
    have h4 := hF.four_mul_card_edgeFinset
    rw [hN, show (6 * β) ^ 2 = 4 * (9 * β ^ 2) by ring] at h4; omega
  have hn_eq : n = N * t + 3 := by
    change Fintype.card ((v : V) × Fin (triangleLiftWeight T t v)) = N * t + 3
    rw [card_blowUp, sum_triangleLiftWeight_over, Finset.card_univ, Finset.univ_inter,
      hT_card, mul_comm t N]
  have h2G : 2 * #(triangleLift F T t).edgeFinset =
      ∑ u : V, triangleLiftWeight T t u *
        ∑ v ∈ F.neighborFinset u, triangleLiftWeight T t v :=
    two_mul_card_edgeFinset_blowUp F (triangleLiftWeight T t)
  have hinner : ∀ u : V, ∑ v ∈ F.neighborFinset u, triangleLiftWeight T t v =
      t * F.degree u + #(F.neighborFinset u ∩ T) := fun u ↦ by
    rw [sum_triangleLiftWeight_over, card_neighborFinset_eq_degree]
  simp_rw [hinner] at h2G
  have houter : ∀ u : V,
      triangleLiftWeight T t u * (t * F.degree u + #(F.neighborFinset u ∩ T)) =
        t * (t * F.degree u + #(F.neighborFinset u ∩ T)) +
          (if u ∈ T then t * F.degree u + #(F.neighborFinset u ∩ T) else 0) := fun u ↦ by
    by_cases hu : u ∈ T <;> simp [hu, add_mul]
  simp_rw [houter, Finset.sum_add_distrib, ← Finset.mul_sum] at h2G
  have hsum_deg : ∑ u : V, F.degree u = 18 * β ^ 2 := by
    rw [F.sum_degrees_eq_twice_card_edges, hF_edges]; ring
  have hsum_inter_all : ∑ u : V, #(F.neighborFinset u ∩ T) = 9 * β := by
    have hpt : ∀ u : V, #(F.neighborFinset u ∩ T) = ∑ v ∈ T, if F.Adj u v then 1 else 0 :=
      fun u ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext v; simp [mem_neighborFinset, and_comm]
    simp_rw [hpt]; rw [Finset.sum_comm]
    have hpt2 : ∀ v ∈ T, (∑ u : V, if F.Adj u v then 1 else 0) = F.degree v := fun v _ ↦ by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
      congr 1; ext u; simp [F.adj_comm]
    rw [Finset.sum_congr rfl hpt2, Finset.sum_congr rfl fun v _ ↦ hdeg_eq v,
      Finset.sum_const, hT_card, smul_eq_mul]; ring
  have hsum_T_val :
      (∑ u : V, if u ∈ T then t * F.degree u + #(F.neighborFinset u ∩ T) else 0) =
        t * (9 * β) + 6 := by
    have hflt : (∑ u : V, if u ∈ T then t * F.degree u + #(F.neighborFinset u ∩ T) else 0) =
        ∑ u ∈ T, (t * F.degree u + #(F.neighborFinset u ∩ T)) := by
      rw [← Finset.sum_filter]; congr 1; ext u; simp
    have hsum_deg_T : ∑ u ∈ T, F.degree u = 9 * β := by
      rw [Finset.sum_congr rfl fun u _ ↦ hdeg_eq u, Finset.sum_const, hT_card, smul_eq_mul]; ring
    have hsum_T_inter : ∑ u ∈ T, #(F.neighborFinset u ∩ T) = 6 := by
      have hpt : ∀ u ∈ T, #(F.neighborFinset u ∩ T) = 2 := fun u hu ↦ by
        have hset : F.neighborFinset u ∩ T = T.erase u := by
          ext v; simp only [mem_inter, mem_neighborFinset, mem_erase]
          exact ⟨fun ⟨huv, hv⟩ ↦ ⟨huv.ne.symm, hv⟩,
            fun ⟨hvu, hv⟩ ↦ ⟨hT.isClique hu hv hvu.symm, hv⟩⟩
        rw [hset, card_erase_of_mem hu, hT_card]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, hT_card, smul_eq_mul]
    rw [hflt, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_deg_T, hsum_T_inter]
  have hsum_main : ∑ i : V, (t * F.degree i + #(F.neighborFinset i ∩ T)) =
      t * (18 * β ^ 2) + 9 * β := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_deg, hsum_inter_all]
  rw [hsum_T_val, hsum_main] at h2G
  have hG_edges : #(triangleLift F T t).edgeFinset = 9 * β ^ 2 * t ^ 2 + 9 * β * t + 3 :=
    Nat.eq_of_mul_eq_mul_left zero_lt_two (by rw [h2G]; ring)
  have hdiv4 : n ^ 2 / 4 = 9 * β ^ 2 * t ^ 2 + 9 * β * t + 2 := by
    rw [show n = 6 * β * t + 3 by rw [hn_eq]; change Fintype.card V * t + 3 = _; rw [hN]]
    rw [show (6 * β * t + 3) ^ 2 = 4 * (9 * β ^ 2 * t ^ 2 + 9 * β * t + 2) + 1 by ring]
    omega
  omega

private lemma bookSize_triangleLift {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : IsTight F) {T : Finset V}
    (hT : F.IsNClique 3 T) (t : ℕ) :
    (triangleLift F T t).bookSize =
      Fintype.card ((v : V) × Fin (triangleLiftWeight T t v)) / 6 + 1 := by
  set G := triangleLift F T t
  set n := Fintype.card ((v : V) × Fin (triangleLiftWeight T t v))
  obtain ⟨β, hN⟩ := hF.six_dvd_card
  have hn_eq : n = Fintype.card V * t + 3 := by
    change Fintype.card ((v : V) × Fin (triangleLiftWeight T t v)) = Fintype.card V * t + 3
    rw [card_blowUp, sum_triangleLiftWeight_over, Finset.card_univ, Finset.univ_inter,
      hT.card_eq, mul_comm t _]
  have hdiv6 : n / 6 = β * t := by rw [hn_eq, hN, mul_assoc]; omega
  rw [hdiv6]
  refine le_antisymm ?_ ?_
  · rw [bookSize_def]
    refine Finset.sup_le fun p hp ↦ ?_
    have hadj : F.Adj p.1.1 p.2.1 := triangleLift_adj.mp (mem_filter.mp hp).2
    change #(G.neighborFinset p.1 ∩ G.neighborFinset p.2) ≤ β * t + 1
    rw [card_inter_neighborFinset_triangleLift, sum_triangleLiftWeight_over]
    set D := F.neighborFinset p.1.1 ∩ F.neighborFinset p.2.1
    have hD_le : #D ≤ β := by
      rcases hF.2.2 p.1.1 p.2.1 hadj with h0 | h6
      · change #D = 0 at h0; omega
      · change 6 * #D = Fintype.card V at h6; omega
    have hDT_le : #(D ∩ T) ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
      obtain ⟨haD, haT⟩ := mem_inter.mp ha; obtain ⟨hbD, hbT⟩ := mem_inter.mp hb
      obtain ⟨hpa, hqa⟩ := mem_inter.mp haD; obtain ⟨hpb, hqb⟩ := mem_inter.mp hbD
      rw [mem_neighborFinset] at hpa hqa hpb hqb
      have hcl2 : F.IsNClique 2 {a, b} :=
        isNClique_insert_of_adj (isNClique_singleton.mpr rfl) fun x hx ↦ by
          rw [mem_singleton.mp hx]; exact hT.isClique haT hbT hab
      have hcl3 : F.IsNClique 3 (insert p.2.1 {a, b}) :=
        isNClique_insert_of_adj hcl2 fun x hx ↦ by
          rcases mem_insert.mp hx with rfl | hx
          · exact hqa
          · rw [mem_singleton.mp hx]; exact hqb
      have hcl4 : F.IsNClique 4 (insert p.1.1 (insert p.2.1 {a, b})) :=
        isNClique_insert_of_adj hcl3 fun x hx ↦ by
          rcases mem_insert.mp hx with rfl | hx
          · exact hadj
          · rcases mem_insert.mp hx with rfl | hx
            · exact hpa
            · rw [mem_singleton.mp hx]; exact hpb
      exact hF.cliqueFree_four _ hcl4
    nlinarith
  · obtain ⟨a, b, c, hab, hac, hbc, hTabc⟩ := Finset.card_eq_three.mp hT.card_eq
    have hadj_ab : F.Adj a b := hT.isClique (hTabc ▸ by simp) (hTabc ▸ by simp) hab
    have hadj_ac : F.Adj a c := hT.isClique (hTabc ▸ by simp) (hTabc ▸ by simp) hac
    have hadj_bc : F.Adj b c := hT.isClique (hTabc ▸ by simp) (hTabc ▸ by simp) hbc
    have hbT : b ∈ T := hTabc ▸ by simp
    have hcT : c ∈ T := hTabc ▸ by simp
    have haT : a ∈ T := hTabc ▸ by simp
    let x : (v : V) × Fin (triangleLiftWeight T t v) := ⟨b, ⟨0, by simp [hbT]⟩⟩
    let y : (v : V) × Fin (triangleLiftWeight T t v) := ⟨c, ⟨0, by simp [hcT]⟩⟩
    have hle := card_inter_neighborFinset_le_bookSize
      (triangleLift_adj.mpr hadj_bc : G.Adj x y)
    change #(G.neighborFinset x ∩ G.neighborFinset y) ≤ G.bookSize at hle
    rw [card_inter_neighborFinset_triangleLift, sum_triangleLiftWeight_over] at hle
    set D := F.neighborFinset b ∩ F.neighborFinset c
    have haD : a ∈ D := mem_inter.mpr
      ⟨(mem_neighborFinset _ _ _).mpr hadj_ab.symm, (mem_neighborFinset _ _ _).mpr hadj_ac.symm⟩
    have hD_eq : #D = β := by
      have hpos := (Finset.card_pos.mpr ⟨a, haD⟩).ne'
      rcases hF.2.2 b c hadj_bc with h0 | h6
      · change #D = 0 at h0; exact absurd h0 hpos
      · change 6 * #D = Fintype.card V at h6; omega
    have haDT : 1 ≤ #(D ∩ T) := Finset.card_pos.mpr ⟨a, mem_inter.mpr ⟨haD, haT⟩⟩
    rw [hD_eq, mul_comm t β] at hle
    change β * t + #(D ∩ T) ≤ (triangleLift F T t).bookSize at hle
    omega

/-- **Triangle-lift properties**: if `F` is tight, `T` is a triangle of `F`, and `1 ≤ t`, then
the unbalanced triangle lift `G = triangleLift F T t` on `n` vertices satisfies
`n = |V(F)| * t + 3`, `e(G) = ⌊n^2 / 4⌋ + 1`, `bk(G) = ⌊n / 6⌋ + 1`, and `λ(T_{n,2}) < λ(G)`. -/
theorem triangleLift_properties {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : IsTight F) {T : Finset V}
    (hT : F.IsNClique 3 T) {t : ℕ} (ht : 1 ≤ t) :
    Fintype.card ((v : V) × Fin (triangleLiftWeight T t v)) = Fintype.card V * t + 3 ∧
      #(triangleLift F T t).edgeFinset =
        Fintype.card ((v : V) × Fin (triangleLiftWeight T t v)) ^ 2 / 4 + 1 ∧
      (triangleLift F T t).bookSize =
        Fintype.card ((v : V) × Fin (triangleLiftWeight T t v)) / 6 + 1 ∧
      (turanGraph (Fintype.card ((v : V) × Fin (triangleLiftWeight T t v))) 2).adjSpectralRadius <
        (triangleLift F T t).adjSpectralRadius := by
  set G := triangleLift F T t
  set n := Fintype.card ((v : V) × Fin (triangleLiftWeight T t v))
  obtain ⟨β, hN⟩ := hF.six_dvd_card
  have hβ_pos : 1 ≤ β := by
    have : 3 ≤ Fintype.card V := hT.card_eq ▸ Finset.card_le_univ T
    omega
  have hn_eq : n = Fintype.card V * t + 3 := by
    change Fintype.card ((v : V) × Fin (triangleLiftWeight T t v)) = Fintype.card V * t + 3
    rw [card_blowUp, sum_triangleLiftWeight_over, Finset.card_univ, Finset.univ_inter,
      hT.card_eq, mul_comm t _]
  have hedge_eq : #G.edgeFinset = n ^ 2 / 4 + 1 := card_edgeFinset_triangleLift hF hT t
  have hbook_eq : G.bookSize = n / 6 + 1 := bookSize_triangleLift hF hT t
  have hspec_lt : (turanGraph n 2).adjSpectralRadius < G.adjSpectralRadius := by
    have hn_pos : 0 < n := by
      rw [hn_eq, hN]
      exact Nat.add_pos_left (Nat.mul_pos (by omega) ht) 3
    have htur : (turanGraph n 2).adjSpectralRadius ≤ (n : ℝ) / 2 :=
      adjSpectralRadius_turanGraph_two_le n
    let ones : ((v : V) × Fin (triangleLiftWeight T t v)) → ℝ := fun _ ↦ 1
    have hne : ones ≠ 0 := by
      have : Nonempty ((v : V) × Fin (triangleLiftWeight T t v)) := Fintype.card_pos_iff.mp hn_pos
      obtain ⟨x₀⟩ := this
      exact Function.ne_iff.mpr ⟨x₀, by simp [ones]⟩
    have hdot1 : ones ⬝ᵥ ones = (n : ℝ) := by simp [dotProduct, ones, n]
    have hdot2 : ones ⬝ᵥ (G.adjMatrix ℝ *ᵥ ones) = (2 * #G.edgeFinset : ℝ) :=
      dotProduct_adjMatrix_mulVec_one_eq_two_mul_edges G
    have hG_ge : (2 * (#G.edgeFinset : ℝ)) / (n : ℝ) ≤ G.adjSpectralRadius := by
      refine G.le_adjSpectralRadius_of_dotProduct_mulVec hne ?_
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      rw [hdot1, hdot2, div_mul_cancel₀ _ hnR]
    have hlt_nat : n ^ 2 < 4 * #G.edgeFinset := by
      rw [hedge_eq]
      have hmod := Nat.div_add_mod (n ^ 2) 4
      have hlt4 : n ^ 2 % 4 < 4 := Nat.mod_lt (n ^ 2) (by decide)
      omega
    have hlt_real : (n : ℝ) / 2 < (2 * (#G.edgeFinset : ℝ)) / (n : ℝ) := by
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hmR : (n : ℝ) ^ 2 < 4 * (#G.edgeFinset : ℝ) := by exact_mod_cast hlt_nat
      rw [div_lt_div_iff₀ (by positivity) hnR]
      linarith
    exact htur.trans_lt (hlt_real.trans_le hG_ge)
  exact ⟨hn_eq, hedge_eq, hbook_eq, hspec_lt⟩

end TriangleLift

end SimpleGraph.SpectralBook
