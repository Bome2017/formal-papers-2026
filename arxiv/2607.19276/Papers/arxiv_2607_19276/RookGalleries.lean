module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hehui Wu, Ningyuan Yang, "A Chain-Level
   Borsuk--Ulam Obstruction Proof of Norine's Antipodal-Coloring Conjecture", arXiv:2607.19276v1
   (arXiv:2607.19276, https://arxiv.org/abs/2607.19276). Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.IntegralLattice.RootLatticeDecomp
public import Papers.arxiv_2607_19276.RookReduction

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Zero-Sum Roots and the Rook Gallery Rank Bound

This module formalizes zero-sum root vectors associated with off-diagonal label pairs in
`Omega` and establishes the rook-gallery rank bound (`arXiv:2607.19276v1`, Section 5.1) on
`EuclideanSpace.zeroSumHyperplane` under standard Lean axioms:

1. **Zero-sum roots**: `omegaRoot` maps `(a, b) : Omega K` to
   $e_a - e_b \in \mathrm{EuclideanSpace.zeroSumHyperplane}\ K$, with nonvanishing
   (`omegaRoot_ne_zero`), swap negation (`omegaRoot_swap`), and injectivity
   (`omegaRoot_injective`).
2. **Rook galleries**: `IsRookGallery` characterizes sequences `Fin m → Omega K`
   whose consecutive pairs share either their first or second coordinate, including galleries
   extracted from adjacent hypercube vertices under a `RookLabeling`.
3. **Gallery rank bound**: `finrank_span_rookGallery_le` proves that if a rook
   gallery of length $m \ge 1$ has $0$ in the convex hull of its root vectors, then the real
   span of its root vectors has dimension at most $m - 2$ (expressed cleanly as
   `Module.finrank ℝ ... + 2 ≤ m`).
4. **Sharpness and nontrivial witnesses**: explicit `Fin 4 → Omega 3` rook gallery whose root
   convex hull contains $0$ and achieves exact rank $2 = 4 - 2$, together with sharpness examples
   showing both the convex-hull condition and the rook-gallery condition are necessary.

## Main declarations

* `Papers.arxiv_2607_19276.omegaRoot`, `Papers.arxiv_2607_19276.omegaRoot_def`,
  `Papers.arxiv_2607_19276.coe_omegaRoot`, `Papers.arxiv_2607_19276.coe_omegaRoot_apply`,
  `Papers.arxiv_2607_19276.omegaRoot_ne_zero`, `Papers.arxiv_2607_19276.omegaRoot_swap`,
  `Papers.arxiv_2607_19276.omegaRoot_injective`
* `Papers.arxiv_2607_19276.IsRookGallery`, `Papers.arxiv_2607_19276.isRookGallery_def`,
  `Papers.arxiv_2607_19276.isRookGallery_iff`,
  `Papers.arxiv_2607_19276.RookLabeling.isRookGallery_of_adj`
* `Papers.arxiv_2607_19276.finrank_span_rookGallery_le`,
  `Papers.arxiv_2607_19276.finrank_span_rookGallery_le_sub`
* `Papers.arxiv_2607_19276.witnessRookGallery`,
  `Papers.arxiv_2607_19276.isRookGallery_witnessRookGallery`,
  `Papers.arxiv_2607_19276.zero_mem_convexHull_witnessRookGallery`,
  `Papers.arxiv_2607_19276.finrank_span_witnessRookGallery`

## Source correspondence

* `hypercube_coloring_topological.tex` (`arXiv:2607.19276v1`),
  Section 5.1:
  * : `Papers.arxiv_2607_19276.finrank_span_rookGallery_le` and
    `Papers.arxiv_2607_19276.finrank_span_rookGallery_le_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19276

open SimpleGraph EuclideanSpace

/-! ### 1. Zero-Sum Roots of Off-Diagonal Pairs -/

section OmegaRoot

/-- The zero-sum root vector $e_a - e_b$ in `EuclideanSpace.zeroSumHyperplane K` associated
with an off-diagonal pair `p = (a, b) : Omega K`. -/
noncomputable def omegaRoot {K : ℕ} (p : Omega K) : zeroSumHyperplane K :=
  ⟨EuclideanSpace.single p.1.1 (1 : ℝ) - EuclideanSpace.single p.1.2 (1 : ℝ), by
    rw [mem_zeroSumHyperplane_iff]
    simp [Finset.sum_sub_distrib, EuclideanSpace.single, PiLp.single_apply]⟩

/-- Definitional expansion of `omegaRoot` in `EuclideanSpace ℝ (Fin K)`. -/
theorem omegaRoot_def {K : ℕ} (p : Omega K) :
    (omegaRoot p : EuclideanSpace ℝ (Fin K)) =
      EuclideanSpace.single p.1.1 (1 : ℝ) - EuclideanSpace.single p.1.2 (1 : ℝ) := rfl

/-- Coercion of `omegaRoot p` to `EuclideanSpace ℝ (Fin K)`. -/
@[simp, grind =]
theorem coe_omegaRoot {K : ℕ} (p : Omega K) :
    (omegaRoot p : EuclideanSpace ℝ (Fin K)) =
      EuclideanSpace.single p.1.1 (1 : ℝ) - EuclideanSpace.single p.1.2 (1 : ℝ) := rfl

/-- Coordinate evaluation of `omegaRoot p` at index `j : Fin K`. -/
theorem coe_omegaRoot_apply {K : ℕ} (p : Omega K) (j : Fin K) :
    (omegaRoot p : EuclideanSpace ℝ (Fin K)) j =
      (if j = p.1.1 then (1 : ℝ) else 0) - (if j = p.1.2 then 1 else 0) := by
  simp [coe_omegaRoot, EuclideanSpace.single, PiLp.single_apply]

/-- Every root vector `omegaRoot p` is nonzero. -/
theorem omegaRoot_ne_zero {K : ℕ} (p : Omega K) : omegaRoot p ≠ 0 := by
  intro h
  have hval := congrArg (fun z : zeroSumHyperplane K ↦
    (z : EuclideanSpace ℝ (Fin K)) p.1.1) h
  have hne : p.1.1 ≠ p.1.2 := p.2
  simp [hne] at hval

/-- Swapping the coordinates of `p : Omega K` negates `omegaRoot p`. -/
@[simp]
theorem omegaRoot_swap {K : ℕ} (p : Omega K) : omegaRoot p.swap = -omegaRoot p := by
  apply Subtype.ext
  simp [coe_omegaRoot, Omega.val_swap, neg_sub]

/-- `omegaRoot` is injective on `Omega K`. -/
theorem omegaRoot_injective {K : ℕ} : Function.Injective (omegaRoot (K := K)) := by
  intro p q hpq
  have h1 := congrArg (fun z : zeroSumHyperplane K ↦
    (z : EuclideanSpace ℝ (Fin K)) p.1.1) hpq
  have h2 := congrArg (fun z : zeroSumHyperplane K ↦
    (z : EuclideanSpace ℝ (Fin K)) p.1.2) hpq
  have hp : p.1.1 ≠ p.1.2 := p.2
  rw [coe_omegaRoot_apply, coe_omegaRoot_apply] at h1 h2
  have h1' : (1 : ℝ) = (if p.1.1 = q.1.1 then 1 else 0) - (if p.1.1 = q.1.2 then 1 else 0) := by
    simpa [hp] using h1
  have h2' : (-1 : ℝ) = (if p.1.2 = q.1.1 then 1 else 0) - (if p.1.2 = q.1.2 then 1 else 0) := by
    simpa [hp.symm] using h2
  have ha : p.1.1 = q.1.1 := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h1'
    split_ifs at h1' <;> norm_num at h1'
  have hb : p.1.2 = q.1.2 := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h2'
    split_ifs at h2' <;> norm_num at h2'
  exact Omega.ext ha hb

@[simp]
theorem omegaRoot_eq_iff {K : ℕ} (p q : Omega K) : omegaRoot p = omegaRoot q ↔ p = q :=
  omegaRoot_injective.eq_iff

end OmegaRoot

/-! ### 2. Rook Galleries and the Rank Bound -/

/-- A sequence `g : Fin m → Omega K` is a **rook gallery** if every two consecutive pairs share
either their first coordinate or their second coordinate. -/
def IsRookGallery {K m : ℕ} (g : Fin m → Omega K) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < m) →
    (g ⟨i, by omega⟩).1.1 = (g ⟨i + 1, hi⟩).1.1 ∨
    (g ⟨i, by omega⟩).1.2 = (g ⟨i + 1, hi⟩).1.2

/-- Definitional unfolding of `IsRookGallery`. -/
theorem isRookGallery_def {K m : ℕ} (g : Fin m → Omega K) :
    IsRookGallery g ↔ ∀ i : ℕ, (hi : i + 1 < m) →
      (g ⟨i, by omega⟩).1.1 = (g ⟨i + 1, hi⟩).1.1 ∨
      (g ⟨i, by omega⟩).1.2 = (g ⟨i + 1, hi⟩).1.2 := Iff.rfl

@[simp, grind =]
theorem isRookGallery_iff {K m : ℕ} (g : Fin m → Omega K) :
    IsRookGallery g ↔ ∀ i : ℕ, (hi : i + 1 < m) →
      (g ⟨i, by omega⟩).1.1 = (g ⟨i + 1, hi⟩).1.1 ∨
      (g ⟨i, by omega⟩).1.2 = (g ⟨i + 1, hi⟩).1.2 := Iff.rfl

/-- Applying a `RookLabeling` to a sequence of vertices whose consecutive terms are adjacent in
`hypercubeGraph N` produces a rook gallery. -/
theorem RookLabeling.isRookGallery_of_adj {N r m : ℕ} (q : RookLabeling N r)
    {v : Fin m → (Fin N → Bool)}
    (hv : ∀ i : ℕ, (hi : i + 1 < m) → (hypercubeGraph N).Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) :
    IsRookGallery (fun i ↦ q (v i)) :=
  fun i hi ↦ q.rook_adj (hv i hi)

section RankBound

private lemma span_omegaRoot_finrank_add_one_le_card {K m : ℕ} (hm : 1 ≤ m)
    (g : Fin m → Omega K) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ omegaRoot (g i))) + 1 ≤
      ((Finset.univ.image fun i : Fin m ↦ (g i).1.1) ∪
        (Finset.univ.image fun i : Fin m ↦ (g i).1.2)).card := by
  let a : Fin m → Fin K := fun i ↦ (g i).1.1
  let b : Fin m → Fin K := fun i ↦ (g i).1.2
  let S : Finset (Fin K) := Finset.univ.image a ∪ Finset.univ.image b
  have ha_mem (i : Fin m) : a i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have hb_mem (i : Fin m) : b i ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
  let L : (S → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin K) :=
    { toFun := fun f ↦ WithLp.toLp 2 fun k ↦ if hk : k ∈ S then f ⟨k, hk⟩ else 0
      map_add' := fun f₁ f₂ ↦ by
        apply PiLp.ext
        intro k
        by_cases hk : k ∈ S <;> simp [hk]
      map_smul' := fun c f ↦ by
        apply PiLp.ext
        intro k
        by_cases hk : k ∈ S <;> simp [hk] }
  have hL_inj : Function.Injective L := by
    intro f₁ f₂ h
    ext s
    have hs := congrArg (fun z : EuclideanSpace ℝ (Fin K) ↦ z s.1) h
    simpa [L, s.2] using hs
  let sumMap : (S → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∑ s : S, f s
      map_add' := fun f₁ f₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by simp [Finset.mul_sum] }
  have hrange : LinearMap.range sumMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    let s₀ : S := ⟨a ⟨0, hm⟩, ha_mem ⟨0, hm⟩⟩
    refine ⟨Pi.single s₀ c, ?_⟩
    simp [sumMap]
  have hrk := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hrange, finrank_top, Module.finrank_self ℝ, Module.finrank_fintype_fun_eq_card ℝ,
    Fintype.card_coe] at hrk
  have hspan_le :
      Submodule.span ℝ (Set.range fun i ↦ (omegaRoot (g i) : EuclideanSpace ℝ (Fin K))) ≤
        (LinearMap.ker sumMap).map L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    let rVec : S → ℝ :=
      fun s ↦ (if s.1 = a i then 1 else 0) - (if s.1 = b i then 1 else 0)
    refine ⟨rVec, ?_, ?_⟩
    · change (∑ s : S, ((if s.1 = a i then (1 : ℝ) else 0) - if s.1 = b i then 1 else 0)) = 0
      rw [Finset.sum_sub_distrib]
      let sa : S := ⟨a i, ha_mem i⟩
      let sb : S := ⟨b i, hb_mem i⟩
      have h1 : ∑ s : S, (if s.1 = a i then (1 : ℝ) else 0) = 1 := by
        have heq : ∀ s : S, (if s.1 = a i then (1 : ℝ) else 0) = if s = sa then 1 else 0 :=
          fun s ↦ by simp [sa, Subtype.ext_iff]
        simp_rw [heq]
        simp
      have h2 : ∑ s : S, (if s.1 = b i then (1 : ℝ) else 0) = 1 := by
        have heq : ∀ s : S, (if s.1 = b i then (1 : ℝ) else 0) = if s = sb then 1 else 0 :=
          fun s ↦ by simp [sb, Subtype.ext_iff]
        simp_rw [heq]
        simp
      rw [h1, h2, sub_self]
    · apply PiLp.ext
      intro k
      rw [coe_omegaRoot_apply]
      dsimp [L, rVec]
      by_cases hk : k ∈ S
      · simp [hk, a, b]
      · have hka : k ≠ a i := fun h ↦ hk (h ▸ ha_mem i)
        have hkb : k ≠ b i := fun h ↦ hk (h ▸ hb_mem i)
        simp [hk, hka, hkb, a, b]
  have hmap_sub :
      (Submodule.span ℝ (Set.range fun i ↦ omegaRoot (g i))).map (zeroSumHyperplane K).subtype =
        Submodule.span ℝ (Set.range fun i ↦ (omegaRoot (g i) : EuclideanSpace ℝ (Fin K))) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hfin_eq₁ :
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ omegaRoot (g i))) =
        Module.finrank ℝ
          (Submodule.span ℝ (Set.range fun i ↦ (omegaRoot (g i) : EuclideanSpace ℝ (Fin K)))) := by
    rw [← hmap_sub]
    exact (Submodule.equivMapOfInjective (zeroSumHyperplane K).subtype
      Subtype.val_injective _).finrank_eq
  have hfin_eq₂ :
      Module.finrank ℝ ((LinearMap.ker sumMap).map L) =
        Module.finrank ℝ (LinearMap.ker sumMap) :=
    (Submodule.equivMapOfInjective L hL_inj _).finrank_eq.symm
  have hmono := Submodule.finrank_mono hspan_le
  rw [hfin_eq₂] at hmono
  change Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ omegaRoot (g i))) + 1 ≤ S.card
  rw [hfin_eq₁]
  omega

private lemma split_graph_card_le_of_isRookGallery {K m : ℕ} (hm : 1 ≤ m)
    {g : Fin m → Omega K} (hg : IsRookGallery g) :
    ((Finset.univ.image fun i : Fin m ↦ (g i).1.1) ∪
        (Finset.univ.image fun i : Fin m ↦ (g i).1.2)).card +
      ((Finset.univ.image fun i : Fin m ↦ (g i).1.1) ∩
        (Finset.univ.image fun i : Fin m ↦ (g i).1.2)).card ≤ m + 1 := by
  classical
  let a : Fin m → Fin K := fun i ↦ (g i).1.1
  let b : Fin m → Fin K := fun i ↦ (g i).1.2
  let A : Finset (Fin K) := Finset.univ.image a
  let B : Finset (Fin K) := Finset.univ.image b
  have ha_mem (i : Fin m) : a i ∈ A := Finset.mem_image_of_mem a (Finset.mem_univ i)
  have hb_mem (i : Fin m) : b i ∈ B := Finset.mem_image_of_mem b (Finset.mem_univ i)
  let V := ↥A ⊕ ↥B
  let G : SimpleGraph V :=
    { Adj := fun x y ↦ ∃ i : Fin m,
        (x = Sum.inl ⟨a i, ha_mem i⟩ ∧ y = Sum.inr ⟨b i, hb_mem i⟩) ∨
        (y = Sum.inl ⟨a i, ha_mem i⟩ ∧ x = Sum.inr ⟨b i, hb_mem i⟩)
      symm := ⟨fun _ _ ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩
      loopless := ⟨fun _ ⟨i, h⟩ ↦ by
        rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact Sum.inl_ne_inr (h₁.symm.trans h₂)⟩ }
  have hadj_i (i : Fin m) : G.Adj (Sum.inl ⟨a i, ha_mem i⟩) (Sum.inr ⟨b i, hb_mem i⟩) :=
    ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have hreach_inl : ∀ k : ℕ, (hk : k < m) →
      G.Reachable (Sum.inl ⟨a ⟨0, hm⟩, ha_mem ⟨0, hm⟩⟩)
        (Sum.inl ⟨a ⟨k, hk⟩, ha_mem ⟨k, hk⟩⟩) := by
    intro k
    induction k with
    | zero => intro hk; exact Reachable.refl _
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      rcases hg k hk with hfst | hsnd
      · have heq : (Sum.inl ⟨a ⟨k, by omega⟩, ha_mem ⟨k, by omega⟩⟩ : V) =
            Sum.inl ⟨a ⟨k + 1, hk⟩, ha_mem ⟨k + 1, hk⟩⟩ := by
          congr 1; exact Subtype.ext hfst
        exact heq ▸ ih'
      · have h1 : G.Adj (Sum.inl ⟨a ⟨k, by omega⟩, ha_mem ⟨k, by omega⟩⟩)
            (Sum.inr ⟨b ⟨k, by omega⟩, hb_mem ⟨k, by omega⟩⟩) := hadj_i ⟨k, by omega⟩
        have h2 : G.Adj (Sum.inl ⟨a ⟨k + 1, hk⟩, ha_mem ⟨k + 1, hk⟩⟩)
            (Sum.inr ⟨b ⟨k + 1, hk⟩, hb_mem ⟨k + 1, hk⟩⟩) := hadj_i ⟨k + 1, hk⟩
        have heq_r : (Sum.inr ⟨b ⟨k, by omega⟩, hb_mem ⟨k, by omega⟩⟩ : V) =
            Sum.inr ⟨b ⟨k + 1, hk⟩, hb_mem ⟨k + 1, hk⟩⟩ := by
          congr 1; exact Subtype.ext hsnd
        have hstep : G.Reachable (Sum.inl ⟨a ⟨k, by omega⟩, ha_mem ⟨k, by omega⟩⟩)
            (Sum.inl ⟨a ⟨k + 1, hk⟩, ha_mem ⟨k + 1, hk⟩⟩) :=
          h1.reachable.trans (heq_r ▸ h2.symm.reachable)
        exact ih'.trans hstep
  have hconn : G.Connected := by
    have hroot : ∀ x : V, G.Reachable (Sum.inl ⟨a ⟨0, hm⟩, ha_mem ⟨0, hm⟩⟩) x := by
      rintro (⟨s, hs⟩ | ⟨s, hs⟩)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
        exact hreach_inl i.val i.isLt
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
        exact (hreach_inl i.val i.isLt).trans (hadj_i i).reachable
    have : Nonempty V := ⟨Sum.inl ⟨a ⟨0, hm⟩, ha_mem ⟨0, hm⟩⟩⟩
    exact ⟨fun x y ↦ (hroot x).symm.trans (hroot y)⟩
  have hvert := hconn.card_vert_le_card_edgeSet_add_one
  let edgeOf : Fin m → Sym2 V :=
    fun i ↦ s(Sum.inl ⟨a i, ha_mem i⟩, Sum.inr ⟨b i, hb_mem i⟩)
  have hedge_sub : G.edgeFinset ⊆ Finset.univ.image edgeOf := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj_xy : G.Adj x y := he
      obtain ⟨i, h⟩ := hadj_xy
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
  have hedge_card : G.edgeFinset.card ≤ m :=
    (Finset.card_le_card hedge_sub).trans
      ((Finset.card_image_le).trans_eq (Fintype.card_fin m))
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    Nat.card_eq_fintype_card, ← edgeFinset_card] at hvert
  dsimp only [A, B, a, b] at hvert
  rw [Finset.card_union_add_card_inter]
  exact hvert.trans (Nat.add_le_add_right hedge_card 1)

private lemma two_le_card_inter_of_zero_mem_convexHull {K m : ℕ} (g : Fin m → Omega K)
    (h0 : (0 : zeroSumHyperplane K) ∈ convexHull ℝ (Set.range fun i ↦ omegaRoot (g i))) :
    2 ≤ ((Finset.univ.image fun i : Fin m ↦ (g i).1.1) ∩
      (Finset.univ.image fun i : Fin m ↦ (g i).1.2)).card := by
  classical
  let a : Fin m → Fin K := fun i ↦ (g i).1.1
  let b : Fin m → Fin K := fun i ↦ (g i).1.2
  let A : Finset (Fin K) := Finset.univ.image a
  let B : Finset (Fin K) := Finset.univ.image b
  rw [convexHull_range_eq_exists_affineCombination] at h0
  obtain ⟨s, w, hw_nonneg, hw_sum, haff⟩ := h0
  let lam : Fin m → ℝ := fun i ↦ if i ∈ s then w i else 0
  have hlam_nonneg (i : Fin m) : 0 ≤ lam i := by
    dsimp [lam]
    split_ifs with hi
    · exact hw_nonneg i hi
    · exact le_refl 0
  have hlam_sum : ∑ i : Fin m, lam i = 1 := by
    dsimp [lam]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hw_sum
  have hlam_vec : ∑ i : Fin m, lam i • omegaRoot (g i) = 0 := by
    have hlin := Finset.affineCombination_eq_linear_combination s (fun i ↦ omegaRoot (g i)) w hw_sum
    rw [hlin] at haff
    dsimp [lam]
    have hite : ∀ i : Fin m, (if i ∈ s then w i else 0) • omegaRoot (g i) =
        if i ∈ s then w i • omegaRoot (g i) else 0 := fun i ↦ by
      split_ifs <;> simp
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    exact haff
  have hflow (k : Fin K) :
      (∑ i : Fin m, if a i = k then lam i else 0) =
        ∑ i : Fin m, if b i = k then lam i else 0 := by
    have hcoord := congrArg (fun z : zeroSumHyperplane K ↦
      (z : EuclideanSpace ℝ (Fin K)) k) hlam_vec
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, PiLp.zero_apply,
      coe_omegaRoot_apply] at hcoord
    have hterm (i : Fin m) :
        lam i * ((if k = (g i).1.1 then (1 : ℝ) else 0) - (if k = (g i).1.2 then 1 else 0)) =
          (if a i = k then lam i else 0) - (if b i = k then lam i else 0) := by
      have hfa : (k = (g i).1.1) ↔ (a i = k) := eq_comm
      have hfb : (k = (g i).1.2) ↔ (b i = k) := eq_comm
      simp only [hfa, hfb]
      by_cases ha : a i = k <;> by_cases hb : b i = k <;> simp [ha, hb]
    simp_rw [hterm] at hcoord
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hcoord
    exact hcoord
  have hex_pos : ∃ i₀ : Fin m, 0 < lam i₀ := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ i : Fin m, lam i = 0 := fun i ↦ le_antisymm (hnone i) (hlam_nonneg i)
    have hsum0 : ∑ i : Fin m, lam i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
    rw [hlam_sum] at hsum0
    norm_num at hsum0
  obtain ⟨i₀, hi₀⟩ := hex_pos
  have hex_a_of_b : ∀ i : Fin m, 0 < lam i → ∃ j : Fin m, a j = b i ∧ 0 < lam j := by
    intro i hi
    have hpos_rhs : 0 < ∑ j : Fin m, if b j = b i then lam j else 0 := by
      have hsingle : lam i ≤ ∑ j : Fin m, if b j = b i then lam j else 0 := by
        refine Finset.single_le_sum (f := fun j ↦ if b j = b i then lam j else 0)
          (fun j _ ↦ by split_ifs <;> simp [hlam_nonneg j]) (Finset.mem_univ i) |>.trans_eq' ?_
        simp
      exact lt_of_lt_of_le hi hsingle
    rw [← hflow (b i)] at hpos_rhs
    by_contra hnone
    push Not at hnone
    have hle0 : ∑ j : Fin m, (if a j = b i then lam j else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ ↦ ?_
      split_ifs with haj
      · exact hnone j haj
      · exact le_refl 0
    exact not_lt_of_ge hle0 hpos_rhs
  let s₁ : Fin K := b i₀
  obtain ⟨i₁, hi₁_eq, hi₁_pos⟩ := hex_a_of_b i₀ hi₀
  let s₂ : Fin K := b i₁
  obtain ⟨i₂, hi₂_eq, -⟩ := hex_a_of_b i₁ hi₁_pos
  have hs₁_mem : s₁ ∈ A ∩ B := Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr ⟨i₁, Finset.mem_univ i₁, hi₁_eq⟩,
      Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩⟩
  have hs₂_mem : s₂ ∈ A ∩ B := Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr ⟨i₂, Finset.mem_univ i₂, hi₂_eq⟩,
      Finset.mem_image.mpr ⟨i₁, Finset.mem_univ i₁, rfl⟩⟩
  have hne : s₁ ≠ s₂ := by
    change b i₀ ≠ b i₁
    rw [← hi₁_eq]
    exact (g i₁).2
  have hsub : ({s₁, s₂} : Finset (Fin K)) ⊆ A ∩ B := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hs₁_mem
    · rw [Finset.mem_singleton.mp hs']; exact hs₂_mem
  have hpair : ({s₁, s₂} : Finset (Fin K)).card = 2 := Finset.card_pair hne
  exact hpair ▸ Finset.card_le_card hsub

/-- **Rook-gallery rank bound.** If `g : Fin m → Omega K` is a
rook gallery of length `1 ≤ m` such that `0` lies in the convex hull of its root vectors, then
the real span of `{omegaRoot (g i) | i : Fin m}` has dimension at most `m - 2`, expressed as
`Module.finrank ℝ ... + 2 ≤ m`. -/
theorem finrank_span_rookGallery_le {K m : ℕ} (hm : 1 ≤ m) {g : Fin m → Omega K}
    (hg : IsRookGallery g)
    (h0 : (0 : zeroSumHyperplane K) ∈ convexHull ℝ (Set.range fun i ↦ omegaRoot (g i))) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ omegaRoot (g i))) + 2 ≤ m := by
  have h1 := span_omegaRoot_finrank_add_one_le_card hm g
  have h2 := split_graph_card_le_of_isRookGallery hm hg
  have h3 := two_le_card_inter_of_zero_mem_convexHull g h0
  omega

/-- Subtracted form of `finrank_span_rookGallery_le`. -/
theorem finrank_span_rookGallery_le_sub {K m : ℕ} (hm : 1 ≤ m) {g : Fin m → Omega K}
    (hg : IsRookGallery g)
    (h0 : (0 : zeroSumHyperplane K) ∈ convexHull ℝ (Set.range fun i ↦ omegaRoot (g i))) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ omegaRoot (g i))) ≤ m - 2 := by
  have h := finrank_span_rookGallery_le hm hg h0
  omega

end RankBound

/-! ### 3. Concrete Nontrivial and Sharpness Witnesses -/

section Witnesses

/-- Concrete rook gallery `![(0, 1), (0, 2), (1, 2), (1, 0)]` of length `4` in `Omega 3`. -/
def witnessRookGallery : Fin 4 → Omega 3 :=
  ![ Omega.mk 0 1 (by decide),
     Omega.mk 0 2 (by decide),
     Omega.mk 1 2 (by decide),
     Omega.mk 1 0 (by decide) ]

/-- `witnessRookGallery` is a valid rook gallery. -/
theorem isRookGallery_witnessRookGallery : IsRookGallery witnessRookGallery := by
  intro i hi
  rcases i with _ | _ | _ | i
  · left; rfl
  · right; rfl
  · left; rfl
  · omega

/-- The convex hull of the roots of `witnessRookGallery` contains `0`. -/
theorem zero_mem_convexHull_witnessRookGallery :
    (0 : zeroSumHyperplane 3) ∈
      convexHull ℝ (Set.range fun i ↦ omegaRoot (witnessRookGallery i)) := by
  let w : Fin 4 → ℝ := ![1 / 2, 0, 0, 1 / 2]
  refine mem_convexHull_of_exists_fintype w (fun i ↦ omegaRoot (witnessRookGallery i)) ?_ ?_
    (fun i ↦ ⟨i, rfl⟩) ?_
  · intro i
    fin_cases i <;> norm_num [w]
  · simp [Fin.sum_univ_four, w]; norm_num
  · apply Subtype.ext
    ext k
    simp only [Fin.sum_univ_four]
    fin_cases k <;> simp [w, witnessRookGallery]

/-- Sharpness witness: the root span of `witnessRookGallery` has exact `finrank` equal to
`2 = 4 - 2`, matching the upper bound of `finrank_span_rookGallery_le`. -/
theorem finrank_span_witnessRookGallery :
    Module.finrank ℝ
      (Submodule.span ℝ (Set.range fun i ↦ omegaRoot (witnessRookGallery i))) = 2 := by
  have hle :
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ omegaRoot (witnessRookGallery i))) + 2 ≤
        4 :=
    finrank_span_rookGallery_le (by omega) isRookGallery_witnessRookGallery
      zero_mem_convexHull_witnessRookGallery
  let v : Fin 2 → zeroSumHyperplane 3 :=
    ![omegaRoot (witnessRookGallery 0), omegaRoot (witnessRookGallery 1)]
  have hv_indep : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrArg (fun z : zeroSumHyperplane 3 ↦
      (z : EuclideanSpace ℝ (Fin 3)) 1) hc
    have h2 := congrArg (fun z : zeroSumHyperplane 3 ↦
      (z : EuclideanSpace ℝ (Fin 3)) 2) hc
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul,
      WithLp.ofLp_smul, PiLp.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero,
      PiLp.zero_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one, coe_omegaRoot_apply,
      witnessRookGallery, Omega.val_mk] at h1 h2
    have hc0 : c 0 = 0 := by norm_num at h1; linarith
    have hc1 : c 1 = 0 := by norm_num at h2; linarith
    fin_cases i <;> assumption
  have hv_le : Submodule.span ℝ (Set.range v) ≤
      Submodule.span ℝ (Set.range fun i ↦ omegaRoot (witnessRookGallery i)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  have hge : 2 ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ omegaRoot (witnessRookGallery i))) := by
    have hfin_v : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = 2 := by
      rw [finrank_span_eq_card hv_indep, Fintype.card_fin]
    exact hfin_v ▸ Submodule.finrank_mono hv_le
  omega

/-- Negative sharpness witness for the convex-hull hypothesis: `![(0, 1), (0, 2)]` is a rook
gallery of length `2` whose root span has `finrank` `2`, showing `0 ∈ convexHull ...` cannot be
dropped from `finrank_span_rookGallery_le`. -/
theorem sharpness_not_zero_mem_convexHull :
    ∃ g : Fin 2 → Omega 3, IsRookGallery g ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ omegaRoot (g i))) = 2 := by
  let g : Fin 2 → Omega 3 := ![Omega.mk 0 1 (by decide), Omega.mk 0 2 (by decide)]
  refine ⟨g, fun i hi ↦ ?_, ?_⟩
  · rcases i with _ | i
    · left; rfl
    · omega
  · have hg_indep : LinearIndependent ℝ (fun i ↦ omegaRoot (g i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h1 := congrArg (fun z : zeroSumHyperplane 3 ↦
        (z : EuclideanSpace ℝ (Fin 3)) 1) hc
      have h2 := congrArg (fun z : zeroSumHyperplane 3 ↦
        (z : EuclideanSpace ℝ (Fin 3)) 2) hc
      simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul,
        WithLp.ofLp_smul, PiLp.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero,
        PiLp.zero_apply, coe_omegaRoot_apply, g] at h1 h2
      have hc0 : c 0 = 0 := by norm_num at h1; linarith
      have hc1 : c 1 = 0 := by norm_num at h2; linarith
      fin_cases i <;> assumption
    rw [finrank_span_eq_card hg_indep, Fintype.card_fin]

/-- Negative sharpness witness for the rook-gallery hypothesis: `![(0, 1), (1, 0), (2, 3)]` in
`Omega 4` contains `0` in its root convex hull yet has root `finrank` `2 > 3 - 2`, showing
`IsRookGallery g` cannot be dropped from `finrank_span_rookGallery_le`. -/
theorem sharpness_not_isRookGallery :
    ∃ g : Fin 3 → Omega 4, ¬ IsRookGallery g ∧
      (0 : zeroSumHyperplane 4) ∈ convexHull ℝ (Set.range fun i ↦ omegaRoot (g i)) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ omegaRoot (g i))) = 2 := by
  let g : Fin 3 → Omega 4 :=
    ![Omega.mk 0 1 (by decide), Omega.mk 1 0 (by decide), Omega.mk 2 3 (by decide)]
  refine ⟨g, fun hg ↦ ?_, ?_, ?_⟩
  · have hstep := hg 1 (by omega)
    rcases hstep with h1 | h2 <;> exact (by decide : ¬ ((1 : Fin 4) = 2 ∨ (0 : Fin 4) = 3))
      (by first | exact Or.inl h1 | exact Or.inr h2)
  · let w : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    refine mem_convexHull_of_exists_fintype w (fun i ↦ omegaRoot (g i)) ?_ ?_
      (fun i ↦ ⟨i, rfl⟩) ?_
    · intro i
      fin_cases i <;> norm_num [w]
    · simp [Fin.sum_univ_three, w]; norm_num
    · apply Subtype.ext
      ext k
      simp only [Fin.sum_univ_three]
      fin_cases k <;> simp [w, g]
  · have hle :
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ omegaRoot (g i))) ≤ 2 := by
      have hsub : Submodule.span ℝ (Set.range fun i ↦ omegaRoot (g i)) ≤
          Submodule.span ℝ (Set.range ![omegaRoot (g 0), omegaRoot (g 2)]) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩
        dsimp only
        fin_cases i
        · exact Submodule.subset_span ⟨0, rfl⟩
        · have hneg : omegaRoot (g 1) = -omegaRoot (g 0) := by
            apply Subtype.ext
            ext k
            fin_cases k <;> simp [g]
          change omegaRoot (g 1) ∈ Submodule.span ℝ (Set.range ![omegaRoot (g 0), omegaRoot (g 2)])
          rw [hneg]
          exact Submodule.neg_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        · exact Submodule.subset_span ⟨1, rfl⟩
      exact (Submodule.finrank_mono hsub).trans
        ((finrank_range_le_card ![omegaRoot (g 0), omegaRoot (g 2)]).trans_eq (Fintype.card_fin 2))
    let v : Fin 2 → zeroSumHyperplane 4 := ![omegaRoot (g 0), omegaRoot (g 2)]
    have hv_indep : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 := congrArg (fun z : zeroSumHyperplane 4 ↦
        (z : EuclideanSpace ℝ (Fin 4)) 0) hc
      have h2 := congrArg (fun z : zeroSumHyperplane 4 ↦
        (z : EuclideanSpace ℝ (Fin 4)) 2) hc
      simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul,
        WithLp.ofLp_smul, PiLp.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero,
        PiLp.zero_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one, coe_omegaRoot_apply,
        g, Omega.val_mk] at h0 h2
      have hc0 : c 0 = 0 := by norm_num at h0; linarith
      have hc1 : c 1 = 0 := by norm_num at h2; linarith
      fin_cases i <;> assumption
    have hv_le : Submodule.span ℝ (Set.range v) ≤
        Submodule.span ℝ (Set.range fun i ↦ omegaRoot (g i)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
    have hge : 2 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ omegaRoot (g i))) := by
      have hfin_v : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = 2 := by
        rw [finrank_span_eq_card hv_indep, Fintype.card_fin]
      exact hfin_v ▸ Submodule.finrank_mono hv_le
    omega

end Witnesses

end Papers.arxiv_2607_19276
