module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2608_24740.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import PaperLib.Combinatorics.HypergraphRegularity.HypergraphRemoval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Perm
import Papers.arxiv_2608_24740.BipartiteRegularity
import Papers.arxiv_2608_24740.GraphSparseRegularity

/-!
# Hypergraph Removal and Sparse $C_5$-Removal in $C_4$-Free Graphs (`arXiv:2608.24740v1`)

This module proves the two introductory removal lemmas stated in Section 1 of
Basu--Reiher--Rödl--Schacht (`arXiv:2608.24740v1`,
`sparse-removal.tex`) under standard Lean axioms:

- **Theorem 1.1 (`hypergraph_removal_lemma`)**: the unlabeled-copy formulation of the `k`-uniform
  hypergraph removal lemma for `k ≥ 2`.
- **Theorem 1.2 (`c4_free_c5_sparse_removal`)**: the Conlon--Fox--Sudakov--Zhao sparse $C_5$
  removal lemma for $C_4$-free graphs via Scott's sparse graph regularity lemma
  (`Papers.arxiv_2608_24740.GraphSparseRegularity`) and a $C_4$-free two-path $C_5$ counting
  lemma.

## Main declarations

- `Papers.arxiv_2608_24740.hypergraph_removal_lemma`: unlabeled `k`-uniform hypergraph removal
  lemma.
- `Papers.arxiv_2608_24740.c4_free_c5_sparse_removal`: sparse $C_5$-removal lemma in $C_4$-free
  graphs.

## Source correspondence

- Section 1 (`sparse-removal.tex`, lines 337–343):
  `hypergraph_removal_lemma`.
- Section 1 (`sparse-removal.tex`, lines 353–356):
  `c4_free_c5_sparse_removal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset
open TauCeti (UniformHypergraph)

/-! ### 1. Theorem 1.1: Unlabeled Hypergraph Removal Lemma -/

private lemma pow_le_two_pow_mul_descFactorial {n s : ℕ} (h : 2 * s ≤ n) :
    n ^ s ≤ 2 ^ s * n.descFactorial s := by
  induction s with
  | zero => simp only [pow_zero, Nat.descFactorial_zero, mul_one, le_rfl]
  | succ j ih =>
    rw [pow_succ, pow_succ, Nat.descFactorial_succ]
    exact (Nat.mul_le_mul (ih (by omega)) (by omega : n ≤ 2 * (n - j))).trans_eq (by ring)

private lemma choose_le_copyCount_of_edges_empty {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    {F : UniformHypergraph k U} (hF : F.edges = ∅) (H : UniformHypergraph k V) :
    (Fintype.card V).choose (Fintype.card U) ≤ copyCount F H := by
  classical
  rw [copyCount_def, ← Finset.card_univ (α := V),
    ← card_powersetCard (Fintype.card U) (Finset.univ : Finset V)]
  refine Finset.card_le_card_of_injOn (fun S ↦ (S, ∅)) (fun S hS ↦ ?_)
    (fun _ _ _ _ hEq ↦ congrArg Prod.fst hEq)
  obtain ⟨e⟩ := Fintype.card_eq.mp ((Fintype.card_coe S).trans (mem_powersetCard.mp hS).2).symm
  let f : U ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hf_hom : F.IsHom H f := by
    rw [UniformHypergraph.isHom_iff, hF]; intro edge hedge; exact False.elim (notMem_empty _ hedge)
  have himg_vert : Finset.univ.image (⇑f) = S := by
    ext v; simp only [mem_image, mem_univ, true_and]
    refine ⟨by rintro ⟨u, rfl⟩; exact (e u).2, fun hv ↦ ⟨e.symm ⟨v, hv⟩, ?_⟩⟩
    simp only [f, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      Function.Embedding.coe_subtype, Equiv.apply_symm_apply]
  refine mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ f, hf_hom⟩, ?_⟩
  simp only [himg_vert, hF, image_empty]

/-- **Theorem 1.1 (Hypergraph Removal Lemma)**: for every `k ≥ 2`, every finite `k`-uniform
hypergraph `F`, and every `ε > 0`, there exist `δ > 0` and `n₀ ≥ 1` such that every `k`-uniform
hypergraph `H` on `n ≥ n₀` vertices containing fewer than `δ * n ^ |U|` unlabeled copies of `F`
admits an `F`-free subhypergraph obtained by removing fewer than `ε * n ^ k` hyperedges. -/
theorem hypergraph_removal_lemma {k : ℕ} (hk : 2 ≤ k) {U : Type*} [Fintype U]
    (F : UniformHypergraph k U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ 1 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
        n₀ ≤ Fintype.card V →
        (copyCount F H : ℝ) < δ * (Fintype.card V : ℝ) ^ Fintype.card U →
        ∃ H' : UniformHypergraph k V, H'.edges ⊆ H.edges ∧
          (#(H.edges \ H'.edges) : ℝ) < ε * (Fintype.card V : ℝ) ^ k ∧
          ¬ F.Embeds H' := by
  by_cases hF : F.edges.Nonempty
  · obtain ⟨δ₀, hδ₀, hrem⟩ :=
      UniformHypergraph.hypergraph_removal (by omega : 1 ≤ k) F hF (half_pos hε)
    let fac : ℝ := ((Fintype.card U).factorial : ℝ)
    have hfac : 0 < fac := Nat.cast_pos.mpr (Nat.factorial_pos _)
    refine ⟨δ₀ / fac, 1, div_pos hδ₀ hfac, le_rfl, fun {V} _ _ H hn hlt ↦ ?_⟩
    have hinj : (F.injHomCount H : ℝ) ≤ δ₀ * (Fintype.card V : ℝ) ^ Fintype.card U := by
      have hle : (F.injHomCount H : ℝ) ≤ fac * (copyCount F H : ℝ) := by
        dsimp only [fac]; exact_mod_cast injHomCount_le_factorial_mul_copyCount F H
      have hmul := mul_lt_mul_of_pos_left hlt hfac
      rw [← mul_assoc, mul_div_cancel₀ _ hfac.ne'] at hmul; linarith
    obtain ⟨H', hsub, hdel, hfree⟩ := hrem H hinj
    have hnk_pos : 0 < (Fintype.card V : ℝ) ^ k :=
      pow_pos (Nat.cast_pos.mpr (by omega : 0 < Fintype.card V)) k
    exact ⟨H', hsub, hdel.trans_lt (by nlinarith), hfree⟩
  · have hF_empty : F.edges = ∅ := not_nonempty_iff_eq_empty.mp hF
    let s := Fintype.card U
    let K : ℕ := 2 ^ s * s.factorial
    have hK_pos : 0 < (K : ℝ) := by dsimp only [K]; positivity
    refine ⟨1 / (2 * (K : ℝ)), max 1 (2 * s), by positivity, le_max_left _ _,
      fun {V} _ _ H hn hlt ↦ ?_⟩
    exfalso
    set n := Fintype.card V
    have hn1 : 1 ≤ n := (le_max_left 1 (2 * s)).trans hn
    have hpow_le : n ^ s ≤ K * copyCount F H := by
      have h1 := pow_le_two_pow_mul_descFactorial ((le_max_right 1 (2 * s)).trans hn)
      rw [Nat.descFactorial_eq_factorial_mul_choose, show 2 ^ s * (s.factorial * n.choose s) =
        K * n.choose s by dsimp only [K]; ring] at h1
      exact h1.trans (Nat.mul_le_mul_left K (choose_le_copyCount_of_edges_empty hF_empty H))
    have hpow_leR : (n : ℝ) ^ s ≤ (K : ℝ) * (copyCount F H : ℝ) := by exact_mod_cast hpow_le
    have hns_pos : 0 < (n : ℝ) ^ s := pow_pos (Nat.cast_pos.mpr (by omega : 0 < n)) s
    have h := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * (K : ℝ))
    have hcancel : 2 * (K : ℝ) * (1 / (2 * (K : ℝ)) * (n : ℝ) ^ s) = (n : ℝ) ^ s := by
      field_simp [hK_pos.ne']
    linarith

/-! ### 2. Graph Edge-Count, Copy-Count, and Power Helpers -/

section Helpers

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow,
    show x * x ^ ((1 : ℝ) / 2) = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2) by rw [Real.rpow_one]]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · norm_num
  · rw [← Real.rpow_add hx_pos]; norm_num

private lemma rpow_five_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((5 : ℝ) / 2) = x ^ 2 * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · norm_num
  · rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]; norm_num

private lemma two_mul_card_edgeFinset_eq_bipEdgeCount_univ {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * #G.edgeFinset = bipEdgeCount G Finset.univ Finset.univ := by
  classical
  rw [bipEdgeCount_def]
  let D := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2
  have hmaps : ∀ p ∈ D, s(p.1, p.2) ∈ G.edgeFinset := fun p hp ↦ by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact (mem_filter.mp hp).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ e ∈ G.edgeFinset, #(D.filter fun p ↦ s(p.1, p.2) = e) = 2 := by
    intro e he; induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hEq : D.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨x, y⟩
      simp only [D, mem_filter, mem_product, mem_univ, true_and, Sym2.eq, Sym2.rel_iff',
        Prod.mk.injEq, Prod.swap_prod_mk, mem_insert, mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ he, Or.inl ⟨h1, h2⟩⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ he.symm, Or.inr ⟨h1, h2⟩⟩)⟩
    rw [hEq]; exact card_pair fun h ↦ he.ne (Prod.mk.inj h).1
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]

private lemma labelledCopyCount_le_factorial_mul_copyCount {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.labelledCopyCount H ≤ (Fintype.card W).factorial * G.copyCount H := by
  classical
  rw [SimpleGraph.copyCount_eq_card_image_copyToSubgraph, SimpleGraph.labelledCopyCount,
    ← Finset.card_univ (α := H.Copy G)]
  set A : Finset (H.Copy G) := Finset.univ
  refine Finset.card_le_mul_card_image A (Fintype.card W).factorial fun sub hsub ↦ ?_
  rcases mem_image.mp hsub with ⟨f₀, _, rfl⟩
  have hsurj : ∀ f ∈ A.filter (fun x : H.Copy G ↦ x.toSubgraph = f₀.toSubgraph),
      ∀ w : W, ∃ w' : W, f₀ w' = f w := fun f hf w ↦ by
    have hverts := congrArg SimpleGraph.Subgraph.verts (mem_filter.mp hf).2
    rcases (hverts ▸ ⟨w, trivial, rfl⟩ : f w ∈ f₀.toSubgraph.verts) with ⟨w', _, hw'⟩
    exact ⟨w', hw'⟩
  let σ : {f // f ∈ A.filter (fun x : H.Copy G ↦ x.toSubgraph = f₀.toSubgraph)} → Equiv.Perm W :=
    fun ⟨f, hf⟩ ↦
      let g : W → W := fun w ↦ Classical.choose (hsurj f hf w)
      have hg : ∀ w, f₀ (g w) = f w := fun w ↦ Classical.choose_spec (hsurj f hf w)
      Equiv.ofBijective g (Finite.injective_iff_bijective.mp fun w₁ w₂ hgw ↦
        f.injective ((hg w₁).symm.trans ((congrArg f₀ hgw).trans (hg w₂))))
  have hσ_inj : Function.Injective σ := fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hEq ↦ by
    ext w
    exact ((Classical.choose_spec (hsurj f₁ hf₁ w)).symm.trans
      (congrArg (fun p : Equiv.Perm W ↦ f₀ (p w)) hEq)).trans
        (Classical.choose_spec (hsurj f₂ hf₂ w))
  exact (Fintype.card_coe _).symm.trans_le
    ((Fintype.card_le_of_injective σ hσ_inj).trans_eq Fintype.card_perm)

end Helpers

/-! ### 3. Sparse $C_5$ Counting and Proof of Theorem 1.2 -/

section SparseC5Removal

private lemma lower_bound_bipEdgeCount_of_regular {V : Type*} {G : SimpleGraph V}
    {X Y X' Y' : Finset V} {m : ℕ} (hX : #X = m) (hY : #Y = m)
    {d₀ δ p : ℝ} (hδ0 : 0 < δ) (hδ_d : δ ≤ d₀ / 2) (hp : 0 < p) (hm : 1 ≤ m)
    (hdens : d₀ * p ≤ bipDensity G X Y) (hreg : IsSparseBipRegular G X Y δ p)
    (hX' : X' ⊆ X) (hY' : Y' ⊆ Y)
    (hcX : δ * (m : ℝ) ≤ (#X' : ℝ)) (hcY : δ * (m : ℝ) ≤ (#Y' : ℝ)) :
    (d₀ / 2) * p * (#X' : ℝ) * (#Y' : ℝ) ≤ (bipEdgeCount G X' Y' : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hXY_pos : 0 < (#X' : ℝ) * (#Y' : ℝ) :=
    mul_pos ((mul_pos hδ0 hm_pos).trans_le hcX) ((mul_pos hδ0 hm_pos).trans_le hcY)
  have habs :=
    (abs_le.mp (isSparseBipRegular_iff.mp hreg X' hX' Y' hY' (hX.symm ▸ hcX) (hY.symm ▸ hcY))).1
  have hlb : (d₀ / 2) * p ≤ bipDensity G X' Y' := by nlinarith only [habs, hdens, hδ_d, hp]
  rw [bipDensity_def] at hlb; rw [mul_assoc]; exact (le_div_iff₀ hXY_pos).mp hlb

private lemma two_path_heavy_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (SimpleGraph.cycleGraph 4).Free G)
    {t : ℕ} (P : EquitPart V t) (hm : 1 ≤ P.m) (hn1 : 1 ≤ Fintype.card V)
    (htm : (Fintype.card V : ℝ) / 2 ≤ (t : ℝ) * (P.m : ℝ))
    {d₀ δ γ : ℝ} (hd₀ : 0 < d₀) (hδ0 : 0 < δ) (hδ6 : δ ≤ 1 / 6) (hδ_d : δ ≤ d₀ / 2)
    (hγ : 0 < γ) {i₀ i₂ : Fin t} {M : Finset (Fin t)} (hM : γ * (t : ℝ) ≤ (#M : ℝ))
    (hregL : ∀ j ∈ M, d₀ * (1 / Real.sqrt (Fintype.card V : ℝ)) ≤
        bipDensity G (P.part i₀) (P.part j) ∧
      IsSparseBipRegular G (P.part i₀) (P.part j) δ (1 / Real.sqrt (Fintype.card V : ℝ)))
    (hregR : ∀ j ∈ M, d₀ * (1 / Real.sqrt (Fintype.card V : ℝ)) ≤
        bipDensity G (P.part j) (P.part i₂) ∧
      IsSparseBipRegular G (P.part j) (P.part i₂) δ (1 / Real.sqrt (Fintype.card V : ℝ)))
    {S₀ S₂ : Finset V} (hS₀ : S₀ ⊆ P.part i₀) (hS₂ : S₂ ⊆ P.part i₂) (hdisj : Disjoint S₀ S₂)
    (hcS₀ : δ * (P.m : ℝ) ≤ (#S₀ : ℝ)) (hcS₂ : δ * (P.m : ℝ) ≤ (#S₂ : ℝ)) :
    let U := M.biUnion P.part
    let Q : V → Finset V := fun v₀ ↦ S₂.filter fun v₂ ↦ ∃ v₁ ∈ U, G.Adj v₀ v₁ ∧ G.Adj v₁ v₂
    let η := γ * d₀ ^ 2 / 32
    η * (#S₀ : ℝ) ≤ (#(S₀.filter fun v₀ ↦ η * (#S₂ : ℝ) ≤ (#(Q v₀) : ℝ)) : ℝ) := by
  intro U Q η
  set n := Fintype.card V
  set p : ℝ := 1 / Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := div_pos one_pos (Real.sqrt_pos.mpr hn_pos)
  have hm_pos : (0 : ℝ) < (P.m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS₂_pos : 0 < (#S₂ : ℝ) := (mul_pos hδ0 hm_pos).trans_le hcS₂
  let L : V → Finset V := fun v₁ ↦ S₀.filter fun v₀ ↦ G.Adj v₀ v₁
  let R : V → Finset V := fun v₁ ↦ S₂.filter fun v₂ ↦ G.Adj v₁ v₂
  have hgood_j : ∀ j ∈ M, (P.m : ℝ) / 2 * (((d₀ / 2) * p * (#S₀ : ℝ)) *
      ((d₀ / 2) * p * (#S₂ : ℝ))) ≤ ∑ v₁ ∈ P.part j, (#(L v₁) : ℝ) * (#(R v₁) : ℝ) := by
    intro j hj
    let B_L := (P.part j).filter fun v₁ ↦ (#(L v₁) : ℝ) < (d₀ / 2) * p * (#S₀ : ℝ)
    let B_R := (P.part j).filter fun v₁ ↦ (#(R v₁) : ℝ) < (d₀ / 2) * p * (#S₂ : ℝ)
    have hBL : (#B_L : ℝ) < δ * (P.m : ℝ) := by
      by_contra hge; push Not at hge
      have hne : B_L.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hδ0 hm_pos).trans_le hge))
      have hlb := lower_bound_bipEdgeCount_of_regular (P.card_part i₀) (P.card_part j)
        hδ0 hδ_d hp_pos hm (hregL j hj).1 (hregL j hj).2 hS₀ (filter_subset _ _) hcS₀ hge
      have hub : (bipEdgeCount G S₀ B_L : ℝ) < (#B_L : ℝ) * ((d₀ / 2) * p * (#S₀ : ℝ)) := by
        rw [bipEdgeCount_sum_right, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
        exact sum_lt_sum_of_nonempty hne fun v₁ hv₁ ↦ by
          rw [bipEdgeCount_singleton_right]; exact (mem_filter.mp hv₁).2
      linarith
    have hBR : (#B_R : ℝ) < δ * (P.m : ℝ) := by
      by_contra hge; push Not at hge
      have hne : B_R.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hδ0 hm_pos).trans_le hge))
      have hlb := lower_bound_bipEdgeCount_of_regular (P.card_part j) (P.card_part i₂)
        hδ0 hδ_d hp_pos hm (hregR j hj).1 (hregR j hj).2 (filter_subset _ _) hS₂ hge hcS₂
      have hub : (bipEdgeCount G B_R S₂ : ℝ) < (#B_R : ℝ) * ((d₀ / 2) * p * (#S₂ : ℝ)) := by
        rw [bipEdgeCount_sum_left, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
        exact sum_lt_sum_of_nonempty hne fun v₁ hv₁ ↦ by
          rw [bipEdgeCount_singleton_left]; exact (mem_filter.mp hv₁).2
      linarith
    let Good := P.part j \ (B_L ∪ B_R)
    have hGood_card : (P.m : ℝ) / 2 ≤ (#Good : ℝ) := by
      have hsub : P.part j ⊆ Good ∪ (B_L ∪ B_R) := fun v hv ↦
        if hb : v ∈ B_L ∪ B_R then mem_union_right _ hb
        else mem_union_left _ (mem_sdiff.mpr ⟨hv, hb⟩)
      have h1 := (P.card_part j).symm.trans_le ((card_le_card hsub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)))
      have hc : (P.m : ℝ) ≤ (#Good : ℝ) + (#B_L : ℝ) + (#B_R : ℝ) := by
        exact_mod_cast (by omega : P.m ≤ #Good + #B_L + #B_R)
      nlinarith
    have hterm : ∀ v₁ ∈ Good, ((d₀ / 2) * p * (#S₀ : ℝ)) * ((d₀ / 2) * p * (#S₂ : ℝ)) ≤
        (#(L v₁) : ℝ) * (#(R v₁) : ℝ) := fun v₁ hv₁ ↦ by
      rcases mem_sdiff.mp hv₁ with ⟨hvP, hnot⟩
      exact mul_le_mul
        (le_of_not_gt fun h ↦ hnot (mem_union_left _ (mem_filter.mpr ⟨hvP, h⟩)))
        (le_of_not_gt fun h ↦ hnot (mem_union_right _ (mem_filter.mpr ⟨hvP, h⟩)))
        (by positivity) (by positivity)
    have hsum_good : (#Good : ℝ) * (((d₀ / 2) * p * (#S₀ : ℝ)) * ((d₀ / 2) * p * (#S₂ : ℝ))) ≤
        ∑ v₁ ∈ Good, (#(L v₁) : ℝ) * (#(R v₁) : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hterm
    exact (mul_le_mul_of_nonneg_right hGood_card (by positivity)).trans
      (hsum_good.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ by positivity))
  let Paths := U.sigma fun v₁ ↦ L v₁ ×ˢ R v₁
  have hPaths_lb : 2 * η * (#S₀ : ℝ) * (#S₂ : ℝ) ≤ (#Paths : ℝ) := by
    have hcard : (#Paths : ℝ) = ∑ j ∈ M, ∑ v₁ ∈ P.part j, (#(L v₁) : ℝ) * (#(R v₁) : ℝ) := by
      dsimp only [Paths, U]; rw [card_sigma, sum_biUnion (fun _ _ _ _ hne ↦ P.disj_parts hne)]
      simp only [card_product, Nat.cast_sum, Nat.cast_mul]
    have hsumM : (#M : ℝ) * ((P.m : ℝ) / 2 * (((d₀ / 2) * p * (#S₀ : ℝ)) *
        ((d₀ / 2) * p * (#S₂ : ℝ)))) ≤ (#Paths : ℝ) := by
      rw [hcard, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hgood_j
    have hp2 : 1 / 2 ≤ (t : ℝ) * (P.m : ℝ) * p ^ 2 := by
      dsimp only [p]; rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le, mul_one_div, le_div_iff₀ hn_pos]
      linarith
    have hm_ineq := mul_le_mul_of_nonneg_left hp2
      (by positivity : 0 ≤ (γ * d₀ ^ 2 / 8) * ((#S₀ : ℝ) * (#S₂ : ℝ)))
    have h2 : 2 * η * (#S₀ : ℝ) * (#S₂ : ℝ) ≤ (γ * (t : ℝ)) * ((P.m : ℝ) / 2 *
        (((d₀ / 2) * p * (#S₀ : ℝ)) * ((d₀ / 2) * p * (#S₂ : ℝ)))) := by
      dsimp only [η]; linarith
    exact h2.trans ((mul_le_mul_of_nonneg_right hM (by positivity)).trans hsumM)
  have hPaths_ub : #Paths ≤ #(S₀.sigma Q) := by
    have hcn := SimpleGraph.free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hfree
    refine card_le_card_of_injOn (fun x ↦ ⟨x.2.1, x.2.2⟩) (fun x hx ↦ ?_) (fun x hx y hy hEq ↦ ?_)
    · have hx1 := mem_sigma.mp hx
      have hx2 := mem_product.mp hx1.2
      exact mem_sigma.mpr ⟨(mem_filter.mp hx2.1).1, mem_filter.mpr ⟨(mem_filter.mp hx2.2).1,
        x.1, hx1.1, (mem_filter.mp hx2.1).2, (mem_filter.mp hx2.2).2⟩⟩
    · have h21 : x.2.1 = y.2.1 := (Sigma.mk.inj_iff.mp hEq).1
      have h22 : x.2.2 = y.2.2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      have hxL := (mem_product.mp (mem_sigma.mp hx).2).1
      have hxR := (mem_product.mp (mem_sigma.mp hx).2).2
      have hyL := (mem_product.mp (mem_sigma.mp hy).2).1
      have hyR := (mem_product.mp (mem_sigma.mp hy).2).2
      have hx0 : x.2.1 ∈ S₀ := (mem_filter.mp hxL).1
      have hx2 : x.2.2 ∈ S₂ := (mem_filter.mp hxR).1
      have hx_adj01 : G.Adj x.2.1 x.1 := (mem_filter.mp hxL).2
      have hx_adj12 : G.Adj x.1 x.2.2 := (mem_filter.mp hxR).2
      have hy_adj01 : G.Adj y.2.1 y.1 := (mem_filter.mp hyL).2
      have hy_adj12 : G.Adj y.1 y.2.2 := (mem_filter.mp hyR).2
      have hne02 : x.2.1 ≠ x.2.2 :=
        fun hEq ↦ Finset.disjoint_left.mp hdisj hx0 (hEq ▸ hx2)
      have hmem1 : x.1 ∈ G.neighborFinset x.2.1 ∩ G.neighborFinset x.2.2 :=
        mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x.2.1 x.1).mpr hx_adj01,
          (SimpleGraph.mem_neighborFinset G x.2.2 x.1).mpr hx_adj12.symm⟩
      have hmem2 : y.1 ∈ G.neighborFinset x.2.1 ∩ G.neighborFinset x.2.2 :=
        mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x.2.1 y.1).mpr
            (by rw [h21]; exact hy_adj01),
          (SimpleGraph.mem_neighborFinset G x.2.2 y.1).mpr
            (by rw [h22]; exact hy_adj12.symm)⟩
      exact Sigma.ext (Finset.card_le_one.mp (hcn hne02) x.1 hmem1 y.1 hmem2)
        (heq_of_eq (Prod.ext h21 h22))
  let S₀' := S₀.filter fun v₀ ↦ η * (#S₂ : ℝ) ≤ (#(Q v₀) : ℝ)
  have hQ_sum : (∑ v₀ ∈ S₀, (#(Q v₀) : ℝ)) ≤
      (#S₀' : ℝ) * (#S₂ : ℝ) + (#S₀ : ℝ) * (η * (#S₂ : ℝ)) := by
    rw [← sum_filter_add_sum_filter_not S₀ (fun v₀ ↦ η * (#S₂ : ℝ) ≤ (#(Q v₀) : ℝ))]
    have h1 : (∑ v₀ ∈ S₀', (#(Q v₀) : ℝ)) ≤ (#S₀' : ℝ) * (#S₂ : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun _ _ ↦ Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    have h2 : (∑ v₀ ∈ S₀.filter (fun v₀ ↦ ¬ η * (#S₂ : ℝ) ≤ (#(Q v₀) : ℝ)), (#(Q v₀) : ℝ)) ≤
        (#S₀ : ℝ) * (η * (#S₂ : ℝ)) :=
      ((sum_le_sum fun _ hv₀ ↦ le_of_not_ge (mem_filter.mp hv₀).2).trans_eq
        (by rw [sum_const, nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_filter_le _ _)) (by dsimp only [η]; positivity))
    linarith
  have hc : (#(S₀.sigma Q) : ℝ) = ∑ v₀ ∈ S₀, (#(Q v₀) : ℝ) := by rw [card_sigma, Nat.cast_sum]
  have htot := hPaths_lb.trans (((Nat.cast_le.mpr hPaths_ub).trans_eq hc).trans hQ_sum)
  exact le_of_mul_le_mul_right
    (by linarith : (η * (#S₀ : ℝ)) * (#S₂ : ℝ) ≤ (#S₀' : ℝ) * (#S₂ : ℝ)) hS₂_pos

private def mkFin5 {α : Type*} (x₀ x₁ x₂ x₃ x₄ : α) : Fin 5 → α := fun k ↦
  match k.1 with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃ | _ => x₄

private lemma cycleGraph_five_cases {u v : Fin 5} (h : (SimpleGraph.cycleGraph 5).Adj u v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) := by
  revert u v; decide

private lemma card_finset_le_labelledCopyCount {α V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (S : Finset α)
    (φ : {x // x ∈ S} → H.Copy G) (hφ : Function.Injective φ) :
    #S ≤ G.labelledCopyCount H := by
  classical
  rw [SimpleGraph.labelledCopyCount]
  exact (Fintype.card_coe S).symm.trans_le (Fintype.card_le_of_injective φ hφ)

private lemma labelledCopyCount_le_card_finset {α V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (S : Finset α)
    (ψ : H.Copy G → {x // x ∈ S}) (hψ : Function.Injective ψ) :
    G.labelledCopyCount H ≤ #S := by
  classical
  rw [SimpleGraph.labelledCopyCount]
  exact (Fintype.card_le_of_injective ψ hψ).trans_eq (Fintype.card_coe S)

private lemma mkFin5_is_copy {V : Type*} {G : SimpleGraph V} {A₀ U₁ A₂ A₃ U₄ : Finset V}
    (h01 : Disjoint A₀ U₁) (h02 : Disjoint A₀ A₂) (h03 : Disjoint A₀ A₃) (h04 : Disjoint A₀ U₄)
    (h12 : Disjoint U₁ A₂) (h13 : Disjoint U₁ A₃) (h14 : Disjoint U₁ U₄)
    (h23 : Disjoint A₂ A₃) (h24 : Disjoint A₂ U₄) (h34 : Disjoint A₃ U₄)
    {v₀ v₁ v₂ v₃ v₄ : V} (hv₀ : v₀ ∈ A₀) (hv₁ : v₁ ∈ U₁) (hv₂ : v₂ ∈ A₂) (hv₃ : v₃ ∈ A₃)
    (hv₄ : v₄ ∈ U₄) (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃)
    (e34 : G.Adj v₃ v₄) (e40 : G.Adj v₄ v₀) :
    ∃ c : (SimpleGraph.cycleGraph 5).Copy G, c 0 = v₀ ∧ c 2 = v₂ ∧ c 3 = v₃ := by
  classical
  let f := mkFin5 v₀ v₁ v₂ v₃ v₄
  have hadj : ∀ {u v : Fin 5}, (SimpleGraph.cycleGraph 5).Adj u v → G.Adj (f u) (f v) := by
    intro u v huv
    rcases cycleGraph_five_cases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e01
    · exact e01.symm
    · exact e12
    · exact e12.symm
    · exact e23
    · exact e23.symm
    · exact e34
    · exact e34.symm
    · exact e40
    · exact e40.symm
  let tag : V → ℕ := fun x ↦
    if x ∈ A₀ then 0 else if x ∈ U₁ then 1 else if x ∈ A₂ then 2 else if x ∈ A₃ then 3 else 4
  have htag : ∀ k : Fin 5, tag (f k) = k.1 := by
    have n10 : v₁ ∉ A₀ := Finset.disjoint_left.mp h01.symm hv₁
    have n20 : v₂ ∉ A₀ := Finset.disjoint_left.mp h02.symm hv₂
    have n21 : v₂ ∉ U₁ := Finset.disjoint_left.mp h12.symm hv₂
    have n30 : v₃ ∉ A₀ := Finset.disjoint_left.mp h03.symm hv₃
    have n31 : v₃ ∉ U₁ := Finset.disjoint_left.mp h13.symm hv₃
    have n32 : v₃ ∉ A₂ := Finset.disjoint_left.mp h23.symm hv₃
    have n40 : v₄ ∉ A₀ := Finset.disjoint_left.mp h04.symm hv₄
    have n41 : v₄ ∉ U₁ := Finset.disjoint_left.mp h14.symm hv₄
    have n42 : v₄ ∉ A₂ := Finset.disjoint_left.mp h24.symm hv₄
    have n43 : v₄ ∉ A₃ := Finset.disjoint_left.mp h34.symm hv₄
    intro k; fin_cases k <;> dsimp only [f, mkFin5, tag]
    · simp only [hv₀, ↓reduceIte]
    · simp only [n10, hv₁, ↓reduceIte]
    · simp only [n20, n21, hv₂, ↓reduceIte]
    · simp only [n30, n31, n32, hv₃, ↓reduceIte]
    · simp only [n40, n41, n42, n43, ↓reduceIte]
  refine ⟨⟨⟨f, fun h ↦ hadj h⟩, fun a b hEq ↦ Fin.ext ?_⟩, rfl, rfl, rfl⟩
  have hEq' : f a = f b := hEq
  rw [← htag a, ← htag b, hEq']

private lemma sparse_c5_counting_config {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hfree : (SimpleGraph.cycleGraph 4).Free G)
    {t : ℕ} (P : EquitPart V t) (hm : 1 ≤ P.m) (hn1 : 1 ≤ Fintype.card V)
    (htm : (Fintype.card V : ℝ) / 2 ≤ (t : ℝ) * (P.m : ℝ))
    {d₀ δ γ : ℝ} (hd₀ : 0 < d₀) (hγ : 0 < γ) (hδ0 : 0 < δ)
    (hδ6 : δ ≤ 1 / 6) (hδ_d : δ ≤ d₀ / 2) (hδ_η : δ ≤ (γ * d₀ ^ 2 / 32) / 3)
    {i₀ i₂ i₃ : Fin t} {A₀ A₂ A₃ : Finset V}
    (hA₀ : A₀ ⊆ P.part i₀) (hA₂ : A₂ ⊆ P.part i₂) (hA₃ : A₃ ⊆ P.part i₃)
    (hd02 : Disjoint A₀ A₂) (hd03 : Disjoint A₀ A₃) (hd23 : Disjoint A₂ A₃)
    (hcA₀ : (P.m : ℝ) / 3 ≤ (#A₀ : ℝ)) (hcA₂ : (P.m : ℝ) / 3 ≤ (#A₂ : ℝ))
    (hcA₃ : (P.m : ℝ) / 3 ≤ (#A₃ : ℝ))
    {M₁ M₄ : Finset (Fin t)} (hdM : Disjoint M₁ M₄)
    (hcM₁ : γ * (t : ℝ) ≤ (#M₁ : ℝ)) (hcM₄ : γ * (t : ℝ) ≤ (#M₄ : ℝ))
    (hM₁_ne : ∀ j ∈ M₁, j ≠ i₀ ∧ j ≠ i₂ ∧ j ≠ i₃)
    (hM₄_ne : ∀ k ∈ M₄, k ≠ i₀ ∧ k ≠ i₂ ∧ k ≠ i₃)
    (hM₁_L : ∀ j ∈ M₁, d₀ * (1 / Real.sqrt (Fintype.card V : ℝ)) ≤
        bipDensity G (P.part i₀) (P.part j) ∧
      IsSparseBipRegular G (P.part i₀) (P.part j) δ (1 / Real.sqrt (Fintype.card V : ℝ)))
    (hM₁_R : ∀ j ∈ M₁, d₀ * (1 / Real.sqrt (Fintype.card V : ℝ)) ≤
        bipDensity G (P.part j) (P.part i₂) ∧
      IsSparseBipRegular G (P.part j) (P.part i₂) δ (1 / Real.sqrt (Fintype.card V : ℝ)))
    (hM₄_L : ∀ k ∈ M₄, d₀ * (1 / Real.sqrt (Fintype.card V : ℝ)) ≤
        bipDensity G (P.part i₀) (P.part k) ∧
      IsSparseBipRegular G (P.part i₀) (P.part k) δ (1 / Real.sqrt (Fintype.card V : ℝ)))
    (hM₄_R : ∀ k ∈ M₄, d₀ * (1 / Real.sqrt (Fintype.card V : ℝ)) ≤
        bipDensity G (P.part k) (P.part i₃) ∧
      IsSparseBipRegular G (P.part k) (P.part i₃) δ (1 / Real.sqrt (Fintype.card V : ℝ)))
    (h23_reg : d₀ * (1 / Real.sqrt (Fintype.card V : ℝ)) ≤
        bipDensity G (P.part i₂) (P.part i₃) ∧
      IsSparseBipRegular G (P.part i₂) (P.part i₃) δ (1 / Real.sqrt (Fintype.card V : ℝ))) :
    (d₀ * (γ * d₀ ^ 2 / 32) ^ 4 / 54) * (1 / Real.sqrt (Fintype.card V : ℝ)) * (P.m : ℝ) ^ 3 ≤
      (G.labelledCopyCount (SimpleGraph.cycleGraph 5) : ℝ) := by
  classical
  set n := Fintype.card V
  set p : ℝ := 1 / Real.sqrt (n : ℝ)
  set η : ℝ := γ * d₀ ^ 2 / 32
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hp_pos : 0 < p := div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
  have hm_pos : (0 : ℝ) < (P.m : ℝ) := Nat.cast_pos.mpr (by omega)
  let U₁ := M₁.biUnion P.part
  let U₄ := M₄.biUnion P.part
  let Q₂ : V → Finset V := fun v₀ ↦ A₂.filter fun v₂ ↦ ∃ v₁ ∈ U₁, G.Adj v₀ v₁ ∧ G.Adj v₁ v₂
  let Q₃ : V → Finset V := fun v₀ ↦ A₃.filter fun v₃ ↦ ∃ v₄ ∈ U₄, G.Adj v₀ v₄ ∧ G.Adj v₄ v₃
  let A₀' := A₀.filter fun v₀ ↦ η * (#A₂ : ℝ) ≤ (#(Q₂ v₀) : ℝ)
  have hA₀'_card : (η / 3) * (P.m : ℝ) ≤ (#A₀' : ℝ) := by
    have h1 := two_path_heavy_subset hfree P hm hn1 htm hd₀ hδ0 hδ6 hδ_d hγ hcM₁ hM₁_L hM₁_R
      hA₀ hA₂ hd02 (by nlinarith only [hδ6, hm_pos, hcA₀]) (by nlinarith only [hδ6, hm_pos, hcA₂])
    exact ((mul_le_mul_of_nonneg_left hcA₀ hη_pos.le).trans_eq' (by ring)).trans h1
  let A₀'' := A₀'.filter fun v₀ ↦ η * (#A₃ : ℝ) ≤ (#(Q₃ v₀) : ℝ)
  have hA₀''_card : (η ^ 2 / 3) * (P.m : ℝ) ≤ (#A₀'' : ℝ) := by
    have h2 := two_path_heavy_subset hfree P hm hn1 htm hd₀ hδ0 hδ6 hδ_d hγ hcM₄ hM₄_L hM₄_R
      ((filter_subset _ _).trans hA₀) hA₃ (hd03.mono_left (filter_subset _ _))
      ((mul_le_mul_of_nonneg_right hδ_η hm_pos.le).trans hA₀'_card)
      (by nlinarith only [hδ6, hm_pos, hcA₃])
    exact ((mul_le_mul_of_nonneg_left hA₀'_card hη_pos.le).trans_eq' (by ring)).trans h2
  let Triples := A₀''.sigma fun v₀ ↦ (Q₂ v₀ ×ˢ Q₃ v₀).filter fun q ↦ G.Adj q.1 q.2
  have hTriples_lb : (d₀ * η ^ 4 / 54) * p * (P.m : ℝ) ^ 3 ≤ (#Triples : ℝ) := by
    have hper : ∀ v₀ ∈ A₀'', (d₀ * η ^ 2 / 18) * p * (P.m : ℝ) ^ 2 ≤
        (#((Q₂ v₀ ×ˢ Q₃ v₀).filter fun q ↦ G.Adj q.1 q.2) : ℝ) := fun v₀ hv₀ ↦ by
      rcases mem_filter.mp hv₀ with ⟨hv₀', hQ₃⟩
      have hQ₂ : (η / 3) * (P.m : ℝ) ≤ (#(Q₂ v₀) : ℝ) :=
        ((mul_le_mul_of_nonneg_left hcA₂ hη_pos.le).trans_eq' (by ring)).trans
          (mem_filter.mp hv₀').2
      have hQ₃' : (η / 3) * (P.m : ℝ) ≤ (#(Q₃ v₀) : ℝ) :=
        ((mul_le_mul_of_nonneg_left hcA₃ hη_pos.le).trans_eq' (by ring)).trans hQ₃
      have hlb := lower_bound_bipEdgeCount_of_regular (P.card_part i₂) (P.card_part i₃)
        hδ0 hδ_d hp_pos hm h23_reg.1 h23_reg.2 ((filter_subset _ _).trans hA₂)
        ((filter_subset _ _).trans hA₃)
        ((mul_le_mul_of_nonneg_right hδ_η hm_pos.le).trans hQ₂)
        ((mul_le_mul_of_nonneg_right hδ_η hm_pos.le).trans hQ₃')
      rw [bipEdgeCount_def] at hlb
      have hmul := mul_le_mul hQ₂ hQ₃' (by positivity) (by positivity)
      exact ((mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (d₀ / 2) * p)).trans_eq'
        (by ring)).trans (hlb.trans_eq' (by ring))
    have hsum : (#A₀'' : ℝ) * ((d₀ * η ^ 2 / 18) * p * (P.m : ℝ) ^ 2) ≤ (#Triples : ℝ) := by
      dsimp only [Triples]; rw [card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum hper
    exact ((mul_le_mul_of_nonneg_right hA₀''_card (by positivity)).trans_eq' (by ring)).trans hsum
  have hd_part_U₁ : ∀ {i : Fin t} {S : Finset V}, S ⊆ P.part i → (∀ j ∈ M₁, j ≠ i) →
      Disjoint S U₁ := fun hS hne ↦ by
    refine Disjoint.mono_left hS ?_
    rw [Finset.disjoint_biUnion_right]; exact fun j hj ↦ P.disj_parts (hne j hj).symm
  have hd_part_U₄ : ∀ {i : Fin t} {S : Finset V}, S ⊆ P.part i → (∀ k ∈ M₄, k ≠ i) →
      Disjoint S U₄ := fun hS hne ↦ by
    refine Disjoint.mono_left hS ?_
    rw [Finset.disjoint_biUnion_right]; exact fun k hk ↦ P.disj_parts (hne k hk).symm
  have hd14 : Disjoint U₁ U₄ := by
    rw [Finset.disjoint_biUnion_left]; intro j hj
    rw [Finset.disjoint_biUnion_right]
    exact fun k hk ↦ P.disj_parts (fun hEq ↦ Finset.disjoint_left.mp hdM hj (hEq ▸ hk))
  have hmake : ∀ x ∈ Triples, ∃ c : (SimpleGraph.cycleGraph 5).Copy G,
      c 0 = x.1 ∧ c 2 = x.2.1 ∧ c 3 = x.2.2 := fun x hx ↦ by
    have hx_sig := mem_sigma.mp hx
    have hfilt := mem_filter.mp hx_sig.2
    have hprod := mem_product.mp hfilt.1
    have hq2 := mem_filter.mp hprod.1
    have hq3 := mem_filter.mp hprod.2
    rcases hq2.2 with ⟨v₁, hv₁, e01, e12⟩
    rcases hq3.2 with ⟨v₄, hv₄, e04, e43⟩
    exact mkFin5_is_copy
      (hd_part_U₁ hA₀ fun j hj ↦ (hM₁_ne j hj).1) hd02 hd03
      (hd_part_U₄ hA₀ fun k hk ↦ (hM₄_ne k hk).1)
      (hd_part_U₁ hA₂ fun j hj ↦ (hM₁_ne j hj).2.1).symm
      (hd_part_U₁ hA₃ fun j hj ↦ (hM₁_ne j hj).2.2).symm hd14 hd23
      (hd_part_U₄ hA₂ fun k hk ↦ (hM₄_ne k hk).2.1)
      (hd_part_U₄ hA₃ fun k hk ↦ (hM₄_ne k hk).2.2)
      ((filter_subset _ _ ((filter_subset _ _) hx_sig.1))) hv₁ hq2.1 hq3.1 hv₄
      e01 e12 hfilt.2 e43.symm e04.symm
  have hTriples_ub : #Triples ≤ G.labelledCopyCount (SimpleGraph.cycleGraph 5) := by
    refine card_finset_le_labelledCopyCount Triples
      (fun x ↦ Classical.choose (hmake x.1 x.2)) fun x y hEq ↦ ?_
    have hx_eq := Classical.choose_spec (hmake x.1 x.2)
    have hy_eq := Classical.choose_spec (hmake y.1 y.2)
    exact Subtype.ext (Sigma.ext
      (hx_eq.1.symm.trans ((congrArg (fun c : _ ↦ c 0) hEq).trans hy_eq.1))
      (heq_of_eq (Prod.ext
        (hx_eq.2.1.symm.trans ((congrArg (fun c : _ ↦ c 2) hEq).trans hy_eq.2.1))
        (hx_eq.2.2.symm.trans ((congrArg (fun c : _ ↦ c 3) hEq).trans hy_eq.2.2)))))
  exact hTriples_lb.trans (Nat.cast_le.mpr hTriples_ub)

private lemma pigeonhole_c3 {t : ℕ} {R : SimpleGraph (Fin t)} {c₃ : ℝ}
    (ht4 : 4 ≤ c₃ * (t : ℝ))
    (hgt : c₃ * (t : ℝ) ^ 3 < (R.labelledCopyCount (SimpleGraph.cycleGraph 3) : ℝ)) :
    ∃ (a c : Fin t) (M₁ M₄ : Finset (Fin t)),
      a ≠ c ∧ R.Adj a c ∧ Disjoint M₁ M₄ ∧
      (c₃ / 4) * (t : ℝ) ≤ (#M₁ : ℝ) ∧ (c₃ / 4) * (t : ℝ) ≤ (#M₄ : ℝ) ∧
      (∀ j ∈ M₁, j ≠ a ∧ j ≠ c ∧ R.Adj a j ∧ R.Adj j c) ∧
      (∀ k ∈ M₄, k ≠ a ∧ k ≠ c ∧ R.Adj a k ∧ R.Adj k c) := by
  classical
  let Pairs := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin t × Fin t ↦ p.1 ≠ p.2 ∧ R.Adj p.1 p.2
  let S : Fin t × Fin t → Finset (Fin t) := fun p ↦
    Finset.univ.filter fun b ↦ b ≠ p.1 ∧ b ≠ p.2 ∧ R.Adj p.1 b ∧ R.Adj b p.2
  have hub : R.labelledCopyCount (SimpleGraph.cycleGraph 3) ≤ #(Pairs.sigma S) := by
    have h01 : (SimpleGraph.cycleGraph 3).Adj 0 1 := by decide
    have h12 : (SimpleGraph.cycleGraph 3).Adj 1 2 := by decide
    have h20 : (SimpleGraph.cycleGraph 3).Adj 2 0 := by decide
    have n02 : (0 : Fin 3) ≠ 2 := by decide
    have n10 : (1 : Fin 3) ≠ 0 := by decide
    have n12 : (1 : Fin 3) ≠ 2 := by decide
    refine labelledCopyCount_le_card_finset (Pairs.sigma S)
      (fun f : (SimpleGraph.cycleGraph 3).Copy R ↦
        (⟨⟨(f 0, f 2), f 1⟩, mem_sigma.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
            f.injective.ne n02, (f.toHom.map_rel h20).symm⟩,
          mem_filter.mpr ⟨mem_univ _, f.injective.ne n10, f.injective.ne n12,
            f.toHom.map_rel h01, f.toHom.map_rel h12⟩⟩⟩ : {x // x ∈ Pairs.sigma S}))
      fun f g hEq ↦ ?_
    have hp : (f 0, f 2) = (g 0, g 2) := (Sigma.mk.inj_iff.mp (congrArg Subtype.val hEq)).1
    have h1 : f 1 = g 1 := eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val hEq)).2
    refine SimpleGraph.Copy.ext fun k ↦ ?_
    rcases k with ⟨k, hk⟩
    match k with
    | 0 => exact (Prod.mk.inj hp).1
    | 1 => exact h1
    | 2 => exact (Prod.mk.inj hp).2
  have hex : ∃ p ∈ Pairs, c₃ * (t : ℝ) < (#(S p) : ℝ) := by
    by_contra hall; push Not at hall
    have hsum : (∑ p ∈ Pairs, (#(S p) : ℝ)) ≤ (#Pairs : ℝ) * (c₃ * (t : ℝ)) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hall
    have hP_le : (#Pairs : ℝ) ≤ (t : ℝ) ^ 2 := by
      have hc : #Pairs ≤ t * t := (card_filter_le _ _).trans_eq
        (by simp only [card_product, card_univ, Fintype.card_fin])
      exact (Nat.cast_le.mpr hc).trans_eq (by push_cast; ring)
    have htot : (R.labelledCopyCount (SimpleGraph.cycleGraph 3) : ℝ) ≤ c₃ * (t : ℝ) ^ 3 := by
      have hc : (#(Pairs.sigma S) : ℝ) = ∑ p ∈ Pairs, (#(S p) : ℝ) := by
        rw [card_sigma, Nat.cast_sum]
      exact ((Nat.cast_le.mpr hub).trans_eq hc).trans
        (hsum.trans ((mul_le_mul_of_nonneg_right hP_le (by positivity)).trans_eq (by ring)))
    linarith
  rcases hex with ⟨⟨a, c⟩, hp_mem, hS_gt⟩
  rcases (mem_filter.mp hp_mem).2 with ⟨hac, hadj_ac⟩
  have hS4 : 4 ≤ #(S (a, c)) := by
    have h4R : (4 : ℝ) ≤ (#(S (a, c)) : ℝ) := by linarith only [ht4, hS_gt]
    exact_mod_cast h4R
  let k := #(S (a, c)) / 2
  have hk2 : 2 ≤ #(S (a, c)) / k :=
    (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (Nat.mul_div_le _ 2)
  have hk_lb : (c₃ / 4) * (t : ℝ) ≤ (k : ℝ) := by
    have h4k : (#(S (a, c)) : ℝ) ≤ 4 * (k : ℝ) := by
      exact_mod_cast (by
        have := Nat.div_add_mod #(S (a, c)) 2
        have := Nat.mod_lt #(S (a, c)) (by decide : 0 < 2)
        omega : #(S (a, c)) ≤ 4 * k)
    linarith
  let M₁ := sliceSet (S (a, c)) k ⟨0, by omega⟩
  let M₄ := sliceSet (S (a, c)) k ⟨1, by omega⟩
  have hcM₁ : (c₃ / 4) * (t : ℝ) ≤ (#M₁ : ℝ) := by rw [card_sliceSet]; exact hk_lb
  have hcM₄ : (c₃ / 4) * (t : ℝ) ≤ (#M₄ : ℝ) := by rw [card_sliceSet]; exact hk_lb
  exact ⟨a, c, M₁, M₄, hac, hadj_ac,
    pairwise_disjoint_sliceSet _ _ (Fin.ne_of_val_ne Nat.zero_ne_one),
    hcM₁, hcM₄,
    fun j hj ↦ (mem_filter.mp (sliceSet_subset _ _ _ hj)).2,
    fun j hj ↦ (mem_filter.mp (sliceSet_subset _ _ _ hj)).2⟩

private lemma pigeonhole_c5 {t : ℕ} {R₁ : SimpleGraph (Fin t)} {c₅ : ℝ}
    (hc₅ : 0 < c₅) (ht4 : 4 ≤ c₅ * (t : ℝ))
    (hgt : c₅ * (t : ℝ) ^ 5 < (R₁.labelledCopyCount (SimpleGraph.cycleGraph 5) : ℝ)) :
    ∃ (i₀ i₂ i₃ : Fin t) (M₁ M₄ : Finset (Fin t)),
      i₀ ≠ i₂ ∧ i₀ ≠ i₃ ∧ i₂ ≠ i₃ ∧ R₁.Adj i₂ i₃ ∧ Disjoint M₁ M₄ ∧
      (c₅ / 8) * (t : ℝ) ≤ (#M₁ : ℝ) ∧ (c₅ / 8) * (t : ℝ) ≤ (#M₄ : ℝ) ∧
      (∀ j ∈ M₁, j ≠ i₀ ∧ j ≠ i₂ ∧ j ≠ i₃ ∧ R₁.Adj i₀ j ∧ R₁.Adj j i₂) ∧
      (∀ k ∈ M₄, k ≠ i₀ ∧ k ≠ i₂ ∧ k ≠ i₃ ∧ R₁.Adj i₀ k ∧ R₁.Adj k i₃) := by
  classical
  let Tri := (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
    fun q : Fin t × (Fin t × Fin t) ↦
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 ∧ R₁.Adj q.2.1 q.2.2
  let S₁ : Fin t × (Fin t × Fin t) → Finset (Fin t) := fun q ↦
    Finset.univ.filter fun j ↦ j ≠ q.1 ∧ j ≠ q.2.1 ∧ j ≠ q.2.2 ∧ R₁.Adj q.1 j ∧ R₁.Adj j q.2.1
  let S₄ : Fin t × (Fin t × Fin t) → Finset (Fin t) := fun q ↦
    Finset.univ.filter fun k ↦ k ≠ q.1 ∧ k ≠ q.2.1 ∧ k ≠ q.2.2 ∧ R₁.Adj q.1 k ∧ R₁.Adj k q.2.2
  have hub : R₁.labelledCopyCount (SimpleGraph.cycleGraph 5) ≤
      #(Tri.sigma fun q ↦ S₁ q ×ˢ S₄ q) := by
    have h01 : (SimpleGraph.cycleGraph 5).Adj 0 1 := by decide
    have h12 : (SimpleGraph.cycleGraph 5).Adj 1 2 := by decide
    have h23 : (SimpleGraph.cycleGraph 5).Adj 2 3 := by decide
    have h34 : (SimpleGraph.cycleGraph 5).Adj 3 4 := by decide
    have h40 : (SimpleGraph.cycleGraph 5).Adj 4 0 := by decide
    have n02 : (0 : Fin 5) ≠ 2 := by decide
    have n03 : (0 : Fin 5) ≠ 3 := by decide
    have n23 : (2 : Fin 5) ≠ 3 := by decide
    have n10 : (1 : Fin 5) ≠ 0 := by decide
    have n12 : (1 : Fin 5) ≠ 2 := by decide
    have n13 : (1 : Fin 5) ≠ 3 := by decide
    have n40 : (4 : Fin 5) ≠ 0 := by decide
    have n42 : (4 : Fin 5) ≠ 2 := by decide
    have n43 : (4 : Fin 5) ≠ 3 := by decide
    refine labelledCopyCount_le_card_finset (Tri.sigma fun q ↦ S₁ q ×ˢ S₄ q)
      (fun f : (SimpleGraph.cycleGraph 5).Copy R₁ ↦
        (⟨⟨(f 0, (f 2, f 3)), (f 1, f 4)⟩,
          mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_product.mpr
            ⟨mem_univ _, mem_univ _⟩⟩, f.injective.ne n02, f.injective.ne n03,
              f.injective.ne n23, f.toHom.map_rel h23⟩,
            mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, f.injective.ne n10,
              f.injective.ne n12, f.injective.ne n13,
              f.toHom.map_rel h01, f.toHom.map_rel h12⟩,
              mem_filter.mpr ⟨mem_univ _, f.injective.ne n40, f.injective.ne n42,
                f.injective.ne n43,
                (f.toHom.map_rel h40).symm, (f.toHom.map_rel h34).symm⟩⟩⟩⟩ :
          {x // x ∈ Tri.sigma fun q ↦ S₁ q ×ˢ S₄ q}))
      fun f g hEq ↦ ?_
    have hq : (f 0, (f 2, f 3)) = (g 0, (g 2, g 3)) :=
      (Sigma.mk.inj_iff.mp (congrArg Subtype.val hEq)).1
    have hp : (f 1, f 4) = (g 1, g 4) :=
      eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val hEq)).2
    refine SimpleGraph.Copy.ext fun k ↦ ?_
    rcases k with ⟨k, hk⟩
    match k with
    | 0 => exact (Prod.mk.inj hq).1
    | 1 => exact (Prod.mk.inj hp).1
    | 2 => exact (Prod.mk.inj (Prod.mk.inj hq).2).1
    | 3 => exact (Prod.mk.inj (Prod.mk.inj hq).2).2
    | 4 => exact (Prod.mk.inj hp).2
  have hex : ∃ q ∈ Tri, c₅ * (t : ℝ) ^ 2 < (#(S₁ q) : ℝ) * (#(S₄ q) : ℝ) := by
    by_contra hall; push Not at hall
    have hsum : (∑ q ∈ Tri, (#(S₁ q) : ℝ) * (#(S₄ q) : ℝ)) ≤ (#Tri : ℝ) * (c₅ * (t : ℝ) ^ 2) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hall
    have hT_le : (#Tri : ℝ) ≤ (t : ℝ) ^ 3 := by
      have hc : #Tri ≤ t * (t * t) := (card_filter_le _ _).trans_eq
        (by simp only [card_product, card_univ, Fintype.card_fin])
      exact (Nat.cast_le.mpr hc).trans_eq (by push_cast; ring)
    have hc : (#(Tri.sigma fun q ↦ S₁ q ×ˢ S₄ q) : ℝ) =
        ∑ q ∈ Tri, (#(S₁ q) : ℝ) * (#(S₄ q) : ℝ) := by
      rw [card_sigma]; simp only [card_product, Nat.cast_sum, Nat.cast_mul]
    have htot : (R₁.labelledCopyCount (SimpleGraph.cycleGraph 5) : ℝ) ≤ c₅ * (t : ℝ) ^ 5 :=
      ((Nat.cast_le.mpr hub).trans_eq hc).trans
        (hsum.trans ((mul_le_mul_of_nonneg_right hT_le (by positivity)).trans_eq (by ring)))
    linarith only [htot, hgt]
  rcases hex with ⟨q, hq_mem, hprod_gt⟩
  rcases q with ⟨i₀, i₂, i₃⟩
  rcases (mem_filter.mp hq_mem).2 with ⟨hi02, hi03, hi23, hadj23⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := pos_of_mul_pos_right (by linarith) hc₅.le
  have hS₁_le_t : (#(S₁ (i₀, i₂, i₃)) : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast (card_filter_le _ _).trans_eq (by simp only [card_univ, Fintype.card_fin])
  have hS₄_le_t : (#(S₄ (i₀, i₂, i₃)) : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast (card_filter_le _ _).trans_eq (by simp only [card_univ, Fintype.card_fin])
  have hS₁_gt : c₅ * (t : ℝ) < (#(S₁ (i₀, i₂, i₃)) : ℝ) := by
    by_contra hle; push Not at hle
    have := mul_le_mul hle hS₄_le_t (Nat.cast_nonneg _) (by positivity)
    nlinarith
  have hS₄_gt : c₅ * (t : ℝ) < (#(S₄ (i₀, i₂, i₃)) : ℝ) := by
    by_contra hle; push Not at hle
    have := mul_le_mul hS₁_le_t hle (by positivity) (Nat.cast_nonneg _)
    nlinarith
  let I := S₁ (i₀, i₂, i₃) ∩ S₄ (i₀, i₂, i₃)
  by_cases hI : (c₅ / 2) * (t : ℝ) ≤ (#I : ℝ)
  · have hI2 : 2 ≤ #I := by
      have h2R : (2 : ℝ) ≤ (#I : ℝ) := by linarith only [ht4, hI]
      exact_mod_cast h2R
    let k := #I / 2
    have hk2 : 2 ≤ #I / k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (Nat.mul_div_le _ 2)
    have hk_lb : (c₅ / 8) * (t : ℝ) ≤ (k : ℝ) := by
      have h4k : (#I : ℝ) ≤ 4 * (k : ℝ) := by
        exact_mod_cast (by
          have := Nat.div_add_mod #I 2; have := Nat.mod_lt #I (by decide : 0 < 2)
          omega : #I ≤ 4 * k)
      linarith
    let M₁ := sliceSet I k ⟨0, by omega⟩
    let M₄ := sliceSet I k ⟨1, by omega⟩
    have hcM₁ : (c₅ / 8) * (t : ℝ) ≤ (#M₁ : ℝ) := by rw [card_sliceSet]; exact hk_lb
    have hcM₄ : (c₅ / 8) * (t : ℝ) ≤ (#M₄ : ℝ) := by rw [card_sliceSet]; exact hk_lb
    exact ⟨i₀, i₂, i₃, M₁, M₄, hi02, hi03, hi23, hadj23,
      pairwise_disjoint_sliceSet _ _ (Fin.ne_of_val_ne Nat.zero_ne_one),
      hcM₁, hcM₄,
      fun j hj ↦ (mem_filter.mp (inter_subset_left (sliceSet_subset _ _ _ hj))).2,
      fun j hj ↦ (mem_filter.mp (inter_subset_right (sliceSet_subset _ _ _ hj))).2⟩
  · push Not at hI
    let M₁ := S₁ (i₀, i₂, i₃) \ I
    let M₄ := S₄ (i₀, i₂, i₃)
    have hdisj : Disjoint M₁ M₄ := Finset.disjoint_left.mpr fun x hx1 hx4 ↦
      (mem_sdiff.mp hx1).2 (mem_inter.mpr ⟨(mem_sdiff.mp hx1).1, hx4⟩)
    have hM₁_lb : (c₅ / 8) * (t : ℝ) ≤ (#M₁ : ℝ) := by
      have hadd : (#M₁ : ℝ) + (#I : ℝ) = (#(S₁ (i₀, i₂, i₃)) : ℝ) := by
        exact_mod_cast card_sdiff_add_card_eq_card inter_subset_left
      linarith
    exact ⟨i₀, i₂, i₃, M₁, M₄, hi02, hi03, hi23, hadj23, hdisj, hM₁_lb, by linarith,
      fun j hj ↦ (mem_filter.mp ((mem_sdiff.mp hj).1)).2, fun k hk ↦ (mem_filter.mp hk).2⟩

private lemma fin5_eq_pair_implies_adj_or_chord {a b : Fin 5} (hne : a ≠ b) :
    (SimpleGraph.cycleGraph 5).Adj a b ∨
      ∃ c d : Fin 5, (SimpleGraph.cycleGraph 5).Adj b c ∧
        (SimpleGraph.cycleGraph 5).Adj c d ∧ (SimpleGraph.cycleGraph 5).Adj d a := by
  revert a b; decide

private lemma free_cycleGraph_five_of_blowup {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (P : EquitPart V t) {R' : SimpleGraph (Fin t)}
    (hR'3 : (SimpleGraph.cycleGraph 3).Free R') (hR'5 : (SimpleGraph.cycleGraph 5).Free R')
    {G' : SimpleGraph V}
    (hG' : ∀ {u v : V}, G'.Adj u v → ∃ i j : Fin t, u ∈ P.part i ∧ v ∈ P.part j ∧ R'.Adj i j) :
    (SimpleGraph.cycleGraph 5).Free G' := by
  rintro ⟨f⟩
  have hex : ∀ k : Fin 5, ∃ i : Fin t, f k ∈ P.part i := fun k ↦ by
    have hadj : (SimpleGraph.cycleGraph 5).Adj k (k + 1) := by revert k; decide
    rcases hG' (f.toHom.map_rel hadj) with ⟨i, _, hi, _, _⟩
    exact ⟨i, hi⟩
  let g : Fin 5 → Fin t := fun k ↦ Classical.choose (hex k)
  have hg_mem : ∀ k : Fin 5, f k ∈ P.part (g k) := fun k ↦ Classical.choose_spec (hex k)
  have hg_adj : ∀ {u v : Fin 5}, (SimpleGraph.cycleGraph 5).Adj u v → R'.Adj (g u) (g v) := by
    intro u v huv
    rcases hG' (f.toHom.map_rel huv) with ⟨i, j, hi, hj, hij⟩
    have hgi : i = g u := by
      by_contra hne; exact Finset.disjoint_left.mp (P.disj_parts hne) hi (hg_mem u)
    have hgj : j = g v := by
      by_contra hne; exact Finset.disjoint_left.mp (P.disj_parts hne) hj (hg_mem v)
    rwa [← hgi, ← hgj]
  by_cases hinj : Function.Injective g
  · exact hR'5 ⟨⟨⟨g, fun h ↦ hg_adj h⟩, hinj⟩⟩
  · unfold Function.Injective at hinj; push Not at hinj
    rcases hinj with ⟨a, b, hab_eq, hab_ne⟩
    rcases fin5_eq_pair_implies_adj_or_chord hab_ne with hadj | ⟨c, d, hbc, hcd, hda⟩
    · have h := hg_adj hadj; rw [hab_eq] at h; exact R'.loopless.irrefl _ h
    · have e01 : R'.Adj (g b) (g c) := hg_adj hbc
      have e12 : R'.Adj (g c) (g d) := hg_adj hcd
      have e20 : R'.Adj (g d) (g b) := by have h := hg_adj hda; rwa [hab_eq] at h
      let tri : Fin 3 → Fin t := fun k ↦ match k.1 with | 0 => g b | 1 => g c | _ => g d
      have htri_ne : ∀ {u v : Fin 3}, u ≠ v → R'.Adj (tri u) (tri v) := by
        have hcases : ∀ {u v : Fin 3}, u ≠ v →
            (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨
            (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2) := by
          intro u v; revert u v; decide
        intro u v huv
        rcases hcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e01
        · exact e01.symm
        · exact e12
        · exact e12.symm
        · exact e20
        · exact e20.symm
      exact hR'3 ⟨⟨⟨tri, fun h ↦ htri_ne h.ne⟩, fun u v hEq ↦ by
        by_contra huv
        have hEq' : tri u = tri v := hEq
        have h := htri_ne huv
        rw [hEq'] at h
        exact R'.loopless.irrefl _ h⟩⟩

private lemma row_crowd_edges_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hfree : (SimpleGraph.cycleGraph 4).Free G)
    {t : ℕ} (P : EquitPart V t) (hm1 : 1 ≤ P.m) (hn1 : 1 ≤ Fintype.card V)
    {C : ℝ} (hC4 : 4 ≤ C)
    (hpm2 : 2 ≤ (1 / Real.sqrt (Fintype.card V : ℝ)) * (P.m : ℝ)) (i : Fin t) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦
        C * (1 / Real.sqrt (Fintype.card V : ℝ)) < bipDensity G (P.part i) (P.part j)),
      (bipEdgeCount G (P.part i) (P.part j) : ℝ)) ≤
      (4 / C) * (P.m : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
  classical
  set n := Fintype.card V
  set p : ℝ := 1 / Real.sqrt (n : ℝ)
  have hC_pos : 0 < C := by linarith only [hC4]
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let J := Finset.univ.filter fun j : Fin t ↦ C * p < bipDensity G (P.part i) (P.part j)
  let B := J.biUnion P.part
  have hB_card : (#B : ℝ) = (#J : ℝ) * (P.m : ℝ) := by
    rw [card_biUnion (fun _ _ _ _ hne ↦ P.disj_parts hne)]
    simp only [P.card_part, sum_const, smul_eq_mul, Nat.cast_mul]
  have he_eq : (∑ j ∈ J, (bipEdgeCount G (P.part i) (P.part j) : ℝ)) =
      (bipEdgeCount G (P.part i) B : ℝ) := by
    rw [← Nat.cast_sum, ← bipEdgeCount_biUnion_right G (P.part i) J P.part
      (fun _ _ _ _ hne ↦ P.disj_parts hne)]
  set ei : ℝ := (bipEdgeCount G (P.part i) B : ℝ)
  rw [he_eq]
  have hei_lb : C * p * (P.m : ℝ) * (#B : ℝ) ≤ ei := by
    have hper : ∀ j ∈ J, C * p * (P.m : ℝ) ^ 2 ≤ (bipEdgeCount G (P.part i) (P.part j) : ℝ) := by
      intro j hj; have hd := (mem_filter.mp hj).2; rw [bipDensity_def] at hd
      rw [P.card_part i, P.card_part j, ← sq] at hd
      exact ((lt_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr (by omega)))).mp hd).le
    have hs : (#J : ℝ) * (C * p * (P.m : ℝ) ^ 2) ≤ ei := by
      rw [← he_eq, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hper
    exact (by rw [hB_card]; ring : C * p * (P.m : ℝ) * (#B : ℝ) =
      (#J : ℝ) * (C * p * (P.m : ℝ) ^ 2)).trans_le hs
  have h2B : 2 * (#B : ℝ) ≤ ei := by
    have hCpm : 2 ≤ C * p * (P.m : ℝ) := by nlinarith only [hC4, hpm2]
    exact (mul_le_mul_of_nonneg_right hCpm (Nat.cast_nonneg #B)).trans hei_lb
  have hbiv : ei ≤ (P.m : ℝ) * Real.sqrt (#B : ℝ) + (#B : ℝ) := by
    have h := c4_free_bipartite_edges_le hfree B (P.part i)
    rwa [bipEdgeCount_comm, P.card_part i] at h
  have he_half : ei / 2 ≤ (P.m : ℝ) * Real.sqrt (#B : ℝ) := by linarith only [hbiv, h2B]
  have hsq1 : (ei / 2) ^ 2 ≤ (P.m : ℝ) ^ 2 * (#B : ℝ) := by
    have hm := pow_le_pow_left₀ (by positivity : 0 ≤ ei / 2) he_half 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg #B)] at hm
  have hsq2 : C * p * (P.m : ℝ) * (ei / 2) ^ 2 ≤ (P.m : ℝ) ^ 2 * ei := by
    have hm := mul_le_mul_of_nonneg_left hsq1 (by positivity : 0 ≤ C * p * (P.m : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left hei_lb (sq_nonneg (P.m : ℝ))
    exact (hm.trans_eq (by ring)).trans hm2
  by_cases hei0 : ei = 0
  · rw [hei0]; positivity
  · have hei_pos : 0 < ei := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hei0)
    have hpm_pos : 0 < (P.m : ℝ) * ei := mul_pos (Nat.cast_pos.mpr (by omega)) hei_pos
    have h4sq : (C * p * ei) * ((P.m : ℝ) * ei) ≤ (4 * (P.m : ℝ)) * ((P.m : ℝ) * ei) := by
      have hlhs : (C * p * ei) * ((P.m : ℝ) * ei) =
          4 * (C * p * (P.m : ℝ) * (ei / 2) ^ 2) := by ring
      have hrhs : (4 * (P.m : ℝ)) * ((P.m : ℝ) * ei) = 4 * ((P.m : ℝ) ^ 2 * ei) := by ring
      linarith only [hsq2, hlhs, hrhs]
    have hcanc : C * p * ei ≤ 4 * (P.m : ℝ) := le_of_mul_le_mul_right h4sq hpm_pos
    have hm := mul_le_mul_of_nonneg_right hcanc hsqrt_pos.le
    have hid : C * p * ei * Real.sqrt (n : ℝ) = C * ei := by
      dsimp only [p]; field_simp [hsqrt_pos.ne']
    rw [hid] at hm
    exact ((le_div_iff₀ hC_pos).mpr (by linarith only [hm] :
      ei * C ≤ 4 * (P.m : ℝ) * Real.sqrt (n : ℝ))).trans_eq (by ring)

private lemma two_mul_card_sdiff_edgeFinset_eq_bipEdgeCount {V : Type*} [Fintype V]
    [DecidableEq V] (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    2 * #(G₁.edgeFinset \ G₂.edgeFinset) = bipEdgeCount (G₁ \ G₂) Finset.univ Finset.univ := by
  classical
  have hsdiff : G₁.edgeFinset \ G₂.edgeFinset =
      @SimpleGraph.edgeFinset V (G₁ \ G₂) (G₁ \ G₂).fintypeEdgeSet := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.sdiff_adj]
  have h2 := two_mul_card_edgeFinset_eq_bipEdgeCount_univ (G₁ \ G₂)
  rwa [← hsdiff] at h2

end SparseC5Removal

/-- **Theorem 1.2 (Conlon--Fox--Sudakov--Zhao Sparse $C_5$-Removal Lemma)**: for every `μ > 0`,
there exist `c > 0` and `n₀ ≥ 1` such that every $C_4$-free simple graph `G` on `n ≥ n₀` vertices
containing fewer than `c * n ^ (5 / 2)` unlabeled copies of $C_5$ admits a $C_5$-free spanning
subgraph `G' ≤ G` obtained by deleting fewer than `μ * n ^ (3 / 2)` edges. -/
theorem c4_free_c5_sparse_removal {μ : ℝ} (hμ : 0 < μ) :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ 1 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V →
        (SimpleGraph.cycleGraph 4).Free G →
        (G.copyCount (SimpleGraph.cycleGraph 5) : ℝ) <
          c * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) →
        ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj), G' ≤ G ∧
          (#(G.edgeFinset \ G'.edgeFinset) : ℝ) <
            μ * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) ∧
          (SimpleGraph.cycleGraph 5).Free G' := by
  let μ₀ : ℝ := min (μ / 2) (1 / 2)
  have hμ₀_pos : 0 < μ₀ := lt_min (half_pos hμ) (by norm_num)
  have hμ₀_lt : μ₀ < μ := (min_le_left _ _).trans_lt (half_lt_self hμ)
  have hμ₀_half : μ₀ ≤ 1 / 2 := min_le_right _ _
  let d₀ : ℝ := μ₀ / 3
  have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; positivity
  let C : ℝ := max 4 (12 / μ₀)
  have hC4 : 4 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith only [hC4]
  have h4_div_C : 4 / C ≤ μ₀ / 3 := by
    rw [div_le_iff₀ hC_pos]
    have h1 := mul_le_mul_of_nonneg_left (le_max_right 4 (12 / μ₀)) hμ₀_pos.le
    rw [mul_div_cancel₀ _ hμ₀_pos.ne'] at h1
    calc (4 : ℝ) = 12 / 3 := by norm_num
      _ ≤ (μ₀ * C) / 3 := div_le_div_of_nonneg_right h1 (by norm_num)
      _ = (μ₀ / 3) * C := by ring
  let ρ : ℝ := μ₀ / (6 * C)
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  obtain ⟨δ_rem3, hδ_rem3_pos, hrem3⟩ := SimpleGraph.graph_removal.{0, 0}
    (SimpleGraph.cycleGraph 3) ⟨0, 1, by decide⟩ (by positivity : 0 < ρ / 4)
  obtain ⟨δ_rem5, hδ_rem5_pos, hrem5⟩ := SimpleGraph.graph_removal.{0, 0}
    (SimpleGraph.cycleGraph 5) ⟨0, 1, by decide⟩ (by positivity : 0 < ρ / 4)
  let c_rem : ℝ := min 1 (min δ_rem3 δ_rem5)
  have hc_rem_pos : 0 < c_rem := lt_min one_pos (lt_min hδ_rem3_pos hδ_rem5_pos)
  let γ : ℝ := c_rem / 8
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  let η : ℝ := γ * d₀ ^ 2 / 32
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  let t₀ : ℕ := max 1 (max ⌈(6 / μ₀) ^ 2⌉₊ ⌈4 / c_rem⌉₊)
  have ht₀1 : 1 ≤ t₀ := le_max_left _ _
  let δ : ℝ := min (1 / 6) (min (d₀ / 2) (min (μ₀ / (6 * C)) (η / 3)))
  have hδ_pos : 0 < δ := lt_min (by norm_num)
    (lt_min (half_pos hd₀_pos) (lt_min (by positivity) (by positivity)))
  have hδ6 : δ ≤ 1 / 6 := min_le_left _ _
  have hδ_half : δ ≤ 1 / 2 := hδ6.trans (by norm_num)
  have hδ_d : δ ≤ d₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_C : δ * C ≤ μ₀ / 6 :=
    (mul_le_mul_of_nonneg_right
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)) hC_pos.le).trans_eq
        (by field_simp [hC_pos.ne'])
  have hδ_η : δ ≤ η / 3 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let τ : ℝ := min (1 / 2) ((μ₀ / 12) ^ 2)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
  have hτ_half : τ ≤ 1 / 2 := min_le_left _ _
  obtain ⟨T_max, N_reg, ht₀_T, hN1, hScott⟩ :=
    scott_sparse_regularity_c4_free ht₀1 hδ_pos hδ_half hτ_pos hτ_half
  have hT_pos : (0 : ℝ) < (T_max : ℝ) := Nat.cast_pos.mpr (ht₀1.trans ht₀_T)
  let c : ℝ := d₀ * η ^ 4 / (120 * 432 * (T_max : ℝ) ^ 3)
  let n₀ : ℕ := max N_reg (16 * T_max ^ 2)
  refine ⟨c, n₀, by dsimp only [c]; positivity, hN1.trans (le_max_left _ _),
    fun {V} _ _ G _ hn hfree hcopy_lt ↦ ?_⟩
  classical
  set n := Fintype.card V
  have hn_reg : N_reg ≤ n := (le_max_left _ _).trans hn
  have hn_T : 16 * T_max ^ 2 ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := hN1.trans hn_reg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set p : ℝ := 1 / Real.sqrt (n : ℝ)
  have hp_pos : 0 < p := div_pos one_pos hsqrt_pos
  obtain ⟨t, P, ht₀_t, ht_T, hm1, hV₀_τ, hirreg_le⟩ := hScott G hn_reg hfree
  have htm_eq : (#P.V₀ : ℝ) + (t : ℝ) * (P.m : ℝ) = (n : ℝ) := by
    exact_mod_cast P.card_V₀_add_mul_eq
  have htm_le_n : (t : ℝ) * (P.m : ℝ) ≤ (n : ℝ) := by
    linarith only [htm_eq, Nat.cast_nonneg (α := ℝ) #P.V₀]
  have htm_ge : (n : ℝ) / 2 ≤ (t : ℝ) * (P.m : ℝ) := by
    have hV₀_half := hV₀_τ.trans (mul_le_mul_of_nonneg_right hτ_half hn_pos.le)
    linarith only [htm_eq, hV₀_half]
  have hm_lb : (n : ℝ) / (2 * (T_max : ℝ)) ≤ (P.m : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h := htm_ge.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht_T) (Nat.cast_nonneg P.m))
    linarith only [h]
  have hpm2 : 2 ≤ p * (P.m : ℝ) := by
    have h4T : 4 * (T_max : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hsq : (4 * (T_max : ℝ)) ^ 2 ≤ (n : ℝ) :=
        (by push_cast; ring : (4 * (T_max : ℝ)) ^ 2 = ((16 * T_max ^ 2 : ℕ) : ℝ)).trans_le
          (Nat.cast_le.mpr hn_T)
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hmul := mul_le_mul_of_nonneg_left hm_lb (div_nonneg zero_le_one hsqrt_pos.le)
    have hsq := Real.mul_self_sqrt hn_pos.le
    have hdiv : (1 / Real.sqrt (n : ℝ)) * ((n : ℝ) / (2 * (T_max : ℝ))) =
        Real.sqrt (n : ℝ) / (2 * (T_max : ℝ)) := by
      calc (1 / Real.sqrt (n : ℝ)) * ((n : ℝ) / (2 * (T_max : ℝ)))
        _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * (2 * (T_max : ℝ))) := by
            rw [hsq]; ring
        _ = Real.sqrt (n : ℝ) / (2 * (T_max : ℝ)) := by field_simp [hsqrt_pos.ne']
    rw [hdiv] at hmul
    exact ((le_div_iff₀ (by positivity)).mpr (by linarith only [h4T])).trans hmul
  have hlab_lt : (G.labelledCopyCount (SimpleGraph.cycleGraph 5) : ℝ) <
      (d₀ * η ^ 4 / 54) * p * (P.m : ℝ) ^ 3 := by
    have hfac : (G.labelledCopyCount (SimpleGraph.cycleGraph 5) : ℝ) ≤
        120 * (G.copyCount (SimpleGraph.cycleGraph 5) : ℝ) := by
      have h := labelledCopyCount_le_factorial_mul_copyCount G (SimpleGraph.cycleGraph 5)
      rw [show (Fintype.card (Fin 5)).factorial = 120 by decide] at h; exact_mod_cast h
    have hm3 : (n : ℝ) ^ 3 / (8 * (T_max : ℝ) ^ 3) ≤ (P.m : ℝ) ^ 3 :=
      (by ring : (n : ℝ) ^ 3 / (8 * (T_max : ℝ) ^ 3) = ((n : ℝ) / (2 * (T_max : ℝ))) ^ 3).trans_le
        (pow_le_pow_left₀ (by positivity) hm_lb 3)
    have hsq := Real.mul_self_sqrt hn_pos.le
    have hpn3 : p * (n : ℝ) ^ 3 = (n : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [rpow_five_halves_eq hn_pos.le]; dsimp only [p]
      calc (1 / Real.sqrt (n : ℝ)) * (n : ℝ) ^ 3
        _ = (n : ℝ) ^ 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) := by
            rw [hsq]; ring
        _ = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by field_simp [hsqrt_pos.ne']
    have hscale : 120 * c * (n : ℝ) ^ ((5 : ℝ) / 2) ≤ (d₀ * η ^ 4 / 54) * p * (P.m : ℝ) ^ 3 := by
      rw [← hpn3]; dsimp only [c]
      have hm := mul_le_mul_of_nonneg_left hm3 (by positivity : 0 ≤ (d₀ * η ^ 4 / 54) * p)
      exact (by field_simp [hT_pos.ne']; ring :
        120 * (d₀ * η ^ 4 / (120 * 432 * (T_max : ℝ) ^ 3)) * (p * (n : ℝ) ^ 3) =
        (d₀ * η ^ 4 / 54) * p * ((n : ℝ) ^ 3 / (8 * (T_max : ℝ) ^ 3))).trans_le hm
    have hlt120 := mul_lt_mul_of_pos_left hcopy_lt (by norm_num : (0 : ℝ) < 120)
    linarith only [hfac, hscale, hlt120]
  let R : SimpleGraph (Fin t) :=
    { Adj := fun i j ↦ i ≠ j ∧ d₀ * p ≤ bipDensity G (P.part i) (P.part j) ∧
        bipDensity G (P.part i) (P.part j) ≤ C * p ∧
        IsSparseBipRegular G (P.part i) (P.part j) δ p
      symm := ⟨fun i j ⟨hne, h1, h2, h3⟩ ↦
        ⟨hne.symm, bipDensity_comm G _ _ ▸ h1, bipDensity_comm G _ _ ▸ h2, h3.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have ht4_crem : 4 ≤ c_rem * (t : ℝ) := by
    have hceil : 4 / c_rem ≤ (t : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans ht₀_t))
    exact ((div_le_iff₀ hc_rem_pos).mp hceil).trans_eq (mul_comm _ _)
  have hR_c3_le : (R.labelledCopyCount (SimpleGraph.cycleGraph 3) : ℝ) ≤
      δ_rem3 * (Fintype.card (Fin t) : ℝ) ^ Fintype.card (Fin 3) := by
    simp only [Fintype.card_fin]; by_contra hgt; push Not at hgt
    have hc_le : c_rem ≤ δ_rem3 := (min_le_right _ _).trans (min_le_left _ _)
    have hgt' : c_rem * (t : ℝ) ^ 3 < (R.labelledCopyCount (SimpleGraph.cycleGraph 3) : ℝ) :=
      (mul_le_mul_of_nonneg_right hc_le (by positivity)).trans_lt hgt
    obtain ⟨a, d, M₁, M₄, had, hadj_ad, hdM, hcM₁, hcM₄, hM₁_sp, hM₄_sp⟩ :=
      pigeonhole_c3 ht4_crem hgt'
    have hm2 : 2 ≤ P.m := by
      have hp_le1 : p ≤ 1 := div_le_one_of_le₀
        (Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hn1))) hsqrt_pos.le
      exact Nat.cast_le.mp (hpm2.trans ((mul_le_mul_of_nonneg_right hp_le1
        (Nat.cast_nonneg P.m)).trans_eq (one_mul _)))
    have h2 : 2 ≤ #(P.part a) / (P.m / 2) := by
      rw [P.card_part a]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.mul_div_le P.m 2)
    have hm_div3 : (P.m : ℝ) / 3 ≤ ((P.m / 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
      have hdiv := Nat.div_add_mod P.m 2
      have hmod := Nat.mod_lt P.m (by decide : 0 < 2)
      exact_mod_cast (by omega : P.m ≤ (P.m / 2) * 3)
    let A₀ := sliceSet (P.part a) (P.m / 2) ⟨0, by omega⟩
    let A₂ := sliceSet (P.part a) (P.m / 2) ⟨1, by omega⟩
    have hcA₀ : (P.m : ℝ) / 3 ≤ (#A₀ : ℝ) := by rw [card_sliceSet]; exact hm_div3
    have hcA₂ : (P.m : ℝ) / 3 ≤ (#A₂ : ℝ) := by rw [card_sliceSet]; exact hm_div3
    have hm_div3_d : (P.m : ℝ) / 3 ≤ (#(P.part d) : ℝ) := by
      rw [P.card_part d]; linarith only [Nat.cast_nonneg (α := ℝ) P.m]
    have hcnt := sparse_c5_counting_config hfree P hm1 hn1 htm_ge hd₀_pos hγ_pos hδ_pos
      hδ6 hδ_d hδ_η (sliceSet_subset _ _ ⟨0, by omega⟩) (sliceSet_subset _ _ ⟨1, by omega⟩)
      subset_rfl (pairwise_disjoint_sliceSet _ _ (Fin.ne_of_val_ne Nat.zero_ne_one))
      ((P.disj_parts had).mono_left (sliceSet_subset _ _ _))
      ((P.disj_parts had).mono_left (sliceSet_subset _ _ _))
      hcA₀ hcA₂ hm_div3_d hdM
      (by dsimp only [γ]; linarith only [hcM₁]) (by dsimp only [γ]; linarith only [hcM₄])
      (fun j hj ↦ ⟨(hM₁_sp j hj).1, (hM₁_sp j hj).1, (hM₁_sp j hj).2.1⟩)
      (fun k hk ↦ ⟨(hM₄_sp k hk).1, (hM₄_sp k hk).1, (hM₄_sp k hk).2.1⟩)
      (fun j hj ↦ ⟨(hM₁_sp j hj).2.2.1.2.1, (hM₁_sp j hj).2.2.1.2.2.2⟩)
      (fun j hj ↦ ⟨bipDensity_comm G _ _ ▸ (hM₁_sp j hj).2.2.1.2.1,
        (hM₁_sp j hj).2.2.1.2.2.2.symm⟩)
      (fun k hk ↦ ⟨(hM₄_sp k hk).2.2.1.2.1, (hM₄_sp k hk).2.2.1.2.2.2⟩)
      (fun k hk ↦ ⟨(hM₄_sp k hk).2.2.2.2.1, (hM₄_sp k hk).2.2.2.2.2.2⟩)
      ⟨hadj_ad.2.1, hadj_ad.2.2.2⟩
    have hcnt' : (d₀ * η ^ 4 / 54) * p * (P.m : ℝ) ^ 3 ≤
        (G.labelledCopyCount (SimpleGraph.cycleGraph 5) : ℝ) := hcnt
    linarith only [hcnt', hlab_lt]
  obtain ⟨R₁, _, hR₁_le, hR₁_del, hR₁_free3⟩ := hrem3 R hR_c3_le
  have hR₁_c5_le : (R₁.labelledCopyCount (SimpleGraph.cycleGraph 5) : ℝ) ≤
      δ_rem5 * (Fintype.card (Fin t) : ℝ) ^ Fintype.card (Fin 5) := by
    simp only [Fintype.card_fin]; by_contra hgt; push Not at hgt
    have hc_le : c_rem ≤ δ_rem5 := (min_le_right _ _).trans (min_le_right _ _)
    have hgt' : c_rem * (t : ℝ) ^ 5 < (R₁.labelledCopyCount (SimpleGraph.cycleGraph 5) : ℝ) :=
      (mul_le_mul_of_nonneg_right hc_le (by positivity)).trans_lt hgt
    obtain ⟨i₀, i₂, i₃, M₁, M₄, hi02, hi03, hi23, hadj23, hdM, hcM₁, hcM₄, hM₁_sp, hM₄_sp⟩ :=
      pigeonhole_c5 hc_rem_pos ht4_crem hgt'
    have h23R := hR₁_le hadj23
    have hm_ge3 : ∀ i : Fin t, (P.m : ℝ) / 3 ≤ (#(P.part i) : ℝ) := fun i ↦ by
      rw [P.card_part i]; linarith only [Nat.cast_nonneg (α := ℝ) P.m]
    have hcnt := sparse_c5_counting_config hfree P hm1 hn1 htm_ge hd₀_pos hγ_pos hδ_pos
      hδ6 hδ_d hδ_η subset_rfl subset_rfl subset_rfl
      (P.disj_parts hi02) (P.disj_parts hi03) (P.disj_parts hi23)
      (hm_ge3 i₀) (hm_ge3 i₂) (hm_ge3 i₃) hdM hcM₁ hcM₄
      (fun j hj ↦ ⟨(hM₁_sp j hj).1, (hM₁_sp j hj).2.1, (hM₁_sp j hj).2.2.1⟩)
      (fun k hk ↦ ⟨(hM₄_sp k hk).1, (hM₄_sp k hk).2.1, (hM₄_sp k hk).2.2.1⟩)
      (fun j hj ↦ ⟨(hR₁_le (hM₁_sp j hj).2.2.2.1).2.1, (hR₁_le (hM₁_sp j hj).2.2.2.1).2.2.2⟩)
      (fun j hj ↦ ⟨(hR₁_le (hM₁_sp j hj).2.2.2.2).2.1, (hR₁_le (hM₁_sp j hj).2.2.2.2).2.2.2⟩)
      (fun k hk ↦ ⟨(hR₁_le (hM₄_sp k hk).2.2.2.1).2.1, (hR₁_le (hM₄_sp k hk).2.2.2.1).2.2.2⟩)
      (fun k hk ↦ ⟨(hR₁_le (hM₄_sp k hk).2.2.2.2).2.1, (hR₁_le (hM₄_sp k hk).2.2.2.2).2.2.2⟩)
      ⟨h23R.2.1, h23R.2.2.2⟩
    have hcnt' : (d₀ * η ^ 4 / 54) * p * (P.m : ℝ) ^ 3 ≤
        (G.labelledCopyCount (SimpleGraph.cycleGraph 5) : ℝ) := hcnt
    linarith only [hcnt', hlab_lt]
  obtain ⟨R', _, hR'_le1, hR'_del1, hR'_free5⟩ := hrem5 R₁ hR₁_c5_le
  have hR'_free3 : (SimpleGraph.cycleGraph 3).Free R' :=
    fun ⟨f⟩ ↦ hR₁_free3 ⟨(SimpleGraph.Copy.ofLE R' R₁ hR'_le1).comp f⟩
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ ∃ i j : Fin t, u ∈ P.part i ∧ v ∈ P.part j ∧ R'.Adj i j
      symm := ⟨fun u v ⟨huv, i, j, hi, hj, hij⟩ ↦ ⟨huv.symm, j, i, hj, hi, hij.symm⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  refine ⟨G', inferInstance, fun _ _ h ↦ h.1, ?_,
    free_cycleGraph_five_of_blowup P hR'_free3 hR'_free5 fun h ↦ h.2⟩
  have htwo_del : 2 * (#(G.edgeFinset \ G'.edgeFinset) : ℝ) =
      (bipEdgeCount (G \ G') Finset.univ Finset.univ : ℝ) := by
    exact_mod_cast two_mul_card_sdiff_edgeFinset_eq_bipEdgeCount G G'
  let U := Finset.univ.biUnion P.part
  have hdecomp : (bipEdgeCount (G \ G') Finset.univ Finset.univ : ℝ) ≤
      2 * (bipEdgeCount G P.V₀ Finset.univ : ℝ) +
        ∑ i : Fin t, ∑ j : Fin t, (bipEdgeCount (G \ G') (P.part i) (P.part j) : ℝ) := by
    have hdisjU : Disjoint P.V₀ U := by
      rw [Finset.disjoint_biUnion_right]; exact fun i _ ↦ P.disj_V₀ i
    have h1 := P.cover ▸ bipEdgeCount_union_left (G \ G') hdisjU Finset.univ
    have h2 := P.cover ▸ bipEdgeCount_union_right (G \ G') U hdisjU
    have hb1 := bipEdgeCount_mono_graph (sdiff_le : G \ G' ≤ G) P.V₀ Finset.univ
    have hb2 := ((bipEdgeCount_mono_sets (subset_univ U) subset_rfl).trans
      (bipEdgeCount_mono_graph (sdiff_le : G \ G' ≤ G) Finset.univ P.V₀)).trans_eq
      (bipEdgeCount_comm G Finset.univ P.V₀)
    have hUU : bipEdgeCount (G \ G') U U =
        ∑ i : Fin t, ∑ j : Fin t, bipEdgeCount (G \ G') (P.part i) (P.part j) := by
      rw [bipEdgeCount_biUnion_left (G \ G') Finset.univ P.part U
        (fun _ _ _ _ hne ↦ P.disj_parts hne)]
      exact sum_congr rfl fun i _ ↦
        bipEdgeCount_biUnion_right (G \ G') (P.part i) Finset.univ P.part
          (fun _ _ _ _ hne ↦ P.disj_parts hne)
    exact_mod_cast (by omega : bipEdgeCount (G \ G') Finset.univ Finset.univ ≤
      2 * bipEdgeCount G P.V₀ Finset.univ +
        ∑ i : Fin t, ∑ j : Fin t, bipEdgeCount (G \ G') (P.part i) (P.part j))
  have hTerm1 : 2 * (bipEdgeCount G P.V₀ Finset.univ : ℝ) ≤
      (μ₀ / 3) * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hb := bipEdgeCount_le_two_mul_sqrt hfree hn1 P.V₀ hτ_pos.le
      (hτ_half.trans (by norm_num)) hV₀_τ
    have hsqτ : Real.sqrt τ ≤ μ₀ / 12 :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
    have hm := mul_le_mul_of_nonneg_right hsqτ (mul_nonneg hn_pos.le hsqrt_pos.le)
    linarith only [hb, hm]
  have hTerm_diag : (∑ i : Fin t, (bipEdgeCount G (P.part i) (P.part i) : ℝ)) ≤
      (μ₀ / 3) * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hper : ∀ i : Fin t, (bipEdgeCount G (P.part i) (P.part i) : ℝ) ≤
        2 * (P.m : ℝ) * Real.sqrt (P.m : ℝ) := fun i ↦ by
      have hb := c4_free_bipartite_edges_le hfree (P.part i) (P.part i)
      rw [P.card_part i] at hb
      have h1m : (1 : ℝ) ≤ Real.sqrt (P.m : ℝ) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hm1))
      nlinarith only [hb, h1m, Nat.cast_nonneg (α := ℝ) P.m]
    have hsum : (∑ i : Fin t, (bipEdgeCount G (P.part i) (P.part i) : ℝ)) ≤
        2 * ((t : ℝ) * (P.m : ℝ)) * Real.sqrt (P.m : ℝ) :=
      ((sum_le_sum fun i _ ↦ hper i).trans_eq
        (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    have hsqrt_tm : Real.sqrt (t : ℝ) * Real.sqrt (P.m : ℝ) ≤ Real.sqrt (n : ℝ) :=
      (Real.sqrt_mul (Nat.cast_nonneg t) (P.m : ℝ)).symm.trans_le (Real.sqrt_le_sqrt htm_le_n)
    have h6_sqrt : 6 / μ₀ ≤ Real.sqrt (t : ℝ) := by
      have hsq : (6 / μ₀) ^ 2 ≤ (t : ℝ) := (Nat.le_ceil _).trans
        (Nat.cast_le.mpr (((le_max_left _ _).trans (le_max_right _ _)).trans ht₀_t))
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hsqrt_m : Real.sqrt (P.m : ℝ) ≤ (μ₀ / 6) * Real.sqrt (n : ℝ) := by
      have hm := (mul_le_mul_of_nonneg_right h6_sqrt (Real.sqrt_nonneg (P.m : ℝ))).trans hsqrt_tm
      rw [div_mul_eq_mul_div, div_le_iff₀ hμ₀_pos] at hm; linarith only [hm]
    have hm2 := mul_le_mul htm_le_n hsqrt_m (Real.sqrt_nonneg _) hn_pos.le
    linarith only [hsum, hm2]
  have hsq_n := Real.mul_self_sqrt hn_pos.le
  have hpn2 : p * (n : ℝ) ^ 2 = (n : ℝ) * Real.sqrt (n : ℝ) := by
    dsimp only [p]
    calc (1 / Real.sqrt (n : ℝ)) * (n : ℝ) ^ 2
      _ = (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) := by
          rw [hsq_n]; ring
      _ = (n : ℝ) * Real.sqrt (n : ℝ) := by field_simp [hsqrt_pos.ne']
  have hpm2_le : (t : ℝ) ^ 2 * (P.m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    (by ring : (t : ℝ) ^ 2 * (P.m : ℝ) ^ 2 = ((t : ℝ) * (P.m : ℝ)) ^ 2).trans_le
      (pow_le_pow_left₀ (by positivity) htm_le_n 2)
  have hTerm_crowd : (∑ i : Fin t, ∑ j ∈ Finset.univ.filter
      (fun j : Fin t ↦ C * p < bipDensity G (P.part i) (P.part j)),
        (bipEdgeCount G (P.part i) (P.part j) : ℝ)) ≤
      (μ₀ / 3) * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hsum : (∑ i : Fin t, ∑ j ∈ Finset.univ.filter
        (fun j : Fin t ↦ C * p < bipDensity G (P.part i) (P.part j)),
          (bipEdgeCount G (P.part i) (P.part j) : ℝ)) ≤
        (4 / C) * ((t : ℝ) * (P.m : ℝ)) * Real.sqrt (n : ℝ) :=
      (sum_le_sum fun i _ ↦ row_crowd_edges_le hfree P hm1 hn1 hC4 hpm2 i).trans_eq
        (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    have hm1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htm_le_n (by positivity : 0 ≤ 4 / C)) hsqrt_pos.le
    have hm2' := mul_le_mul_of_nonneg_right h4_div_C (mul_nonneg hn_pos.le hsqrt_pos.le)
    linarith only [hsum, hm1, hm2']
  let DelR := (Finset.univ ×ˢ Finset.univ).filter fun q : Fin t × Fin t ↦
    R.Adj q.1 q.2 ∧ ¬ R'.Adj q.1 q.2
  have hDelR_card : (#DelR : ℝ) ≤ ρ * (t : ℝ) ^ 2 := by
    have hsub : R.edgeFinset \ R'.edgeFinset ⊆
        (R.edgeFinset \ R₁.edgeFinset) ∪ (R₁.edgeFinset \ R'.edgeFinset) := fun e he ↦
      if he1 : e ∈ R₁.edgeFinset then mem_union_right _ (mem_sdiff.mpr ⟨he1, (mem_sdiff.mp he).2⟩)
      else mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1, he1⟩)
    have hdel_tot : (#(R.edgeFinset \ R'.edgeFinset) : ℝ) ≤ (ρ / 2) * (t : ℝ) ^ 2 := by
      simp only [Fintype.card_fin] at hR₁_del hR'_del1
      have hc : (#(R.edgeFinset \ R'.edgeFinset) : ℝ) ≤
          (#(R.edgeFinset \ R₁.edgeFinset) : ℝ) + (#(R₁.edgeFinset \ R'.edgeFinset) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      linarith only [hc, hR₁_del, hR'_del1]
    have hDelR_eq : #DelR = 2 * #(R.edgeFinset \ R'.edgeFinset) := by
      rw [two_mul_card_sdiff_edgeFinset_eq_bipEdgeCount R R', bipEdgeCount_def]
      rfl
    have hDelR_eqR : (#DelR : ℝ) = 2 * (#(R.edgeFinset \ R'.edgeFinset) : ℝ) := by
      exact_mod_cast hDelR_eq
    linarith only [hDelR_eqR, hdel_tot]
  have hGrid_ub : (∑ i : Fin t, ∑ j : Fin t, (bipEdgeCount (G \ G') (P.part i) (P.part j) : ℝ)) ≤
      (∑ i : Fin t, (bipEdgeCount G (P.part i) (P.part i) : ℝ)) +
      (∑ i : Fin t, ∑ j : Fin t, d₀ * p * (P.m : ℝ) ^ 2) +
      (∑ i : Fin t, ∑ j ∈ Finset.univ.filter
        (fun j : Fin t ↦ C * p < bipDensity G (P.part i) (P.part j)),
          (bipEdgeCount G (P.part i) (P.part j) : ℝ)) +
      (#(irregPairs G P δ p) : ℝ) * (C * p * (P.m : ℝ) ^ 2) +
      (#DelR : ℝ) * (C * p * (P.m : ℝ) ^ 2) := by
    have hcell : ∀ i j : Fin t, (bipEdgeCount (G \ G') (P.part i) (P.part j) : ℝ) ≤
        (if i = j then (bipEdgeCount G (P.part i) (P.part j) : ℝ) else 0) +
        d₀ * p * (P.m : ℝ) ^ 2 +
        (if C * p < bipDensity G (P.part i) (P.part j) then
          (bipEdgeCount G (P.part i) (P.part j) : ℝ) else 0) +
        (if (i, j) ∈ irregPairs G P δ p then C * p * (P.m : ℝ) ^ 2 else 0) +
        (if (i, j) ∈ DelR then C * p * (P.m : ℝ) ^ 2 else 0) := fun i j ↦ by
      have hm2_pos : 0 < (P.m : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
      have hd_nn : 0 ≤ d₀ * p * (P.m : ℝ) ^ 2 := by positivity
      have h1_nn : 0 ≤ if i = j then (bipEdgeCount G (P.part i) (P.part j) : ℝ) else 0 := by
        split_ifs <;> positivity
      have h3_nn : 0 ≤ if C * p < bipDensity G (P.part i) (P.part j) then
          (bipEdgeCount G (P.part i) (P.part j) : ℝ) else 0 := by split_ifs <;> positivity
      have h4_nn : 0 ≤ if (i, j) ∈ irregPairs G P δ p then C * p * (P.m : ℝ) ^ 2 else 0 := by
        split_ifs <;> positivity
      have h5_nn : 0 ≤ if (i, j) ∈ DelR then C * p * (P.m : ℝ) ^ 2 else 0 := by
        split_ifs <;> positivity
      by_cases hR'ij : R'.Adj i j
      · have hz : bipEdgeCount (G \ G') (P.part i) (P.part j) = 0 := by
          rw [bipEdgeCount_def, card_eq_zero, filter_eq_empty_iff]
          intro q hq hadj; rcases mem_product.mp hq with ⟨hqi, hqj⟩
          rcases (SimpleGraph.sdiff_adj G G' q.1 q.2).mp hadj with ⟨hG_q, hnotG'⟩
          exact hnotG' ⟨hG_q, i, j, hqi, hqj, hR'ij⟩
        rw [hz, Nat.cast_zero]; linarith only [hd_nn, h1_nn, h3_nn, h4_nn, h5_nn]
      have hleG : (bipEdgeCount (G \ G') (P.part i) (P.part j) : ℝ) ≤
          (bipEdgeCount G (P.part i) (P.part j) : ℝ) :=
        Nat.cast_le.mpr (bipEdgeCount_mono_graph sdiff_le _ _)
      by_cases hij : i = j
      · have hit : (if i = j then (bipEdgeCount G (P.part i) (P.part j) : ℝ) else 0) =
            (bipEdgeCount G (P.part i) (P.part j) : ℝ) := ite_eq_left_iff.mpr fun h ↦ absurd hij h
        linarith only [hleG, hit, hd_nn, h3_nn, h4_nn, h5_nn]
      by_cases hcr : C * p < bipDensity G (P.part i) (P.part j)
      · have hit : (if C * p < bipDensity G (P.part i) (P.part j) then
            (bipEdgeCount G (P.part i) (P.part j) : ℝ) else 0) =
            (bipEdgeCount G (P.part i) (P.part j) : ℝ) := ite_eq_left_iff.mpr fun h ↦ absurd hcr h
        linarith only [hleG, hit, h1_nn, hd_nn, h4_nn, h5_nn]
      push Not at hcr
      have hle_Cp : (bipEdgeCount G (P.part i) (P.part j) : ℝ) ≤ C * p * (P.m : ℝ) ^ 2 := by
        rw [bipDensity_def, P.card_part i, P.card_part j, ← sq] at hcr
        exact (div_le_iff₀ hm2_pos).mp hcr
      by_cases hsp : bipDensity G (P.part i) (P.part j) < d₀ * p
      · rw [bipDensity_def, P.card_part i, P.card_part j, ← sq] at hsp
        have hle_d₀ := ((div_lt_iff₀ hm2_pos).mp hsp).le
        linarith only [hleG, hle_d₀, h1_nn, h3_nn, h4_nn, h5_nn]
      push Not at hsp
      by_cases hreg : IsSparseBipRegular G (P.part i) (P.part j) δ p
      · have hmemD : (i, j) ∈ DelR := mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ i, mem_univ j⟩,
          ⟨hij, hsp, hcr, hreg⟩, hR'ij⟩
        have hit : (if (i, j) ∈ DelR then C * p * (P.m : ℝ) ^ 2 else 0) =
            C * p * (P.m : ℝ) ^ 2 := ite_eq_left_iff.mpr fun h ↦ absurd hmemD h
        linarith only [hleG, hle_Cp, hit, h1_nn, hd_nn, h3_nn, h4_nn]
      · have hmemI : (i, j) ∈ irregPairs G P δ p := mem_irregPairs_iff.mpr ⟨hij, hreg⟩
        have hit : (if (i, j) ∈ irregPairs G P δ p then C * p * (P.m : ℝ) ^ 2 else 0) =
            C * p * (P.m : ℝ) ^ 2 := ite_eq_left_iff.mpr fun h ↦ absurd hmemI h
        linarith only [hleG, hle_Cp, hit, h1_nn, hd_nn, h3_nn, h5_nn]
    have hsum := sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcell i j
    simp only [sum_add_distrib] at hsum
    have hs1 : (∑ i : Fin t, ∑ j : Fin t,
        if i = j then (bipEdgeCount G (P.part i) (P.part j) : ℝ) else 0) =
        ∑ i : Fin t, (bipEdgeCount G (P.part i) (P.part i) : ℝ) :=
      sum_congr rfl fun i _ ↦ by simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    have hs3 : ∀ i : Fin t, (∑ j : Fin t, if C * p < bipDensity G (P.part i) (P.part j) then
        (bipEdgeCount G (P.part i) (P.part j) : ℝ) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ C * p < bipDensity G (P.part i) (P.part j)),
          (bipEdgeCount G (P.part i) (P.part j) : ℝ) := fun i ↦ by rw [← sum_filter]
    have hs_set : ∀ (S : Finset (Fin t × Fin t)) (val : ℝ),
        (∑ i : Fin t, ∑ j : Fin t, if (i, j) ∈ S then val else 0) = (#S : ℝ) * val := fun S val ↦ by
      rw [← Fintype.sum_prod_type fun q : Fin t × Fin t ↦ if q ∈ S then val else 0,
        ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (subset_univ S),
        sum_const, nsmul_eq_mul]
    rw [hs1, sum_congr rfl fun i _ ↦ hs3 i, hs_set (irregPairs G P δ p), hs_set DelR] at hsum
    exact hsum
  have hTerm_sp : (∑ i : Fin t, ∑ j : Fin t, d₀ * p * (P.m : ℝ) ^ 2) ≤
      (μ₀ / 3) * (n : ℝ) * Real.sqrt (n : ℝ) := by
    calc (∑ i : Fin t, ∑ j : Fin t, d₀ * p * (P.m : ℝ) ^ 2)
      _ = d₀ * p * ((t : ℝ) ^ 2 * (P.m : ℝ) ^ 2) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (μ₀ / 3) * (p * (n : ℝ) ^ 2) := by
          dsimp only [d₀]
          exact (mul_le_mul_of_nonneg_left hpm2_le (by positivity)).trans_eq (by ring)
      _ = (μ₀ / 3) * (n : ℝ) * Real.sqrt (n : ℝ) := by rw [hpn2]; ring
  have hTerm_irreg : (#(irregPairs G P δ p) : ℝ) * (C * p * (P.m : ℝ) ^ 2) ≤
      (μ₀ / 6) * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hirreg_le' : (#(irregPairs G P δ p) : ℝ) ≤ δ * (t : ℝ) ^ 2 := hirreg_le
    calc (#(irregPairs G P δ p) : ℝ) * (C * p * (P.m : ℝ) ^ 2)
      _ ≤ (δ * (t : ℝ) ^ 2) * (C * p * (P.m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hirreg_le' (by positivity)
      _ = (δ * C) * (p * ((t : ℝ) ^ 2 * (P.m : ℝ) ^ 2)) := by ring
      _ ≤ (μ₀ / 6) * (p * (n : ℝ) ^ 2) :=
          mul_le_mul hδ_C (mul_le_mul_of_nonneg_left hpm2_le hp_pos.le) (by positivity)
            (by positivity)
      _ = (μ₀ / 6) * (n : ℝ) * Real.sqrt (n : ℝ) := by rw [hpn2]; ring
  have hTerm_delR : (#DelR : ℝ) * (C * p * (P.m : ℝ) ^ 2) ≤
      (μ₀ / 6) * (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hρC : ρ * C = μ₀ / 6 := by dsimp only [ρ]; field_simp [hC_pos.ne']
    calc (#DelR : ℝ) * (C * p * (P.m : ℝ) ^ 2)
      _ ≤ (ρ * (t : ℝ) ^ 2) * (C * p * (P.m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hDelR_card (by positivity)
      _ = (ρ * C) * (p * ((t : ℝ) ^ 2 * (P.m : ℝ) ^ 2)) := by ring
      _ ≤ (μ₀ / 6) * (p * (n : ℝ) ^ 2) := by
          rw [hρC]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpm2_le hp_pos.le) (by positivity)
      _ = (μ₀ / 6) * (n : ℝ) * Real.sqrt (n : ℝ) := by rw [hpn2]; ring
  have htot_bip : (bipEdgeCount (G \ G') Finset.univ Finset.univ : ℝ) ≤
      (5 / 3) * μ₀ * (n : ℝ) * Real.sqrt (n : ℝ) := by
    linarith only [hdecomp, hTerm1, hGrid_ub, hTerm_diag, hTerm_sp, hTerm_crowd,
      hTerm_irreg, hTerm_delR]
  rw [rpow_three_halves_eq hn_pos.le]
  have hstrict : μ₀ * ((n : ℝ) * Real.sqrt (n : ℝ)) < μ * ((n : ℝ) * Real.sqrt (n : ℝ)) :=
    mul_lt_mul_of_pos_right hμ₀_lt (mul_pos hn_pos hsqrt_pos)
  linarith only [htwo_del, htot_bip, hstrict, hμ₀_pos, hn_pos, hsqrt_pos]

end Papers.arxiv_2608_24740
