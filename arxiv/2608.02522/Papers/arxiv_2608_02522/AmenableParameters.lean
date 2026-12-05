module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Locally bipartite
   subgraphs via multicolor Ramsey numbers", arXiv:2608.02522v2, https://arxiv.org/abs/2608.02522v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.Duality
public import PaperLib.Combinatorics.FractionalColoring.HallRatio
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2608_02522.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# $\chi$-Amenability of Chromatic Number, Fractional Chromatic Number, and Hall Ratio

This module establishes, in Lean with standard Lean axioms, that the chromatic number $\chi$, the
fractional chromatic number $\chi_f$, and the Hall ratio `SimpleGraph.hallRatio` ($\rho$) are
$\chi$-amenable finite graph parameters:

1. **Chromatic number**: union submultiplicativity
   `(G₁ ⊔ G₂).chromaticNumber.toNat ≤ G₁.chromaticNumber.toNat * G₂.chromaticNumber.toNat` via
   product colorings, and $\chi$-amenability with constant `C = 1` via the full subgraph `⊤`.
2. **Union submultiplicativity of $\rho$ and $\chi_f$**: iterated maximum-independent-set
   extraction on induced subgraphs proves `(G₁ ⊔ G₂).hallRatio ≤ G₁.hallRatio * G₂.hallRatio`, and
   tensor-intersection convolution of optimal fractional colorings proves
   `(G₁ ⊔ G₂).fractionalChromaticNumber ≤`
   `G₁.fractionalChromaticNumber * G₂.fractionalChromaticNumber`.
3. **Subgraph chromatic-control with constant $C = \frac{2}{1 - e^{-1}}$**:
   - For $\chi_f$, strong LP duality yields optimal primal weights $\gamma$ and dual clique weights
     $\mu$ of common value $z = \chi_f(G)$; sampling $k = \lceil z \rceil$ independent sets from
     $\gamma / z$ over the finite product space `Fin k → G.indepSets` produces an induced subgraph
     `G'` covered by $k$ independent sets whose restricted dual clique weight is at least
     $z (1 - e^{-1})$.
   - For $\rho$, greedy removal of $k = \lceil \rho(G) \rceil$ maximum independent sets from an
     optimal induced vertex subset covers at least $(1 - e^{-1}) |V(H)|$ vertices while keeping
     independence number at most $\alpha(H)$.

## Main declarations

- **Chromatic number**: `chromaticNumber_sup_le_mul`, `isChiAmenable_chromaticNumber`.
- **Union submultiplicativity**: `hallRatio_sup_le_mul`, `fractionalChromaticNumber_sup_le_mul`,
  `hallRatio_and_fractionalChromaticNumber_sup_le_mul`.
- **Subgraph chromatic-control and $\chi$-amenability**:
  `one_le_two_div_one_sub_exp_neg_one`,
  `exists_subgraph_fractionalChromaticNumber_chi_bound`,
  `exists_subgraph_hallRatio_chi_bound`,
  `isChiAmenable_fractionalChromaticNumber`,
  `isChiAmenable_hallRatio`.

## Source correspondence

Corresponds to `general.tex`:
- Section 1 (`\label{thm:amenable}`): $\chi$-amenability of $\chi$, $\chi_f$, and $\rho$.
- Section 4.1 (`\label{sec:amenable}`, `\label{lem:productver1}`, `\label{lem:amenver1}`): union
  submultiplicativity and subgraph chromatic-control for $\chi$, $\chi_f$, and $\rho$.
-/

@[expose] public section

open scoped BigOperators SimpleGraph

namespace Papers.arxiv_2608_02522

universe u

/-! ### 1. Chromatic Number $\chi$ is $\chi$-Amenable -/

section ChromaticNumber

private lemma colorable_sup_mul {V : Type*} {G₁ G₂ : SimpleGraph V} {n₁ n₂ : ℕ}
    (h₁ : G₁.Colorable n₁) (h₂ : G₂.Colorable n₂) : (G₁ ⊔ G₂).Colorable (n₁ * n₂) := by
  obtain ⟨c₁⟩ := h₁
  obtain ⟨c₂⟩ := h₂
  let cProd : (G₁ ⊔ G₂).Coloring (Fin n₁ × Fin n₂) :=
    SimpleGraph.Coloring.mk (fun v ↦ (c₁ v, c₂ v)) fun {u v} hadj hEq ↦ by
      rw [SimpleGraph.sup_adj] at hadj
      rcases hadj with hadj₁ | hadj₂
      · exact c₁.valid hadj₁ (Prod.ext_iff.mp hEq).1
      · exact c₂.valid hadj₂ (Prod.ext_iff.mp hEq).2
  exact ⟨(G₁ ⊔ G₂).recolorOfEquiv finProdFinEquiv cProd⟩

/-- **Union submultiplicativity of the chromatic number**: for any two simple graphs `G₁` and `G₂`
on a common finite vertex type `V`, the chromatic number of `G₁ ⊔ G₂` is at most the product of
the chromatic numbers of `G₁` and `G₂`. -/
theorem chromaticNumber_sup_le_mul {V : Type*} [Finite V] (G₁ G₂ : SimpleGraph V) :
    (G₁ ⊔ G₂).chromaticNumber.toNat ≤
      G₁.chromaticNumber.toNat * G₂.chromaticNumber.toNat := by
  have hc₁ : G₁.Colorable G₁.chromaticNumber.toNat := G₁.colorable_chromaticNumber_of_fintype
  have hc₂ : G₂.Colorable G₂.chromaticNumber.toNat := G₂.colorable_chromaticNumber_of_fintype
  exact ENat.toNat_le_of_le_natCast (colorable_sup_mul hc₁ hc₂).chromaticNumber_le

/-- The chromatic number `G ↦ (G.chromaticNumber.toNat : ℝ)` is a $\chi$-amenable graph
parameter (witnessed by constant `C = 1` and the full subgraph `⊤`). -/
theorem isChiAmenable_chromaticNumber :
    IsChiAmenable.{u}
      (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ (G.chromaticNumber.toNat : ℝ)) := by
  rw [isChiAmenable_def]
  refine ⟨fun G ↦ Nat.cast_nonneg _, fun G₁ G₂ ↦ ?_, 1, le_rfl, fun G ↦ ⟨⊤, fun {_} ↦ ?_⟩⟩
  · exact_mod_cast chromaticNumber_sup_le_mul G₁ G₂
  · have hiso : (⊤ : G.Subgraph).coe ≃g G := SimpleGraph.Subgraph.topIso
    have hchi : (⊤ : G.Subgraph).coe.chromaticNumber = G.chromaticNumber :=
      le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom hiso.toHom)
        (SimpleGraph.chromaticNumber_mono_of_hom hiso.symm.toHom)
    rw [hchi, div_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩

end ChromaticNumber

/-! ### 2. Union Submultiplicativity of Hall Ratio and Fractional Chromatic Number -/

section Submultiplicativity

private lemma exists_max_indep_finset_subset {V : Type*} [Finite V] (G : SimpleGraph V)
    {s : Finset V} (hs : s.Nonempty) :
    ∃ I : Finset V, I.Nonempty ∧ I ⊆ s ∧ G.IsIndepSet (I : Set V) ∧
      I.card = (G.induce (s : Set V)).indepNum ∧
      (s.card : ℝ) ≤ G.hallRatio * (I.card : ℝ) := by
  have : Nonempty (s : Set V) := hs.coe_sort
  obtain ⟨I₀, hI₀⟩ := (G.induce (s : Set V)).exists_isNIndepSet_indepNum
  have hpos : 0 < (G.induce (s : Set V)).indepNum :=
    (G.induce (s : Set V)).one_le_indepNum_of_nonempty
  let I : Finset V := I₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hcard : I.card = (G.induce (s : Set V)).indepNum :=
    (Finset.card_map _).trans hI₀.card_eq
  have hI_ne : I.Nonempty := Finset.card_pos.mp (hcard ▸ hpos)
  have hIs : I ⊆ s := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_coe.mp x.2
  have hI_ind : G.IsIndepSet (I : Set V) := by
    rw [Finset.coe_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
    exact hI₀.isIndepSet hx hy (Subtype.coe_ne_coe.mp hne) hadj
  have hdiv : (s.card : ℝ) / (I.card : ℝ) ≤ G.hallRatio := by
    rw [hcard]
    exact G.div_indepNum_induce_le_hallRatio hs
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (hcard ▸ hpos)
  exact ⟨I, hI_ne, hIs, hI_ind, hcard, (div_le_iff₀ hI_pos).mp hdiv⟩

private lemma card_le_indepNum_induce_of_subset {V : Type*} [Finite V] {G : SimpleGraph V}
    {J s : Finset V} (hJs : J ⊆ s) (hJ_ind : G.IsIndepSet (J : Set V)) :
    J.card ≤ (G.induce (s : Set V)).indepNum := by
  classical
  cases nonempty_fintype V
  let J₀ : Finset (s : Set V) := Finset.univ.filter fun x : (s : Set V) ↦ x.1 ∈ J
  have hmap : J₀.map ⟨Subtype.val, Subtype.val_injective⟩ = J := by
    ext v
    simp only [J₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨fun ⟨w, _, hwJ, hwv⟩ ↦ hwv ▸ hwJ,
      fun hvJ ↦ ⟨v, Finset.mem_coe.mpr (hJs hvJ), hvJ, rfl⟩⟩
  have hcard : J₀.card = J.card := by
    rw [← hmap, Finset.card_map]
  have hJ₀_ind : (G.induce (s : Set V)).IsIndepSet (J₀ : Set (s : Set V)) := by
    intro x hx y hy hxy hadj
    simp only [J₀, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hx hy
    exact hJ_ind hx hy (Subtype.coe_ne_coe.mpr hxy) hadj
  exact hcard ▸ hJ₀_ind.card_le_indepNum

/-- **Union submultiplicativity of the Hall ratio**: for any two simple graphs `G₁` and `G₂` on a
common finite vertex type `V`, `(G₁ ⊔ G₂).hallRatio ≤ G₁.hallRatio * G₂.hallRatio`. -/
theorem hallRatio_sup_le_mul {V : Type*} [Finite V] (G₁ G₂ : SimpleGraph V) :
    (G₁ ⊔ G₂).hallRatio ≤ G₁.hallRatio * G₂.hallRatio := by
  by_cases hV : IsEmpty V
  · rw [SimpleGraph.hallRatio_of_isEmpty, SimpleGraph.hallRatio_of_isEmpty,
      SimpleGraph.hallRatio_of_isEmpty]
    simp
  · have : Nonempty V := not_isEmpty_iff.mp hV
    obtain ⟨s, hs, hs_eq⟩ := (G₁ ⊔ G₂).exists_induce_eq_hallRatio
    rw [← hs_eq]
    obtain ⟨I, hI_ne, hIs, hI_ind, _, hI_bound⟩ := exists_max_indep_finset_subset G₁ hs
    obtain ⟨J, hJ_ne, hJI, hJ_ind, _, hJ_bound⟩ := exists_max_indep_finset_subset G₂ hI_ne
    have hJs : J ⊆ s := hJI.trans hIs
    have hJ_sup_ind : (G₁ ⊔ G₂).IsIndepSet (J : Set V) := by
      intro x hx y hy hxy hadj
      rw [SimpleGraph.sup_adj] at hadj
      rcases hadj with hadj₁ | hadj₂
      · exact hI_ind (Finset.coe_subset.mpr hJI hx) (Finset.coe_subset.mpr hJI hy) hxy hadj₁
      · exact hJ_ind hx hy hxy hadj₂
    have hJ_le_alpha : J.card ≤ ((G₁ ⊔ G₂).induce (s : Set V)).indepNum :=
      card_le_indepNum_induce_of_subset hJs hJ_sup_ind
    have halpha_pos : (0 : ℝ) < (((G₁ ⊔ G₂).induce (s : Set V)).indepNum : ℝ) :=
      Nat.cast_pos.mpr ((Finset.card_pos.mpr hJ_ne).trans_le hJ_le_alpha)
    have hr₁ : 0 ≤ G₁.hallRatio := G₁.hallRatio_nonneg
    have hr₂ : 0 ≤ G₂.hallRatio := G₂.hallRatio_nonneg
    rw [div_le_iff₀ halpha_pos]
    calc
      (s.card : ℝ) ≤ G₁.hallRatio * (I.card : ℝ) := hI_bound
      _ ≤ G₁.hallRatio * (G₂.hallRatio * (J.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hJ_bound hr₁
      _ = (G₁.hallRatio * G₂.hallRatio) * (J.card : ℝ) := (mul_assoc ..).symm
      _ ≤ (G₁.hallRatio * G₂.hallRatio) * (((G₁ ⊔ G₂).induce (s : Set V)).indepNum : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ_le_alpha) (mul_nonneg hr₁ hr₂)

private lemma inter_mem_sup_indepSets {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} {S₁ S₂ : Finset V}
    (h₁ : S₁ ∈ G₁.indepSets) (h₂ : S₂ ∈ G₂.indepSets) :
    S₁ ∩ S₂ ∈ (G₁ ⊔ G₂).indepSets := by
  rw [SimpleGraph.mem_indepSets_iff] at h₁ h₂ ⊢
  intro x hx y hy hxy hadj
  rw [Finset.coe_inter] at hx hy
  rw [SimpleGraph.sup_adj] at hadj
  rcases hadj with hadj₁ | hadj₂
  · exact h₁ hx.1 hy.1 hxy hadj₁
  · exact h₂ hx.2 hy.2 hxy hadj₂

/-- **Union submultiplicativity of the fractional chromatic number**: for any two simple graphs
`G₁` and `G₂` on a common finite vertex type `V`, the fractional chromatic number of `G₁ ⊔ G₂` is
at most `G₁.fractionalChromaticNumber * G₂.fractionalChromaticNumber`. -/
theorem fractionalChromaticNumber_sup_le_mul {V : Type*} [Fintype V] (G₁ G₂ : SimpleGraph V) :
    (G₁ ⊔ G₂).fractionalChromaticNumber ≤
      G₁.fractionalChromaticNumber * G₂.fractionalChromaticNumber := by
  classical
  obtain ⟨γ₁, hγ₁, htot₁⟩ := G₁.exists_isFractionalColoring_eq_fractionalChromaticNumber
  obtain ⟨γ₂, hγ₂, htot₂⟩ := G₂.exists_isFractionalColoring_eq_fractionalChromaticNumber
  let P : Finset (Finset V × Finset V) := G₁.indepSets ×ˢ G₂.indepSets
  let γ : Finset V → ℝ := fun S ↦
    ∑ p ∈ P.filter (fun p ↦ p.1 ∩ p.2 = S), γ₁ p.1 * γ₂ p.2
  have hmaps : ∀ p ∈ P, p.1 ∩ p.2 ∈ (G₁ ⊔ G₂).indepSets := fun p hp ↦
    inter_mem_sup_indepSets (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
  have hγ_nonneg : ∀ S ∈ (G₁ ⊔ G₂).indepSets, 0 ≤ γ S := fun S _ ↦
    Finset.sum_nonneg fun p hp ↦ by
      have hpP := (Finset.mem_filter.mp hp).1
      exact mul_nonneg (hγ₁.nonneg (Finset.mem_product.mp hpP).1)
        (hγ₂.nonneg (Finset.mem_product.mp hpP).2)
  have hγ_vw : ∀ v : V, 1 ≤ (G₁ ⊔ G₂).vertexWeight γ v := fun v ↦ by
    let F₁ : Finset (Finset V) :=
      (Set.toFinite {S : Finset V | G₁.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset
    let F₂ : Finset (Finset V) :=
      (Set.toFinite {S : Finset V | G₂.IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset
    let F : Finset (Finset V) :=
      (Set.toFinite {S : Finset V | (G₁ ⊔ G₂).IsIndepSet (S : Set V) ∧ v ∈ S}).toFinset
    have hfilter_eq :
        P.filter (fun p ↦ p.1 ∩ p.2 ∈ F) = F₁ ×ˢ F₂ := by
      ext ⟨S₁, S₂⟩
      simp only [P, F₁, F₂, F, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq, SimpleGraph.mem_indepSets_iff, Finset.mem_inter]
      refine ⟨fun ⟨⟨h₁, h₂⟩, _, hv₁, hv₂⟩ ↦ ⟨⟨h₁, hv₁⟩, ⟨h₂, hv₂⟩⟩,
        fun ⟨⟨h₁, hv₁⟩, ⟨h₂, hv₂⟩⟩ ↦ ⟨⟨h₁, h₂⟩, ?_, hv₁, hv₂⟩⟩
      exact SimpleGraph.mem_indepSets_iff.mp
        (inter_mem_sup_indepSets (SimpleGraph.mem_indepSets_iff.mpr h₁)
          (SimpleGraph.mem_indepSets_iff.mpr h₂))
    have hvw_prod : (G₁ ⊔ G₂).vertexWeight γ v =
        G₁.vertexWeight γ₁ v * G₂.vertexWeight γ₂ v := by
      calc
        (G₁ ⊔ G₂).vertexWeight γ v
            = ∑ S ∈ F, ∑ p ∈ P.filter (fun p ↦ p.1 ∩ p.2 = S), γ₁ p.1 * γ₂ p.2 :=
          SimpleGraph.vertexWeight_def (G₁ ⊔ G₂) γ v
        _ = ∑ p ∈ P.filter (fun p ↦ p.1 ∩ p.2 ∈ F), γ₁ p.1 * γ₂ p.2 :=
          Finset.sum_fiberwise_eq_sum_filter P F (fun p ↦ p.1 ∩ p.2) (fun p ↦ γ₁ p.1 * γ₂ p.2)
        _ = ∑ p ∈ F₁ ×ˢ F₂, γ₁ p.1 * γ₂ p.2 := by rw [hfilter_eq]
        _ = (∑ S₁ ∈ F₁, γ₁ S₁) * (∑ S₂ ∈ F₂, γ₂ S₂) := by
          rw [Finset.sum_product, ← Finset.sum_mul_sum]
        _ = G₁.vertexWeight γ₁ v * G₂.vertexWeight γ₂ v := by
          rw [← SimpleGraph.vertexWeight_def, ← SimpleGraph.vertexWeight_def]
    rw [hvw_prod]
    simpa using mul_le_mul (hγ₁.one_le_vertexWeight v) (hγ₂.one_le_vertexWeight v)
      zero_le_one (SimpleGraph.vertexWeight_nonneg hγ₁.1 v)
  have hγ_fc : (G₁ ⊔ G₂).IsFractionalColoring γ :=
    (SimpleGraph.isFractionalColoring_def (G₁ ⊔ G₂) γ).mpr ⟨hγ_nonneg, hγ_vw⟩
  have hγ_tot : (G₁ ⊔ G₂).totalWeight γ =
      G₁.fractionalChromaticNumber * G₂.fractionalChromaticNumber := by
    calc
      (G₁ ⊔ G₂).totalWeight γ
          = ∑ S ∈ (G₁ ⊔ G₂).indepSets, ∑ p ∈ P.filter (fun p ↦ p.1 ∩ p.2 = S), γ₁ p.1 * γ₂ p.2 :=
        SimpleGraph.totalWeight_def (G₁ ⊔ G₂) γ
      _ = ∑ p ∈ P, γ₁ p.1 * γ₂ p.2 :=
        Finset.sum_fiberwise_of_maps_to hmaps (fun p ↦ γ₁ p.1 * γ₂ p.2)
      _ = (∑ S₁ ∈ G₁.indepSets, γ₁ S₁) * (∑ S₂ ∈ G₂.indepSets, γ₂ S₂) := by
        rw [Finset.sum_product, ← Finset.sum_mul_sum]
      _ = G₁.totalWeight γ₁ * G₂.totalWeight γ₂ := by
        rw [← SimpleGraph.totalWeight_def, ← SimpleGraph.totalWeight_def]
      _ = G₁.fractionalChromaticNumber * G₂.fractionalChromaticNumber := by
        rw [htot₁, htot₂]
  exact (SimpleGraph.fractionalChromaticNumber_le_totalWeight hγ_fc).trans_eq hγ_tot

/-- Combined union submultiplicativity for both the Hall ratio and the fractional chromatic number
on a common finite vertex type `V`. -/
theorem hallRatio_and_fractionalChromaticNumber_sup_le_mul {V : Type*} [Fintype V]
    (G₁ G₂ : SimpleGraph V) :
    (G₁ ⊔ G₂).hallRatio ≤ G₁.hallRatio * G₂.hallRatio ∧
      (G₁ ⊔ G₂).fractionalChromaticNumber ≤
        G₁.fractionalChromaticNumber * G₂.fractionalChromaticNumber :=
  ⟨hallRatio_sup_le_mul G₁ G₂, fractionalChromaticNumber_sup_le_mul G₁ G₂⟩

end Submultiplicativity

/-! ### 3. Subgraph Chromatic-Control for $\chi_f$ and $\rho$ -/

section SubgraphChromaticControl

private lemma one_sub_exp_neg_one_pos : 0 < 1 - Real.exp (-1) := by
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- The chromatic-control constant `2 / (1 - Real.exp (-1))` is at least `1`. -/
theorem one_le_two_div_one_sub_exp_neg_one : 1 ≤ 2 / (1 - Real.exp (-1)) := by
  have hpos : 0 < 1 - Real.exp (-1) := one_sub_exp_neg_one_pos
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  rw [one_le_div hpos]
  linarith

private lemma one_sub_inv_pow_ceil_le_exp_neg_one {z : ℝ} (hz : 1 ≤ z) :
    (1 - 1 / z) ^ Nat.ceil z ≤ Real.exp (-1) := by
  have hz_pos : 0 < z := by linarith
  have hinv_le : 1 / z ≤ 1 := div_le_one_of_le₀ hz hz_pos.le
  have hbase_nonneg : 0 ≤ 1 - 1 / z := by linarith
  have hbase_exp : 1 - 1 / z ≤ Real.exp (-(1 / z)) := by
    linarith [Real.add_one_le_exp (-(1 / z))]
  have hceil_ge : z ≤ (Nat.ceil z : ℝ) := Nat.le_ceil z
  have hdiv_ge : 1 ≤ (Nat.ceil z : ℝ) / z := (one_le_div hz_pos).mpr hceil_ge
  calc
    (1 - 1 / z) ^ Nat.ceil z ≤ Real.exp (-(1 / z)) ^ Nat.ceil z :=
      pow_le_pow_left₀ hbase_nonneg hbase_exp (Nat.ceil z)
    _ = Real.exp ((Nat.ceil z : ℝ) * (-(1 / z))) :=
      (Real.exp_nat_mul (-(1 / z)) (Nat.ceil z)).symm
    _ = Real.exp (-((Nat.ceil z : ℝ) / z)) := by ring_nf
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)

private lemma chi_control_bounds_of_ceil {z w : ℝ} {m : ℕ} (hz : 1 ≤ z)
    (hm : m ≤ Nat.ceil z) (hw : z * (1 - Real.exp (-1)) ≤ w) :
    z / (2 / (1 - Real.exp (-1))) ≤ w ∧ (m : ℝ) ≤ (2 / (1 - Real.exp (-1))) * w := by
  have hpos : 0 < 1 - Real.exp (-1) := one_sub_exp_neg_one_pos
  have hne : 1 - Real.exp (-1) ≠ 0 := hpos.ne'
  have hz_nonneg : 0 ≤ z := by linarith
  constructor
  · have hdiv_eq : z / (2 / (1 - Real.exp (-1))) = z * (1 - Real.exp (-1)) / 2 := by
      field_simp [hne]
    have hprod_nonneg : 0 ≤ z * (1 - Real.exp (-1)) := mul_nonneg hz_nonneg hpos.le
    rw [hdiv_eq]
    linarith
  · have hm_le : (m : ℝ) ≤ (Nat.ceil z : ℝ) := Nat.cast_le.mpr hm
    have hceil_lt : (Nat.ceil z : ℝ) < z + 1 := Nat.ceil_lt_add_one hz_nonneg
    have h2z : (m : ℝ) ≤ 2 * z := by linarith
    have hC_nonneg : 0 ≤ 2 / (1 - Real.exp (-1)) := div_nonneg zero_le_two hpos.le
    calc
      (m : ℝ) ≤ 2 * z := h2z
      _ = (2 / (1 - Real.exp (-1))) * (z * (1 - Real.exp (-1))) := by field_simp [hne]
      _ ≤ (2 / (1 - Real.exp (-1))) * w := mul_le_mul_of_nonneg_left hw hC_nonneg

private lemma chromaticNumber_induce_biUnion_toNat_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (I : Fin k → Finset V)
    (hI : ∀ j : Fin k, G.IsIndepSet (I j : Set V)) :
    ((⊤ : G.Subgraph).induce
      ((Finset.univ.biUnion I : Finset V) : Set V)).coe.chromaticNumber.toNat ≤ k := by
  let U : Finset V := Finset.univ.biUnion I
  let G' : G.Subgraph := (⊤ : G.Subgraph).induce (U : Set V)
  have hex : ∀ x : G'.verts, ∃ j : Fin k, x.1 ∈ I j := fun x ↦ by
    have hxU : x.1 ∈ (U : Set V) := by simpa [G'] using x.2
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hxU)
    exact ⟨j, hj⟩
  let col : G'.coe.Coloring (Fin k) :=
    SimpleGraph.Coloring.mk (fun x ↦ Classical.choose (hex x)) fun {x y} hadj hEq ↦ by
      have hx : x.1 ∈ I (Classical.choose (hex x)) := Classical.choose_spec (hex x)
      have hy : y.1 ∈ I (Classical.choose (hex x)) := hEq ▸ Classical.choose_spec (hex y)
      exact hI (Classical.choose (hex x)) hx hy (Subtype.coe_ne_coe.mpr hadj.ne)
        (G'.coe_adj_sub x y hadj)
  have hcol : G'.coe.Colorable k := ⟨col⟩
  exact ENat.toNat_le_of_le_natCast hcol.chromaticNumber_le

private lemma one_le_fractionalChromaticNumber_of_nonempty {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.fractionalChromaticNumber :=
  (SimpleGraph.fractionalChromaticNumber_bot_of_nonempty (V := V)).symm.trans_le
    (SimpleGraph.fractionalChromaticNumber_mono bot_le)

private lemma vertexWeight_eq_sum_indepSets_ite_local {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (γ : Finset V → ℝ) (v : V) :
    G.vertexWeight γ v = ∑ S ∈ G.indepSets, if v ∈ S then γ S else 0 := by
  rw [SimpleGraph.vertexWeight_def, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp [SimpleGraph.mem_indepSets_iff]

/-- **Subgraph chromatic-control for the fractional chromatic number**: with
`C = 2 / (1 - Real.exp (-1))`, every finite simple graph `G` admits a subgraph `G'` satisfying
`G.fractionalChromaticNumber / C ≤ G'.coe.fractionalChromaticNumber` and
`(G'.coe.chromaticNumber.toNat : ℝ) ≤ C * G'.coe.fractionalChromaticNumber`. -/
theorem exists_subgraph_fractionalChromaticNumber_chi_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ G' : G.Subgraph, ∀ [Fintype G'.verts],
      G.fractionalChromaticNumber / (2 / (1 - Real.exp (-1))) ≤
        G'.coe.fractionalChromaticNumber ∧
      (G'.coe.chromaticNumber.toNat : ℝ) ≤
        (2 / (1 - Real.exp (-1))) * G'.coe.fractionalChromaticNumber := by
  by_cases hV : IsEmpty V
  · refine ⟨⊤, fun {_} ↦ ?_⟩
    have : IsEmpty (⊤ : G.Subgraph).verts := ⟨fun x ↦ isEmptyElim x.1⟩
    rw [SimpleGraph.fractionalChromaticNumber_of_isEmpty G,
      SimpleGraph.fractionalChromaticNumber_of_isEmpty (⊤ : G.Subgraph).coe,
      SimpleGraph.chromaticNumber_eq_zero_of_isEmpty]
    simp
  · classical
    have : Nonempty V := not_isEmpty_iff.mp hV
    let z : ℝ := G.fractionalChromaticNumber
    have hz1 : 1 ≤ z := one_le_fractionalChromaticNumber_of_nonempty G
    have hz_pos : 0 < z := by linarith
    let k : ℕ := Nat.ceil z
    obtain ⟨γ, hγ, hγ_tot⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
    obtain ⟨μ, hμ, hμ_sum⟩ := G.exists_isFractionalClique_eq_fractionalChromaticNumber
    have hμ_z : ∑ v : V, μ v = z := hμ_sum
    let p : G.indepSets → ℝ := fun I ↦ γ I.1 / z
    have hp_nonneg : ∀ I : G.indepSets, 0 ≤ p I := fun I ↦
      div_nonneg (hγ.nonneg I.2) hz_pos.le
    have hp_sum : ∑ I : G.indepSets, p I = 1 := by
      calc
        ∑ I : G.indepSets, γ I.1 / z = (∑ I : G.indepSets, γ I.1) / z := (Finset.sum_div ..).symm
        _ = (∑ S ∈ G.indepSets, γ S) / z := by rw [Finset.sum_coe_sort G.indepSets γ]
        _ = G.totalWeight γ / z := by rw [← SimpleGraph.totalWeight_def]
        _ = 1 := by rw [hγ_tot, div_self hz_pos.ne']
    let Ω := Fin k → G.indepSets
    let W : Ω → ℝ := fun ω ↦ ∏ j : Fin k, p (ω j)
    have hW_nonneg : ∀ ω : Ω, 0 ≤ W ω := fun ω ↦
      Finset.prod_nonneg fun j _ ↦ hp_nonneg (ω j)
    have hW_sum : ∑ ω : Ω, W ω = 1 := by
      rw [← Fintype.sum_pow p k, hp_sum, one_pow]
    let U : Ω → Finset V := fun ω ↦ Finset.univ.biUnion fun j : Fin k ↦ (ω j).1
    have hcov_prob : ∀ v : V,
        1 - Real.exp (-1) ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ v ∈ U ω), W ω := fun v ↦ by
      let q : G.indepSets → ℝ := fun I ↦ if v ∈ I.1 then 0 else p I
      have hq_nonneg : ∀ I : G.indepSets, 0 ≤ q I := fun I ↦ by
        dsimp [q]; split_ifs; exacts [le_rfl, hp_nonneg I]
      have hhit_sum : ∑ I : G.indepSets, (if v ∈ I.1 then p I else 0) =
          G.vertexWeight γ v / z := by
        calc
          ∑ I : G.indepSets, (if v ∈ I.1 then γ I.1 / z else 0)
              = ∑ I : G.indepSets, (if v ∈ I.1 then γ I.1 else 0) / z :=
            Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> simp
          _ = (∑ I : G.indepSets, if v ∈ I.1 then γ I.1 else 0) / z := (Finset.sum_div ..).symm
          _ = (∑ S ∈ G.indepSets, if v ∈ S then γ S else 0) / z := by
            rw [Finset.sum_coe_sort G.indepSets (fun S ↦ if v ∈ S then γ S else 0)]
          _ = G.vertexWeight γ v / z := by rw [← vertexWeight_eq_sum_indepSets_ite_local]
      have hq_add : (∑ I : G.indepSets, if v ∈ I.1 then p I else 0) +
          (∑ I : G.indepSets, q I) = 1 := by
        rw [← Finset.sum_add_distrib]
        calc
          ∑ I : G.indepSets, ((if v ∈ I.1 then p I else 0) + q I)
              = ∑ I : G.indepSets, p I := Finset.sum_congr rfl fun I _ ↦ by
                dsimp [q]; by_cases hv : v ∈ I.1 <;> simp [hv]
          _ = 1 := hp_sum
      have hq_sum_eq : ∑ I : G.indepSets, q I = 1 - G.vertexWeight γ v / z := by
        linarith [hhit_sum, hq_add]
      have hq_sum_nonneg : 0 ≤ ∑ I : G.indepSets, q I :=
        Finset.sum_nonneg fun I _ ↦ hq_nonneg I
      have hvw_div : 1 / z ≤ G.vertexWeight γ v / z :=
        div_le_div_of_nonneg_right (hγ.one_le_vertexWeight v) hz_pos.le
      have hq_sum_le : ∑ I : G.indepSets, q I ≤ 1 - 1 / z := by linarith
      have hmiss_eq : ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ v ∉ U ω), W ω =
          (∑ I : G.indepSets, q I) ^ k := by
        rw [Finset.sum_filter, Fintype.sum_pow q k]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hvU : v ∉ U ω
        · have hall : ∀ j : Fin k, v ∉ (ω j).1 := fun j hj ↦
            hvU (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hvU h]
          exact Finset.prod_congr rfl fun j _ ↦ by simp [q, hall j]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvU]
          push Not at hvU
          obtain ⟨j₀, _, hj₀⟩ := Finset.mem_biUnion.mp hvU
          exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [q, hj₀])).symm
      have hmiss_le : ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ v ∉ U ω), W ω ≤ Real.exp (-1) := by
        rw [hmiss_eq]
        exact (pow_le_pow_left₀ hq_sum_nonneg hq_sum_le k).trans
          (one_sub_inv_pow_ceil_le_exp_neg_one hz1)
      have hpart := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset Ω) (fun ω : Ω ↦ v ∈ U ω) W
      linarith [hW_sum, hpart, hmiss_le]
    have hexp_ge : z * (1 - Real.exp (-1)) ≤ ∑ ω : Ω, W ω * (∑ v ∈ U ω, μ v) := by
      have hswap : ∑ ω : Ω, W ω * (∑ v ∈ U ω, μ v) =
          ∑ v : V, μ v * (∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ v ∈ U ω), W ω) := by
        calc
          ∑ ω : Ω, W ω * (∑ v ∈ U ω, μ v)
              = ∑ ω : Ω, ∑ v : V, W ω * (if v ∈ U ω then μ v else 0) :=
            Finset.sum_congr rfl fun ω _ ↦ by
              have hu : ∑ v ∈ U ω, μ v = ∑ v : V, if v ∈ U ω then μ v else 0 := by
                simp [Finset.sum_ite_mem]
              rw [hu, Finset.mul_sum]
          _ = ∑ v : V, ∑ ω : Ω, W ω * (if v ∈ U ω then μ v else 0) := Finset.sum_comm
          _ = ∑ v : V, μ v * (∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ v ∈ U ω), W ω) :=
            Finset.sum_congr rfl fun v _ ↦ by
              rw [Finset.sum_filter, Finset.mul_sum]
              exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
      rw [hswap, ← hμ_z, Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hcov_prob v) (hμ.nonneg v)
    have hΩ_ne : (Finset.univ : Finset Ω).Nonempty :=
      ⟨fun _ ↦ ⟨∅, G.empty_mem_indepSets⟩, Finset.mem_univ _⟩
    obtain ⟨ω₀, _, hω₀_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset Ω) (fun ω : Ω ↦ ∑ v ∈ U ω, μ v) hΩ_ne
    have hU₀_ge : z * (1 - Real.exp (-1)) ≤ ∑ v ∈ U ω₀, μ v := by
      calc
        z * (1 - Real.exp (-1)) ≤ ∑ ω : Ω, W ω * (∑ v ∈ U ω, μ v) := hexp_ge
        _ ≤ ∑ ω : Ω, W ω * (∑ v ∈ U ω₀, μ v) := Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left (hω₀_max ω (Finset.mem_univ ω)) (hW_nonneg ω)
        _ = (∑ ω : Ω, W ω) * (∑ v ∈ U ω₀, μ v) := (Finset.sum_mul ..).symm
        _ = ∑ v ∈ U ω₀, μ v := by rw [hW_sum, one_mul]
    let G' : G.Subgraph := (⊤ : G.Subgraph).induce (U ω₀ : Set V)
    refine ⟨G', fun {_} ↦ ?_⟩
    have hchi_le : G'.coe.chromaticNumber.toNat ≤ k :=
      chromaticNumber_induce_biUnion_toNat_le G (fun j ↦ (ω₀ j).1)
        (fun j ↦ SimpleGraph.mem_indepSets_iff.mp (ω₀ j).2)
    let μ' : G'.verts → ℝ := fun x ↦ μ x.1
    have hμ'_fc : G'.coe.IsFractionalClique μ' := by
      rw [SimpleGraph.isFractionalClique_def]
      refine ⟨fun x ↦ hμ.nonneg x.1, fun S hS ↦ ?_⟩
      let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
      have hS' : S' ∈ G.indepSets := by
        rw [SimpleGraph.mem_indepSets_iff] at hS ⊢
        rw [Finset.coe_map]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
        have hadj' : G'.coe.Adj x y := by
          change G'.Adj x.1 y.1
          rw [SimpleGraph.Subgraph.induce_adj]
          exact ⟨x.2, y.2, SimpleGraph.Subgraph.top_adj.mpr hadj⟩
        exact hS hx hy (Subtype.coe_ne_coe.mp hne) hadj'
      have hsum_eq : ∑ x ∈ S, μ' x = ∑ v ∈ S', μ v := by
        simp [S', μ', Finset.sum_map]
      rw [hsum_eq]
      exact hμ.sum_le_one hS'
    have hmap_univ : (Finset.univ : Finset G'.verts).map ⟨Subtype.val, Subtype.val_injective⟩ =
        U ω₀ := by
      ext v
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
        Subtype.exists]
      exact ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ Finset.mem_coe.mp (by simpa [G'] using hw),
        fun hv ↦ ⟨v, by simpa [G'] using Finset.mem_coe.mpr hv, rfl⟩⟩
    have hμ'_sum : ∑ x : G'.verts, μ' x = ∑ v ∈ U ω₀, μ v := by
      rw [← hmap_univ, Finset.sum_map]
      rfl
    have hchif_ge : z * (1 - Real.exp (-1)) ≤ G'.coe.fractionalChromaticNumber := by
      rw [← G'.coe.fractionalCliqueNumber_eq_fractionalChromaticNumber]
      exact hU₀_ge.trans
        (hμ'_sum ▸ SimpleGraph.le_fractionalCliqueNumber_of_isFractionalClique hμ'_fc)
    exact chi_control_bounds_of_ceil hz1 hchi_le hchif_ge

private noncomputable def greedyIndep {V : Type*} [Fintype V] (G : SimpleGraph V)
    (R : Finset V) : Finset V :=
  if hR : R.Nonempty then Classical.choose (exists_max_indep_finset_subset G hR) else ∅

private lemma greedyIndep_subset {V : Type*} [Fintype V] (G : SimpleGraph V) (R : Finset V) :
    greedyIndep G R ⊆ R := by
  dsimp [greedyIndep]
  split_ifs with hR
  · exact (Classical.choose_spec (exists_max_indep_finset_subset G hR)).2.1
  · exact Finset.empty_subset R

private lemma greedyIndep_isIndepSet {V : Type*} [Fintype V] (G : SimpleGraph V) (R : Finset V) :
    G.IsIndepSet (greedyIndep G R : Set V) := by
  dsimp [greedyIndep]
  split_ifs with hR
  · exact (Classical.choose_spec (exists_max_indep_finset_subset G hR)).2.2.1
  · simp [SimpleGraph.IsIndepSet]

private lemma card_sdiff_greedyIndep_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (R : Finset V) :
    ((R \ greedyIndep G R).card : ℝ) ≤ (1 - 1 / G.hallRatio) * (R.card : ℝ) := by
  have hz1 : 1 ≤ G.hallRatio := G.one_le_hallRatio
  have hz_pos : 0 < G.hallRatio := by linarith
  by_cases hR : R.Nonempty
  · have hspec := Classical.choose_spec (exists_max_indep_finset_subset G hR)
    have heq : greedyIndep G R = Classical.choose (exists_max_indep_finset_subset G hR) :=
      dite_eq_left_of_eq_true (eq_true hR)
    have hsub : greedyIndep G R ⊆ R := heq ▸ hspec.2.1
    have hbound : (R.card : ℝ) ≤ G.hallRatio * ((greedyIndep G R).card : ℝ) :=
      heq ▸ hspec.2.2.2.2
    have hdiv : (R.card : ℝ) / G.hallRatio ≤ ((greedyIndep G R).card : ℝ) :=
      (div_le_iff₀ hz_pos).mpr (by linarith)
    have hadd : (R \ greedyIndep G R).card + (greedyIndep G R).card = R.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hadd_real : ((R \ greedyIndep G R).card : ℝ) + ((greedyIndep G R).card : ℝ) =
        (R.card : ℝ) := by exact_mod_cast hadd
    have hring : (R.card : ℝ) - (R.card : ℝ) / G.hallRatio =
        (1 - 1 / G.hallRatio) * (R.card : ℝ) := by ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR]
    simp

/-- **Subgraph chromatic-control for the Hall ratio**: with `C = 2 / (1 - Real.exp (-1))`, every
finite simple graph `G` admits a subgraph `G'` satisfying `G.hallRatio / C ≤ G'.coe.hallRatio`
and `(G'.coe.chromaticNumber.toNat : ℝ) ≤ C * G'.coe.hallRatio`. -/
theorem exists_subgraph_hallRatio_chi_bound {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ G' : G.Subgraph, ∀ [Fintype G'.verts],
      G.hallRatio / (2 / (1 - Real.exp (-1))) ≤ G'.coe.hallRatio ∧
      (G'.coe.chromaticNumber.toNat : ℝ) ≤ (2 / (1 - Real.exp (-1))) * G'.coe.hallRatio := by
  by_cases hV : IsEmpty V
  · refine ⟨⊤, fun {_} ↦ ?_⟩
    have : IsEmpty (⊤ : G.Subgraph).verts := ⟨fun x ↦ isEmptyElim x.1⟩
    rw [G.hallRatio_of_isEmpty, (⊤ : G.Subgraph).coe.hallRatio_of_isEmpty,
      SimpleGraph.chromaticNumber_eq_zero_of_isEmpty]
    simp
  · classical
    cases nonempty_fintype V
    have : Nonempty V := not_isEmpty_iff.mp hV
    let z : ℝ := G.hallRatio
    have hz1 : 1 ≤ z := G.one_le_hallRatio
    have hz_pos : 0 < z := by linarith
    have hbase_nonneg : 0 ≤ 1 - 1 / z := by
      have : 1 / z ≤ 1 := div_le_one_of_le₀ hz1 hz_pos.le
      linarith
    let k : ℕ := Nat.ceil z
    obtain ⟨s, hs, hs_eq⟩ := G.exists_induce_eq_hallRatio
    let rem : ℕ → Finset V := fun i ↦ Nat.rec s (fun _ R ↦ R \ greedyIndep G R) i
    let I : ℕ → Finset V := fun i ↦ greedyIndep G (rem i)
    have hrem_sub : ∀ i : ℕ, rem i ⊆ s := by
      intro i
      induction i with
      | zero => exact Finset.Subset.refl s
      | succ i ih => exact Finset.sdiff_subset.trans ih
    have hrem_sdiff : ∀ i : ℕ, s \ (Finset.range i).biUnion I = rem i := by
      intro i
      induction i with
      | zero => simp [rem]
      | succ i ih =>
        have hstep : rem (i + 1) = rem i \ I i := rfl
        rw [Finset.range_add_one, Finset.biUnion_insert, hstep, ← ih]
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
    have hrem_card : ∀ i : ℕ, ((rem i).card : ℝ) ≤ (1 - 1 / z) ^ i * (s.card : ℝ) := by
      intro i
      induction i with
      | zero => simp [rem]
      | succ i ih =>
        calc
          ((rem (i + 1)).card : ℝ) ≤ (1 - 1 / z) * ((rem i).card : ℝ) :=
            card_sdiff_greedyIndep_le G (rem i)
          _ ≤ (1 - 1 / z) * ((1 - 1 / z) ^ i * (s.card : ℝ)) :=
            mul_le_mul_of_nonneg_left ih hbase_nonneg
          _ = (1 - 1 / z) ^ (i + 1) * (s.card : ℝ) := by rw [← mul_assoc, ← pow_succ']
    let U : Finset V := Finset.univ.biUnion fun j : Fin k ↦ I j.1
    have hU_eq_range : U = (Finset.range k).biUnion I := by
      ext v
      simp [U, Fin.exists_iff]
    have hUs : U ⊆ s := by
      rw [hU_eq_range]
      exact Finset.biUnion_subset.mpr fun i _ ↦ (greedyIndep_subset G (rem i)).trans (hrem_sub i)
    have hsdiff_U : ((s \ U).card : ℝ) ≤ Real.exp (-1) * (s.card : ℝ) := by
      rw [hU_eq_range, hrem_sdiff k]
      calc
        ((rem k).card : ℝ) ≤ (1 - 1 / z) ^ k * (s.card : ℝ) := hrem_card k
        _ ≤ Real.exp (-1) * (s.card : ℝ) :=
          mul_le_mul_of_nonneg_right (one_sub_inv_pow_ceil_le_exp_neg_one hz1)
            (Nat.cast_nonneg s.card)
    have hadd_U : ((s \ U).card : ℝ) + (U.card : ℝ) = (s.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hUs
    have hU_card_ge : (1 - Real.exp (-1)) * (s.card : ℝ) ≤ (U.card : ℝ) := by
      have hring : (s.card : ℝ) - Real.exp (-1) * (s.card : ℝ) =
          (1 - Real.exp (-1)) * (s.card : ℝ) := by ring
      linarith
    have hs_card_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
    have hU_card_pos : (0 : ℝ) < (U.card : ℝ) :=
      (mul_pos one_sub_exp_neg_one_pos hs_card_pos).trans_le hU_card_ge
    have hU_ne : U.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hU_card_pos)
    let G' : G.Subgraph := (⊤ : G.Subgraph).induce (U : Set V)
    refine ⟨G', fun {_} ↦ ?_⟩
    have hchi_le : G'.coe.chromaticNumber.toNat ≤ k :=
      chromaticNumber_induce_biUnion_toNat_le G (fun j : Fin k ↦ I j.1)
        (fun j ↦ greedyIndep_isIndepSet G (rem j.1))
    have hne_verts : Nonempty G'.verts := by
      have hneU : Nonempty (U : Set V) := hU_ne.coe_sort
      simpa [G'] using hneU
    have hind_G'_pos : 0 < G'.coe.indepNum := G'.coe.one_le_indepNum_of_nonempty
    have hind_G'_le : G'.coe.indepNum ≤ (G.induce (s : Set V)).indepNum := by
      obtain ⟨t, ht⟩ := G'.coe.exists_isNIndepSet_indepNum
      let t' : Finset V := t.map ⟨Subtype.val, Subtype.val_injective⟩
      have ht'_sub : t' ⊆ s := by
        intro v hv
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
        have hxU : x.1 ∈ (U : Set V) := by simpa [G'] using x.2
        exact hUs (Finset.mem_coe.mp hxU)
      have ht'_ind : G.IsIndepSet (t' : Set V) := by
        rw [Finset.coe_map]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
        have hxU : x.1 ∈ (U : Set V) := by simpa [G'] using x.2
        have hyU : y.1 ∈ (U : Set V) := by simpa [G'] using y.2
        have hadj' : G'.coe.Adj x y := by
          change G'.Adj x.1 y.1
          rw [SimpleGraph.Subgraph.induce_adj]
          exact ⟨hxU, hyU, SimpleGraph.Subgraph.top_adj.mpr hadj⟩
        exact ht.isIndepSet hx hy (Subtype.coe_ne_coe.mp hne) hadj'
      have ht'_card : t'.card = G'.coe.indepNum := (Finset.card_map _).trans ht.card_eq
      exact ht'_card ▸ card_le_indepNum_induce_of_subset ht'_sub ht'_ind
    have hrho_G'_ge_div : (U.card : ℝ) / (G'.coe.indepNum : ℝ) ≤ G'.coe.hallRatio := by
      have hdiv := G'.coe.div_indepNum_induce_le_hallRatio (S := Finset.univ) Finset.univ_nonempty
      let G'_univ := G'.coe.induce ((Finset.univ : Finset G'.verts) : Set G'.verts)
      have hiso : G'_univ ≃g G'.coe :=
        { toEquiv :=
            { toFun := Subtype.val
              invFun := fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := Iff.rfl }
      have hind_univ : G'_univ.indepNum = G'.coe.indepNum := by
        apply le_antisymm
        · obtain ⟨q, hq⟩ := G'_univ.exists_isNIndepSet_indepNum
          let q' : Finset G'.verts := q.map hiso.toEquiv.toEmbedding
          have hq'_ind : G'.coe.IsIndepSet (q' : Set G'.verts) := by
            rw [Finset.coe_map]
            rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
            exact hq.isIndepSet hx hy (fun h ↦ hne (congrArg hiso h)) (hiso.map_rel_iff.mp hadj)
          exact ((Finset.card_map _).trans hq.card_eq) ▸ hq'_ind.card_le_indepNum
        · obtain ⟨q, hq⟩ := G'.coe.exists_isNIndepSet_indepNum
          let q' := q.map hiso.symm.toEquiv.toEmbedding
          have hq'_ind : G'_univ.IsIndepSet (q' : Set _) := by
            rw [Finset.coe_map]
            rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
            exact hq.isIndepSet hx hy (fun h ↦ hne (congrArg hiso.symm h))
              (hiso.symm.map_rel_iff.mp hadj)
          exact ((Finset.card_map _).trans hq.card_eq) ▸ hq'_ind.card_le_indepNum
      have hcard_univ : (Finset.univ : Finset G'.verts).card = U.card := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        change Nat.card (U : Set V) = U.card
        rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      rwa [hcard_univ, hind_univ] at hdiv
    have halpha_s_pos : (0 : ℝ) < ((G.induce (s : Set V)).indepNum : ℝ) :=
      Nat.cast_pos.mpr (hind_G'_pos.trans_le hind_G'_le)
    have hrho_ge : z * (1 - Real.exp (-1)) ≤ G'.coe.hallRatio := by
      calc
        z * (1 - Real.exp (-1))
            = (1 - Real.exp (-1)) * ((s.card : ℝ) / ((G.induce (s : Set V)).indepNum : ℝ)) := by
          rw [hs_eq, mul_comm]
        _ = ((1 - Real.exp (-1)) * (s.card : ℝ)) / ((G.induce (s : Set V)).indepNum : ℝ) :=
          (mul_div_assoc ..).symm
        _ ≤ (U.card : ℝ) / ((G.induce (s : Set V)).indepNum : ℝ) :=
          div_le_div_of_nonneg_right hU_card_ge halpha_s_pos.le
        _ ≤ (U.card : ℝ) / (G'.coe.indepNum : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg U.card) (Nat.cast_pos.mpr hind_G'_pos)
            (Nat.cast_le.mpr hind_G'_le)
        _ ≤ G'.coe.hallRatio := hrho_G'_ge_div
    exact chi_control_bounds_of_ceil hz1 hchi_le hrho_ge

/-- The fractional chromatic number `@SimpleGraph.fractionalChromaticNumber` is a $\chi$-amenable
graph parameter (witnessed by constant `C = 2 / (1 - Real.exp (-1))`). -/
theorem isChiAmenable_fractionalChromaticNumber :
    IsChiAmenable.{u} (@SimpleGraph.fractionalChromaticNumber) := by
  rw [isChiAmenable_def]
  exact ⟨fun G ↦ G.fractionalChromaticNumber_nonneg,
    fun G₁ G₂ ↦ fractionalChromaticNumber_sup_le_mul G₁ G₂,
    2 / (1 - Real.exp (-1)), one_le_two_div_one_sub_exp_neg_one,
    fun G ↦ exists_subgraph_fractionalChromaticNumber_chi_bound G⟩

/-- The canonical Hall ratio `SimpleGraph.hallRatio` is a $\chi$-amenable graph parameter
(witnessed by constant `C = 2 / (1 - Real.exp (-1))`). -/
theorem isChiAmenable_hallRatio :
    IsChiAmenable.{u} (fun {V : Type u} [Fintype V] (G : SimpleGraph V) ↦ G.hallRatio) := by
  rw [isChiAmenable_def]
  exact ⟨fun G ↦ G.hallRatio_nonneg,
    fun G₁ G₂ ↦ hallRatio_sup_le_mul G₁ G₂,
    2 / (1 - Real.exp (-1)), one_le_two_div_one_sub_exp_neg_one,
    fun G ↦ exists_subgraph_hallRatio_chi_bound G⟩

end SubgraphChromaticControl

end Papers.arxiv_2608_02522
