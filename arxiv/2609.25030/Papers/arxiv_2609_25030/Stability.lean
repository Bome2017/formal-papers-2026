module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Feng, Lu Lu, Tingzeng Wu, "Spectral
   extremal hypergraphs without long Berge cycles", arXiv:2609.25030,
   https://arxiv.org/abs/2609.25030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_25030/README.md.
-/

public import Papers.arxiv_2609_25030.Asymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences

/-!
# Quantitative Perron-Vector Stability for Extremal Berge-Cycle-Free Hypergraphs

This module formalizes the second half of Section 3 of Lihua Feng, Lu Lu, and Tingzeng Wu,
*Spectral extremal hypergraphs without long Berge cycles* (`arXiv:2609.25030v1`), under standard
Lean axioms. Given fixed `3 ≤ r`, `2 * r + 1 ≤ k`, `s := (k - 1) / 2`, and `ε > 0`, any
sufficiently large `n`-vertex Berge-$C_{\ge k}$-free `r`-uniform hypergraph whose spectral radius
is within `δ n ^ ((r - 1) / r)` of $L_{r,s} n^{(r-1)/r}$ has its Perron eigenvector concentrated
almost uniformly on an `s`-vertex core `S`, with vanishing `(s + 1)`-st largest entry, tail
$\ell^r$-mass close to `1 / r`, normalized tail $\ell^1$-mass close to `r ^ (-1 / r)`, and fewer
than `ε n` outside vertices whose restricted `S`-link fails to be complete.

## Main declarations

- `Papers.arxiv_2609_25030.badVerts_eq_filter`,
  `Papers.arxiv_2609_25030.mem_goodVerts_iff_forall`,
  `Papers.arxiv_2609_25030.mem_badVerts_iff_exists`: link characterizations of good and bad
  outside vertices.
- `Papers.arxiv_2609_25030.polyEval_le_core_link_sum`: finite-`n` core-tail edge-split upper
  bound on `polyEval H x` relative to `coreFin n ((k - 1) / 2)`.
- `Papers.arxiv_2609_25030.perron_vector_stability_fin`: quantitative Perron-vector stability on
  `Fin n` with nonincreasing coordinates and core `coreFin n ((k - 1) / 2)`.
- `Papers.arxiv_2609_25030.exists_core_perron_stability`: coordinate-free quantitative
  Perron-vector stability on an arbitrary finite vertex set `V`.

## Source correspondence

- Section 3, Theorem 3.5 and Eqs. (15)–(25) (`SpectraForbiddenLong0819.tex`, lines 801–971).
-/

public section

namespace Papers.arxiv_2609_25030

open Finset SimpleGraph TauCeti

/-! ### Link characterizations of good and bad outside vertices -/

section GoodBadCharacterizations

/-- The set `badVerts H S` consists precisely of those outside vertices `y ∈ univ \ S` whose
restricted link `(restrictedLink H S y).edges` is not the complete `(r - 1)`-uniform clique
`S.powersetCard (r - 1)`. -/
theorem badVerts_eq_filter {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (S : Finset V) :
    badVerts H S =
      (univ \ S).filter fun y ↦ (restrictedLink H S y).edges ≠ S.powersetCard (r - 1) := by
  ext y; simp [mem_badVerts_iff]

/-- An outside vertex `g` lies in `goodVerts H S` if and only if `g ∉ S` and
`insert g F ∈ H.edges` for every `(r - 1)`-subset `F` of `S`. -/
theorem mem_goodVerts_iff_forall {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {S : Finset V} {g : V} :
    g ∈ goodVerts H S ↔ g ∉ S ∧ ∀ F ∈ S.powersetCard (r - 1), insert g F ∈ H.edges := by
  rw [mem_goodVerts_iff]; refine and_congr_right fun hgS ↦ ⟨fun hEq F hF ↦ ?_, fun hall ↦ ?_⟩
  · exact ((mem_restrictedLink_edges_iff_of_notMem hgS).mp (hEq.symm ▸ hF)).2
  · ext F; refine ⟨fun hF ↦ ((mem_restrictedLink_edges_iff_of_notMem hgS).mp hF).1, fun hF ↦ ?_⟩
    exact (mem_restrictedLink_edges_iff_of_notMem hgS).mpr ⟨hF, hall F hF⟩

/-- A vertex `b` lies in `badVerts H S` if and only if `b ∉ S` and there exists some
`(r - 1)`-subset `F` of `S` with `insert b F ∉ H.edges`. -/
theorem mem_badVerts_iff_exists {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {S : Finset V} {b : V} :
    b ∈ badVerts H S ↔ b ∉ S ∧ ∃ F ∈ S.powersetCard (r - 1), insert b F ∉ H.edges := by
  refine ⟨fun hb ↦ ⟨(mem_badVerts_iff.mp hb).1, exists_missing_core_edge_of_mem_badVerts hb⟩, ?_⟩
  rintro ⟨hbS, F, hFS, hnot⟩
  exact mem_badVerts_iff.mpr ⟨hbS, fun hEq ↦
    hnot ((mem_restrictedLink_edges_iff_of_notMem hbS).mp (hEq.symm ▸ hFS)).2⟩

end GoodBadCharacterizations

/-! ### Finite-`n` core-tail decomposition and algebraic helpers -/

section CoreSplitHelpers

private lemma insert_inter_sdiff_univ_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {X F : Finset V} {y : V} (hy : y ∉ X) (hFX : F ⊆ X) : insert y F ∩ (univ \ X) = {y} := by
  ext z; simp only [mem_inter, mem_insert, mem_sdiff, mem_univ, true_and, mem_singleton]
  exact ⟨fun ⟨hz, hzX⟩ ↦ hz.resolve_right fun hFz ↦ hzX (hFX hFz), fun h ↦ ⟨Or.inl h, h ▸ hy⟩⟩

private lemma coord_le_one_unitSphere {r : ℕ} (hr : 1 ≤ r) {V : Type*} [Fintype V]
    {x : V → ℝ} (hx : x ∈ Hypermatrix.unitSphereNonneg r V) (v : V) : x v ≤ 1 := by
  have hpow : x v ^ r ≤ 1 :=
    (single_le_sum (fun u _ ↦ pow_nonneg (hx.1 u) r) (mem_univ v)).trans_eq hx.2
  by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt (by omega : r ≠ 0)]

private def embCore {n s : ℕ} (hsn : s ≤ n) : Fin s ↪ Fin n :=
  ⟨fun i ↦ ⟨i.val, i.isLt.trans_le hsn⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
@[simp] private lemma embCore_apply {n s : ℕ} (hsn : s ≤ n) (i : Fin s) :
    embCore hsn i = ⟨i.val, i.isLt.trans_le hsn⟩ := by rfl
private lemma map_embCore_eq_coreFin {n s : ℕ} (hsn : s ≤ n) :
    (univ : Finset (Fin s)).map (embCore hsn) = coreFin n s := by
  ext j; simp only [mem_map, mem_univ, true_and, mem_coreFin_iff, embCore_apply]
  exact ⟨fun ⟨i, h⟩ ↦ h ▸ i.isLt, fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩⟩
private lemma sum_coreFin_eq_sum_fin {n s : ℕ} (hsn : s ≤ n) (g : Fin n → ℝ) :
    ∑ j ∈ coreFin n s, g j = ∑ i : Fin s, g (embCore hsn i) := by
  rw [← map_embCore_eq_coreFin hsn, sum_map]
private lemma elemSymm_coreFin_eq_elemSymmFin {n s : ℕ} (hsn : s ≤ n) (q : ℕ) (x : Fin n → ℝ) :
    elemSymm q (coreFin n s) x = elemSymmFin q (x ∘ embCore hsn) := by
  rw [elemSymm_apply, elemSymmFin_apply, ← map_embCore_eq_coreFin hsn, powersetCard_map, sum_map]
  exact sum_congr rfl fun F _ ↦ prod_map F (embCore hsn) x

/-- **Core-tail edge-split upper bound on `polyEval H x`**: for `3 ≤ r`, `2 * r + 1 ≤ k`,
`s := (k - 1) / 2`, `s + 1 ≤ n`, a Berge-$C_{\ge k}$-free `H : UniformHypergraph r (Fin n)`, and a
nonincreasing `x ∈ Hypermatrix.unitSphereNonneg r (Fin n)` (`Antitone x`), splitting hyperedges by
their intersection size with `Y := univ \ coreFin n s` yields
`polyEval H x ≤ r * ∑_{y ∈ Y} x y * ∑_{F ∈ L_S(y)} x_F +
r * (s.choose r + ((k - 1).choose r) * s + ((k - 1).choose r) * x ⟨s, _⟩ * n ^ ((r - 1) / r))`. -/
theorem polyEval_le_core_link_sum {r k n : ℕ} (hr : 3 ≤ r) (hk : 2 * r + 1 ≤ k)
    (hn : (k - 1) / 2 + 1 ≤ n) {H : UniformHypergraph r (Fin n)}
    (hfree : IsBergeLongCycleFree k H) {x : Fin n → ℝ}
    (hx : x ∈ Hypermatrix.unitSphereNonneg r (Fin n)) (hanti : Antitone x) :
    polyEval H x ≤
      (r : ℝ) * (∑ y ∈ univ \ coreFin n ((k - 1) / 2),
          x y * ∑ F ∈ (restrictedLink H (coreFin n ((k - 1) / 2)) y).edges, ∏ v ∈ F, x v) +
        (r : ℝ) * ((((k - 1) / 2).choose r : ℝ) +
          ((k - 1).choose r : ℝ) * (((k - 1) / 2 : ℕ) : ℝ) +
          ((k - 1).choose r : ℝ) * x ⟨(k - 1) / 2, by omega⟩ *
            (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ))) := by
  set s : ℕ := (k - 1) / 2; set q : ℕ := r - 1; set κ : ℕ := (k - 1).choose r
  have hrk : r + 3 ≤ k := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hx_nn : ∀ i : Fin n, 0 ≤ x i := hx.1
  have hx_le1 : ∀ i : Fin n, x i ≤ 1 := coord_le_one_unitSphere (by omega) hx
  have hprod_le1 : ∀ A : Finset (Fin n), ∏ v ∈ A, x v ≤ 1 := fun A ↦
    (prod_le_prod₀ (fun v _ ↦ hx_nn v) (fun v _ ↦ hx_le1 v)).trans_eq prod_const_one
  let S : Finset (Fin n) := coreFin n s; let Y : Finset (Fin n) := univ \ S
  have hcardS : #S = s := card_coreFin (by omega)
  have hsum_Y_le : ∑ y ∈ Y, x y ≤ (n : ℝ) ^ ((q : ℝ) / (r : ℝ)) := by
    have hcard_le : (#Y : ℝ) ^ ((q : ℝ) / (r : ℝ)) ≤ (n : ℝ) ^ ((q : ℝ) / (r : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast (card_le_univ Y).trans_eq (Fintype.card_fin n)) (by positivity)
    have hR_le1 : (∑ y ∈ Y, x y ^ r) ^ ((1 : ℝ) / (r : ℝ)) ≤ 1 := by
      simpa using Real.rpow_le_rpow (sum_nonneg fun y _ ↦ pow_nonneg (hx_nn y) r)
        ((sum_le_univ_sum_of_nonneg fun i ↦ pow_nonneg (hx_nn i) r).trans_eq hx.2)
        (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ))
    refine (holder_sum_le_rpow (by omega : 2 ≤ r) Y x fun y _ ↦ hx_nn y).trans ?_
    exact (mul_le_mul hcard_le hR_le1 (Real.rpow_nonneg (sum_nonneg fun y _ ↦
      pow_nonneg (hx_nn y) r) _) (by positivity)).trans_eq (mul_one _)
  let E0 := H.edges.filter fun e ↦ #(e ∩ Y) = 0; let E1 := H.edges.filter fun e ↦ #(e ∩ Y) = 1
  let E2 := H.edges.filter fun e ↦ 2 ≤ #(e ∩ Y)
  have hsplit : ∑ e ∈ H.edges, (∏ v ∈ e, x v) =
      (∑ e ∈ E0, ∏ v ∈ e, x v) + (∑ e ∈ E1, ∏ v ∈ e, x v) + (∑ e ∈ E2, ∏ v ∈ e, x v) := by
    have hd01 : Disjoint E0 E1 := disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    have hd012 : Disjoint (E0 ∪ E1) E2 := disjoint_left.mpr fun e h01 h2 ↦ by
      rcases mem_union.mp h01 with h0 | h1 <;>
        (have := (mem_filter.mp ‹_›).2; have := (mem_filter.mp h2).2; omega)
    have hun : (E0 ∪ E1) ∪ E2 = H.edges := by
      ext e; simp only [E0, E1, E2, mem_union, mem_filter, ← and_or_left]
      exact ⟨And.left, fun he ↦ ⟨he, by omega⟩⟩
    rw [← sum_union hd01, ← sum_union hd012, hun]
  have hE0_bound : ∑ e ∈ E0, (∏ v ∈ e, x v) ≤ (s.choose r : ℝ) := by
    have hE0_sub : E0 ⊆ S.powersetCard r := fun e he ↦ by
      rcases mem_filter.mp he with ⟨heH, h0⟩; rw [card_eq_zero] at h0
      refine mem_powersetCard.mpr ⟨fun v hve ↦ ?_, H.edge_card e heH⟩; by_contra hvS
      exact notMem_empty v (h0 ▸ mem_inter.mpr ⟨hve, mem_sdiff.mpr ⟨mem_univ v, hvS⟩⟩)
    refine (sum_le_sum fun e (_ : e ∈ E0) ↦ hprod_le1 e).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one, ← hcardS, ← card_powersetCard]
    exact_mod_cast card_le_card hE0_sub
  obtain ⟨φ, hφ_mem, hφ_load⟩ := exists_bounded_orientation hr hrk hfree
  let E2' : Finset H.edges := univ.filter fun e : H.edges ↦ e.1 ∈ E2
  have hE2_eq : ∑ e ∈ E2, (∏ v ∈ e, x v) = ∑ e ∈ E2', (∏ v ∈ e.1, x v) :=
    sum_bij (fun e he ↦ ⟨e, (mem_filter.mp he).1⟩) (fun _ he ↦ mem_filter.mpr ⟨mem_univ _, he⟩)
      (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun e he ↦ ⟨e.1, (mem_filter.mp he).2, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)
  let E2S := E2'.filter fun e ↦ φ e ∈ S; let E2Y := E2'.filter fun e ↦ φ e ∈ Y
  have hE2_split : ∑ e ∈ E2', (∏ v ∈ e.1, x v) =
      (∑ e ∈ E2S, ∏ v ∈ e.1, x v) + (∑ e ∈ E2Y, ∏ v ∈ e.1, x v) := by
    have hd : Disjoint E2S E2Y := disjoint_filter.mpr fun _ _ hS hY ↦ (mem_sdiff.mp hY).2 hS
    have hun : E2S ∪ E2Y = E2' := by
      ext e; simp only [E2S, E2Y, mem_union, mem_filter, Y, mem_sdiff, mem_univ, true_and]
      exact ⟨fun h ↦ h.elim And.left And.left, fun he ↦ (em (φ e ∈ S)).imp (⟨he, ·⟩) (⟨he, ·⟩)⟩
    rw [← sum_union hd, hun]
  have hE2S_bound : ∑ e ∈ E2S, (∏ v ∈ e.1, x v) ≤ (κ : ℝ) * (s : ℝ) := by
    have hbi : E2S = S.biUnion fun v ↦ E2'.filter fun e ↦ φ e = v := by
      ext e; simp only [E2S, mem_biUnion, mem_filter]
      exact ⟨fun ⟨he, hv⟩ ↦ ⟨φ e, hv, he, rfl⟩, fun ⟨_, hv, he, rfl⟩ ↦ ⟨he, hv⟩⟩
    have hcard_E2S : #E2S ≤ s * κ := by
      rw [hbi]; refine card_biUnion_le.trans ((sum_le_sum fun v _ ↦ (card_le_card fun e he ↦
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩).trans (hφ_load v)).trans_eq ?_)
      rw [sum_const, hcardS, smul_eq_mul]
    refine (sum_le_sum fun e (_ : e ∈ E2S) ↦ hprod_le1 e.1).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact (Nat.cast_le.mpr hcard_E2S).trans_eq (by push_cast; ring)
  let sIdx : Fin n := ⟨s, by omega⟩
  have hE2Y_bound : ∑ e ∈ E2Y, (∏ v ∈ e.1, x v) ≤
      (κ : ℝ) * x sIdx * (n : ℝ) ^ ((q : ℝ) / (r : ℝ)) := by
    have heach_e : ∀ e ∈ E2Y, ∏ v ∈ e.1, x v ≤ x sIdx * x (φ e) := fun e he ↦ by
      rcases mem_filter.mp he with ⟨he2', hyY⟩
      have h2le : 2 ≤ #(e.1 ∩ Y) := (mem_filter.mp (mem_filter.mp he2').2).2
      have hy_in : φ e ∈ e.1 ∩ Y := mem_inter.mpr ⟨hφ_mem e, hyY⟩
      obtain ⟨z, hz_er⟩ := card_pos.mp (by rw [card_erase_of_mem hy_in]; omega : 0 < _)
      rcases mem_erase.mp hz_er with ⟨hzy, hz_in⟩; rcases mem_inter.mp hz_in with ⟨hze, hzY⟩
      have hzs : s ≤ z.val := by
        have hz_not : z ∉ S := (mem_sdiff.mp hzY).2
        rw [mem_coreFin_iff, not_lt] at hz_not; exact hz_not
      rw [← prod_erase_mul e.1 x (hφ_mem e),
        ← prod_erase_mul (e.1.erase (φ e)) x (mem_erase.mpr ⟨hzy, hze⟩)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul (hprod_le1 _) (hanti (Fin.mk_le_mk.mpr hzs)) (hx_nn z) zero_le_one)
        (hx_nn (φ e))).trans_eq (by ring)
    have hdisjY : (Y : Set (Fin n)).PairwiseDisjoint (fun y ↦ E2'.filter fun e ↦ φ e = y) :=
      fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hbiY : E2Y = Y.biUnion fun y ↦ E2'.filter fun e ↦ φ e = y := by
      ext e; simp only [E2Y, mem_biUnion, mem_filter]
      exact ⟨fun ⟨he, hy⟩ ↦ ⟨φ e, hy, he, rfl⟩, fun ⟨_, hy, he, rfl⟩ ↦ ⟨he, hy⟩⟩
    calc ∑ e ∈ E2Y, (∏ v ∈ e.1, x v) ≤ ∑ e ∈ E2Y, x sIdx * x (φ e) := sum_le_sum heach_e
      _ = ∑ y ∈ Y, ∑ e ∈ E2'.filter (fun e ↦ φ e = y), x sIdx * x (φ e) := by
          rw [hbiY, sum_biUnion hdisjY]
      _ ≤ ∑ y ∈ Y, (κ : ℝ) * (x sIdx * x y) := sum_le_sum fun y _ ↦ by
          rw [sum_congr rfl fun e he ↦ by rw [(mem_filter.mp he).2], sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hx_nn sIdx) (hx_nn y))
          exact_mod_cast (card_le_card fun e he ↦
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩).trans (hφ_load y)
      _ = (κ : ℝ) * x sIdx * ∑ y ∈ Y, x y := by rw [← mul_sum, ← mul_sum, ← mul_assoc]
      _ ≤ (κ : ℝ) * x sIdx * (n : ℝ) ^ ((q : ℝ) / (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_Y_le (mul_nonneg (Nat.cast_nonneg κ) (hx_nn sIdx))
  have hE1_eq : ∑ e ∈ E1, (∏ v ∈ e, x v) =
      ∑ y ∈ Y, x y * ∑ F ∈ (restrictedLink H S y).edges, ∏ v ∈ F, x v := by
    simp_rw [mul_sum]; rw [sum_sigma']; symm
    refine sum_bij (fun (p : Σ _ : Fin n, Finset (Fin n)) _ ↦ insert p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨y, F⟩ hp; rcases mem_sigma.mp hp with ⟨hyY, hF⟩
      rcases (mem_restrictedLink_edges_iff_of_notMem (mem_sdiff.mp hyY).2).mp hF with ⟨hFS, heH⟩
      have hinter := insert_inter_sdiff_univ_singleton (mem_sdiff.mp hyY).2
        (mem_powersetCard.mp hFS).1
      exact mem_filter.mpr ⟨heH, by rw [show Y = univ \ S from rfl, hinter, card_singleton]⟩
    · rintro ⟨y₁, F₁⟩ hp₁ ⟨y₂, F₂⟩ hp₂ hEq
      rcases mem_sigma.mp hp₁ with ⟨hy₁Y, hF₁⟩; rcases mem_sigma.mp hp₂ with ⟨hy₂Y, hF₂⟩
      have hy₁S := (mem_sdiff.mp hy₁Y).2; have hy₂S := (mem_sdiff.mp hy₂Y).2
      have hFS₁ :=
        (mem_powersetCard.mp ((mem_restrictedLink_edges_iff_of_notMem hy₁S).mp hF₁).1).1
      have hFS₂ :=
        (mem_powersetCard.mp ((mem_restrictedLink_edges_iff_of_notMem hy₂S).mp hF₂).1).1
      have hs : ({y₁} : Finset (Fin n)) = {y₂} := by
        rw [← insert_inter_sdiff_univ_singleton hy₁S hFS₁,
          ← insert_inter_sdiff_univ_singleton hy₂S hFS₂, hEq]
      have hy_eq : y₁ = y₂ := mem_singleton.mp (hs ▸ mem_singleton_self y₁); subst hy_eq
      have her := congrArg (fun A : Finset (Fin n) ↦ A.erase y₁) hEq
      rw [erase_insert (fun h ↦ hy₁S (hFS₁ h)), erase_insert (fun h ↦ hy₁S (hFS₂ h))] at her
      subst her; rfl
    · intro e he; rcases mem_filter.mp he with ⟨heH, h1⟩; obtain ⟨y, hy_eq⟩ := card_eq_one.mp h1
      rcases mem_inter.mp (hy_eq ▸ mem_singleton_self y) with ⟨hye, hyY⟩
      have hyS : y ∉ S := (mem_sdiff.mp hyY).2
      have her_sub : e.erase y ⊆ S := fun z hz ↦ by
        rcases mem_erase.mp hz with ⟨hzy, hze⟩; by_contra hzS
        exact hzy (mem_singleton.mp
          (hy_eq ▸ mem_inter.mpr ⟨hze, mem_sdiff.mpr ⟨mem_univ z, hzS⟩⟩))
      refine ⟨⟨y, e.erase y⟩, mem_sigma.mpr ⟨hyY, (mem_restrictedLink_edges_iff_of_notMem hyS).mpr
        ⟨mem_powersetCard.mpr ⟨her_sub, by rw [card_erase_of_mem hye, H.edge_card e heH]⟩,
          (insert_erase hye).symm ▸ heH⟩⟩, insert_erase hye⟩
    · rintro ⟨y, F⟩ hp; rcases mem_sigma.mp hp with ⟨hyY, hF⟩
      have hyS := (mem_sdiff.mp hyY).2
      have hFS := (mem_powersetCard.mp ((mem_restrictedLink_edges_iff_of_notMem hyS).mp hF).1).1
      exact (prod_insert fun h ↦ hyS (hFS h)).symm
  rw [polyEval_apply, hsplit, hE1_eq, hE2_eq, hE2_split]
  have htot := add_le_add (add_le_add hE0_bound
    (le_refl (∑ y ∈ Y, x y * ∑ F ∈ (restrictedLink H S y).edges, ∏ v ∈ F, x v)))
    (add_le_add hE2S_bound hE2Y_bound)
  exact (mul_le_mul_of_nonneg_left htot hr_pos.le).trans_eq (by ring)

private lemma rayleigh_cutoff_with_eta {r k M n : ℕ} (hr : 3 ≤ r) (hk : 2 * r + 1 ≤ k)
    (hM : (k - 1) / 2 + 1 ≤ M) (hn : M ≤ n) {H : UniformHypergraph r (Fin n)}
    (hfree : IsBergeLongCycleFree k H) {x : Fin n → ℝ}
    (hx : x ∈ Hypermatrix.unitSphereNonneg r (Fin n)) (hanti : Antitone x) :
    polyEval H x ≤
      asympConst r ((k - 1) / 2) * (1 - x ⟨(k - 1) / 2, by omega⟩ ^ r) *
          (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) +
        (r : ℝ) * ((k - 1).choose r : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) *
          (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) +
        (r : ℝ) * ((M.choose r : ℝ) + ((k - 1).choose r : ℝ) * (M : ℝ) +
          (M : ℝ) * (2 : ℝ) ^ (M.choose (r - 1)) * (M.choose (r - 1) : ℝ)) := by
  set s : ℕ := (k - 1) / 2; set q : ℕ := r - 1; set p : ℝ := (q : ℝ) / (r : ℝ)
  have hqs : q ≤ s := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnp_pos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn_pos p
  have hray := rayleigh_fixed_cutoff_bound hr hk (by omega : s ≤ M) hn hfree hx hanti
  let sIdx : Fin n := ⟨s, by omega⟩; let Rset : Finset (Fin n) := univ.filter fun i ↦ M ≤ i.val
  let T : ℝ := ∑ i ∈ coreFin n s, x i ^ r; let R : ℝ := ∑ i ∈ Rset, x i ^ r
  have hT_nn : 0 ≤ T := sum_nonneg fun i _ ↦ pow_nonneg (hx.1 i) r
  have hR_nn : 0 ≤ R := sum_nonneg fun i _ ↦ pow_nonneg (hx.1 i) r
  have hsum3 : T + x sIdx ^ r + R ≤ 1 := by
    have hd1 : Disjoint (coreFin n s) {sIdx} := by simp [sIdx]
    have hd2 : Disjoint (coreFin n s ∪ {sIdx}) Rset := disjoint_left.mpr fun i hi1 hi2 ↦ by
      have hMi : M ≤ i.val := (mem_filter.mp hi2).2
      rcases mem_union.mp hi1 with hcore | hsing
      · have := mem_coreFin_iff.mp hcore; omega
      · rw [mem_singleton.mp hsing] at hMi; change M ≤ s at hMi; omega
    have hun : ∑ i ∈ (coreFin n s ∪ {sIdx}) ∪ Rset, x i ^ r = T + x sIdx ^ r + R := by
      rw [sum_union hd2, sum_union hd1, sum_singleton]
    rw [← hun]; exact (sum_le_univ_sum_of_nonneg fun i ↦ pow_nonneg (hx.1 i) r).trans_eq hx.2
  have hcardS : #(coreFin n s) = s := card_coreFin (by omega)
  have helem_le : elemSymm q (coreFin n s) x ≤ (s.choose q : ℝ) * (T / (s : ℝ)) ^ p := by
    have h := elemSymm_le_choose_mul_rpow (by omega : 2 ≤ r) (by rw [hcardS]; exact hqs) x
      (fun i _ ↦ hx.1 i)
    rwa [hcardS] at h
  have hRrpow_le : R ^ ((1 : ℝ) / (r : ℝ)) ≤ (1 - x sIdx ^ r - T) ^ ((1 : ℝ) / (r : ℝ)) :=
    Real.rpow_le_rpow hR_nn (by linarith) (by positivity)
  have hopt := rpow_core_tail_le (by omega : 2 ≤ r) hT_nn (by linarith : T ≤ 1 - x sIdx ^ r)
  have helem_nn : 0 ≤ elemSymm q (coreFin n s) x := by
    rw [elemSymm_apply]; exact sum_nonneg fun F _ ↦ prod_nonneg fun v _ ↦ hx.1 v
  have hmain : (r : ℝ) * elemSymm q (coreFin n s) x * R ^ ((1 : ℝ) / (r : ℝ)) ≤
      asympConst r s * (1 - x sIdx ^ r) := by
    calc (r : ℝ) * elemSymm q (coreFin n s) x * R ^ ((1 : ℝ) / (r : ℝ))
        ≤ (r : ℝ) * ((s.choose q : ℝ) * (T / (s : ℝ)) ^ p) *
            (1 - x sIdx ^ r - T) ^ ((1 : ℝ) / (r : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left helem_le hr_pos.le)
            hRrpow_le (by positivity) (by positivity)
      _ = (r : ℝ) * (s.choose q : ℝ) / ((s : ℝ) ^ p) *
            (T ^ p * (1 - x sIdx ^ r - T) ^ ((1 : ℝ) / (r : ℝ))) := by
          rw [Real.div_rpow hT_nn hs_pos.le]; ring
      _ ≤ (r : ℝ) * (s.choose q : ℝ) / ((s : ℝ) ^ p) *
            ((1 - x sIdx ^ r) * (((q : ℝ) ^ p) / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left hopt (by positivity)
      _ = asympConst r s * (1 - x sIdx ^ r) := by
          rw [asympConst_apply]
          change (r : ℝ) * (s.choose q : ℝ) / ((s : ℝ) ^ p) *
              ((1 - x sIdx ^ r) * (((q : ℝ) ^ p) / (r : ℝ))) =
            (s.choose q : ℝ) * ((q : ℝ) / (s : ℝ)) ^ p * (1 - x sIdx ^ r)
          rw [Real.div_rpow hq_pos.le hs_pos.le]
          have := hr_pos.ne'; have := (Real.rpow_pos_of_pos hs_pos p).ne'; field_simp
  have hterm1 : (r : ℝ) * elemSymm q (coreFin n s) x *
      ((n : ℝ) ^ p * R ^ ((1 : ℝ) / (r : ℝ))) ≤
      asympConst r s * (1 - x sIdx ^ r) * (n : ℝ) ^ p :=
    (by ring : _ = ((r : ℝ) * elemSymm q (coreFin n s) x * R ^ ((1 : ℝ) / (r : ℝ))) *
      (n : ℝ) ^ p).trans_le (mul_le_mul_of_nonneg_right hmain hnp_pos.le)
  exact hray.trans (by linarith [hterm1])

end CoreSplitHelpers

/-! ### Quantitative Perron-vector stability -/

section PerronStability

private lemma exists_seq_strictMono {α : Type*} {f : α → ℕ} {P : ℕ → α → Prop}
    (h : ∀ (j N : ℕ), ∃ x : α, N ≤ f x ∧ P j x) :
    ∃ u : ℕ → α, StrictMono (f ∘ u) ∧ ∀ j : ℕ, P j (u j) := by
  classical
  let ch (j N : ℕ) : {x : α // N ≤ f x ∧ P j x} :=
    ⟨Classical.choose (h j N), Classical.choose_spec (h j N)⟩
  let u : ℕ → α := fun j ↦ Nat.rec (ch 0 0).1 (fun k prev ↦ (ch (k + 1) (f prev + 1)).1) j
  refine ⟨u, strictMono_nat_of_lt_succ fun j ↦ (ch (j + 1) (f (u j) + 1)).2.1, fun j ↦ ?_⟩
  cases j with
  | zero => exact (ch 0 0).2.2
  | succ k => exact (ch (k + 1) (f (u k) + 1)).2.2

private structure StabilitySample (r k : ℕ) where
  n : ℕ
  hn : (k - 1) / 2 + 1 ≤ n
  H : UniformHypergraph r (Fin n)
  hfree : IsBergeLongCycleFree k H
  x : Fin n → ℝ
  hx : x ∈ Hypermatrix.unitSphereNonneg r (Fin n)
  hanti : Antitone x
  heval : polyEval H x = adjSpectralRadius H

private def StabilityConclusion {r k : ℕ} (ε : ℝ) (C : StabilitySample r k) : Prop :=
  C.x ⟨(k - 1) / 2, by have := C.hn; omega⟩ < ε ∧
    (∀ i ∈ coreFin C.n ((k - 1) / 2),
      |C.x i ^ r - ((r - 1 : ℕ) : ℝ) / ((r : ℝ) * (((k - 1) / 2 : ℕ) : ℝ))| < ε) ∧
    (|(∑ i ∈ univ \ coreFin C.n ((k - 1) / 2), C.x i ^ r) - 1 / (r : ℝ)| < ε ∧
      |(∑ i ∈ univ \ coreFin C.n ((k - 1) / 2), C.x i) /
        (C.n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) -
        (r : ℝ) ^ (-(1 : ℝ) / (r : ℝ))| < ε) ∧
    (#(badVerts C.H (coreFin C.n ((k - 1) / 2))) : ℝ) < ε * (C.n : ℝ)

/-- **Quantitative Perron-vector stability on `Fin n`**: for fixed `3 ≤ r`, `2 * r + 1 ≤ k`,
`s := (k - 1) / 2`, and every `ε > 0`, there exist `δ > 0` and `n₀ ≥ s + 1` such that for every
`n ≥ n₀`, every Berge-$C_{\ge k}$-free `r`-uniform hypergraph `H` on `Fin n`, and every
nonincreasing `x ∈ Hypermatrix.unitSphereNonneg r (Fin n)` (`Antitone x`) attaining
`polyEval H x = adjSpectralRadius H` with
`(asympConst r s - δ) * n ^ ((r - 1) / r) ≤ adjSpectralRadius H`, setting `S := coreFin n s`:
1. `x ⟨s, _⟩ < ε`;
2. `|x i ^ r - (r - 1) / (r * s)| < ε` for all `i ∈ S`;
3. `|(∑ i ∈ univ \ S, x i ^ r) - 1 / r| < ε` and
   `|(∑ i ∈ univ \ S, x i) / n ^ ((r - 1) / r) - r ^ (-1 / r)| < ε`;
4. `#(badVerts H S) < ε * n`. -/
theorem perron_vector_stability_fin {r k : ℕ} (hr : 3 ≤ r) (hk : 2 * r + 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧
      ∃ hn₀ : (k - 1) / 2 + 1 ≤ n₀,
        ∀ ⦃n : ℕ⦄ (hn : n₀ ≤ n) {H : UniformHypergraph r (Fin n)},
          IsBergeLongCycleFree k H →
          ∀ ⦃x : Fin n → ℝ⦄, x ∈ Hypermatrix.unitSphereNonneg r (Fin n) →
            Antitone x → polyEval H x = adjSpectralRadius H →
            (asympConst r ((k - 1) / 2) - δ) *
              (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ≤ adjSpectralRadius H →
            x ⟨(k - 1) / 2, by omega⟩ < ε ∧
            (∀ i ∈ coreFin n ((k - 1) / 2),
              |x i ^ r - ((r - 1 : ℕ) : ℝ) / ((r : ℝ) * (((k - 1) / 2 : ℕ) : ℝ))| < ε) ∧
            (|(∑ i ∈ univ \ coreFin n ((k - 1) / 2), x i ^ r) - 1 / (r : ℝ)| < ε ∧
              |(∑ i ∈ univ \ coreFin n ((k - 1) / 2), x i) /
                (n : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) -
                (r : ℝ) ^ (-(1 : ℝ) / (r : ℝ))| < ε) ∧
            (#(badVerts H (coreFin n ((k - 1) / 2))) : ℝ) < ε * (n : ℝ) := by
  classical
  set s : ℕ := (k - 1) / 2; set q : ℕ := r - 1; set κ : ℕ := (k - 1).choose r
  set p : ℝ := (q : ℝ) / (r : ℝ); have hqs : q ≤ s := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hp_pos : 0 < p := div_pos hq_pos hr_pos
  have hL_pos : 0 < asympConst r s := asympConst_pos (by omega) hqs
  by_contra hnot
  have hex_cex : ∀ (j N : ℕ), ∃ C : StabilitySample r k, N ≤ C.n ∧
      ((asympConst r s - 1 / ((j + 1 : ℕ) : ℝ)) * (C.n : ℝ) ^ p ≤ adjSpectralRadius C.H ∧
        ¬ StabilityConclusion ε C) := by
    intro j N; by_contra hno; push Not at hno
    refine hnot ⟨1 / ((j + 1 : ℕ) : ℝ), max N (s + 1), by positivity, le_max_right _ _, ?_⟩
    intro n hn H hfree x hx hanti heval hrad
    exact hno ⟨n, (le_max_right N (s + 1)).trans hn, H, hfree, x, hx, hanti, heval⟩
      ((le_max_left N (s + 1)).trans hn) hrad
  obtain ⟨seq, hseq_mono, hseq_spec⟩ := exists_seq_strictMono hex_cex
  have hn_atTop : Filter.Tendsto (fun j ↦ (seq j).n) Filter.atTop Filter.atTop :=
    hseq_mono.tendsto_atTop
  have hn_pos : ∀ j : ℕ, (0 : ℝ) < ((seq j).n : ℝ) := fun j ↦ by
    have := (seq j).hn; exact_mod_cast (by omega : 0 < (seq j).n)
  have hnp_pos : ∀ j : ℕ, 0 < ((seq j).n : ℝ) ^ p := fun j ↦ Real.rpow_pos_of_pos (hn_pos j) p
  have hpoly_lim : Filter.Tendsto (fun j ↦ polyEval (seq j).H (seq j).x / ((seq j).n : ℝ) ^ p)
      Filter.atTop (nhds (asympConst r s)) := by
    have hup_lim : Filter.Tendsto (fun j ↦ spex r (seq j).n k / ((seq j).n : ℝ) ^ p)
        Filter.atTop (nhds (asympConst r s)) := (tendsto_spex_div_rpow hr hk).comp hn_atTop
    have hinv_zero : Filter.Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        (tendsto_inv_atTop_zero : Filter.Tendsto Inv.inv (Filter.atTop : Filter ℝ) (nhds 0)).comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      simpa only [one_div] using h1
    have hlow_lim : Filter.Tendsto (fun j : ℕ ↦ asympConst r s - 1 / ((j + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (asympConst r s)) := by
      simpa [sub_zero] using tendsto_const_nhds.sub hinv_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hup_lim (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [le_div_iff₀ (hnp_pos j), (seq j).heval]; exact (hseq_spec j).1
    · rw [(seq j).heval]; exact div_le_div_of_nonneg_right
        (adjSpectralRadius_le_spex (by omega) (Fintype.card_fin _) (seq j).hfree) (hnp_pos j).le
  -- Step 1: η_j := x_j ⟨s, _⟩ → 0
  let η : ℕ → ℝ := fun j ↦ (seq j).x ⟨s, by have := (seq j).hn; omega⟩
  have hη_nn : ∀ j : ℕ, 0 ≤ η j := fun j ↦ (seq j).hx.1 _
  have hη_lim : Filter.Tendsto η Filter.atTop (nhds 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Filter.Eventually.of_forall fun j ↦ ha.trans_le (hη_nn j), fun b hb ↦ ?_⟩
    set δb : ℝ := asympConst r s * b ^ r / 3; have hδb : 0 < δb := by positivity
    have hM_tend : Filter.Tendsto
        (fun M : ℕ ↦ (r : ℝ) * (κ : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)))
        Filter.atTop (nhds 0) := by
      simp_rw [neg_div (r : ℝ) (1 : ℝ)]; simpa [mul_zero] using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (1 : ℝ) / (r : ℝ))).comp
          tendsto_natCast_atTop_atTop)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hM_tend).2 δb hδb)
    let M : ℕ := max M₀ (s + 1); have hMs : s + 1 ≤ M := le_max_right M₀ (s + 1)
    have hM_small : (r : ℝ) * (κ : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) < δb :=
      hM₀ M (le_max_left M₀ (s + 1))
    let CM : ℝ := (r : ℝ) * ((M.choose r : ℝ) + (κ : ℝ) * (M : ℝ) +
      (M : ℝ) * (2 : ℝ) ^ (M.choose q) * (M.choose q : ℝ))
    have hCM_tend : Filter.Tendsto (fun j : ℕ ↦ CM * ((seq j).n : ℝ) ^ (-p))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        (((tendsto_rpow_neg_atTop hp_pos).comp tendsto_natCast_atTop_atTop).comp hn_atTop)
    filter_upwards [hn_atTop.eventually (Filter.eventually_ge_atTop M),
      (tendsto_order.mp hCM_tend).2 δb hδb,
      (tendsto_order.mp hpoly_lim).1 (asympConst r s - δb) (by linarith)] with j hjM hjCM hjPoly
    by_contra hge; push Not at hge
    have hbr_le : b ^ r ≤ (η j) ^ r := pow_le_pow_left₀ hb.le hge r
    have hcut := rayleigh_cutoff_with_eta hr hk hMs hjM (seq j).hfree (seq j).hx (seq j).hanti
    have hCM_div : CM / ((seq j).n : ℝ) ^ p < δb := by
      rwa [Real.rpow_neg (hn_pos j).le, ← div_eq_mul_inv] at hjCM
    have hdiv_le : polyEval (seq j).H (seq j).x / ((seq j).n : ℝ) ^ p ≤
        asympConst r s * (1 - (η j) ^ r) +
          (r : ℝ) * (κ : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) + CM / ((seq j).n : ℝ) ^ p := by
      rw [div_le_iff₀ (hnp_pos j)]
      have hmul : (asympConst r s * (1 - (η j) ^ r) +
          (r : ℝ) * (κ : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) + CM / ((seq j).n : ℝ) ^ p) *
          ((seq j).n : ℝ) ^ p =
          asympConst r s * (1 - (η j) ^ r) * ((seq j).n : ℝ) ^ p +
            (r : ℝ) * (κ : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * ((seq j).n : ℝ) ^ p + CM := by
        have := (hnp_pos j).ne'; field_simp
      rw [hmul]; exact hcut
    have hprod_le : asympConst r s * (1 - (η j) ^ r) ≤ asympConst r s - 3 * δb := by
      dsimp only [δb]; nlinarith [hL_pos, hbr_le]
    linarith [hjPoly, hdiv_le, hprod_le, hM_small, hCM_div]
  -- Step 2: Core-tail algebraic constants and decomposition on S_j = coreFin n_j s
  set c_star : ℝ := ((q : ℝ) / ((r : ℝ) * (s : ℝ))) ^ ((1 : ℝ) / (r : ℝ))
  set A_star : ℝ := (s.choose q : ℝ) * c_star ^ q
  have hc_pos : 0 < c_star := Real.rpow_pos_of_pos (by positivity) _
  have hA_pos : 0 < A_star := mul_pos (by exact_mod_cast Nat.choose_pos hqs) (pow_pos hc_pos q)
  have hc_pow : c_star ^ r = (q : ℝ) / ((r : ℝ) * (s : ℝ)) := by
    rw [← Real.rpow_natCast c_star r, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  have hr_inv : ((1 : ℝ) / (r : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) = (r : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) := by
    rw [neg_div, Real.rpow_neg hr_pos.le, ← Real.inv_rpow hr_pos.le, inv_eq_one_div]
  have hA_prod_eq : (r : ℝ) * A_star * (r : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) = asympConst r s := by
    have hcq : c_star ^ q = ((q : ℝ) / (s : ℝ)) ^ p * ((1 : ℝ) / (r : ℝ)) ^ p := by
      rw [← Real.rpow_natCast c_star q, ← Real.rpow_mul (by positivity), one_div_mul_eq_div,
        show (q : ℝ) / ((r : ℝ) * (s : ℝ)) = ((q : ℝ) / (s : ℝ)) * ((1 : ℝ) / (r : ℝ)) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
    have hr_comb : ((1 : ℝ) / (r : ℝ)) ^ p * ((1 : ℝ) / (r : ℝ)) ^ ((1 : ℝ) / (r : ℝ)) =
        (1 : ℝ) / (r : ℝ) := by
      rw [← Real.rpow_add (by positivity), ← add_div,
        show (q : ℝ) + 1 = (r : ℝ) by exact_mod_cast (by omega : q + 1 = r),
        div_self hr_pos.ne', Real.rpow_one]
    dsimp only [A_star]; rw [asympConst_apply, hcq, ← hr_inv]
    calc (r : ℝ) * ((s.choose q : ℝ) * (((q : ℝ) / (s : ℝ)) ^ p * ((1 : ℝ) / (r : ℝ)) ^ p)) *
          ((1 : ℝ) / (r : ℝ)) ^ ((1 : ℝ) / (r : ℝ))
        = ((r : ℝ) * (((1 : ℝ) / (r : ℝ)) ^ p * ((1 : ℝ) / (r : ℝ)) ^ ((1 : ℝ) / (r : ℝ)))) *
          ((s.choose q : ℝ) * ((q : ℝ) / (s : ℝ)) ^ p) := by ring
      _ = (s.choose q : ℝ) * ((q : ℝ) / (s : ℝ)) ^ p := by
          rw [hr_comb, mul_one_div_cancel hr_pos.ne', one_mul]
  have hA_div_eq : asympConst r s / ((r : ℝ) * A_star) = (r : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) :=
    (div_eq_iff (mul_pos hr_pos hA_pos).ne').mpr (hA_prod_eq.symm.trans (mul_comm _ _))
  have hsn : ∀ j : ℕ, s ≤ (seq j).n := fun j ↦ Nat.le_of_succ_le (seq j).hn
  let u : ℕ → Fin s → ℝ := fun j ↦ (seq j).x ∘ embCore (hsn j)
  let Tseq : ℕ → ℝ := fun j ↦ ∑ v ∈ coreFin (seq j).n s, (seq j).x v ^ r
  let Aseq : ℕ → ℝ := fun j ↦ elemSymm q (coreFin (seq j).n s) (seq j).x
  let R1seq : ℕ → ℝ := fun j ↦ ∑ y ∈ univ \ coreFin (seq j).n s, (seq j).x y
  let errSeq : ℕ → ℝ := fun j ↦ (r : ℝ) * ((s.choose r : ℝ) + (κ : ℝ) * (s : ℝ) +
    (κ : ℝ) * η j * ((seq j).n : ℝ) ^ p)
  have herr_lim : Filter.Tendsto (fun j ↦ errSeq j / ((seq j).n : ℝ) ^ p)
      Filter.atTop (nhds 0) := by
    have hconst_tend : Filter.Tendsto
        (fun j ↦ (r : ℝ) * ((s.choose r : ℝ) + (κ : ℝ) * (s : ℝ)) * ((seq j).n : ℝ) ^ (-p))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        (((tendsto_rpow_neg_atTop hp_pos).comp tendsto_natCast_atTop_atTop).comp hn_atTop)
    have hη_term : Filter.Tendsto (fun j ↦ (r : ℝ) * (κ : ℝ) * η j) Filter.atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := (r : ℝ) * (κ : ℝ))).mul hη_lim
    have h0 : Filter.Tendsto
        (fun j ↦ (r : ℝ) * ((s.choose r : ℝ) + (κ : ℝ) * (s : ℝ)) * ((seq j).n : ℝ) ^ (-p) +
          (r : ℝ) * (κ : ℝ) * η j) Filter.atTop (nhds 0) := by
      simpa [add_zero] using hconst_tend.add hη_term
    refine Filter.Tendsto.congr (fun j ↦ ?_) h0
    dsimp only [errSeq]; rw [Real.rpow_neg (hn_pos j).le]; have := (hnp_pos j).ne'; field_simp
  have hT_le1 : ∀ j : ℕ, Tseq j ≤ 1 := fun j ↦
    (sum_le_univ_sum_of_nonneg fun v ↦ pow_nonneg ((seq j).hx.1 v) r).trans_eq (seq j).hx.2
  have hT_nn : ∀ j : ℕ, 0 ≤ Tseq j := fun j ↦ sum_nonneg fun v _ ↦ pow_nonneg ((seq j).hx.1 v) r
  have htail_rpow : ∀ j : ℕ, ∑ y ∈ univ \ coreFin (seq j).n s, (seq j).x y ^ r = 1 - Tseq j :=
    fun j ↦ eq_sub_of_add_eq' <| by
      dsimp only [Tseq]; rw [← sum_union disjoint_sdiff_self_right,
        union_sdiff_of_subset (subset_univ _), (seq j).hx.2]
  have hR1_holder : ∀ j : ℕ, R1seq j / ((seq j).n : ℝ) ^ p ≤
      (1 - Tseq j) ^ ((1 : ℝ) / (r : ℝ)) := fun j ↦ by
    rw [div_le_iff₀ (hnp_pos j), mul_comm, ← htail_rpow j]
    have hcard : (#(univ \ coreFin (seq j).n s) : ℝ) ^ p ≤ ((seq j).n : ℝ) ^ p :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)) hp_pos.le
    exact (holder_sum_le_rpow (by omega : 2 ≤ r) _ _ fun y _ ↦ (seq j).hx.1 y).trans
      (mul_le_mul_of_nonneg_right hcard
        (Real.rpow_nonneg (sum_nonneg fun y _ ↦ pow_nonneg ((seq j).hx.1 y) r) _))
  have hmaster_le : ∀ j : ℕ, polyEval (seq j).H (seq j).x ≤
      (r : ℝ) * Aseq j * R1seq j + errSeq j -
        (r : ℝ) * ∑ y ∈ univ \ coreFin (seq j).n s, (seq j).x y *
          (Aseq j - ∑ F ∈ (restrictedLink (seq j).H (coreFin (seq j).n s) y).edges,
            ∏ v ∈ F, (seq j).x v) := fun j ↦ by
    have hsp := polyEval_le_core_link_sum hr hk (seq j).hn (seq j).hfree (seq j).hx (seq j).hanti
    have hident : ∑ y ∈ univ \ coreFin (seq j).n s, (seq j).x y *
          (∑ F ∈ (restrictedLink (seq j).H (coreFin (seq j).n s) y).edges, ∏ v ∈ F, (seq j).x v) =
        Aseq j * R1seq j - ∑ y ∈ univ \ coreFin (seq j).n s, (seq j).x y *
          (Aseq j - ∑ F ∈ (restrictedLink (seq j).H (coreFin (seq j).n s) y).edges,
            ∏ v ∈ F, (seq j).x v) := by
      dsimp only [R1seq]; rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    exact hsp.trans_eq (by rw [hident]; dsimp only [errSeq, η, s, q, κ, p]; ring)
  have hlink_le_A : ∀ (j : ℕ) {y : Fin (seq j).n}, y ∈ univ \ coreFin (seq j).n s →
      ∑ F ∈ (restrictedLink (seq j).H (coreFin (seq j).n s) y).edges,
        ∏ v ∈ F, (seq j).x v ≤ Aseq j := fun j y hyY ↦ by
    dsimp only [Aseq]; rw [elemSymm_apply]; exact sum_le_sum_of_subset_of_nonneg
      (fun F hF ↦ ((mem_restrictedLink_edges_iff_of_notMem (mem_sdiff.mp hyY).2).mp hF).1)
      (fun F _ _ ↦ prod_nonneg fun v _ ↦ (seq j).hx.1 v)
  have hdeficit_nn : ∀ j : ℕ, 0 ≤ ∑ y ∈ univ \ coreFin (seq j).n s, (seq j).x y *
      (Aseq j - ∑ F ∈ (restrictedLink (seq j).H (coreFin (seq j).n s) y).edges,
        ∏ v ∈ F, (seq j).x v) := fun j ↦
    sum_nonneg fun y hyY ↦ mul_nonneg ((seq j).hx.1 y) (sub_nonneg.mpr (hlink_le_A j hyY))
  have hpoly_le_AR : ∀ j : ℕ, polyEval (seq j).H (seq j).x / ((seq j).n : ℝ) ^ p ≤
      (r : ℝ) * Aseq j * (R1seq j / ((seq j).n : ℝ) ^ p) + errSeq j / ((seq j).n : ℝ) ^ p :=
    fun j ↦ by
      rw [div_le_iff₀ (hnp_pos j)]
      have hmul : ((r : ℝ) * Aseq j * (R1seq j / ((seq j).n : ℝ) ^ p) +
          errSeq j / ((seq j).n : ℝ) ^ p) * ((seq j).n : ℝ) ^ p =
          (r : ℝ) * Aseq j * R1seq j + errSeq j := by have := (hnp_pos j).ne'; field_simp
      rw [hmul]; linarith [hmaster_le j, mul_nonneg hr_pos.le (hdeficit_nn j)]
  -- Step 3: Sequential compactness on [0, 1]^s forces u j → fun _ ↦ c_star
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds (fun _ : Fin s ↦ c_star)) := by
    rw [tendsto_pi_nhds]; intro i₀; by_contra hnot_i₀
    have hnot_abs : ¬ Filter.Tendsto (fun j ↦ |u j i₀ - c_star|) Filter.atTop (nhds 0) := by
      intro habs; refine hnot_i₀ <| tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa [sub_zero] using tendsto_const_nhds.sub habs)
        (by simpa [add_zero] using tendsto_const_nhds.add habs)
        (fun j ↦ by linarith [(abs_sub_le_iff.mp (le_refl |u j i₀ - c_star|)).2])
        (fun j ↦ by linarith [(abs_sub_le_iff.mp (le_refl |u j i₀ - c_star|)).1])
    rw [tendsto_order] at hnot_abs; push Not at hnot_abs
    obtain ⟨δ₀, hδ₀, hfreq'⟩ :=
      hnot_abs fun a ha ↦ Filter.Eventually.of_forall fun j ↦ ha.trans_le (abs_nonneg _)
    obtain ⟨ψ, hψ_mono, hψ_far⟩ := exists_seq_strictMono (f := id)
      fun _ N ↦ Filter.frequently_atTop.mp hfreq' N
    let K : Set (Fin s → ℝ) := Set.univ.pi fun _ : Fin s ↦ Set.Icc (0 : ℝ) 1
    have hK_cpt : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have huK : ∀ m : ℕ, u (ψ m) ∈ K := fun m i _ ↦
      ⟨(seq (ψ m)).hx.1 _, coord_le_one_unitSphere (by omega) (seq (ψ m)).hx _⟩
    obtain ⟨a, haK, φ, hφ_mono, ha_tend⟩ := hK_cpt.tendsto_subseq huK
    let idx : ℕ → ℕ := ψ ∘ φ
    have hidx_atTop : Filter.Tendsto idx Filter.atTop Filter.atTop :=
      (hψ_mono.comp hφ_mono).tendsto_atTop
    have ha_nn : ∀ i : Fin s, 0 ≤ a i := fun i ↦ (haK i trivial).1
    have ha_coord : ∀ i : Fin s, Filter.Tendsto (fun m ↦ u (idx m) i) Filter.atTop (nhds (a i)) :=
      tendsto_pi_nhds.mp ha_tend
    have ha_ne : a i₀ ≠ c_star := fun hEq ↦ by
      have h1 := (tendsto_order.mp (hEq ▸ ha_coord i₀)).1 (c_star - δ₀) (by linarith)
      have h2 := (tendsto_order.mp (hEq ▸ ha_coord i₀)).2 (c_star + δ₀) (by linarith)
      obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
      have hlt : |u (idx m) i₀ - c_star| < δ₀ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      exact absurd hlt (not_lt.mpr (hψ_far (φ m)))
    let Ta : ℝ := ∑ i : Fin s, a i ^ r
    have hT_sub : Filter.Tendsto (fun m ↦ Tseq (idx m)) Filter.atTop (nhds Ta) := by
      have heq : (fun m ↦ Tseq (idx m)) = fun m ↦ ∑ i : Fin s, (u (idx m) i) ^ r :=
        funext fun m ↦ sum_coreFin_eq_sum_fin (hsn (idx m)) fun v ↦ (seq (idx m)).x v ^ r
      rw [heq]; exact tendsto_finsetSum univ fun i _ ↦ (ha_coord i).pow r
    have hTa_nn : 0 ≤ Ta := ge_of_tendsto' hT_sub fun m ↦ hT_nn (idx m)
    have hTa_le1 : Ta ≤ 1 := le_of_tendsto' hT_sub fun m ↦ hT_le1 (idx m)
    have hA_sub : Filter.Tendsto (fun m ↦ Aseq (idx m)) Filter.atTop
        (nhds (elemSymmFin q a)) := by
      have heq : (fun m ↦ Aseq (idx m)) = fun m ↦ elemSymmFin q (u (idx m)) :=
        funext fun m ↦ elemSymm_coreFin_eq_elemSymmFin (hsn (idx m)) q (seq (idx m)).x
      rw [heq]; simp only [elemSymmFin_apply]
      exact tendsto_finsetSum _ fun F _ ↦ tendsto_finsetProd F fun i _ ↦ ha_coord i
    have hrhs_tend : Filter.Tendsto
        (fun m ↦ (r : ℝ) * Aseq (idx m) * (1 - Tseq (idx m)) ^ ((1 : ℝ) / (r : ℝ)) +
          errSeq (idx m) / ((seq (idx m)).n : ℝ) ^ p) Filter.atTop
        (nhds ((r : ℝ) * elemSymmFin q a * (1 - Ta) ^ ((1 : ℝ) / (r : ℝ)) + 0)) :=
      (((tendsto_const_nhds.mul hA_sub).mul
        ((tendsto_const_nhds.sub hT_sub).rpow_const
          (Or.inr (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ))))).add (herr_lim.comp hidx_atTop))
    rw [add_zero] at hrhs_tend
    have hstep_le : ∀ m : ℕ,
        polyEval (seq (idx m)).H (seq (idx m)).x / ((seq (idx m)).n : ℝ) ^ p ≤
          (r : ℝ) * Aseq (idx m) * (1 - Tseq (idx m)) ^ ((1 : ℝ) / (r : ℝ)) +
            errSeq (idx m) / ((seq (idx m)).n : ℝ) ^ p := fun m ↦ by
      have hA_nn : 0 ≤ Aseq (idx m) := by
        dsimp only [Aseq]; rw [elemSymm_apply]
        exact sum_nonneg fun F _ ↦ prod_nonneg fun v _ ↦ (seq (idx m)).hx.1 v
      exact (hpoly_le_AR (idx m)).trans <| add_le_add_left
        (mul_le_mul_of_nonneg_left (hR1_holder (idx m)) (mul_nonneg hr_pos.le hA_nn)) _
    have hL_le : asympConst r s ≤
        (r : ℝ) * elemSymmFin q a * (1 - Ta) ^ ((1 : ℝ) / (r : ℝ)) :=
      le_of_tendsto_of_tendsto (hpoly_lim.comp hidx_atTop) hrhs_tend
        (Filter.Eventually.of_forall hstep_le)
    have helem_a := elemSymmFin_le_choose_mul_rpow (by omega : 2 ≤ r) hqs a ha_nn
    have hopt_a := rpow_core_tail_le (by omega : 2 ≤ r) hTa_nn hTa_le1
    have hmid_le : (r : ℝ) * elemSymmFin q a * (1 - Ta) ^ ((1 : ℝ) / (r : ℝ)) ≤
        (r : ℝ) * ((s.choose q : ℝ) * (Ta / (s : ℝ)) ^ p) * (1 - Ta) ^ ((1 : ℝ) / (r : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left helem_a hr_pos.le)
        (Real.rpow_nonneg (sub_nonneg.mpr hTa_le1) _)
    have htop_eq : (r : ℝ) * ((s.choose q : ℝ) * (Ta / (s : ℝ)) ^ p) *
        (1 - Ta) ^ ((1 : ℝ) / (r : ℝ)) =
        ((r : ℝ) * (s.choose q : ℝ) / (s : ℝ) ^ p) *
          (Ta ^ p * (1 - Ta) ^ ((1 : ℝ) / (r : ℝ))) := by
      rw [Real.div_rpow hTa_nn hs_pos.le]; ring
    have hcoef_pos : 0 < (r : ℝ) * (s.choose q : ℝ) / (s : ℝ) ^ p :=
      div_pos (mul_pos hr_pos (by exact_mod_cast Nat.choose_pos hqs))
        (Real.rpow_pos_of_pos hs_pos p)
    have hcap_eq : ((r : ℝ) * (s.choose q : ℝ) / (s : ℝ) ^ p) *
        (1 * (((q : ℝ) ^ p) / (r : ℝ))) = asympConst r s := by
      rw [asympConst_apply]
      change ((r : ℝ) * (s.choose q : ℝ) / (s : ℝ) ^ p) * (1 * (((q : ℝ) ^ p) / (r : ℝ))) =
        (s.choose q : ℝ) * ((q : ℝ) / (s : ℝ)) ^ p
      rw [Real.div_rpow hq_pos.le hs_pos.le]
      have := hr_pos.ne'; have := (Real.rpow_pos_of_pos hs_pos p).ne'; field_simp
    have htop_le : (r : ℝ) * ((s.choose q : ℝ) * (Ta / (s : ℝ)) ^ p) *
        (1 - Ta) ^ ((1 : ℝ) / (r : ℝ)) ≤ asympConst r s := by
      rw [htop_eq, ← hcap_eq]; exact mul_le_mul_of_nonneg_left hopt_a hcoef_pos.le
    have hopt_eq : Ta ^ p * (1 - Ta) ^ ((1 : ℝ) / (r : ℝ)) = 1 * (((q : ℝ) ^ p) / (r : ℝ)) :=
      mul_left_cancel₀ hcoef_pos.ne' (by linarith [hL_le, hmid_le, htop_eq, hcap_eq, htop_le])
    have hTa_val : Ta = (q : ℝ) / (r : ℝ) := by
      simpa [one_mul] using (rpow_core_tail_eq_iff (by omega : 2 ≤ r) hTa_nn hTa_le1).mp hopt_eq
    have h1Ta_pos : 0 < (1 - Ta) ^ ((1 : ℝ) / (r : ℝ)) := by
      refine Real.rpow_pos_of_pos ?_ _; rw [hTa_val, sub_pos]
      exact (div_lt_one hr_pos).mpr (by exact_mod_cast (by omega : q < r))
    have helem_eq : elemSymmFin q a = (s.choose q : ℝ) * (Ta / (s : ℝ)) ^ p :=
      mul_left_cancel₀ hr_pos.ne' (mul_right_cancel₀ h1Ta_pos.ne'
        (by linarith [hL_le, hmid_le, htop_le]))
    have hconst_a : ∀ i j : Fin s, a i = a j :=
      (elemSymmFin_eq_choose_mul_rpow_iff (by omega : 2 ≤ r) hqs a ha_nn).mp helem_eq
    have hai₀_pow : a i₀ ^ r = c_star ^ r := by
      have hsum_a : Ta = (s : ℝ) * a i₀ ^ r := by
        dsimp only [Ta]
        rw [sum_congr rfl fun i _ ↦ by rw [hconst_a i i₀], sum_const, card_fin, nsmul_eq_mul]
      rw [hsum_a] at hTa_val; rw [hc_pow]
      have := hs_pos.ne'; have := hr_pos.ne'; field_simp at hTa_val ⊢; linarith
    have hai₀_eq : a i₀ = c_star := by
      calc a i₀ = (a i₀ ^ r) ^ ((1 : ℝ) / (r : ℝ)) := by
            rw [← Real.rpow_natCast (a i₀) r, ← Real.rpow_mul (ha_nn i₀),
              mul_one_div_cancel hr_pos.ne', Real.rpow_one]
        _ = (c_star ^ r) ^ ((1 : ℝ) / (r : ℝ)) := by rw [hai₀_pow]
        _ = c_star := by
            rw [← Real.rpow_natCast c_star r, ← Real.rpow_mul hc_pos.le,
              mul_one_div_cancel hr_pos.ne', Real.rpow_one]
    exact ha_ne hai₀_eq
  -- Consequences of Step 3 on the full sequence
  have hu_coord : ∀ i : Fin s, Filter.Tendsto (fun j ↦ u j i) Filter.atTop (nhds c_star) :=
    tendsto_pi_nhds.mp hu_lim
  have hT_lim : Filter.Tendsto Tseq Filter.atTop (nhds ((q : ℝ) / (r : ℝ))) := by
    have heq : Tseq = fun j ↦ ∑ i : Fin s, (u j i) ^ r :=
      funext fun j ↦ sum_coreFin_eq_sum_fin (hsn j) fun v ↦ (seq j).x v ^ r
    have htarget : ∑ _ : Fin s, c_star ^ r = (q : ℝ) / (r : ℝ) := by
      rw [sum_const, card_fin, nsmul_eq_mul, hc_pow]
      have := hs_pos.ne'; have := hr_pos.ne'; field_simp
    rw [heq, ← htarget]; exact tendsto_finsetSum univ fun i _ ↦ (hu_coord i).pow r
  have h1q : 1 - (q : ℝ) / (r : ℝ) = (1 : ℝ) / (r : ℝ) := by
    have h1 : (q : ℝ) + 1 = (r : ℝ) := by exact_mod_cast (by omega : q + 1 = r)
    have := hr_pos.ne'; field_simp; linarith
  have htail_rpow_lim : Filter.Tendsto
      (fun j ↦ ∑ y ∈ univ \ coreFin (seq j).n s, (seq j).x y ^ r)
      Filter.atTop (nhds (1 / (r : ℝ))) := by
    simpa [htail_rpow, h1q] using (tendsto_const_nhds (x := (1 : ℝ))).sub hT_lim
  have hA_lim : Filter.Tendsto Aseq Filter.atTop (nhds A_star) := by
    have heq : Aseq = fun j ↦ elemSymmFin q (u j) :=
      funext fun j ↦ elemSymm_coreFin_eq_elemSymmFin (hsn j) q (seq j).x
    have htarget : elemSymmFin q (fun _ : Fin s ↦ c_star) = A_star := by
      rw [elemSymmFin_apply, sum_congr rfl fun F hF ↦ by
        rw [prod_const, (mem_powersetCard.mp hF).2],
        sum_const, card_powersetCard, card_fin, nsmul_eq_mul]
    rw [heq, ← htarget]; simp only [elemSymmFin_apply]
    exact tendsto_finsetSum _ fun F _ ↦ tendsto_finsetProd F fun i _ ↦ hu_coord i
  -- Step 4: R1seq j / n_j ^ p → r ^ (-1 / r)
  have h1T_rpow_lim : Filter.Tendsto (fun j ↦ (1 - Tseq j) ^ ((1 : ℝ) / (r : ℝ)))
      Filter.atTop (nhds ((r : ℝ) ^ (-(1 : ℝ) / (r : ℝ)))) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hT_lim).rpow_const
      (Or.inr (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (r : ℝ)))
    rwa [h1q, hr_inv] at h
  have hR1_lim : Filter.Tendsto (fun j ↦ R1seq j / ((seq j).n : ℝ) ^ p)
      Filter.atTop (nhds ((r : ℝ) ^ (-(1 : ℝ) / (r : ℝ)))) := by
    have hlow_tend : Filter.Tendsto
        (fun j ↦ (polyEval (seq j).H (seq j).x / ((seq j).n : ℝ) ^ p -
          errSeq j / ((seq j).n : ℝ) ^ p) / ((r : ℝ) * Aseq j))
        Filter.atTop (nhds ((r : ℝ) ^ (-(1 : ℝ) / (r : ℝ)))) := by
      have h := (hpoly_lim.sub herr_lim).div (tendsto_const_nhds.mul hA_lim)
        (mul_pos hr_pos hA_pos).ne'
      rwa [sub_zero, hA_div_eq] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend h1T_rpow_lim ?_
      (Filter.Eventually.of_forall hR1_holder)
    filter_upwards [(tendsto_order.mp hA_lim).1 0 hA_pos] with j hjA
    rw [div_le_iff₀ (mul_pos hr_pos hjA), mul_comm]; linarith [hpoly_le_AR j]
  -- Step 5: Link deficit and bad-vertex ℓ¹-mass vanish, forcing #(badVerts) < ε * n eventually
  let defSeq : ℕ → ℝ := fun j ↦ (∑ y ∈ univ \ coreFin (seq j).n s, (seq j).x y *
      (Aseq j - ∑ F ∈ (restrictedLink (seq j).H (coreFin (seq j).n s) y).edges,
        ∏ v ∈ F, (seq j).x v)) / ((seq j).n : ℝ) ^ p
  have hdef_lim : Filter.Tendsto defSeq Filter.atTop (nhds 0) := by
    have hup_def : Filter.Tendsto
        (fun j ↦ ((r : ℝ) * Aseq j * (R1seq j / ((seq j).n : ℝ) ^ p) +
          errSeq j / ((seq j).n : ℝ) ^ p -
          polyEval (seq j).H (seq j).x / ((seq j).n : ℝ) ^ p) / (r : ℝ))
        Filter.atTop (nhds 0) := by
      have hlim := (((tendsto_const_nhds (x := (r : ℝ))).mul hA_lim).mul hR1_lim).add herr_lim
        |>.sub hpoly_lim
      rw [hA_prod_eq, add_zero, sub_self] at hlim; simpa [zero_div] using hlim.div_const (r : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup_def
      (fun j ↦ div_nonneg (hdeficit_nn j) (hnp_pos j).le) fun j ↦ ?_
    rw [le_div_iff₀ hr_pos, mul_comm, ← mul_div_assoc, show
      (r : ℝ) * Aseq j * (R1seq j / ((seq j).n : ℝ) ^ p) +
        errSeq j / ((seq j).n : ℝ) ^ p - polyEval (seq j).H (seq j).x / ((seq j).n : ℝ) ^ p =
      ((r : ℝ) * Aseq j * R1seq j + errSeq j - polyEval (seq j).H (seq j).x) /
        ((seq j).n : ℝ) ^ p by have := (hnp_pos j).ne'; field_simp]
    exact div_le_div_of_nonneg_right (by linarith [hmaster_le j]) (hnp_pos j).le
  let badSum : ℕ → ℝ := fun j ↦
    (∑ b ∈ badVerts (seq j).H (coreFin (seq j).n s), (seq j).x b) / ((seq j).n : ℝ) ^ p
  have hbadSum_lim : Filter.Tendsto badSum Filter.atTop (nhds 0) := by
    let c₀ : ℝ := (c_star / 2) ^ q; have hc₀_pos : 0 < c₀ := pow_pos (half_pos hc_pos) q
    have hev_core_lb : ∀ᶠ j in Filter.atTop, ∀ i : Fin s, c_star / 2 < u j i :=
      Filter.eventually_all.mpr fun i ↦
        (tendsto_order.mp (hu_coord i)).1 (c_star / 2) (half_lt_self hc_pos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [zero_div] using hdef_lim.div_const c₀)
      (Filter.Eventually.of_forall fun j ↦
        div_nonneg (sum_nonneg fun b _ ↦ (seq j).hx.1 b) (hnp_pos j).le) ?_
    filter_upwards [hev_core_lb] with j hj_lb
    rw [le_div_iff₀ hc₀_pos, mul_comm, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hnp_pos j).le; rw [mul_sum]
    have hbad_sub : badVerts (seq j).H (coreFin (seq j).n s) ⊆
        univ \ coreFin (seq j).n s := fun b hb ↦
      mem_sdiff.mpr ⟨mem_univ b, (mem_badVerts_iff.mp hb).1⟩
    refine (sum_le_sum fun b hb ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg hbad_sub fun y hyY _ ↦
        mul_nonneg ((seq j).hx.1 y) (sub_nonneg.mpr (hlink_le_A j hyY)))
    obtain ⟨F₀, hF₀S, hF₀_not⟩ := exists_missing_core_edge_of_mem_badVerts hb
    have hbS : b ∉ coreFin (seq j).n s := (mem_badVerts_iff.mp hb).1
    have hsub_er : (restrictedLink (seq j).H (coreFin (seq j).n s) b).edges ⊆
        ((coreFin (seq j).n s).powersetCard q).erase F₀ := fun F hF ↦
      mem_erase.mpr ⟨fun hEq ↦ hF₀_not
        ((mem_restrictedLink_edges_iff_of_notMem hbS).mp (hEq ▸ hF)).2,
        ((mem_restrictedLink_edges_iff_of_notMem hbS).mp hF).1⟩
    have hprod_ge : c₀ ≤ ∏ v ∈ F₀, (seq j).x v := by
      rcases mem_powersetCard.mp hF₀S with ⟨hF₀_sub, hF₀_card⟩
      have hv_ge : ∀ v ∈ F₀, c_star / 2 ≤ (seq j).x v := fun v hv ↦
        (hj_lb ⟨v.val, mem_coreFin_iff.mp (hF₀_sub hv)⟩).le
      exact (by rw [prod_const, hF₀_card] : c₀ = ∏ _ ∈ F₀, c_star / 2).trans_le
        (prod_le_prod₀ (fun _ _ ↦ (half_pos hc_pos).le) hv_ge)
    have hgap : ∏ v ∈ F₀, (seq j).x v ≤ Aseq j -
        ∑ F ∈ (restrictedLink (seq j).H (coreFin (seq j).n s) b).edges,
          ∏ v ∈ F, (seq j).x v := by
      rw [le_sub_iff_add_le, add_comm]; dsimp only [Aseq]; rw [elemSymm_apply,
        ← sum_erase_add _ _ hF₀S]
      exact add_le_add_left (sum_le_sum_of_subset_of_nonneg hsub_er
        fun F _ _ ↦ prod_nonneg fun v _ ↦ (seq j).hx.1 v) _
    exact (mul_comm c₀ ((seq j).x b)).trans_le
      (mul_le_mul_of_nonneg_left (hprod_ge.trans hgap) ((seq j).hx.1 b))
  have hev_iv : ∀ᶠ j in Filter.atTop,
      (#(badVerts (seq j).H (coreFin (seq j).n s)) : ℝ) < ε * ((seq j).n : ℝ) := by
    let ε₁ : ℝ := min ε (1 / 2); have hε₁_pos : 0 < ε₁ := lt_min hε (by norm_num)
    have hε₁_le : ε₁ ≤ 1 / 2 := min_le_right ε (1 / 2); let θ : ℝ := (1 - ε₁) ^ p
    have hθ_lt1 : θ < 1 := by
      simpa using Real.rpow_lt_rpow (by linarith : 0 ≤ 1 - ε₁) (by linarith : 1 - ε₁ < 1) hp_pos
    let Ltail : ℝ := (r : ℝ) ^ (-(1 : ℝ) / (r : ℝ))
    have hLtail_pos : 0 < Ltail := Real.rpow_pos_of_pos hr_pos _
    have hgood_lim : Filter.Tendsto (fun j ↦ R1seq j / ((seq j).n : ℝ) ^ p - badSum j)
        Filter.atTop (nhds Ltail) := by simpa [sub_zero] using hR1_lim.sub hbadSum_lim
    have hcap_lim : Filter.Tendsto (fun j ↦ θ * (1 - Tseq j) ^ ((1 : ℝ) / (r : ℝ)))
        Filter.atTop (nhds (θ * Ltail)) := tendsto_const_nhds.mul h1T_rpow_lim
    let mid : ℝ := (Ltail + θ * Ltail) / 2
    have hgt_mid : mid < Ltail := by dsimp [mid]; nlinarith [hθ_lt1, hLtail_pos]
    have hlt_mid : θ * Ltail < mid := by dsimp [mid]; nlinarith [hθ_lt1, hLtail_pos]
    filter_upwards [(tendsto_order.mp hgood_lim).1 mid hgt_mid,
      (tendsto_order.mp hcap_lim).2 mid hlt_mid] with j hj_gt hj_lt
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (min_le_left ε (1 / 2)) (hn_pos j).le)
    by_contra hge; push Not at hge
    let Yj := univ \ coreFin (seq j).n s
    let Bj := badVerts (seq j).H (coreFin (seq j).n s); let Gj := Yj \ Bj
    have hBY : Bj ⊆ Yj := fun b hb ↦ mem_sdiff.mpr ⟨mem_univ b, (mem_badVerts_iff.mp hb).1⟩
    have hsplit_Y : R1seq j / ((seq j).n : ℝ) ^ p - badSum j =
        (∑ g ∈ Gj, (seq j).x g) / ((seq j).n : ℝ) ^ p := by
      dsimp only [R1seq, badSum]; rw [← sub_div]; congr 1
      change ∑ y ∈ Yj, (seq j).x y - ∑ b ∈ Bj, (seq j).x b = ∑ g ∈ Gj, (seq j).x g
      rw [← union_sdiff_of_subset hBY, sum_union disjoint_sdiff_self_right, add_sub_cancel_left]
    have hcard_G : (#Gj : ℝ) ≤ (1 - ε₁) * ((seq j).n : ℝ) := by
      have hG_le : #Gj ≤ (seq j).n - #Bj :=
        (card_le_card (sdiff_subset_sdiff (subset_univ Yj) (Subset.refl Bj))).trans_eq
          (by rw [card_sdiff_of_subset (subset_univ Bj), card_fin])
      have hBj_le : #Bj ≤ (seq j).n := (card_le_univ Bj).trans_eq (Fintype.card_fin _)
      have hcast : (#Gj : ℝ) ≤ ((seq j).n : ℝ) - (#Bj : ℝ) := by
        rw [← Nat.cast_sub hBj_le]; exact_mod_cast hG_le
      linarith
    have hG_rpow : (#Gj : ℝ) ^ p ≤ θ * ((seq j).n : ℝ) ^ p :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_G hp_pos.le).trans_eq
        (Real.mul_rpow (by linarith) (hn_pos j).le)
    have hG_tail : (∑ g ∈ Gj, (seq j).x g ^ r) ^ ((1 : ℝ) / (r : ℝ)) ≤
        (1 - Tseq j) ^ ((1 : ℝ) / (r : ℝ)) := by
      rw [← htail_rpow j]; exact Real.rpow_le_rpow
        (sum_nonneg fun g _ ↦ pow_nonneg ((seq j).hx.1 g) r)
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun y _ _ ↦ pow_nonneg ((seq j).hx.1 y) r)
        (by positivity)
    have hG_holder : (∑ g ∈ Gj, (seq j).x g) / ((seq j).n : ℝ) ^ p ≤
        θ * (1 - Tseq j) ^ ((1 : ℝ) / (r : ℝ)) := by
      rw [div_le_iff₀ (hnp_pos j)]
      refine (holder_sum_le_rpow (by omega : 2 ≤ r) Gj (seq j).x
        fun g _ ↦ (seq j).hx.1 g).trans ?_
      exact (mul_le_mul hG_rpow hG_tail
        (Real.rpow_nonneg (sum_nonneg fun g _ ↦ pow_nonneg ((seq j).hx.1 g) r) _)
        (mul_nonneg (Real.rpow_nonneg (by linarith) p) (hnp_pos j).le)).trans_eq (by ring)
    rw [hsplit_Y] at hj_gt; linarith [hj_gt, hj_lt, hG_holder]
  -- Combine eventualities (i)–(iv) to contradict ¬ StabilityConclusion ε (seq j)
  have hev_i : ∀ᶠ j in Filter.atTop, η j < ε := (tendsto_order.mp hη_lim).2 ε hε
  have hev_ii : ∀ᶠ j in Filter.atTop, ∀ i ∈ coreFin (seq j).n s,
      |(seq j).x i ^ r - (q : ℝ) / ((r : ℝ) * (s : ℝ))| < ε := by
    have hall : ∀ᶠ j in Filter.atTop,
        ∀ i : Fin s, |(u j i) ^ r - (q : ℝ) / ((r : ℝ) * (s : ℝ))| < ε := by
      refine Filter.eventually_all.mpr fun i ↦ ?_
      let L_i : ℝ := (q : ℝ) / ((r : ℝ) * (s : ℝ))
      have hp_tend : Filter.Tendsto (fun j ↦ (u j i) ^ r) Filter.atTop (nhds L_i) := by
        dsimp only [L_i]; exact hc_pow ▸ (hu_coord i).pow r
      filter_upwards [(tendsto_order.mp hp_tend).1 (L_i - ε) (by linarith),
        (tendsto_order.mp hp_tend).2 (L_i + ε) (by linarith)] with j h1 h2
      exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    filter_upwards [hall] with j hj i hi
    simpa [u, embCore_apply] using hj ⟨i.val, mem_coreFin_iff.mp hi⟩
  have hev_iii1 : ∀ᶠ j in Filter.atTop,
      |(∑ y ∈ univ \ coreFin (seq j).n s, (seq j).x y ^ r) - 1 / (r : ℝ)| < ε := by
    filter_upwards [(tendsto_order.mp htail_rpow_lim).1 (1 / (r : ℝ) - ε) (by linarith),
      (tendsto_order.mp htail_rpow_lim).2 (1 / (r : ℝ) + ε) (by linarith)] with j h1 h2
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hev_iii2 : ∀ᶠ j in Filter.atTop,
      |R1seq j / ((seq j).n : ℝ) ^ p - (r : ℝ) ^ (-(1 : ℝ) / (r : ℝ))| < ε := by
    let L_r : ℝ := (r : ℝ) ^ (-(1 : ℝ) / (r : ℝ))
    filter_upwards [(tendsto_order.mp hR1_lim).1 (L_r - ε) (by linarith),
      (tendsto_order.mp hR1_lim).2 (L_r + ε) (by linarith)] with j h1 h2
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  obtain ⟨j, hj1, hj2, ⟨hj3a, hj3b⟩, hj4⟩ :=
    (hev_i.and (hev_ii.and ((hev_iii1.and hev_iii2).and hev_iv))).exists
  exact (hseq_spec j).2 ⟨hj1, hj2, ⟨hj3a, hj3b⟩, hj4⟩

/-- **Coordinate-free quantitative Perron-vector stability**: for fixed `3 ≤ r`, `2 * r + 1 ≤ k`,
`s := (k - 1) / 2`, and `ε > 0`, there exist `δ > 0` and `n₀ ≥ s + 1` such that for any finite
vertex type `V` with `n₀ ≤ Fintype.card V`, any Berge-$C_{\ge k}$-free `r`-uniform hypergraph `H`
on `V`, and any `x ∈ Hypermatrix.unitSphereNonneg r V` with `polyEval H x = adjSpectralRadius H`
and `(asympConst r s - δ) * (Fintype.card V) ^ ((r - 1) / r) ≤ adjSpectralRadius H`, there exists
a core subset `S : Finset V` of cardinality `s` satisfying `x y ≤ x v` and `x y < ε` for `v ∈ S`,
`y ∉ S`, `|x v ^ r - (r - 1) / (r * s)| < ε` on `S`, tail $\ell^r$ and normalized $\ell^1$ mass
bounds within `ε`, and `#(badVerts H S) < ε * Fintype.card V`. -/
theorem exists_core_perron_stability {r k : ℕ} (hr : 3 ≤ r) (hk : 2 * r + 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ (k - 1) / 2 + 1 ≤ n₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∀ {H : UniformHypergraph r V}, IsBergeLongCycleFree k H →
          ∀ {x : V → ℝ}, x ∈ Hypermatrix.unitSphereNonneg r V →
            polyEval H x = adjSpectralRadius H →
            (asympConst r ((k - 1) / 2) - δ) *
              (Fintype.card V : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ≤ adjSpectralRadius H →
            ∃ S : Finset V, #S = (k - 1) / 2 ∧
              (∀ v ∈ S, ∀ y ∉ S, x y ≤ x v) ∧ (∀ y ∉ S, x y < ε) ∧
              (∀ v ∈ S,
                |x v ^ r - ((r - 1 : ℕ) : ℝ) / ((r : ℝ) * (((k - 1) / 2 : ℕ) : ℝ))| < ε) ∧
              (|(∑ y ∈ univ \ S, x y ^ r) - 1 / (r : ℝ)| < ε ∧
                |(∑ y ∈ univ \ S, x y) / (Fintype.card V : ℝ) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) -
                  (r : ℝ) ^ (-(1 : ℝ) / (r : ℝ))| < ε) ∧
              (#(badVerts H S) : ℝ) < ε * (Fintype.card V : ℝ) := by
  obtain ⟨δ, n₀, hδ, hn₀, hstab⟩ := perron_vector_stability_fin hr hk hε
  refine ⟨δ, n₀, hδ, hn₀, fun {V} _ _ hn {H} hfree {x} hx heval hrad ↦ ?_⟩
  set n : ℕ := Fintype.card V; set s : ℕ := (k - 1) / 2
  let e₀ : V ≃ Fin n := Fintype.equivFin V
  let e : Fin n ≃ V := (Tuple.sortDesc (x ∘ e₀.symm)).trans e₀.symm; let x' : Fin n → ℝ := x ∘ e
  have hanti : Antitone x' := Tuple.antitone_sortDesc (x ∘ e₀.symm)
  have hx' : x' ∈ Hypermatrix.unitSphereNonneg r (Fin n) :=
    ⟨fun i ↦ hx.1 (e i), (Equiv.sum_comp e fun v ↦ x v ^ r).trans hx.2⟩
  let H' : UniformHypergraph r (Fin n) := H.mapEquiv e.symm
  let φ : H.Iso H' := UniformHypergraph.isoMapEquiv e.symm H
  have hfree' : IsBergeLongCycleFree k H' := (isBergeLongCycleFree_iso_iff φ).mp hfree
  have hrad_eq : adjSpectralRadius H = adjSpectralRadius H' :=
    adjSpectralRadius_iso_eq (by omega) φ
  have hmemH' : ∀ f : Finset (Fin n), f ∈ H'.edges ↔ f.map e.toEmbedding ∈ H.edges :=
    fun f ↦ by simp [H']
  have hpoly_eq : polyEval H' x' = polyEval H x := by
    rw [polyEval_apply, polyEval_apply]; congr 1
    refine sum_bij (fun f _ ↦ f.map e.toEmbedding) (fun f hf ↦ (hmemH' f).mp hf)
      (fun _ _ _ _ h ↦ Finset.map_injective e.toEmbedding h) (fun g hg ↦ ?_)
      (fun f _ ↦ (prod_map f e.toEmbedding x).symm)
    have hmap : (g.map e.symm.toEmbedding).map e.toEmbedding = g := by ext v; simp
    exact ⟨g.map e.symm.toEmbedding, (hmemH' _).mpr (hmap.symm ▸ hg), hmap⟩
  obtain ⟨h1, h2, ⟨h3a, h3b⟩, h4⟩ := hstab hn hfree' hx' hanti
    (hpoly_eq.trans (heval.trans hrad_eq)) (hrad_eq ▸ hrad)
  let S' : Finset (Fin n) := coreFin n s; let S : Finset V := S'.map e.toEmbedding
  have hmemS : ∀ i : Fin n, e i ∈ S ↔ i ∈ S' := fun i ↦ by simp [S]
  have hsdiff_map : (univ \ S').map e.toEmbedding = univ \ S := by
    ext v; simp only [mem_map, mem_sdiff, mem_univ, true_and, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨i, hi, hv⟩ ↦ hv ▸ fun hS ↦ hi ((hmemS i).mp hS),
      fun hvS ↦ ⟨e.symm v, fun hi ↦ hvS ((e.apply_symm_apply v) ▸ (hmemS _).mpr hi),
        e.apply_symm_apply v⟩⟩
  have hbad_map : (badVerts H' S').map e.toEmbedding = badVerts H S := by
    ext v; simp only [mem_map, mem_badVerts_iff_exists, Equiv.coe_toEmbedding]; constructor
    · rintro ⟨i, ⟨hiS', F', hF'S', hnot'⟩, rfl⟩
      refine ⟨fun hS ↦ hiS' ((hmemS i).mp hS), F'.map e.toEmbedding, ?_, fun hmem ↦ ?_⟩
      · rw [powersetCard_map]; exact mem_map.mpr ⟨F', hF'S', rfl⟩
      · have hins : (insert i F').map e.toEmbedding = insert (e i) (F'.map e.toEmbedding) := by
          ext w; simp
        exact hnot' ((hmemH' _).mpr (hins ▸ hmem))
    · rintro ⟨hvS, F, hFS, hnot⟩
      rw [powersetCard_map] at hFS; rcases mem_map.mp hFS with ⟨F', hF'S', rfl⟩
      refine ⟨e.symm v, ⟨fun hiS' ↦ hvS ((e.apply_symm_apply v) ▸ (hmemS _).mpr hiS'),
        F', hF'S', fun hmem' ↦ hnot ?_⟩, e.apply_symm_apply v⟩
      have hins : (insert (e.symm v) F').map e.toEmbedding =
          insert v (F'.map e.toEmbedding) := by ext w; simp
      exact hins ▸ (hmemH' _).mp hmem'
  have hout_idx : ∀ {y : V}, y ∉ S → s ≤ (e.symm y).val := fun {y} hy ↦ by
    by_contra hlt; push Not at hlt
    exact hy ((e.apply_symm_apply y) ▸ mem_map.mpr ⟨e.symm y, mem_coreFin_iff.mpr hlt, rfl⟩)
  refine ⟨S, (card_map _).trans (card_coreFin (by omega)), ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro v hv y hy; rcases mem_map.mp hv with ⟨i, hi, rfl⟩
    simpa [x'] using
      hanti (Fin.le_iff_val_le_val.mpr ((mem_coreFin_iff.mp hi).le.trans (hout_idx hy)))
  · intro y hy
    have hle : x' (e.symm y) ≤ x' ⟨s, by omega⟩ := hanti (Fin.le_iff_val_le_val.mpr (hout_idx hy))
    exact ((by simp [x'] : x y = x' (e.symm y)).trans_le hle).trans_lt h1
  · intro v hv; rcases mem_map.mp hv with ⟨i, hi, rfl⟩; exact h2 i hi
  · rw [← hsdiff_map, sum_map]; exact h3a
  · rw [← hsdiff_map, sum_map]; exact h3b
  · rw [← hbad_map, card_map]; exact h4
end PerronStability
end Papers.arxiv_2609_25030
