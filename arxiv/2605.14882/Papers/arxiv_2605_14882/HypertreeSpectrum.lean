module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, "Perturbation of
   the largest matching root of hypergraphs", arXiv:2605.14882,
   https://arxiv.org/abs/2605.14882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14882.HypertreeDecomp
public import Papers.arxiv_2605_14882.SpectralEdgeMove

import Mathlib.Algebra.Polynomial.Roots

/-!
# Spectral Radius and Largest Matching Root of `k`-Uniform Hypertrees

Proves that for every finite `k`-uniform hypertree `T` (`2 ≤ k`), the largest matching root `λ(T)`
equals the adjacency spectral radius `ρ(T)` and is a simple root of `matchingPoly k T`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Main public results (`Papers.«arxiv-2605.14882»`):
`norm_le_hypergraphSpectralRadius_of_aeval_matchingPoly_eq_zero`,
`eval_deleteVert_matchingPoly_pos_at_spectralRadius`, `eval_matchingPoly_at_spectralRadius`, and
`IsKTree.{largestMatchingRoot_eq_spectralRadius, eval_matchingPoly_largestMatchingRoot,
eval_deleteVert_matchingPoly_pos, eval_deleteVert_matchingPoly_pos_of_spectralRadius_le,
eval_derivative_matchingPoly_pos, rootMultiplicity_largestMatchingRoot,
largestMatchingRoot_lt_of_isProperSubhypergraph}`.

Source: `arXiv:2605.14882v1`, Section 2.3, Theorem 2.4 (`\label{largestrootdeflemma}`, lines
996–999) specialized to `k`-trees (`T(T, ≺, u) ≃ T`) and Lemma 3.3 (`\label{subgraphlagroot}`,
lines 1147–1152) on `k`-trees. Source discrepancies: None.
-/

public section

open scoped Finset
open Hypergraph Polynomial

namespace Papers.arxiv_2605_14882

section ComplexAdjacencyHelpers

private lemma injective_of_range_eq_finset {W : Type*} {r : ℕ} {s : Finset W} (hs : #s = r)
    {m : Fin r → W} (hm : Set.range m = (s : Set W)) : Function.Injective m := by
  let f : Fin r → s := fun j ↦ ⟨m j, Finset.mem_coe.mp (hm ▸ Set.mem_range_self j)⟩
  have hsurj : Function.Surjective f := fun ⟨v, hv⟩ ↦ by
    obtain ⟨j, hj⟩ := hm.symm ▸ Finset.mem_coe.mpr hv; exact ⟨j, Subtype.ext hj⟩
  exact fun _ _ h ↦
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by simp [hs]⟩).1 (Subtype.ext h)

private lemma range_cons_eq_iff {W : Type*} [DecidableEq W] {r : ℕ} {i : W} {s : Finset W}
    (hs : #s = r + 1) (hi : i ∈ s) (m : Fin r → W) :
    Set.range (Fin.cons i m : Fin (r + 1) → W) = (s : Set W) ↔
      Set.range m = ((s.erase i : Finset W) : Set W) := by
  constructor
  · intro hrange
    have hinj := injective_of_range_eq_finset hs hrange
    ext v; simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
      Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨Finset.mem_coe.mp (hrange ▸ ⟨j.succ, by simp⟩),
        fun h ↦ Fin.succ_ne_zero j (hinj (by simpa using h))⟩
    · rintro ⟨hvs, hvne⟩
      obtain ⟨t, ht⟩ := hrange.symm ▸ Finset.mem_coe.mpr hvs
      exact Fin.cases (fun h0 ↦ (hvne h0.symm).elim) (fun j hj ↦ ⟨j, hj⟩) t ht
  · intro hrange
    ext v; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
    change (i = v ∨ v ∈ Set.range m) ↔ v ∈ (s : Set W)
    rw [hrange, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hvi : v = i
    · subst hvi; simp [hi]
    · simp [hvi, Ne.symm hvi]

private lemma card_tuples_range_eq {W : Type*} [Fintype W] {r : ℕ} (t : Finset W) (ht : #t = r) :
    #(by classical exact Finset.univ.filter (fun m : Fin r → W ↦ Set.range m = (t : Set W))) =
      r.factorial := by
  classical
  have heq : (Finset.univ.filter (fun m : Fin r → W ↦ Set.range m = (t : Set W))).card =
      Fintype.card (Fin r ≃ t) :=
    Finset.card_bij
      (fun m hm ↦ Equiv.ofBijective
        (fun j ↦ ⟨m j, Finset.mem_coe.mp ((Finset.mem_filter.mp hm).2 ▸ Set.mem_range_self j)⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h ↦
          injective_of_range_eq_finset ht (Finset.mem_filter.mp hm).2 (congrArg Subtype.val h),
          by simp [ht]⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ funext fun j ↦ congrArg Subtype.val (Equiv.congr_fun h j))
      (fun e _ ↦ ⟨fun j ↦ (e j : W), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        ext v; simp only [Set.mem_range, Finset.mem_coe]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩⟩, by ext j; rfl⟩)
  rw [heq, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [ht])), Fintype.card_fin]

private lemma prod_comp_of_range_eq_finset {W R : Type*} [CommMonoid R] {r : ℕ} {t : Finset W}
    (ht : #t = r) {m : Fin r → W} (hm : Set.range m = (t : Set W)) (x : W → R) :
    ∏ j : Fin r, x (m j) = ∏ v ∈ t, x v :=
  Finset.prod_bij (fun j _ ↦ m j) (fun j _ ↦ Finset.mem_coe.mp (hm ▸ Set.mem_range_self j))
    (fun _ _ _ _ h ↦ injective_of_range_eq_finset ht hm h)
    (fun v hv ↦ by
      obtain ⟨j, hj⟩ := hm.symm ▸ Finset.mem_coe.mpr hv; exact ⟨j, Finset.mem_univ _, hj⟩)
    (fun _ _ ↦ rfl)

private lemma contract_toComplex_adjHypermatrix_apply {V : Type*} {k : ℕ} (hk : 1 ≤ k)
    {H : Hypergraph V} [Fintype V(H)] (hfin : V(H).Finite) (hU : H.IsUniform k) (y : V → ℂ)
    {v : V} (hv : v ∈ V(H)) :
    Hypermatrix.contract (Hypermatrix.toComplex (adjHypermatrix k H)) (fun w : V(H) ↦ y w.1)
        ⟨v, hv⟩ =
      ∑ f ∈ (H.finite_incEdges hfin v).toFinset, ∏ b ∈ edgeChildrenFinset hfin v f, y b := by
  classical
  let H₀ : Hypergraph V(H) := onVertexSubtype H
  have hU₀ : H₀.IsUniform k := isUniform_onVertexSubtype_iff.mpr hU
  let v₀ : V(H) := ⟨v, hv⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hfact_ne : ((r.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  let c : ℂ := 1 / (r.factorial : ℂ)
  have hsum_sub : Hypermatrix.contract (Hypermatrix.toComplex (adjHypermatrix (r + 1) H))
      (fun w : V(H) ↦ y w.1) v₀ = ∑ s ∈ H₀.incEdgeFinset v₀, ∏ w ∈ s.erase v₀, y w.1 := by
    rw [Hypermatrix.contract_apply_succ]
    have hterm : ∀ m : Fin r → V(H),
        Hypermatrix.toComplex (adjHypermatrix (r + 1) H) (Fin.cons v₀ m) *
          ∏ j : Fin r, y (m j).1 =
        ∑ s ∈ H₀.incEdgeFinset v₀,
          if Set.range (Fin.cons v₀ m : Fin (r + 1) → V(H)) = (s : Set V(H)) then
            c * ∏ j : Fin r, y (m j).1 else 0 := fun m ↦ by
      rw [Hypermatrix.toComplex_apply, adjHypermatrix_def, Hypergraph.adjTensor_apply,
        Nat.add_sub_cancel]
      by_cases hE : Set.range (Fin.cons v₀ m : Fin (r + 1) → V(H)) ∈ E(H₀)
      · let s₀ := (Set.toFinite (Set.range (Fin.cons v₀ m : Fin (r + 1) → V(H)))).toFinset
        have hs₀_coe : (s₀ : Set V(H)) = Set.range (Fin.cons v₀ m : Fin (r + 1) → V(H)) :=
          Set.Finite.coe_toFinset _
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hE).elim), Finset.sum_eq_single s₀]
        · simp [hs₀_coe, c]
        · exact fun s _ hne ↦ ite_eq_right_iff.mpr fun heq ↦
            (hne (Finset.coe_injective (heq.symm.trans hs₀_coe.symm))).elim
        · exact fun hnot ↦ (hnot (Hypergraph.mem_incEdgeFinset.mpr
            ⟨hs₀_coe.symm ▸ hE, Finset.mem_coe.mp (hs₀_coe ▸ ⟨0, by simp⟩)⟩)).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hE h).elim), Complex.ofReal_zero, zero_mul]
        exact (Finset.sum_eq_zero fun s hs ↦ by rw [ite_eq_right_iff]; exact fun heq ↦
          (hE (heq.symm ▸ (Hypergraph.mem_incEdgeFinset.mp hs).1)).elim).symm
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hvs := (Hypergraph.mem_incEdgeFinset.mp hs).2
    have hcard_s : #s = r + 1 := hU₀.card_eq_of_mem_edgeFinset
      (Hypergraph.mem_edgeFinset.mpr (Hypergraph.mem_incEdgeFinset.mp hs).1)
    have hcard_erase : #(s.erase v₀) = r := by
      rw [Finset.card_erase_of_mem hvs, hcard_s, Nat.add_sub_cancel]
    simp_rw [range_cons_eq_iff hcard_s hvs]
    rw [← Finset.sum_filter, Finset.sum_congr rfl fun m hm ↦ by
        rw [prod_comp_of_range_eq_finset hcard_erase (Finset.mem_filter.mp hm).2
          (fun w : V(H) ↦ y w.1)],
      Finset.sum_const, card_tuples_range_eq (s.erase v₀) hcard_erase, nsmul_eq_mul, ← mul_assoc]
    simp only [c, mul_one_div_cancel hfact_ne, one_mul]
  rw [hsum_sub]
  refine Finset.sum_bij (fun s _ ↦ Subtype.val '' (s : Set V(H)))
    (fun s hs ↦ (Set.Finite.mem_toFinset _).mpr <| Hypergraph.mem_incEdges_iff.mpr
      ⟨mem_onVertexSubtype_edgeSet_iff.mp (Hypergraph.mem_incEdgeFinset.mp hs).1,
        ⟨v₀, (Hypergraph.mem_incEdgeFinset.mp hs).2, rfl⟩⟩)
    (fun _ _ _ _ h ↦ Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective h))
    (fun f hf ↦ ?_) (fun s hs ↦ ?_)
  · rcases Hypergraph.mem_incEdges_iff.mp ((Set.Finite.mem_toFinset _).mp hf) with ⟨hfE, hvf⟩
    let s : Finset V(H) := Finset.univ.filter (fun w : V(H) ↦ w.1 ∈ f)
    have hscoe : Subtype.val '' (s : Set V(H)) = f := by
      ext z; simp only [s, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨w, hw, hzw⟩ ↦ hzw ▸ hw,
        fun hz ↦ ⟨⟨z, H.subset_vertexSet_of_mem_edgeSet hfE hz⟩, hz, rfl⟩⟩
    exact ⟨s, Hypergraph.mem_incEdgeFinset.mpr
      ⟨by rw [mem_onVertexSubtype_edgeSet_iff, hscoe]; exact hfE, by simp [s, v₀, hvf]⟩, hscoe⟩
  · have hfE := mem_onVertexSubtype_edgeSet_iff.mp (Hypergraph.mem_incEdgeFinset.mp hs).1
    refine Finset.prod_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
    · rcases Finset.mem_erase.mp hw with ⟨hwv, hws⟩
      rw [mem_edgeChildrenFinset_iff_of_mem_edgeSet hfE]
      exact ⟨⟨w, hws, rfl⟩, fun h ↦ hwv (Subtype.ext (Set.mem_singleton_iff.mp h))⟩
    · rw [mem_edgeChildrenFinset_iff_of_mem_edgeSet hfE] at hb
      rcases hb with ⟨⟨w, hws, rfl⟩, hne⟩
      exact ⟨w, Finset.mem_erase.mpr
        ⟨fun h ↦ hne (Set.mem_singleton_iff.mpr (congrArg Subtype.val h)), hws⟩, rfl⟩

private lemma exists_pow_eq_complex {k : ℕ} (hk : 1 ≤ k) (c : ℂ) : ∃ ζ : ℂ, ζ ^ k = c := by
  have hdeg : 0 < (Polynomial.X ^ k - Polynomial.C c).degree := by
    rw [Polynomial.degree_X_pow_sub_C (by omega) c]; exact_mod_cast hk
  obtain ⟨ζ, hζ⟩ := Complex.exists_root hdeg
  exact ⟨ζ, sub_eq_zero.mp (by simpa using hζ)⟩

end ComplexAdjacencyHelpers

section ComplexRootUpperBound

variable {V : Type*}

private lemma edgeChildrenFinset_eq_of_isSubhypergraph {S T : Hypergraph V}
    (hSfin : V(S).Finite) (hTfin : V(T).Finite) (hsub : S.IsSubhypergraph T)
    {f : Set V} (hf : f ∈ E(S)) (v : V) :
    edgeChildrenFinset hSfin v f = edgeChildrenFinset hTfin v f := by
  ext b; rw [mem_edgeChildrenFinset_iff_of_mem_edgeSet hf,
    mem_edgeChildrenFinset_iff_of_mem_edgeSet (hsub.2 hf)]

private lemma aeval_deleteVert_ne_zero_of_sub {k : ℕ} (hk : 2 ≤ k) {S : Hypergraph V}
    (hS : IsKTree k S) {z : ℂ}
    (hchild : ∀ H : Hypergraph V, IsKTree k H → H.IsSubhypergraph S → H.size < S.size →
      Polynomial.aeval z (matchingPoly k H) ≠ 0)
    {w : V} (hw : w ∈ V(S)) :
    Polynomial.aeval z (matchingPoly k (deleteVert S w)) ≠ 0 := by
  rw [hS.matchingPoly_deleteVert_eq_prod_childTree hk hw, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun f hf ↦ by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun a ha ↦ ?_
    have hf_inc : f ∈ S.incEdges w := (Set.Finite.mem_toFinset _).mp hf
    have ha_diff : a ∈ f \ {w} := (mem_edgeChildrenFinset_iff_of_mem_edgeSet hf_inc.1).mp ha
    exact hchild (childTree S w f a) (hS.isKTree_childTree hk hf_inc ha_diff)
      (hS.isSubhypergraph_childTree w f a) (hS.childTree_size_lt hk hf_inc ha_diff)

private noncomputable def rootRatio (k : ℕ) (S : Hypergraph V) (w : V) (z : ℂ) : ℂ :=
  Polynomial.aeval z (matchingPoly k S) / Polynomial.aeval z (matchingPoly k (deleteVert S w))

private lemma rootRatio_recurrence {k : ℕ} (hk : 2 ≤ k) {S : Hypergraph V} (hS : IsKTree k S)
    {z : ℂ}
    (hchild : ∀ H : Hypergraph V, IsKTree k H → H.IsSubhypergraph S → H.size < S.size →
      Polynomial.aeval z (matchingPoly k H) ≠ 0)
    {w : V} (hw : w ∈ V(S)) :
    rootRatio k S w z = z -
      ∑ f ∈ (S.finite_incEdges hS.isKGraph.finite_vertexSet w).toFinset,
        ∏ a ∈ edgeChildrenFinset hS.isKGraph.finite_vertexSet w f,
          (rootRatio k (childTree S w f a) a z)⁻¹ := by
  classical
  let hS_fin := hS.isKGraph.finite_vertexSet
  let incS := (S.finite_incEdges hS_fin w).toFinset
  let chS := edgeChildrenFinset hS_fin w
  have hdel_ne := aeval_deleteVert_ne_zero_of_sub hk hS hchild hw
  have haeval : Polynomial.aeval z (matchingPoly k S) =
      z * Polynomial.aeval z (matchingPoly k (deleteVert S w)) -
        ∑ f ∈ incS, Polynomial.aeval z (matchingPoly k (deleteEdgeVerts S f)) := by
    rw [matchingPoly_eq_X_mul_deleteVert_sub_sum_incEdges (by omega) hS.isKGraph hw,
      map_sub, map_mul, aeval_X, map_sum]
  rw [rootRatio, haeval, sub_div, mul_div_cancel_right₀ _ hdel_ne, Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hf_inc : f ∈ S.incEdges w := (Set.Finite.mem_toFinset _).mp hf
  let A : ℂ := ∏ f' ∈ incS.erase f,
    ∏ a' ∈ chS f', Polynomial.aeval z (matchingPoly k (childTree S w f' a'))
  have h_delV : Polynomial.aeval z (matchingPoly k (deleteVert S w)) =
      A * ∏ a ∈ chS f, Polynomial.aeval z (matchingPoly k (childTree S w f a)) := by
    rw [hS.matchingPoly_deleteVert_eq_prod_childTree hk hw, map_prod,
      ← Finset.prod_erase_mul _ _ hf]
    dsimp only [A, incS, chS]; congr 1 <;> simp only [map_prod]
  have h_delEV : Polynomial.aeval z (matchingPoly k (deleteEdgeVerts S f)) =
      A * ∏ a ∈ chS f, Polynomial.aeval z (matchingPoly k (deleteVert (childTree S w f a) a)) := by
    rw [hS.matchingPoly_deleteEdgeVerts_eq_prod_childTree hk hw hf_inc, map_mul, map_prod,
      map_prod]
    congr 1; refine Finset.prod_congr rfl fun _ _ ↦ map_prod _ _ _
  have hA_ne : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f' hf' ↦
    Finset.prod_ne_zero_iff.mpr fun a' ha' ↦ by
      have hf'_inc := (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hf')
      have ha'_diff := (mem_edgeChildrenFinset_iff_of_mem_edgeSet hf'_inc.1).mp ha'
      exact hchild (childTree S w f' a') (hS.isKTree_childTree hk hf'_inc ha'_diff)
        (hS.isSubhypergraph_childTree w f' a') (hS.childTree_size_lt hk hf'_inc ha'_diff)
  rw [h_delEV, h_delV, mul_div_mul_left _ _ hA_ne, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [rootRatio, inv_div]

private lemma exists_edge_child_values {k : ℕ} (hk : 2 ≤ k) [DecidableEq V] {ch : Finset V}
    (hcard : ch.card = k - 1) {yw : ℂ} (hyw : yw ≠ 0) {r : V → ℂ} (hr : ∀ a ∈ ch, r a ≠ 0) :
    ∃ c : V → ℂ, (∀ a ∈ ch, c a ≠ 0) ∧
      (∏ a ∈ ch, c a = yw ^ (k - 1) * ∏ a ∈ ch, (r a)⁻¹) ∧
      (∀ a ∈ ch, yw * ∏ b ∈ ch.erase a, c b = r a * c a ^ (k - 1)) := by
  have hne_ch : ch.Nonempty := Finset.card_pos.mp (by omega)
  let a₀ := hne_ch.choose; have ha₀ : a₀ ∈ ch := hne_ch.choose_spec
  let P : ℂ := yw ^ k * ∏ b ∈ ch, (r b)⁻¹
  have hP_ne : P ≠ 0 := mul_ne_zero (pow_ne_zero k hyw)
    (Finset.prod_ne_zero_iff.mpr fun b hb ↦ inv_ne_zero (hr b hb))
  have hk1 : 1 ≤ k := by omega
  let cRest : V → ℂ := fun b ↦ (exists_pow_eq_complex hk1 (P / r b)).choose
  have hcRest_pow : ∀ b : V, cRest b ^ k = P / r b :=
    fun b ↦ (exists_pow_eq_complex hk1 (P / r b)).choose_spec
  have hcRest_ne : ∀ b ∈ ch, cRest b ≠ 0 := fun b hb h0 ↦ by
    have hpow := hcRest_pow b; rw [h0, zero_pow (by omega)] at hpow
    exact (div_ne_zero hP_ne (hr b hb)) hpow.symm
  let prodRest : ℂ := ∏ b ∈ ch.erase a₀, cRest b
  have hprodRest_ne : prodRest ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b hb ↦ hcRest_ne b (Finset.mem_of_mem_erase hb)
  let c₀ : ℂ := (P / yw) / prodRest
  have hc₀_ne : c₀ ≠ 0 := div_ne_zero (div_ne_zero hP_ne hyw) hprodRest_ne
  let c : V → ℂ := fun a ↦ if a = a₀ then c₀ else cRest a
  have hc_ne : ∀ a ∈ ch, c a ≠ 0 := fun a ha ↦ by
    dsimp only [c]; split_ifs; exacts [hc₀_ne, hcRest_ne a ha]
  have hc_erase : ∀ b ∈ ch.erase a₀, c b = cRest b := fun b hb ↦ by
    dsimp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hb h).elim]
  have hprod_eq : ∏ a ∈ ch, c a = P / yw := by
    rw [← Finset.mul_prod_erase ch c ha₀, Finset.prod_congr rfl hc_erase]
    simp only [c, ↓reduceIte]; exact div_mul_cancel₀ (P / yw) hprodRest_ne
  have hexp : k - 1 + 1 = k := by omega
  have hpow_c₀ : c₀ ^ k = P / r a₀ := by
    have hcard_er : (ch.erase a₀).card = k - 2 := by
      rw [Finset.card_erase_of_mem ha₀, hcard]; omega
    have hra₀ : r a₀ ≠ 0 := hr a₀ ha₀; have hywk : yw ^ k ≠ 0 := pow_ne_zero k hyw
    have hprod_inv : ∏ b ∈ ch.erase a₀, (r b)⁻¹ = P * r a₀ / yw ^ k := by
      have : P = yw ^ k * (r a₀)⁻¹ * ∏ b ∈ ch.erase a₀, (r b)⁻¹ := by
        dsimp only [P]; rw [← Finset.mul_prod_erase ch (fun b ↦ (r b)⁻¹) ha₀]; ring
      rw [this]; field_simp
    have hprodRest_pow : prodRest ^ k = P ^ (k - 1) * r a₀ / yw ^ k := by
      have hexp2 : k - 2 + 1 = k - 1 := by omega
      calc prodRest ^ k = ∏ b ∈ ch.erase a₀, cRest b ^ k := (Finset.prod_pow _ _ _).symm
        _ = ∏ b ∈ ch.erase a₀, (P * (r b)⁻¹) :=
            Finset.prod_congr rfl fun b _ ↦ by rw [hcRest_pow b, div_eq_mul_inv]
        _ = P ^ (k - 2) * (P * r a₀ / yw ^ k) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_er, hprod_inv]
        _ = P ^ (k - 1) * r a₀ / yw ^ k := by rw [← hexp2, pow_succ]; ring
    apply mul_right_cancel₀ (pow_ne_zero k hprodRest_ne)
    calc c₀ ^ k * prodRest ^ k = P ^ k / yw ^ k := by
          rw [← mul_pow, div_mul_cancel₀ (P / yw) hprodRest_ne, div_pow]
      _ = (P / r a₀) * prodRest ^ k := by
          rw [show P ^ k = P ^ (k - 1) * P by conv_lhs => rw [← hexp, pow_succ], hprodRest_pow]
          field_simp
  have hc_pow : ∀ a ∈ ch, c a ^ k = P / r a := fun a _ ↦ by
    by_cases ha0 : a = a₀ <;> simp [c, ha0, hpow_c₀, hcRest_pow]
  refine ⟨c, hc_ne, ?_, fun a ha ↦ ?_⟩
  · rw [hprod_eq]; dsimp only [P]; conv_lhs => rw [← hexp, pow_succ']; field_simp
  · have hpow_ca : c a ^ k = c a * c a ^ (k - 1) := by conv_lhs => rw [← hexp, pow_succ']
    apply mul_left_cancel₀ (hc_ne a ha)
    calc c a * (yw * ∏ b ∈ ch.erase a, c b) = yw * ∏ b ∈ ch, c b := by
          rw [← mul_assoc, mul_comm (c a) yw, mul_assoc, Finset.mul_prod_erase ch c ha]
      _ = P := by rw [hprod_eq, mul_div_cancel₀ P hyw]
      _ = r a * c a ^ k := by rw [hc_pow a ha, mul_div_cancel₀ P (hr a ha)]
      _ = c a * (r a * c a ^ (k - 1)) := by rw [hpow_ca]; ring

private lemma exists_subtree_eigenvector {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V} {z : ℂ}
    (hchild_T : ∀ H : Hypergraph V, IsKTree k H → H.IsSubhypergraph T → H.size < T.size →
      Polynomial.aeval z (matchingPoly k H) ≠ 0) :
    ∀ n : ℕ, n ≤ T.size → ∀ S : Hypergraph V, (hS : IsKTree k S) → S.IsSubhypergraph T →
      S.size = n → ∀ w ∈ V(S), ∀ yw : ℂ, yw ≠ 0 →
        ∃ y : V → ℂ, y w = yw ∧ (∀ v ∈ V(S), y v ≠ 0) ∧
          (∑ f ∈ (S.finite_incEdges hS.isKGraph.finite_vertexSet w).toFinset,
            ∏ b ∈ edgeChildrenFinset hS.isKGraph.finite_vertexSet w f, y b =
              (z - rootRatio k S w z) * yw ^ (k - 1)) ∧
          (∀ v ∈ V(S), v ≠ w →
            ∑ f ∈ (S.finite_incEdges hS.isKGraph.finite_vertexSet v).toFinset,
              ∏ b ∈ edgeChildrenFinset hS.isKGraph.finite_vertexSet v f, y b =
                z * y v ^ (k - 1)) := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn S hS hsub hsz w hw yw hyw
    have hchild_S : ∀ H : Hypergraph V, IsKTree k H → H.IsSubhypergraph S → H.size < S.size →
        Polynomial.aeval z (matchingPoly k H) ≠ 0 :=
      fun H hH hHS _ ↦ hchild_T H hH (hHS.trans hsub) (by omega)
    let hS_fin := hS.isKGraph.finite_vertexSet
    let incS := (S.finite_incEdges hS_fin w).toFinset
    let chS : Set V → Finset V := edgeChildrenFinset hS_fin w
    have hc_edge : ∀ f ∈ incS, ∃ c : V → ℂ, (∀ a ∈ chS f, c a ≠ 0) ∧
        (∏ a ∈ chS f, c a = yw ^ (k - 1) *
          ∏ a ∈ chS f, (rootRatio k (childTree S w f a) a z)⁻¹) ∧
        (∀ a ∈ chS f, yw * ∏ b ∈ (chS f).erase a, c b =
          rootRatio k (childTree S w f a) a z * c a ^ (k - 1)) := fun f hf ↦ by
      have hf_inc := (Set.Finite.mem_toFinset _).mp hf
      refine exists_edge_child_values hk (card_edgeChildrenFinset (by omega) hS.isKGraph hf_inc)
        hyw fun a ha ↦ ?_
      have ha_diff := (mem_edgeChildrenFinset_iff_of_mem_edgeSet hf_inc.1).mp ha
      let Sfa := childTree S w f a
      have hSfa := hS.isKTree_childTree hk hf_inc ha_diff
      have hSfa_sub := (hS.isSubhypergraph_childTree w f a).trans hsub
      have hSfa_sz := lt_of_lt_of_le (hS.childTree_size_lt hk hf_inc ha_diff) (hsz ▸ hn)
      exact div_ne_zero (hchild_T Sfa hSfa hSfa_sub hSfa_sz) (aeval_deleteVert_ne_zero_of_sub hk
        hSfa (fun H hH hHS hHsz ↦ hchild_T H hH (hHS.trans hSfa_sub) (hHsz.trans hSfa_sz))
        (hS.mem_childTree_vertexSet_self hf_inc ha_diff))
    let cEdge : Set V → V → ℂ := fun f ↦ if hf : f ∈ incS then (hc_edge f hf).choose else 0
    have hcEdge_spec : ∀ f (hf : f ∈ incS), (∀ a ∈ chS f, cEdge f a ≠ 0) ∧
        (∏ a ∈ chS f, cEdge f a = yw ^ (k - 1) *
          ∏ a ∈ chS f, (rootRatio k (childTree S w f a) a z)⁻¹) ∧
        (∀ a ∈ chS f, yw * ∏ b ∈ (chS f).erase a, cEdge f b =
          rootRatio k (childTree S w f a) a z * cEdge f a ^ (k - 1)) :=
      fun f hf ↦ by simpa only [cEdge, hf, ↓reduceDIte] using (hc_edge f hf).choose_spec
    let ih_branch := fun (f : Set V) (hf : f ∈ incS) (a : V) (ha : a ∈ chS f) ↦
      have hf_inc := (Set.Finite.mem_toFinset _).mp hf
      have ha_diff := (mem_edgeChildrenFinset_iff_of_mem_edgeSet hf_inc.1).mp ha
      let Sfa := childTree S w f a
      have hSfa_sz : Sfa.size < S.size := hS.childTree_size_lt hk hf_inc ha_diff
      ih Sfa.size (hsz ▸ hSfa_sz) (by omega) Sfa (hS.isKTree_childTree hk hf_inc ha_diff)
        ((hS.isSubhypergraph_childTree w f a).trans hsub) rfl a
        (hS.mem_childTree_vertexSet_self hf_inc ha_diff) (cEdge f a) ((hcEdge_spec f hf).1 a ha)
    let yBranch : (Σ _ : Set V, V) → V → ℂ := fun p ↦
      if h : p.1 ∈ incS ∧ p.2 ∈ chS p.1 then (ih_branch p.1 h.1 p.2 h.2).choose else 0
    let branchPred : V → Prop := fun v ↦
      ∃ p : Σ _ : Set V, V, (p.1 ∈ incS ∧ p.2 ∈ chS p.1) ∧ v ∈ V(childTree S w p.1 p.2)
    let y : V → ℂ := fun v ↦
      if v = w then yw else if h : branchPred v then yBranch h.choose v else 0
    have hy_w : y w = yw := by simp [y]
    have hy_branch : ∀ {f : Set V} (hf : f ∈ incS) {a : V} (ha : a ∈ chS f) {v : V},
        v ∈ V(childTree S w f a) → y v = yBranch ⟨f, a⟩ v := by
      intro f hf a ha v hv
      have hvw : v ≠ w :=
        fun h ↦ hS.notMem_childTree_vertexSet_root w _ _ (by rw [h] at hv; exact hv)
      have hbr : branchPred v := ⟨⟨f, a⟩, ⟨hf, ha⟩, hv⟩
      have hch_eq : hbr.choose = ⟨f, a⟩ := by
        obtain ⟨⟨hf', ha'⟩, hv'⟩ := hbr.choose_spec; by_contra hne
        have hf_inc := (Set.Finite.mem_toFinset _).mp hf
        have hf'_inc := (Set.Finite.mem_toFinset _).mp hf'
        exact Set.disjoint_left.mp (hS.disjoint_childTree_vertexSet hf'_inc hf_inc
          ((mem_edgeChildrenFinset_iff_of_mem_edgeSet hf'_inc.1).mp ha')
          ((mem_edgeChildrenFinset_iff_of_mem_edgeSet hf_inc.1).mp ha)
          fun heq ↦ hne (Sigma.ext (Prod.mk.inj heq).1 (heq_of_eq (Prod.mk.inj heq).2))) hv' hv
      simp only [y, hvw, hbr, ↓reduceIte, ↓reduceDIte, hch_eq]
    have hy_a : ∀ {f : Set V} (hf : f ∈ incS) {a : V} (ha : a ∈ chS f),
        y a = cEdge f a := fun {f} hf {a} ha ↦ by
      have hf_inc := (Set.Finite.mem_toFinset _).mp hf
      have ha_diff := (mem_edgeChildrenFinset_iff_of_mem_edgeSet hf_inc.1).mp ha
      rw [hy_branch hf ha (hS.mem_childTree_vertexSet_self hf_inc ha_diff)]
      simpa only [yBranch, hf, ha, and_self, ↓reduceDIte] using (ih_branch f hf a ha).choose_spec.1
    have hmem_del : ∀ {v : V}, v ∈ V(S) → v ≠ w →
        ∃ f ∈ incS, ∃ a ∈ chS f, v ∈ V(childTree S w f a) := fun {v} hv hvw ↦ by
      have hv_del : v ∈ V(deleteVert S w) := by rw [deleteVert_vertexSet]; exact ⟨hv, hvw⟩
      rw [← hS.iUnion_childTree_vertexSet hw] at hv_del
      simp only [Set.mem_iUnion, exists_prop] at hv_del
      obtain ⟨f, hf_inc, a, ha_diff, hv_sub⟩ := hv_del
      exact ⟨f, (Set.Finite.mem_toFinset _).mpr hf_inc,
        a, (mem_edgeChildrenFinset_iff_of_mem_edgeSet hf_inc.1).mpr ha_diff, hv_sub⟩
    refine ⟨y, hy_w, ?_, ?_, ?_⟩
    · intro v hv
      by_cases hvw : v = w
      · rw [hvw, hy_w]; exact hyw
      · obtain ⟨f, hf, a, ha, hv_sub⟩ := hmem_del hv hvw
        rw [hy_branch hf ha hv_sub]
        simpa only [yBranch, hf, ha, and_self, ↓reduceDIte] using
          (ih_branch f hf a ha).choose_spec.2.1 v hv_sub
    · rw [rootRatio_recurrence hk hS hchild_S hw, sub_sub_cancel, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      rw [Finset.prod_congr rfl fun a ha ↦ hy_a hf ha, (hcEdge_spec f hf).2.1, mul_comm]
    · intro v hv hvw
      obtain ⟨f, hf, a, ha, hv_sub⟩ := hmem_del hv hvw
      have hf_inc := (Set.Finite.mem_toFinset _).mp hf
      have ha_diff := (mem_edgeChildrenFinset_iff_of_mem_edgeSet hf_inc.1).mp ha
      let Sfa := childTree S w f a
      have hSfa := hS.isKTree_childTree hk hf_inc ha_diff
      have hSfa_fin := hSfa.isKGraph.finite_vertexSet
      have hcongr_sum : ∀ u : V, ∑ g ∈ (Sfa.finite_incEdges hSfa_fin u).toFinset,
          ∏ b ∈ edgeChildrenFinset hS_fin u g, y b =
          ∑ g ∈ (Sfa.finite_incEdges hSfa_fin u).toFinset,
            ∏ b ∈ edgeChildrenFinset hSfa_fin u g, yBranch ⟨f, a⟩ b := fun u ↦
        Finset.sum_congr rfl fun g hg ↦ by
          have hgE := ((Set.Finite.mem_toFinset _).mp hg).1
          rw [← edgeChildrenFinset_eq_of_isSubhypergraph hSfa_fin hS_fin
            (hS.isSubhypergraph_childTree w f a) hgE u]
          exact Finset.prod_congr rfl fun b hb ↦ hy_branch hf ha
            (Sfa.mem_vertexSet_of_mem_edgeSet hgE
              ((mem_edgeChildrenFinset_iff_of_mem_edgeSet hgE).mp hb).1)
      by_cases hva : v = a
      · have hinc_a := hS.incEdges_eq_insert_childTree hf_inc ha_diff
        have hfin_eq : (S.finite_incEdges hS_fin a).toFinset =
            insert f (Sfa.finite_incEdges hSfa_fin a).toFinset := by
          ext g; simp only [Finset.mem_insert, Set.Finite.mem_toFinset]
          rw [hinc_a.1, Set.mem_insert_iff]
        have hsum_child : ∑ g ∈ (Sfa.finite_incEdges hSfa_fin a).toFinset,
            ∏ b ∈ edgeChildrenFinset hS_fin a g, y b =
            (z - rootRatio k Sfa a z) * cEdge f a ^ (k - 1) := by
          rw [hcongr_sum a]; simpa [yBranch, hf, ha] using (ih_branch f hf a ha).choose_spec.2.2.1
        have hch_a_eq : edgeChildrenFinset hS_fin a f = insert w ((chS f).erase a) := by
          ext b; simp only [chS, Finset.mem_insert, Finset.mem_erase,
            mem_edgeChildrenFinset_iff_of_mem_edgeSet hf_inc.1, Set.mem_sdiff,
            Set.mem_singleton_iff]
          exact ⟨fun ⟨hbf, hba⟩ ↦ by by_cases hbw : b = w <;> simp [hbw, hba, hbf],
            fun h ↦ h.elim (fun hbw ↦ hbw ▸ ⟨hf_inc.2, fun heq ↦ ha_diff.2 heq.symm⟩)
              fun ⟨hba, hbf, _⟩ ↦ ⟨hbf, hba⟩⟩
        have hprod_edge : ∏ b ∈ edgeChildrenFinset hS_fin a f, y b =
            rootRatio k Sfa a z * cEdge f a ^ (k - 1) := by
          rw [hch_a_eq, Finset.prod_insert (fun hm ↦ ((mem_edgeChildrenFinset_iff_of_mem_edgeSet
              hf_inc.1).mp (Finset.mem_of_mem_erase hm)).2 rfl), hy_w,
            Finset.prod_congr rfl fun b hb ↦ hy_a hf (Finset.mem_of_mem_erase hb)]
          exact (hcEdge_spec f hf).2.2 a ha
        rw [hva, hfin_eq, Finset.sum_insert
          (by simpa only [Set.Finite.mem_toFinset] using hinc_a.2),
          hprod_edge, hsum_child, hy_a hf ha]; ring
      · have hfin_eq : (S.finite_incEdges hS_fin v).toFinset =
            (Sfa.finite_incEdges hSfa_fin v).toFinset := by
          ext g; simp only [Set.Finite.mem_toFinset]
          rw [hS.incEdges_childTree_of_ne hf_inc ha_diff hv_sub hva]
        rw [hfin_eq, hcongr_sum v, hy_branch hf ha hv_sub]
        simpa [yBranch, hf, ha] using (ih_branch f hf a ha).choose_spec.2.2.2 v hv_sub hva

/-- Every complex root `z` of `matchingPoly k T` for a `k`-tree `T` (`2 ≤ k`) satisfies
`‖z‖ ≤ hypergraphSpectralRadius k T`. -/
theorem norm_le_hypergraphSpectralRadius_of_aeval_matchingPoly_eq_zero {k : ℕ} (hk : 2 ≤ k)
    {T : Hypergraph V} (hT : IsKTree k T) {z : ℂ}
    (hz : Polynomial.aeval z (matchingPoly k T) = 0) :
    ‖z‖ ≤ hypergraphSpectralRadius k T := by
  suffices ∀ n : ℕ, ∀ T : Hypergraph V, IsKTree k T → T.size = n → ∀ z : ℂ,
      Polynomial.aeval z (matchingPoly k T) = 0 → ‖z‖ ≤ hypergraphSpectralRadius k T from
    this T.size T hT rfl z hz
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hT hsz z hz
    by_cases hsz0 : T.size = 0
    · rw [matchingPoly_edgeless k ((Set.ncard_eq_zero hT.isKGraph.finite_edgeSet).mp hsz0),
        show T.order = 1 by simpa [hsz0] using hT.order_eq_mul_size_add_one (by omega), pow_one,
        aeval_X] at hz
      rw [hz, norm_zero]; exact hypergraphSpectralRadius_nonneg k T
    · have hE_ne : E(T).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun hE0 ↦ hsz0 (by simp [Hypergraph.size_def, hE0])
      by_contra hlt; push Not at hlt
      have hchild_T : ∀ H : Hypergraph V, IsKTree k H → H.IsSubhypergraph T → H.size < T.size →
          Polynomial.aeval z (matchingPoly k H) ≠ 0 := fun H hH hHT hHsz hHz ↦ by
        have hρ_lt := hypergraphSpectralRadius_lt_of_isSubhypergraph_ne hk
          hT.isKGraph.finite_vertexSet hT.isKGraph.isUniform hT.isConnected hE_ne hHT
          fun heq ↦ by rw [heq] at hHsz; exact Nat.lt_irrefl _ hHsz
        linarith [ih H.size (hsz ▸ hHsz) H hH rfl z hHz]
      obtain ⟨u, hu⟩ := hT.isConnected.1
      obtain ⟨y, hyu, _, hy_u, hy_ne⟩ := exists_subtree_eigenvector hk hchild_T T.size le_rfl T hT
        (IsSubhypergraph.refl T) rfl u hu 1 one_ne_zero
      rw [show rootRatio k T u z = 0 by simp [rootRatio, hz], sub_zero, one_pow, mul_one] at hy_u
      let _ : Fintype V(T) := hT.isKGraph.finite_vertexSet.fintype
      let y₀ : V(T) → ℂ := fun w ↦ y w.1
      have heig : Hypermatrix.IsEigenvector (R := ℂ) (Hypermatrix.toComplex (adjHypermatrix k T))
          z y₀ := by
        refine ⟨fun h0 ↦ one_ne_zero (α := ℂ) (by simpa [y₀, hyu] using congrFun h0 ⟨u, hu⟩),
          funext fun v ↦ ?_⟩
        rw [contract_toComplex_adjHypermatrix_apply (by omega) hT.isKGraph.finite_vertexSet
          hT.isKGraph.isUniform y v.2]
        simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply, y₀]
        by_cases hvu : v.1 = u
        · rw [hvu, hy_u, hyu, one_pow, mul_one]
        · exact hy_ne v.1 v.2 hvu
      linarith [norm_le_hypergraphSpectralRadius_of_isEigenvalue (by omega)
        hT.isKGraph.finite_vertexSet ⟨y₀, heig⟩]

end ComplexRootUpperBound

section PerronRatioAndRootEquality

variable {V : Type*}

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma finprod_edge_sdiff_eq {H : Hypergraph V} (hfin : V(H).Finite) {e : Set V}
    (he : e ∈ E(H)) (v : V) (f : V → ℝ) :
    ∏ᶠ b ∈ e \ {v}, f b = ∏ b ∈ edgeChildrenFinset hfin v e, f b := by
  classical
  rw [finprod_mem_eq_finite_toFinset_prod f
    (hfin.subset (H.subset_vertexSet_of_mem_edgeSet he)).sdiff]
  congr 1; ext b; rw [Set.Finite.mem_toFinset, mem_edgeChildrenFinset_iff_of_mem_edgeSet he]

private lemma finprod_edge_sdiff_pos {T : Hypergraph V} (hfin : V(T).Finite) {f : Set V}
    (hf : f ∈ E(T)) (v : V) {x : V → ℝ} (hx_pos : ∀ u ∈ V(T), 0 < x u) :
    0 < ∏ᶠ b ∈ f \ {v}, x b := by
  rw [finprod_edge_sdiff_eq hfin hf v x]
  exact Finset.prod_pos fun b hb ↦ hx_pos b (T.mem_vertexSet_of_mem_edgeSet hf
    ((mem_edgeChildrenFinset_iff_of_mem_edgeSet hf).mp hb).1)

private lemma finprod_edge_eq_mul_sdiff {H : Hypergraph V} (hfin : V(H).Finite) {e : Set V}
    (he : e ∈ E(H)) {v : V} (hv : v ∈ e) (f : V → ℝ) :
    ∏ᶠ b ∈ e, f b = f v * ∏ᶠ b ∈ e \ {v}, f b := by
  classical
  have hfin_e := hfin.subset (H.subset_vertexSet_of_mem_edgeSet he)
  rw [finprod_mem_eq_finite_toFinset_prod f hfin_e,
    finprod_mem_eq_finite_toFinset_prod f hfin_e.sdiff,
    ← Finset.mul_prod_erase hfin_e.toFinset f (hfin_e.mem_toFinset.mpr hv)]
  congr 2; ext b; simp [Set.mem_sdiff, Set.mem_singleton_iff, and_comm]

private lemma eval_child_ratio_step {k : ℕ} (hk : 2 ≤ k) {T H : Hypergraph V} (hT : IsKTree k T)
    (hH : IsKTree k H) (hsub : H.IsSubhypergraph T) {x : V → ℝ}
    (hx_pos : ∀ v ∈ V(T), 0 < x v) (r : ℝ) {w : V} (hw : w ∈ V(H))
    (hch : ∀ f ∈ (H.finite_incEdges hH.isKGraph.finite_vertexSet w).toFinset,
      ∀ a ∈ edgeChildrenFinset hH.isKGraph.finite_vertexSet w f,
        0 < (matchingPoly k (deleteVert (childTree H w f a) a)).eval r ∧
        (matchingPoly k (childTree H w f a)).eval r =
          ((∏ᶠ b ∈ f \ {a}, x b) / x a ^ (k - 1)) *
            (matchingPoly k (deleteVert (childTree H w f a) a)).eval r) :
    0 < (matchingPoly k (deleteVert H w)).eval r ∧
      (matchingPoly k H).eval r =
        (r - (∑ f ∈ (H.finite_incEdges hH.isKGraph.finite_vertexSet w).toFinset,
          ∏ᶠ b ∈ f \ {w}, x b) / x w ^ (k - 1)) *
          (matchingPoly k (deleteVert H w)).eval r := by
  classical
  let hH_fin := hH.isKGraph.finite_vertexSet
  let incH := (H.finite_incEdges hH_fin w).toFinset
  let chH : Set V → Finset V := edgeChildrenFinset hH_fin w
  have hchild_pos : ∀ f ∈ incH, ∀ a ∈ chH f,
      0 < (matchingPoly k (childTree H w f a)).eval r := fun f hf a ha ↦ by
    have hf_inc := (Set.Finite.mem_toFinset _).mp hf
    have ha_diff := (mem_edgeChildrenFinset_iff_of_mem_edgeSet hf_inc.1).mp ha
    obtain ⟨hdel_pos, heq⟩ := hch f hf a ha; rw [heq]
    exact mul_pos (div_pos (finprod_edge_sdiff_pos hT.isKGraph.finite_vertexSet (hsub.2 hf_inc.1)
      a hx_pos) (pow_pos (hx_pos a (T.mem_vertexSet_of_mem_edgeSet (hsub.2 hf_inc.1)
      ha_diff.1)) (k - 1))) hdel_pos
  have hdel_pos : 0 < (matchingPoly k (deleteVert H w)).eval r := by
    rw [hH.matchingPoly_deleteVert_eq_prod_childTree hk hw, eval_prod]
    exact Finset.prod_pos fun f hf ↦ by
      rw [eval_prod]; exact Finset.prod_pos fun a ha ↦ hchild_pos f hf a ha
  have hdelEV_eq : ∀ f ∈ incH, (matchingPoly k (deleteEdgeVerts H f)).eval r =
      ((∏ᶠ b ∈ f \ {w}, x b) / x w ^ (k - 1)) * (matchingPoly k (deleteVert H w)).eval r := by
    intro f hf
    have hf_inc := (Set.Finite.mem_toFinset _).mp hf; have hfT : f ∈ E(T) := hsub.2 hf_inc.1
    let Ff : ℝ := ∏ᶠ b ∈ f, x b
    have hFf_w : Ff = x w * ∏ᶠ b ∈ f \ {w}, x b :=
      finprod_edge_eq_mul_sdiff hT.isKGraph.finite_vertexSet hfT hf_inc.2 x
    have hxw_pos := hx_pos w (hsub.1 hw)
    have hB_pos := finprod_edge_sdiff_pos hT.isKGraph.finite_vertexSet hfT w hx_pos
    have hFf_pos : 0 < Ff := hFf_w ▸ mul_pos hxw_pos hB_pos
    have hexp : k - 1 + 1 = k := by omega
    have hratio_edge : ∏ a ∈ chH f, ((matchingPoly k (deleteVert (childTree H w f a) a)).eval r /
        (matchingPoly k (childTree H w f a)).eval r) = (∏ᶠ b ∈ f \ {w}, x b) / x w ^ (k - 1) := by
      have hterm : ∀ a ∈ chH f, (matchingPoly k (deleteVert (childTree H w f a) a)).eval r /
          (matchingPoly k (childTree H w f a)).eval r = x a ^ k / Ff := fun a ha ↦ by
        have ha_diff := (mem_edgeChildrenFinset_iff_of_mem_edgeSet hf_inc.1).mp ha
        have hxa_pos := hx_pos a (T.mem_vertexSet_of_mem_edgeSet hfT ha_diff.1)
        have hprod_a_pos := finprod_edge_sdiff_pos hT.isKGraph.finite_vertexSet hfT a hx_pos
        have hFf_a : Ff = x a * ∏ᶠ b ∈ f \ {a}, x b :=
          finprod_edge_eq_mul_sdiff hT.isKGraph.finite_vertexSet hfT ha_diff.1 x
        obtain ⟨hdel_a, heq_a⟩ := hch f hf a ha
        rw [heq_a, hFf_a]; conv_rhs => rw [← hexp, pow_succ]
        field_simp
      rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_pow,
        Finset.prod_const, card_edgeChildrenFinset (by omega) hH.isKGraph hf_inc]
      dsimp only [chH]
      rw [edgeChildrenFinset_eq_of_isSubhypergraph hH_fin hT.isKGraph.finite_vertexSet hsub
          hf_inc.1 w,
        ← finprod_edge_sdiff_eq hT.isKGraph.finite_vertexSet hfT w x, hFf_w,
        show (∏ᶠ b ∈ f \ {w}, x b) ^ k = (∏ᶠ b ∈ f \ {w}, x b) ^ (k - 1) *
          ∏ᶠ b ∈ f \ {w}, x b by conv_lhs => rw [← hexp, pow_succ], mul_pow]
      field_simp
    have hmul_eq : (∏ a ∈ chH f, (matchingPoly k (deleteVert (childTree H w f a) a)).eval r) =
        ((∏ᶠ b ∈ f \ {w}, x b) / x w ^ (k - 1)) *
          ∏ a ∈ chH f, (matchingPoly k (childTree H w f a)).eval r := by
      rw [← hratio_edge, Finset.prod_div_distrib]
      exact (div_mul_cancel₀ _ (Finset.prod_pos fun a ha ↦ hchild_pos f hf a ha).ne').symm
    rw [hH.matchingPoly_deleteEdgeVerts_eq_prod_childTree hk hw hf_inc,
      hH.matchingPoly_deleteVert_eq_prod_childTree hk hw, eval_mul, eval_prod, eval_prod]
    simp only [eval_prod]
    rw [← Finset.prod_erase_mul incH (fun f' ↦ ∏ a' ∈ chH f',
      (matchingPoly k (childTree H w f' a')).eval r) hf, hmul_eq]; ring
  refine ⟨hdel_pos, ?_⟩
  rw [matchingPoly_eq_X_mul_deleteVert_sub_sum_incEdges (by omega) hH.isKGraph hw,
    eval_sub, eval_mul, eval_X, eval_finset_sum, Finset.sum_congr rfl hdelEV_eq,
    ← Finset.sum_mul, ← Finset.sum_div]; ring

private lemma eval_subtree_perron_ratio {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V} (hT : IsKTree k T)
    {x : V → ℝ} (hx : IsPerronVector k T x) :
    ∀ n : ℕ, ∀ S : Hypergraph V, IsKTree k S → S.IsSubhypergraph T → S.size = n →
      ∀ w ∈ V(S), ∀ e ∈ T.incEdges w,
        T.incEdges w = insert e (S.incEdges w) → e ∉ S.incEdges w →
        (∀ v ∈ V(S), v ≠ w → S.incEdges v = T.incEdges v) →
        0 < (matchingPoly k (deleteVert S w)).eval (hypergraphSpectralRadius k T) ∧
          (matchingPoly k S).eval (hypergraphSpectralRadius k T) =
            ((∏ᶠ b ∈ e \ {w}, x b) / x w ^ (k - 1)) *
              (matchingPoly k (deleteVert S w)).eval (hypergraphSpectralRadius k T) := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS hsub hsz w hw e he hinc_w he_not hinc_ne
    let hS_fin := hS.isKGraph.finite_vertexSet
    have hstep := eval_child_ratio_step hk hT hS hsub (fun _ hv ↦ hx.pos hv)
      (hypergraphSpectralRadius k T) hw fun f hf a ha ↦ by
        have hf_inc := (Set.Finite.mem_toFinset _).mp hf
        have ha_diff := (mem_edgeChildrenFinset_iff_of_mem_edgeSet hf_inc.1).mp ha
        let Sfa := childTree S w f a
        have ha_Sfa := hS.mem_childTree_vertexSet_self hf_inc ha_diff
        have hinc_a := hinc_ne a ((hS.isSubhypergraph_childTree w f a).1 ha_Sfa) ha_diff.2
        have hSfa_inc := hS.incEdges_eq_insert_childTree hf_inc ha_diff
        refine ih Sfa.size (hsz ▸ hS.childTree_size_lt hk hf_inc ha_diff) Sfa
          (hS.isKTree_childTree hk hf_inc ha_diff)
          ((hS.isSubhypergraph_childTree w f a).trans hsub) rfl a ha_Sfa f
          ⟨hsub.2 hf_inc.1, ha_diff.1⟩ (hinc_a ▸ hSfa_inc.1) hSfa_inc.2 fun v hv hva ↦ ?_
        rw [hS.incEdges_childTree_of_ne hf_inc ha_diff hv hva, hinc_ne v
          ((hS.isSubhypergraph_childTree w f a).1 hv)
          fun h ↦ hS.notMem_childTree_vertexSet_root w f a (by rw [h] at hv; exact hv)]
    refine ⟨hstep.1, ?_⟩; rw [hstep.2]; congr 1
    have hcon := hx.contract_eq (by omega) hT.isKGraph.isUniform (hsub.1 hw)
    have hfin_eq : (T.finite_incEdges hT.isKGraph.finite_vertexSet w).toFinset =
        insert e (S.finite_incEdges hS_fin w).toFinset := by
      ext f; simp only [Finset.mem_insert, Set.Finite.mem_toFinset]; rw [hinc_w, Set.mem_insert_iff]
    rw [finsum_mem_eq_finite_toFinset_sum _ (T.finite_incEdges hT.isKGraph.finite_vertexSet w),
      hfin_eq, Finset.sum_insert (by simpa only [Set.Finite.mem_toFinset] using he_not)] at hcon
    have hxw_ne : x w ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) (hx.pos (hsub.1 hw)).ne'
    rw [eq_div_iff hxw_ne, sub_mul, div_mul_cancel₀ _ hxw_ne]; linarith

private lemma eval_top_perron_step {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V} (hT : IsKTree k T)
    {x : V → ℝ} (hx : IsPerronVector k T x) {v : V} (hv : v ∈ V(T)) :
    0 < (matchingPoly k (deleteVert T v)).eval (hypergraphSpectralRadius k T) ∧
      (matchingPoly k T).eval (hypergraphSpectralRadius k T) =
        (hypergraphSpectralRadius k T -
          (∑ f ∈ (T.finite_incEdges hT.isKGraph.finite_vertexSet v).toFinset,
            ∏ᶠ b ∈ f \ {v}, x b) / x v ^ (k - 1)) *
          (matchingPoly k (deleteVert T v)).eval (hypergraphSpectralRadius k T) :=
  eval_child_ratio_step hk hT hT (IsSubhypergraph.refl T) (fun _ hu ↦ hx.pos hu)
    (hypergraphSpectralRadius k T) hv fun f hf a ha ↦ by
      have hf_inc := (Set.Finite.mem_toFinset _).mp hf
      have ha_diff := (mem_edgeChildrenFinset_iff_of_mem_edgeSet hf_inc.1).mp ha
      let Tfa := childTree T v f a
      have hTfa_inc := hT.incEdges_eq_insert_childTree hf_inc ha_diff
      exact eval_subtree_perron_ratio hk hT hx Tfa.size Tfa
        (hT.isKTree_childTree hk hf_inc ha_diff) (hT.isSubhypergraph_childTree v f a) rfl a
        (hT.mem_childTree_vertexSet_self hf_inc ha_diff) f ⟨hf_inc.1, ha_diff.1⟩
        hTfa_inc.1 hTfa_inc.2 fun u hu hua ↦ hT.incEdges_childTree_of_ne hf_inc ha_diff hu hua

/-- For every `k`-tree `T` (`2 ≤ k`) and every `v ∈ V(T)`, `matchingPoly k (deleteVert T v)` is
strictly positive at `hypergraphSpectralRadius k T`. -/
theorem eval_deleteVert_matchingPoly_pos_at_spectralRadius {k : ℕ} (hk : 2 ≤ k)
    {T : Hypergraph V} (hT : IsKTree k T) {v : V} (hv : v ∈ V(T)) :
    0 < (matchingPoly k (deleteVert T v)).eval (hypergraphSpectralRadius k T) := by
  obtain ⟨x, hx⟩ :=
    exists_isPerronVector hk hT.isKGraph.finite_vertexSet hT.isKGraph.isUniform hT.isConnected
  exact (eval_top_perron_step hk hT hx hv).1

/-- `hypergraphSpectralRadius k T` is a root of `matchingPoly k T` for `k`-trees (`2 ≤ k`). -/
theorem eval_matchingPoly_at_spectralRadius {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) : (matchingPoly k T).eval (hypergraphSpectralRadius k T) = 0 := by
  obtain ⟨v, hv⟩ := hT.isConnected.1
  obtain ⟨x, hx⟩ :=
    exists_isPerronVector hk hT.isKGraph.finite_vertexSet hT.isKGraph.isUniform hT.isConnected
  have hcon := hx.contract_eq (by omega) hT.isKGraph.isUniform hv
  rw [finsum_mem_eq_finite_toFinset_sum _ (T.finite_incEdges hT.isKGraph.finite_vertexSet v)]
    at hcon
  rw [(eval_top_perron_step hk hT hx hv).2, hcon,
    mul_div_cancel_right₀ _ (pow_ne_zero (k - 1) (hx.pos hv).ne'), sub_self, zero_mul]

/-- For every `k`-tree `T` (`2 ≤ k`), the largest matching root equals the adjacency spectral
radius: `largestMatchingRoot k T = hypergraphSpectralRadius k T`. -/
theorem IsKTree.largestMatchingRoot_eq_spectralRadius {k : ℕ} (hk : 2 ≤ k)
    {T : Hypergraph V} (hT : IsKTree k T) :
    largestMatchingRoot k T = hypergraphSpectralRadius k T := by
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, hznorm⟩ :=
      exists_complex_root_norm_eq_largestMatchingRoot (by omega) hT.isKGraph hT.isConnected.1
    exact hznorm ▸ norm_le_hypergraphSpectralRadius_of_aeval_matchingPoly_eq_zero hk hT hz
  · have hle := abs_le_largestMatchingRoot_of_eval_eq_zero (by omega)
      (eval_matchingPoly_at_spectralRadius hk hT)
    rwa [abs_of_nonneg (hypergraphSpectralRadius_nonneg k T)] at hle

/-- `largestMatchingRoot k T` is a root of `matchingPoly k T` for `k`-trees (`2 ≤ k`). -/
theorem IsKTree.eval_matchingPoly_largestMatchingRoot {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) : (matchingPoly k T).eval (largestMatchingRoot k T) = 0 := by
  rw [hT.largestMatchingRoot_eq_spectralRadius hk]; exact eval_matchingPoly_at_spectralRadius hk hT

/-- For every `k`-tree `T` (`2 ≤ k`) and every `v ∈ V(T)`, `matchingPoly k (deleteVert T v)` is
strictly positive at `largestMatchingRoot k T`. -/
theorem IsKTree.eval_deleteVert_matchingPoly_pos {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) {v : V} (hv : v ∈ V(T)) :
    0 < (matchingPoly k (deleteVert T v)).eval (largestMatchingRoot k T) := by
  rw [hT.largestMatchingRoot_eq_spectralRadius hk]
  exact eval_deleteVert_matchingPoly_pos_at_spectralRadius hk hT hv

/-- For every `k`-tree `T` (`2 ≤ k`), `v ∈ V(T)`, and `x ≥ hypergraphSpectralRadius k T`,
`(matchingPoly k (deleteVert T v)).eval x > 0`. -/
theorem IsKTree.eval_deleteVert_matchingPoly_pos_of_spectralRadius_le {k : ℕ} (hk : 2 ≤ k)
    {T : Hypergraph V} (hT : IsKTree k T) {v : V} (hv : v ∈ V(T)) {x : ℝ}
    (hx : hypergraphSpectralRadius k T ≤ x) :
    0 < (matchingPoly k (deleteVert T v)).eval x := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact eval_deleteVert_matchingPoly_pos_at_spectralRadius hk hT hv
  · rw [hT.matchingPoly_deleteVert_eq_prod_childTree hk hv, eval_prod]
    refine Finset.prod_pos fun f hf ↦ by
      rw [eval_prod]; refine Finset.prod_pos fun a ha ↦ ?_
      have hf_inc := (Set.Finite.mem_toFinset _).mp hf
      have ha_diff := (mem_edgeChildrenFinset_iff_of_mem_edgeSet hf_inc.1).mp ha
      have hS := hT.isKTree_childTree hk hf_inc ha_diff
      refine eval_matchingPoly_pos_of_gt_largestMatchingRoot (by omega) ?_
      rw [hS.largestMatchingRoot_eq_spectralRadius hk]
      exact (hypergraphSpectralRadius_mono hk hT.isKGraph.finite_vertexSet
        (hT.isSubhypergraph_childTree v f a)).trans_lt hlt

/-- For every `k`-tree `T` (`2 ≤ k`), the derivative of `matchingPoly k T` is strictly positive at
`largestMatchingRoot k T`. -/
theorem IsKTree.eval_derivative_matchingPoly_pos {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) :
    0 < (Polynomial.derivative (matchingPoly k T)).eval (largestMatchingRoot k T) := by
  rw [derivative_matchingPoly_eq_sum_deleteVert (by omega) hT.isKGraph, eval_finset_sum]
  obtain ⟨u, hu⟩ := hT.isConnected.1
  exact Finset.sum_pos (fun _ hv ↦
    hT.eval_deleteVert_matchingPoly_pos hk ((Set.Finite.mem_toFinset _).mp hv))
    ⟨u, (Set.Finite.mem_toFinset _).mpr hu⟩

/-- `largestMatchingRoot k T` is a simple root of `matchingPoly k T` (`2 ≤ k`). -/
theorem IsKTree.rootMultiplicity_largestMatchingRoot {k : ℕ} (hk : 2 ≤ k) {T : Hypergraph V}
    (hT : IsKTree k T) : (matchingPoly k T).rootMultiplicity (largestMatchingRoot k T) = 1 := by
  let p := matchingPoly k T; let r := largestMatchingRoot k T
  have hpos : 1 ≤ p.rootMultiplicity r := (Polynomial.rootMultiplicity_pos
    (matchingPoly_ne_zero (by omega) T)).mpr (hT.eval_matchingPoly_largestMatchingRoot hk)
  have hnot : ¬ 2 ≤ p.rootMultiplicity r := fun hle ↦ by
    obtain ⟨q, hq⟩ := dvd_trans (pow_dvd_pow _ hle) (Polynomial.pow_rootMultiplicity_dvd p r)
    have hderiv : (Polynomial.derivative p).eval r = 0 := by
      rw [hq, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one]; simp [pow_two]
    linarith [hT.eval_derivative_matchingPoly_pos hk]
  change p.rootMultiplicity r = 1; omega

/-- Strict subhypergraph monotonicity of `largestMatchingRoot` on `k`-trees (`2 ≤ k`). -/
theorem IsKTree.largestMatchingRoot_lt_of_isProperSubhypergraph {k : ℕ} (hk : 2 ≤ k)
    {S T : Hypergraph V} (hS : IsKTree k S) (hT : IsKTree k T) (hE : E(T).Nonempty)
    (hsub : S.IsSubhypergraph T) (hne : S ≠ T) :
    largestMatchingRoot k S < largestMatchingRoot k T := by
  rw [hS.largestMatchingRoot_eq_spectralRadius hk, hT.largestMatchingRoot_eq_spectralRadius hk]
  exact hypergraphSpectralRadius_lt_of_isSubhypergraph_ne hk hT.isKGraph.finite_vertexSet
    hT.isKGraph.isUniform hT.isConnected hE hsub hne

end PerronRatioAndRootEquality

end Papers.arxiv_2605_14882
