module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Pragya Verma, "Bounds on Linear
   Turán Number for Trees", arXiv:2601.17325 (arXiv:2601.17325v4),
   https://arxiv.org/abs/2601.17325. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2601_17325.CrownTransfer

/-!
# Linear Turán Upper Bound for the Crown `E_4^r` (`arXiv:2601.17325v4`)

This module completes the proof of the linear Turán upper bound for the `r`-uniform crown
configuration $E_4^r$ (`3 ≤ r`) from Sections 2 and 5 of Rajat Adak and Pragya Verma,
*Bounds on Linear Turán Number for Trees* (`arXiv:2601.17325v4`), proved under standard Lean
axioms:

1. **Minimal-counterexample structure**:
   - `minDeg_ge_two_of_minimal_crown_counterexample`: in any vertex-minimal linear crown-free
     counterexample to `r * #H.edges ≤ (2 * r - 1) * |V|`, every vertex has degree at least `2`.
   - `exists_rem_of_edge_minimal_crown_counterexample`: in any edge-minimal linear crown-free
     counterexample, `r * #H.edges = |V| * (2 * r - 1) + l` for some `1 ≤ l ≤ r`.
2. **Lower bound on total capped edge weight `T^*(H)`**:
   - `crownCappedTotal_ge` and `crownCappedTotal_ge_of_minimal_counterexample`:
     `T^*(H) ≥ |V| * (2 * r - 1)^2 + l * (4 * r - 1) + (r - 2) * (3 * r - 1) * |L(H)|`.
3. **Crown linear Turán upper bound**:
   - `mul_card_edges_le_of_not_embeds_crownHypergraph`: for `3 ≤ r`, every linear crown-free
     `r`-uniform hypergraph `H` on `V` satisfies `r * #H.edges ≤ (2 * r - 1) * |V|`.
   - `linearExtremalNumber_crownHypergraph_le` and
     `linearExtremalNumber_crownHypergraph_real_le`:
     $ex_r^{\mathrm{lin}}(n, E_4^r) \le (2r - 1)n / r$.
4. **Fano plane non-vacuity witnesses**:
   - `not_embeds_crownHypergraph_fanoBIBDHypergraph`,
     `seven_le_linearExtremalNumber_crownHypergraph`, and `fanoBIBDHypergraph_crown_bound_witness`.

## Main declarations

- `Papers.arxiv_2601_17325.minDeg_ge_two_of_minimal_crown_counterexample`,
  `Papers.arxiv_2601_17325.exists_rem_of_edge_minimal_crown_counterexample`
- `Papers.arxiv_2601_17325.crownCappedTotal_ge`,
  `Papers.arxiv_2601_17325.crownCappedTotal_ge_of_minimal_counterexample`
- `Papers.arxiv_2601_17325.mul_card_edges_le_of_not_embeds_crownHypergraph`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_crownHypergraph_le`,
  `Papers.arxiv_2601_17325.linearExtremalNumber_crownHypergraph_real_le`
- `Papers.arxiv_2601_17325.not_embeds_crownHypergraph_fanoBIBDHypergraph`,
  `Papers.arxiv_2601_17325.seven_le_linearExtremalNumber_crownHypergraph`,
  `Papers.arxiv_2601_17325.fanoBIBDHypergraph_crown_bound_witness`

## Source correspondence

- `main.tex` (`arXiv:2601.17325v4`):
  - Section 5 minimal-counterexample reductions (lines 406–413, 493):
    `minDeg_ge_two_of_minimal_crown_counterexample`,
    `exists_rem_of_edge_minimal_crown_counterexample`.
  - Section 5, Lemma `\label{lem:T*bound}` (lines 567–593):
    `crownCappedTotal_ge`, `crownCappedTotal_ge_of_minimal_counterexample`.
  - Section 2, Theorem `\label{E4thm}` (lines 231–233) and Section 5 proof (lines 406–413,
    600–617): `mul_card_edges_le_of_not_embeds_crownHypergraph`,
    `linearExtremalNumber_crownHypergraph_le`,
    `linearExtremalNumber_crownHypergraph_real_le`.
-/

public section

namespace Papers.arxiv_2601_17325

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

/-! ### 1. Minimal-Counterexample Reductions -/

section MinimalCounterexample

private lemma card_edges_restrict_erase {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (v : V) :
    #(H.restrict (univ.erase v)).edges + H.degree v = #H.edges := by
  rw [card_edges_restrict, edges_induce, degree_def, incEdges_def]
  have hsub : H.edges.filter (· ⊆ univ.erase v) = H.edges.filter (fun e ↦ ¬ (v ∈ e)) := by
    ext e
    simp only [mem_filter, subset_iff, mem_erase, mem_univ, and_true]
    exact and_congr_right fun _ ↦ ⟨fun h hv ↦ h hv rfl, fun hv _ hx hEq ↦ hv (hEq ▸ hx)⟩
  rw [hsub, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := H.edges) (p := (v ∈ ·))

/-- In any vertex-minimal linear crown-free counterexample `H` (`3 ≤ r`) violating
`r * #H.edges ≤ (2 * r - 1) * |V|`, every vertex has degree at least `2`. -/
theorem minDeg_ge_two_of_minimal_crown_counterexample {r : ℕ} (hr : 3 ≤ r) {V : Type*}
    [Fintype V] [DecidableEq V] {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hfree : ¬ (crownHypergraph r hr).Embeds H)
    (hcounter : (2 * r - 1) * Fintype.card V < r * #H.edges)
    (hmin_vert : ∀ S : Finset V, #S < Fintype.card V → (H.restrict S).IsLinear →
      ¬ (crownHypergraph r hr).Embeds (H.restrict S) →
      r * #(H.restrict S).edges ≤ (2 * r - 1) * #S)
    (v : V) : 2 ≤ H.degree v := by
  by_contra hv
  push Not at hv
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  let S : Finset V := univ.erase v
  have hScard : #S = Fintype.card V - 1 := by
    rw [card_erase_of_mem (mem_univ v), card_univ]
  have hSlt : #S < Fintype.card V := by omega
  have hSlin : (H.restrict S).IsLinear := hlin.restrict S
  have hSfree : ¬ (crownHypergraph r hr).Embeds (H.restrict S) := fun h ↦ by
    rcases embeds_iff.mp h with ⟨f, hf⟩
    rcases embeds_iff.mp (H.restrict_embeds S) with ⟨g, hg⟩
    exact hfree (hg.comp hf).embeds
  have hSbound := hmin_vert S hSlt hSlin hSfree
  rw [hScard] at hSbound
  have hsum := card_edges_restrict_erase H v
  have hH_le : #H.edges ≤ #(H.restrict S).edges + 1 := by
    change #H.edges ≤ #(H.restrict (univ.erase v)).edges + 1
    omega
  have hmul_r : r * #H.edges ≤ r * #(H.restrict S).edges + r := by
    calc r * #H.edges ≤ r * (#(H.restrict S).edges + 1) := Nat.mul_le_mul_left r hH_le
      _ = r * #(H.restrict S).edges + r := by ring
  have hmul_sub : (2 * r - 1) * Fintype.card V =
      (2 * r - 1) * (Fintype.card V - 1) + (2 * r - 1) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hV_pos
    rw [hd]
    simp only [Nat.add_sub_cancel_left]
    ring
  omega

/-- In any edge-minimal linear crown-free counterexample `H` (`3 ≤ r`) violating
`r * #H.edges ≤ (2 * r - 1) * |V|`, there exists `l` with `1 ≤ l ≤ r` and
`r * #H.edges = |V| * (2 * r - 1) + l`. -/
theorem exists_rem_of_edge_minimal_crown_counterexample {r : ℕ} (hr : 3 ≤ r) {V : Type*}
    [Fintype V] [DecidableEq V] {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hfree : ¬ (crownHypergraph r hr).Embeds H)
    (hcounter : (2 * r - 1) * Fintype.card V < r * #H.edges)
    (hmin_edge : ∀ H' : UniformHypergraph r V, H'.edges ⊂ H.edges → H'.IsLinear →
      ¬ (crownHypergraph r hr).Embeds H' →
      r * #H'.edges ≤ (2 * r - 1) * Fintype.card V) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ r ∧ r * #H.edges = Fintype.card V * (2 * r - 1) + l := by
  have hH_pos : 0 < #H.edges := by
    by_contra h0
    have hH0 : #H.edges = 0 := by omega
    rw [hH0, mul_zero] at hcounter
    omega
  obtain ⟨e, heH⟩ := card_pos.mp hH_pos
  let H' : UniformHypergraph r V :=
    { edges := H.edges.erase e
      edge_card f hf := H.edge_card f (mem_erase.mp hf).2 }
  have hssub : H'.edges ⊂ H.edges :=
    Finset.ssubset_iff_subset_ne.mpr ⟨erase_subset e H.edges, fun hEq ↦ by
      have hm : e ∈ H.edges.erase e := by change e ∈ H'.edges; rw [hEq]; exact heH
      exact notMem_erase e H.edges hm⟩
  have hH'lin : H'.IsLinear := hlin.of_edges_subset (erase_subset e H.edges)
  have hH'free : ¬ (crownHypergraph r hr).Embeds H' := fun h ↦ by
    rcases embeds_iff.mp h with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    refine hfree (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun g hg ↦ ?_⟩⟩)
    exact (mem_erase.mp ((isHom_iff.mp hfhom) g hg)).2
  have hH'bound := hmin_edge H' hssub hH'lin hH'free
  have hH'card : #H'.edges + 1 = #H.edges := by
    change #(H.edges.erase e) + 1 = #H.edges
    rw [card_erase_of_mem heH]
    omega
  have hmul_step : r * #H.edges = r * #H'.edges + r := by
    rw [← hH'card]
    ring
  have hcomm : (2 * r - 1) * Fintype.card V = Fintype.card V * (2 * r - 1) := mul_comm _ _
  refine ⟨r * #H.edges - Fintype.card V * (2 * r - 1), ?_, ?_, ?_⟩ <;> omega

end MinimalCounterexample

/-! ### 2. Lower Bound on Total Capped Edge Weight `T^*(H)` -/

section CappedTotalBound

private lemma crownTransferSqSum_zero_ge {r l k : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V]
    {f : Fin (k + 1) → V → ℕ}
    (hf₀ : ∀ v : V, 2 * r - 1 ≤ f 0 v ∧ f 0 v ≤ 3 * r - 1)
    (hf₀_sum : ∑ v : V, f 0 v = Fintype.card V * (2 * r - 1) + l) :
    (Fintype.card V : ℤ) * (2 * (r : ℤ) - 1) ^ 2 + (l : ℤ) * (4 * (r : ℤ) - 1) ≤
      (crownTransferSqSum f 0 : ℤ) := by
  have hsq_step : ∀ v : V,
      ((4 * (r : ℤ) - 1) * (f 0 v : ℤ) - (2 * (r : ℤ) - 1) * (2 * (r : ℤ))) ≤
        (f 0 v : ℤ) ^ 2 := fun v ↦ by
    have h0 : 0 ≤ ((f 0 v : ℤ) - (2 * (r : ℤ) - 1)) * ((f 0 v : ℤ) - 2 * (r : ℤ)) := by
      rcases le_or_gt (f 0 v) (2 * r - 1) with hle | hlt
      · have h1 : (f 0 v : ℤ) - (2 * (r : ℤ) - 1) ≤ 0 := by
          have := (hf₀ v).1
          omega
        have h2 : (f 0 v : ℤ) - 2 * (r : ℤ) ≤ 0 := by omega
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
      · have h1 : 0 ≤ (f 0 v : ℤ) - (2 * (r : ℤ) - 1) := by omega
        have h2 : 0 ≤ (f 0 v : ℤ) - 2 * (r : ℤ) := by omega
        exact mul_nonneg h1 h2
    linarith
  have hsumZ : (crownTransferSqSum f 0 : ℤ) = ∑ v : V, (f 0 v : ℤ) ^ 2 := by
    rw [crownTransferSqSum_def, Nat.cast_sum]
    exact sum_congr rfl fun _ _ ↦ by simp
  have hf₀_sumZ : ∑ v : V, (f 0 v : ℤ) =
      (Fintype.card V : ℤ) * (2 * (r : ℤ) - 1) + (l : ℤ) := by
    have hZ : ((∑ v : V, f 0 v : ℕ) : ℤ) =
        ((Fintype.card V * (2 * r - 1) + l : ℕ) : ℤ) := by exact_mod_cast hf₀_sum
    rw [Nat.cast_sum] at hZ
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * r),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hZ
  calc (Fintype.card V : ℤ) * (2 * (r : ℤ) - 1) ^ 2 + (l : ℤ) * (4 * (r : ℤ) - 1)
      = (4 * (r : ℤ) - 1) * ((Fintype.card V : ℤ) * (2 * (r : ℤ) - 1) + (l : ℤ)) -
          (Fintype.card V : ℤ) * ((2 * (r : ℤ) - 1) * (2 * (r : ℤ))) := by ring
    _ = ∑ v : V, ((4 * (r : ℤ) - 1) * (f 0 v : ℤ) - (2 * (r : ℤ) - 1) * (2 * (r : ℤ))) := by
          rw [sum_sub_distrib, ← mul_sum, hf₀_sumZ, sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ v : V, (f 0 v : ℤ) ^ 2 := sum_le_sum fun v _ ↦ hsq_step v
    _ = (crownTransferSqSum f 0 : ℤ) := hsumZ.symm

/-- If `H` is a linear crown-free `r`-uniform hypergraph (`3 ≤ r`) with minimum degree at least `2`
and `r * #H.edges = |V| * (2 * r - 1) + l` (`l ≤ r`), then
`T^*(H) ≥ |V| * (2 * r - 1)^2 + l * (4 * r - 1) + (r - 2) * (3 * r - 1) * |L(H)|`. -/
theorem crownCappedTotal_ge {r l : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hfree : ¬ (crownHypergraph r hr).Embeds H) (hδ : ∀ w : V, 2 ≤ H.degree w)
    (hl : l ≤ r) (hedges : r * #H.edges = Fintype.card V * (2 * r - 1) + l) :
    Fintype.card V * (2 * r - 1) ^ 2 + l * (4 * r - 1) +
        (r - 2) * (3 * r - 1) * #(crownLargeVerts H) ≤ crownCappedTotal H := by
  have hd_sum : ∑ v : V, H.degree v = Fintype.card V * (2 * r - 1) + l := by
    rw [H.sum_degree_eq_mul_card_edges, hedges]
  obtain ⟨k, f, I, D, hID_disj, hID_union, hf₀, hf₀_sum, hfk, hsteps, hD_init⟩ :=
    exists_degreeTransferSequence H.degree hl hd_sum
  have hL_sub_I : crownLargeVerts H ⊆ I :=
    crownLargeVerts_subset_I hr hID_disj hID_union hfk hsteps hD_init
  have hT_k : (crownTransferSqSum f (Fin.last k) : ℤ) =
      (crownTransferSqSum f 0 : ℤ) + ∑ v ∈ I, crownTransferVertDelta f v :=
    crownTransferSqSum_last_eq hID_disj hsteps
  have hT_zero : (Fintype.card V : ℤ) * (2 * (r : ℤ) - 1) ^ 2 + (l : ℤ) * (4 * (r : ℤ) - 1) ≤
      (crownTransferSqSum f 0 : ℤ) :=
    crownTransferSqSum_zero_ge hr hf₀ hf₀_sum
  have hsum_I_split : ∑ v ∈ I, crownTransferVertDelta f v =
      ∑ v ∈ crownLargeVerts H, crownTransferVertDelta f v +
        ∑ v ∈ I \ crownLargeVerts H, crownTransferVertDelta f v := by
    rw [← sum_sdiff hL_sub_I, add_comm]
  have hnonneg_rest : 0 ≤ ∑ v ∈ I \ crownLargeVerts H, crownTransferVertDelta f v :=
    sum_nonneg fun v hv ↦ crownTransferVertDelta_nonneg_of_mem_I hID_disj hsteps hD_init
      (mem_sdiff.mp hv).1 (hf₀ v).1
  have hL_delta : ∑ v ∈ crownLargeVerts H,
      ((H.degree v : ℤ) ^ 2 - (4 * (r : ℤ) - 3) * H.degree v +
        ((r : ℤ) - 2) * (3 * (r : ℤ) - 1)) ≤
      ∑ v ∈ crownLargeVerts H, crownTransferVertDelta f v :=
    sum_le_sum fun v hvL ↦
      crownTransferVertDelta_ge_of_mem_crownLargeVerts hr hID_disj hID_union hf₀ hfk hsteps
        hD_init hvL
  have hdiff_sum : ∑ e ∈ H.edges, ((crownEdgeDegSum H e : ℤ) - crownCappedEdgeSum H e) =
      ∑ v ∈ crownLargeVerts H, ∑ e ∈ H.incEdges v,
        ((crownEdgeDegSum H e : ℤ) - crownCappedEdgeSum H e) := by
    have hzero : ∀ e ∈ H.edges, e ∉ (crownLargeVerts H).biUnion H.incEdges →
        (crownEdgeDegSum H e : ℤ) - crownCappedEdgeSum H e = 0 := fun e he henot ↦ by
      rw [crownCappedEdgeSum_def]
      split_ifs with hex
      · rcases hex with ⟨v, hve, hvL⟩
        exfalso
        exact henot (mem_biUnion.mpr ⟨v, mem_crownLargeVerts_iff.mpr hvL,
          mem_incEdges_iff.mpr ⟨he, hve⟩⟩)
      · exact sub_self _
    have hsub : (crownLargeVerts H).biUnion H.incEdges ⊆ H.edges := fun e he ↦ by
      rcases mem_biUnion.mp he with ⟨v, _, hve⟩
      exact (mem_incEdges_iff.mp hve).1
    have hsub_eq := sum_subset hsub hzero
    have hbi := sum_biUnion (s := crownLargeVerts H) (t := H.incEdges)
        (f := fun e ↦ (crownEdgeDegSum H e : ℤ) - crownCappedEdgeSum H e)
        fun v₁ hv₁ v₂ hv₂ hne ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
      rcases mem_incEdges_iff.mp he₁ with ⟨heH, hv₁e⟩
      rcases mem_incEdges_iff.mp he₂ with ⟨_, hv₂e⟩
      have hcard := card_inter_crownLargeVerts_le_one hr hlin hfree hδ heH
      have hm1 : v₁ ∈ e ∩ crownLargeVerts H := mem_inter.mpr ⟨hv₁e, hv₁⟩
      have hm2 : v₂ ∈ e ∩ crownLargeVerts H := mem_inter.mpr ⟨hv₂e, hv₂⟩
      exact hne (card_le_one.mp hcard v₁ hm1 v₂ hm2)
    exact hsub_eq.symm.trans hbi
  have hdiff_le : ∑ e ∈ H.edges, ((crownEdgeDegSum H e : ℤ) - crownCappedEdgeSum H e) ≤
      ∑ v ∈ crownLargeVerts H, ((H.degree v : ℤ) ^ 2 - (4 * (r : ℤ) - 3) * H.degree v) := by
    rw [hdiff_sum]
    refine sum_le_sum fun v hvL ↦ ?_
    have hnat := sum_crownEdgeDegSum_sub_crownCappedEdgeSum_le hr hlin hfree hδ hvL
    have hv_ge : 4 * r - 3 ≤ H.degree v := mem_crownLargeVerts_iff.mp hvL
    have hsq_le : (4 * r - 3) * H.degree v ≤ H.degree v ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ hv_ge
    have hterm_le : ∀ e ∈ H.incEdges v, crownCappedEdgeSum H e ≤ crownEdgeDegSum H e :=
      fun e _ ↦ crownCappedEdgeSum_le H e
    have hZ : ((∑ e ∈ H.incEdges v, (crownEdgeDegSum H e - crownCappedEdgeSum H e) : ℕ) : ℤ) ≤
        ((H.degree v ^ 2 - (4 * r - 3) * H.degree v : ℕ) : ℤ) := by exact_mod_cast hnat
    have hsumZ :
        ((∑ e ∈ H.incEdges v, (crownEdgeDegSum H e - crownCappedEdgeSum H e) : ℕ) : ℤ) =
          ∑ e ∈ H.incEdges v, ((crownEdgeDegSum H e : ℤ) - crownCappedEdgeSum H e) := by
      rw [Nat.cast_sum]
      exact sum_congr rfl fun e he ↦ Nat.cast_sub (hterm_le e he)
    rw [hsumZ] at hZ
    rwa [Nat.cast_sub hsq_le, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ 4 * r),
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hZ
  have hT_starZ : (crownCappedTotal H : ℤ) =
      (crownTransferSqSum f (Fin.last k) : ℤ) -
        ∑ e ∈ H.edges, ((crownEdgeDegSum H e : ℤ) - crownCappedEdgeSum H e) := by
    have hTk_eq : (crownTransferSqSum f (Fin.last k) : ℤ) =
        ∑ e ∈ H.edges, (crownEdgeDegSum H e : ℤ) := by
      rw [crownTransferSqSum_def]
      simp_rw [hfk, ← sum_crownEdgeDegSum_eq_sum_degree_sq, Nat.cast_sum]
    rw [hTk_eq, ← sum_sub_distrib, crownCappedTotal_def, Nat.cast_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hL_bound : (#(crownLargeVerts H) : ℤ) * ((r : ℤ) - 2) * (3 * (r : ℤ) - 1) +
      ∑ v ∈ crownLargeVerts H, ((H.degree v : ℤ) ^ 2 - (4 * (r : ℤ) - 3) * H.degree v) ≤
      ∑ v ∈ crownLargeVerts H, crownTransferVertDelta f v := by
    have hcongr : ∑ v ∈ crownLargeVerts H,
        (((H.degree v : ℤ) ^ 2 - (4 * (r : ℤ) - 3) * H.degree v) +
          ((r : ℤ) - 2) * (3 * (r : ℤ) - 1)) =
        (∑ v ∈ crownLargeVerts H, ((H.degree v : ℤ) ^ 2 - (4 * (r : ℤ) - 3) * H.degree v)) +
          (#(crownLargeVerts H) : ℤ) * ((r : ℤ) - 2) * (3 * (r : ℤ) - 1) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      ring
    linarith [hL_delta, hcongr]
  have hfinalZ : (Fintype.card V : ℤ) * (2 * (r : ℤ) - 1) ^ 2 + (l : ℤ) * (4 * (r : ℤ) - 1) +
      ((r : ℤ) - 2) * (3 * (r : ℤ) - 1) * (#(crownLargeVerts H) : ℤ) ≤
      (crownCappedTotal H : ℤ) := by
    linarith
  have hcast_lhs : ((Fintype.card V * (2 * r - 1) ^ 2 + l * (4 * r - 1) +
      (r - 2) * (3 * r - 1) * #(crownLargeVerts H) : ℕ) : ℤ) =
      (Fintype.card V : ℤ) * (2 * (r : ℤ) - 1) ^ 2 + (l : ℤ) * (4 * (r : ℤ) - 1) +
        ((r : ℤ) - 2) * (3 * (r : ℤ) - 1) * (#(crownLargeVerts H) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ 2 * r),
      Nat.cast_sub (by omega : 1 ≤ 4 * r),
      Nat.cast_sub (by omega : 2 ≤ r),
      Nat.cast_sub (by omega : 1 ≤ 3 * r), Nat.cast_ofNat, Nat.cast_one]
  rw [← hcast_lhs] at hfinalZ
  exact_mod_cast hfinalZ

/-- In any subhypergraph-minimal linear crown-free counterexample `H` (`3 ≤ r`) violating
`r * #H.edges ≤ (2 * r - 1) * |V|`, there exists `l` with `1 ≤ l ≤ r`,
`r * #H.edges = |V| * (2 * r - 1) + l`, and
`T^*(H) ≥ |V| * (2 * r - 1)^2 + l * (4 * r - 1) + (r - 2) * (3 * r - 1) * |L(H)|`. -/
theorem crownCappedTotal_ge_of_minimal_counterexample {r : ℕ} (hr : 3 ≤ r) {V : Type*}
    [Fintype V] [DecidableEq V] {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hfree : ¬ (crownHypergraph r hr).Embeds H)
    (hcounter : (2 * r - 1) * Fintype.card V < r * #H.edges)
    (hmin_vert : ∀ S : Finset V, #S < Fintype.card V → (H.restrict S).IsLinear →
      ¬ (crownHypergraph r hr).Embeds (H.restrict S) →
      r * #(H.restrict S).edges ≤ (2 * r - 1) * #S)
    (hmin_edge : ∀ H' : UniformHypergraph r V, H'.edges ⊂ H.edges → H'.IsLinear →
      ¬ (crownHypergraph r hr).Embeds H' →
      r * #H'.edges ≤ (2 * r - 1) * Fintype.card V) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ r ∧ r * #H.edges = Fintype.card V * (2 * r - 1) + l ∧
      Fintype.card V * (2 * r - 1) ^ 2 + l * (4 * r - 1) +
        (r - 2) * (3 * r - 1) * #(crownLargeVerts H) ≤ crownCappedTotal H := by
  have hδ : ∀ w : V, 2 ≤ H.degree w :=
    minDeg_ge_two_of_minimal_crown_counterexample hr hlin hfree hcounter hmin_vert
  obtain ⟨l, hl1, hlr, hedges⟩ :=
    exists_rem_of_edge_minimal_crown_counterexample hr hlin hfree hcounter hmin_edge
  exact ⟨l, hl1, hlr, hedges, crownCappedTotal_ge hr hlin hfree hδ hlr hedges⟩

end CappedTotalBound

/-! ### 3. Crown Linear Turán Upper Bound and Fano Plane Witnesses -/

section CrownBound

private lemma false_of_crownCappedTotal_ge {r l : ℕ} (hr : 3 ≤ r) {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hfree : ¬ (crownHypergraph r hr).Embeds H) (hδ : ∀ w : V, 2 ≤ H.degree w)
    (hl_pos : 1 ≤ l) (hedges : r * #H.edges = Fintype.card V * (2 * r - 1) + l)
    (hTstar : Fintype.card V * (2 * r - 1) ^ 2 + l * (4 * r - 1) +
      (r - 2) * (3 * r - 1) * #(crownLargeVerts H) ≤ crownCappedTotal H) : False := by
  have havg : #H.edges * (r * (2 * r - 1)) < crownCappedTotal H := by
    have hmul_eq : #H.edges * (r * (2 * r - 1)) =
        Fintype.card V * (2 * r - 1) ^ 2 + l * (2 * r - 1) := by
      calc #H.edges * (r * (2 * r - 1)) = (r * #H.edges) * (2 * r - 1) := by ring
        _ = (Fintype.card V * (2 * r - 1) + l) * (2 * r - 1) := by rw [hedges]
        _ = Fintype.card V * (2 * r - 1) ^ 2 + l * (2 * r - 1) := by ring
    have hstrict : l * (2 * r - 1) < l * (4 * r - 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hl_pos
    omega
  have hsum_lt : ∑ _e ∈ H.edges, (r * (2 * r - 1)) < ∑ e ∈ H.edges, crownCappedEdgeSum H e := by
    rw [sum_const, smul_eq_mul, ← crownCappedTotal_def]
    exact havg
  obtain ⟨e, heH, he_gt⟩ := exists_lt_of_sum_lt hsum_lt
  have he_ge : r * (2 * r - 1) + 1 ≤ crownCappedEdgeSum H e := he_gt
  have hB_lt : r ^ 2 + 3 * r - 3 < crownCappedEdgeSum H e := by
    have hdiff : r ^ 2 + 3 * r - 3 < r * (2 * r - 1) + 1 := by
      zify [show 3 ≤ r ^ 2 + 3 * r by nlinarith, show 1 ≤ 2 * r by omega]
      nlinarith
    omega
  have hno_large : ¬ ∃ v ∈ e, 4 * r - 3 ≤ H.degree v := by
    rintro ⟨v, hve, hvL⟩
    have hleB : crownCappedEdgeSum H e ≤ r ^ 2 + 3 * r - 3 := by
      rw [crownCappedEdgeSum_def]
      split_ifs with h
      · exact min_le_right _ _
      · exact False.elim (h ⟨v, hve, hvL⟩)
    omega
  have hs_eq : crownCappedEdgeSum H e = crownEdgeDegSum H e := by
    rw [crownCappedEdgeSum_def]
    split_ifs
    rfl
  have hs_ge : r * (2 * r - 1) + 1 ≤ crownEdgeDegSum H e := hs_eq ▸ he_ge
  have hx_ex : ∃ x ∈ e, 2 * r ≤ H.degree x := by
    by_contra hnone
    push Not at hnone
    have hle : crownEdgeDegSum H e ≤ r * (2 * r - 1) := by
      rw [crownEdgeDegSum_def]
      calc ∑ v ∈ e, H.degree v ≤ ∑ _v ∈ e, (2 * r - 1) := sum_le_sum fun v hv ↦ by
            have := hnone v hv; omega
        _ = #e * (2 * r - 1) := by rw [sum_const, smul_eq_mul]
        _ = r * (2 * r - 1) := by rw [H.edge_card e heH]
    omega
  rcases hx_ex with ⟨x, hxe, hdx⟩
  have hdx_ub : H.degree x ≤ 4 * r - 4 := by
    have hnot : ¬ (4 * r - 3 ≤ H.degree x) := fun h ↦ hno_large ⟨x, hxe, h⟩
    omega
  have hy_ex : ∃ y ∈ e.erase x, r + 1 ≤ H.degree y := by
    by_contra hnone
    push Not at hnone
    have hrest : ∑ y ∈ e.erase x, H.degree y ≤ (r - 1) * r := by
      calc ∑ y ∈ e.erase x, H.degree y ≤ ∑ _y ∈ e.erase x, r := sum_le_sum fun y hy ↦ by
            have := hnone y hy; omega
        _ = #(e.erase x) * r := by rw [sum_const, smul_eq_mul]
        _ = (r - 1) * r := by rw [card_erase_of_mem hxe, H.edge_card e heH]
    have hsum_ub : crownEdgeDegSum H e ≤ (4 * r - 4) + (r - 1) * r := by
      rw [crownEdgeDegSum_def, ← insert_erase hxe, sum_insert (notMem_erase x e)]
      omega
    have hcontra : (4 * r - 4) + (r - 1) * r < r * (2 * r - 1) + 1 := by
      zify [show 4 ≤ 4 * r by omega, show 1 ≤ r by omega, show 1 ≤ 2 * r by omega]
      nlinarith
    omega
  rcases hy_ex with ⟨y, hy_er, hdy⟩
  have hyx : y ≠ x := (mem_erase.mp hy_er).1
  have hye : y ∈ e := (mem_erase.mp hy_er).2
  have hrem_pos : 0 < #((e.erase x).erase y) := by
    rw [card_erase_of_mem hy_er, card_erase_of_mem hxe, H.edge_card e heH]
    omega
  obtain ⟨z, hz_mem⟩ := card_pos.mp hrem_pos
  have hzy : z ≠ y := (mem_erase.mp hz_mem).1
  have hzx : z ≠ x := (mem_erase.mp (mem_erase.mp hz_mem).2).1
  have hze : z ∈ e := (mem_erase.mp (mem_erase.mp hz_mem).2).2
  exact hfree (embeds_crownHypergraph_of_degrees hr hlin heH hyx.symm hzx.symm hzy.symm
    hxe hye hze hdx hdy (hδ z))

/-- For `3 ≤ r`, every linear crown-free `r`-uniform hypergraph `H` on a finite vertex type `V`
satisfies `r * #H.edges ≤ (2 * r - 1) * |V|`. -/
theorem mul_card_edges_le_of_not_embeds_crownHypergraph {r : ℕ} (hr : 3 ≤ r) {V : Type*}
    [Fintype V] [DecidableEq V] {H : UniformHypergraph r V} (hlin : H.IsLinear)
    (hfree : ¬ (crownHypergraph r hr).Embeds H) :
    r * #H.edges ≤ (2 * r - 1) * Fintype.card V := by
  suffices key : ∀ m : ℕ, ∀ {W : Type 0} [Fintype W] [DecidableEq W] (G : UniformHypergraph r W),
      Fintype.card W + #G.edges = m → G.IsLinear → ¬ (crownHypergraph r hr).Embeds G →
      r * #G.edges ≤ (2 * r - 1) * Fintype.card W by
    let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let H0 : UniformHypergraph r (Fin (Fintype.card V)) := H.mapEquiv φ
    have hH0_lin : H0.IsLinear := (isLinear_mapEquiv φ H).mpr hlin
    have hH0_free : ¬ (crownHypergraph r hr).Embeds H0 := fun h ↦ by
      rcases embeds_iff.mp h with ⟨f, hf⟩
      exact hfree (((H.isoMapEquiv φ).symm.isInducedEmbed.isEmbed).comp hf).embeds
    have hres := key (Fintype.card V + #H0.edges) H0 (by rw [Fintype.card_fin]) hH0_lin hH0_free
    simpa [H0, card_edges_mapEquiv, Fintype.card_fin] using hres
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W _ _ G hm hGlin hGfree
    by_contra hcounter
    push Not at hcounter
    have hmin_vert : ∀ S : Finset W, #S < Fintype.card W → (G.restrict S).IsLinear →
        ¬ (crownHypergraph r hr).Embeds (G.restrict S) →
        r * #(G.restrict S).edges ≤ (2 * r - 1) * #S := by
      intro S hSlt hSlin hSfree
      have hSedges : #(G.restrict S).edges ≤ #G.edges := by
        rw [card_edges_restrict, edges_induce]
        exact card_filter_le _ _
      have hlt_m : Fintype.card ↥S + #(G.restrict S).edges < m := by
        rw [Fintype.card_coe]
        omega
      simpa [Fintype.card_coe] using ih _ hlt_m (G.restrict S) rfl hSlin hSfree
    have hmin_edge : ∀ G' : UniformHypergraph r W, G'.edges ⊂ G.edges → G'.IsLinear →
        ¬ (crownHypergraph r hr).Embeds G' →
        r * #G'.edges ≤ (2 * r - 1) * Fintype.card W := by
      intro G' hssub hG'lin hG'free
      have hlt_e : #G'.edges < #G.edges := card_lt_card hssub
      exact ih _ (by omega) G' rfl hG'lin hG'free
    have hδ : ∀ w : W, 2 ≤ G.degree w :=
      minDeg_ge_two_of_minimal_crown_counterexample hr hGlin hGfree hcounter hmin_vert
    obtain ⟨l, hl1, _, hedges, hTstar⟩ :=
      crownCappedTotal_ge_of_minimal_counterexample hr hGlin hGfree hcounter hmin_vert hmin_edge
    exact false_of_crownCappedTotal_ge hr hGlin hGfree hδ hl1 hedges hTstar

/-- For `3 ≤ r` and every `n : ℕ`, the linear Turán number of the `r`-uniform crown satisfies
`r * linearExtremalNumber (crownHypergraph r hr) n ≤ (2 * r - 1) * n` and
`linearExtremalNumber (crownHypergraph r hr) n ≤ (2 * r - 1) * n / r`. -/
theorem linearExtremalNumber_crownHypergraph_le {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    r * linearExtremalNumber (crownHypergraph r hr) n ≤ (2 * r - 1) * n ∧
      linearExtremalNumber (crownHypergraph r hr) n ≤ (2 * r - 1) * n / r := by
  have hnot_empty : ¬ (crownHypergraph r hr).Embeds (empty r (Fin n)) := by
    rw [embeds_crownHypergraph_iff hr isLinear_empty]
    simp
  rcases exists_isLinear_not_embeds_card_edges_eq_linearExtremalNumber hnot_empty with
    ⟨H, hlin, hfree, hEq⟩
  have hmul : r * linearExtremalNumber (crownHypergraph r hr) n ≤ (2 * r - 1) * n := by
    rw [← hEq]
    simpa [Fintype.card_fin] using mul_card_edges_le_of_not_embeds_crownHypergraph hr hlin hfree
  exact ⟨hmul, (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by simpa [mul_comm] using hmul)⟩

/-- Real-valued linear Turán upper bound for the `r`-uniform crown (`3 ≤ r`):
`(linearExtremalNumber (crownHypergraph r hr) n : ℝ) ≤ (2 * r - 1) * n / r`. -/
theorem linearExtremalNumber_crownHypergraph_real_le {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    (linearExtremalNumber (crownHypergraph r hr) n : ℝ) ≤ (2 * (r : ℝ) - 1) * n / r := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [le_div_iff₀ hrpos]
  have hnat : (r : ℝ) * linearExtremalNumber (crownHypergraph r hr) n ≤
      ((2 * r - 1 : ℕ) : ℝ) * (n : ℝ) := by
    exact_mod_cast (linearExtremalNumber_crownHypergraph_le hr n).1
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hnat
  linarith

/-- The `3`-uniform crown $E_4^3$ does not embed into the `7`-vertex Fano plane hypergraph
`fanoBIBDHypergraph`, since $E_4^3$ has `9` vertices across its three pairwise disjoint teeth. -/
theorem not_embeds_crownHypergraph_fanoBIBDHypergraph :
    ¬ (crownHypergraph 3 (by decide)).Embeds fanoBIBDHypergraph := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨φ, hφ⟩
  have hcard := Fintype.card_le_of_injective φ (isEmbed_iff.mp hφ).1
  revert hcard
  decide

/-- The `7`-edge Fano plane hypergraph witnesses
`7 ≤ linearExtremalNumber (crownHypergraph 3 (by decide)) 7`. -/
theorem seven_le_linearExtremalNumber_crownHypergraph :
    7 ≤ linearExtremalNumber (crownHypergraph 3 (by decide)) 7 := by
  have hle := card_edges_le_linearExtremalNumber not_embeds_crownHypergraph_fanoBIBDHypergraph
    isLinear_fanoBIBDHypergraph
  rwa [card_edges_fanoBIBDHypergraph] at hle

/-- Non-vacuity witness on the `7`-vertex, `7`-edge Fano plane hypergraph `fanoBIBDHypergraph`:
it is linear, crown-free, and satisfies
`3 * #fanoBIBDHypergraph.edges ≤ (2 * 3 - 1) * Fintype.card (Fin 7)`. -/
theorem fanoBIBDHypergraph_crown_bound_witness :
    fanoBIBDHypergraph.IsLinear ∧
      ¬ (crownHypergraph 3 (by decide)).Embeds fanoBIBDHypergraph ∧
      3 * #fanoBIBDHypergraph.edges ≤ (2 * 3 - 1) * Fintype.card (Fin 7) :=
  ⟨isLinear_fanoBIBDHypergraph, not_embeds_crownHypergraph_fanoBIBDHypergraph,
    mul_card_edges_le_of_not_embeds_crownHypergraph (by decide) isLinear_fanoBIBDHypergraph
      not_embeds_crownHypergraph_fanoBIBDHypergraph⟩

end CrownBound

end Papers.arxiv_2601_17325
