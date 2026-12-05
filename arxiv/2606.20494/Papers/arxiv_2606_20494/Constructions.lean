module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levente Bodnár, Jun Gao, Oleg Pikhurko,
   Mingyuan Rong, Shumin Sun, "Strong non-principality of positive codegree Turán density",
   arXiv:2606.20494, https://arxiv.org/abs/2606.20494. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20494.CoreExtension

/-!
# Explicit Hypergraph Constructions `H_r^k`, `Q_2^k`, and `D_r^k` (`arXiv:2606.20494`)

This module constructs the hypergraph families from Section 2 of
Bodnár–Gao–Pikhurko–Rong–Sun, *"Strong non-principality of positive codegree Turán density"*
(`arXiv:2606.20494`):

1. `hGraph` (`H_r^k`) and `hGraph_gammaPlus_and_not_isColorable` (`Corollary thm:H graph`):
   for every `r ≥ 1` and `k ≥ 2`, `H_r^k` is not `r`-colorable and satisfies
   `γ^+(H_r^k) = (r - 1) / r`.
2. `q2Graph` (`Q_2^k`): `2`-colorable (`q2Graph_isColorable_two`), embeds into `H_2^k`
   (`q2Graph_embeds_h2Graph`), and satisfies `γ^+(Q_2^k) = 1 / 2`
   (`Proposition pro:F graph`, `q2Graph_gammaPlus_eq_half`).
3. `rainbowPartite`: the balanced rainbow `m`-partite `k`-graph (`(e : Set (Fin n)).InjOn (· % m)`),
   with minimum positive codegree bound `rainbowPartite_minPosCodegree_ge`.
4. `dGraph` (`D_r^k`) and `le_gammaPlus_dGraph` (`Proposition pro:D graph`):
   for every `r ≥ 2` and `k ≥ 3`, `γ^+(D_r^k) ≥ (r - 2) / (k + r - 3)`.

## Main declarations

- `Papers.arxiv_2606_20494.hGraph`, `hGraph_gammaPlus_and_not_isColorable` (`thm:H graph`)
- `Papers.arxiv_2606_20494.q2Graph`, `q2GraphFin`, `q2Graph_embeds_h2Graph`,
  `q2Graph_isColorable_two`, `half_le_gammaPlus_q2Graph` (`pro:F graph`),
  `q2Graph_gammaPlus_eq_half`
- `Papers.arxiv_2606_20494.rainbowPartite`, `rainbowPartite_minPosCodegree_ge`
- `Papers.arxiv_2606_20494.dGraph`, `dGraphFin`, `le_gammaPlus_dGraph` (`pro:D graph`)
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2606_20494

/-! ### The family `H_r^k` (`Corollary thm:H graph`) -/

/-- The inductive `k`-uniform hypergraph `H_r^k` packaged with its vertex cardinality `Fin m`:
`H_1^k` is a single `k`-edge, `H_r^2 := K_{r+1}`, and `H_r^k := F(H_r^{k-1}, H_{r-1}^k)` for
`r ≥ 2`, `k ≥ 3`. -/
noncomputable def hGraph : (r k : ℕ) → Σ m : ℕ, UniformHypergraph k (Fin m)
  | 0, k => ⟨0, empty k (Fin 0)⟩
  | 1, k => ⟨k, complete k (Fin k)⟩
  | r + 2, k =>
      match k with
      | 0 => ⟨0, empty 0 (Fin 0)⟩
      | 1 => ⟨1, empty 1 (Fin 1)⟩
      | 2 => ⟨r + 3, complete 2 (Fin (r + 3))⟩
      | k + 3 =>
          let R := hGraph (r + 2) (k + 2)
          let H := hGraph (r + 1) (k + 3)
          let F := coreExtension (by omega : 1 ≤ k + 3) R.2 H.2
          ⟨Fintype.card (Fin R.1 ⊕ (↥R.2.edges × Fin H.1)), F.mapEquiv (Fintype.equivFin _)⟩

/-- Base case `r = 1`: `H_1^k` is the single `k`-edge `complete k (Fin k)`. -/
lemma hGraph_one (k : ℕ) : hGraph 1 k = ⟨k, complete k (Fin k)⟩ := by rw [hGraph]

/-- Base case `k = 2`, `r ≥ 2`: `H_r^2` is `K_{r+1}^{(2)}`. -/
lemma hGraph_add_two_two (r : ℕ) : hGraph (r + 2) 2 = ⟨r + 3, complete 2 (Fin (r + 3))⟩ := by
  rw [hGraph]

/-- Inductive step `r ≥ 2`, `k ≥ 3`: `H_r^k` is isomorphic to `coreExtension _ H_r^{k-1} H_{r-1}^k`.
-/
lemma hGraph_step_isIso {r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) :
    (coreExtension (by omega : 1 ≤ k) (hGraph r (k - 1)).2 (hGraph (r - 1) k).2).IsIso
      (hGraph r k).2 := by
  rcases r with _ | _ | r'
  · omega
  · omega
  · rcases k with _ | _ | _ | k'
    · omega
    · omega
    · omega
    · change (coreExtension _ (hGraph (r' + 2) (k' + 2)).2 (hGraph (r' + 1) (k' + 3)).2).IsIso
        (hGraph (r' + 2) (k' + 3)).2
      rw [hGraph]
      exact isIso_iff.mpr ⟨isoMapEquiv _ _⟩

private lemma complete_self_not_isColorable (k : ℕ) :
    ¬ (complete k (Fin k)).IsColorable 1 := by
  intro hc
  rcases isColorable_iff.mp hc with ⟨c, hprop⟩
  have huniv : (univ : Finset (Fin k)) ∈ (complete k (Fin k)).edges := by
    rw [mem_edges_complete, card_univ, Fintype.card_fin]
  rcases hprop univ huniv with ⟨u, _, v, _, huv⟩
  exact huv (Subsingleton.elim (c u) (c v))

private lemma singleMinPosCodegreeTuranDensity_complete_self (k : ℕ) :
    singleMinPosCodegreeTuranDensity (complete k (Fin k)) = 0 := by
  refine le_antisymm ?_ ((singleMinCodegreeTuranDensity_nonneg _).trans
    (singleMinCodegreeTuranDensity_le_singleMinPosCodegreeTuranDensity _))
  rw [singleMinPosCodegreeTuranDensity_def]
  refine minPosCodegreeTuranDensity_le_of_threshold le_rfl fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop 1] with n hn G hGfree
  have hnot_emb : ¬ (complete k (Fin k)).Embeds G := isFree_singletonFamily_iff.mp hGfree
  have hemp : G.edges = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro e heG
    have hecard : #e = k := G.edge_card e heG
    let σ := e.equivFinOfCardEq hecard
    refine hnot_emb (embeds_iff.mpr ⟨fun i ↦ (σ.symm i).1,
      isEmbed_iff.mpr ⟨fun i j hEq ↦ σ.symm.injective (Subtype.ext hEq),
        isHom_iff.mpr fun f hf ↦ ?_⟩⟩)
    have hf_univ : f = univ :=
      eq_univ_of_card f (by rw [Fintype.card_fin]; exact (complete k (Fin k)).edge_card f hf)
    have himg : f.image (fun i ↦ (σ.symm i).1) = e := by
      rw [hf_univ]
      ext x
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (σ.symm i).2, fun hx ↦ ⟨σ ⟨x, hx⟩, by simp⟩⟩
    rwa [himg]
  rw [minPosCodegree_eq_zero_iff.mpr hemp, Nat.cast_zero]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

private lemma complete_succ_not_isColorable {r : ℕ} :
    ¬ (complete 2 (Fin (r + 1))).IsColorable r := by
  intro hc
  rcases isColorable_iff.mp hc with ⟨c, hprop⟩
  obtain ⟨u, v, huv, hcu⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  have hedge : ({u, v} : Finset (Fin (r + 1))) ∈ (complete 2 (Fin (r + 1))).edges := by
    rw [mem_edges_complete, card_pair huv]
  rcases hprop {u, v} hedge with ⟨x, hx, y, hy, hxy⟩
  rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
  · exact hxy rfl
  · rw [mem_singleton.mp hy'] at hxy; exact hxy hcu
  · rw [mem_singleton.mp hx'] at hxy; exact hxy hcu.symm
  · rw [mem_singleton.mp hx', mem_singleton.mp hy'] at hxy; exact hxy rfl

/-- **Corollary (`thm:H graph`)**: for all integers `r ≥ 1` and `k ≥ 2`, `H_r^k` is not
`r`-colorable and satisfies `γ^+(H_r^k) = (r - 1) / r`. -/
theorem hGraph_gammaPlus_and_not_isColorable {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    ¬ (hGraph r k).2.IsColorable r ∧
      singleMinPosCodegreeTuranDensity (hGraph r k).2 = ((r : ℝ) - 1) / (r : ℝ) := by
  induction k, hk using Nat.le_induction generalizing r with
  | base =>
      rcases r with _ | _ | r'
      · omega
      · rw [hGraph_one]
        refine ⟨complete_self_not_isColorable 2, ?_⟩
        rw [singleMinPosCodegreeTuranDensity_complete_two (r := 1) le_rfl]
      · rw [hGraph_add_two_two]
        exact ⟨complete_succ_not_isColorable,
          singleMinPosCodegreeTuranDensity_complete_two (r := r' + 2) (by omega)⟩
  | succ k hk ihk =>
      induction r, hr using Nat.le_induction with
      | base =>
          rw [hGraph_one]
          refine ⟨complete_self_not_isColorable (k + 1), ?_⟩
          rw [singleMinPosCodegreeTuranDensity_complete_self (k + 1)]
          norm_num
      | succ r hr ihr =>
          have hR := ihk (by omega : 1 ≤ r + 1)
          have hH := ihr
          have hH_dens : singleMinPosCodegreeTuranDensity (hGraph r (k + 1)).2 =
              ((↑(r + 1) : ℝ) - 2) / ((↑(r + 1) : ℝ) - 1) := by
            rw [hH.2]; push_cast; congr 1 <;> ring
          have hstep := coreExtension_gammaPlus_eq (r := r + 1) (k := k + 1)
            (by omega) (by omega) hR.1 hH.1 hR.2 hH_dens
          have hiso := hGraph_step_isIso (r := r + 1) (k := k + 1) (by omega) (by omega)
          exact ⟨fun hcol ↦ hstep.1 ((IsColorable.congr hiso (r + 1)).mpr hcol),
            (singleMinPosCodegreeTuranDensity_congr hiso).symm.trans hstep.2⟩

/-! ### The `2`-colorable construction `Q_2^k` (`Proposition pro:F graph`) -/

/-- The `k`-uniform hypergraph `Q_2^k` (`k ≥ 3`): start from a core copy `Y` of `H_2^{k-1}`,
attach `k` new vertices `x_0^S, ..., x_{k-1}^S` forming a `k`-edge for every `(k - 1)`-edge `S` of
`Y`, and add only the two cone edges `S ∪ {x_0^S}` and `S ∪ {x_1^S}`. -/
noncomputable def q2Graph (k : ℕ) (hk : 3 ≤ k) :
    UniformHypergraph k (Fin (hGraph 2 (k - 1)).1 ⊕ (↥(hGraph 2 (k - 1)).2.edges × Fin k)) where
  edges :=
    ((univ : Finset ↥(hGraph 2 (k - 1)).2.edges).image fun S ↦
      insert (Sum.inr (S, ⟨0, by omega⟩)) (S.1.image Sum.inl)) ∪
    ((univ : Finset ↥(hGraph 2 (k - 1)).2.edges).image fun S ↦
      insert (Sum.inr (S, ⟨1, by omega⟩)) (S.1.image Sum.inl)) ∪
    ((univ : Finset ↥(hGraph 2 (k - 1)).2.edges).image fun S ↦
      (univ : Finset (Fin k)).image fun w ↦ Sum.inr (S, w))
  edge_card f hf := by
    rcases mem_union.mp hf with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · rcases mem_image.mp h1 with ⟨S, _, rfl⟩
        rw [card_insert_of_notMem (by simp), card_image_of_injective _ Sum.inl_injective,
          (hGraph 2 (k - 1)).2.edge_card S.1 S.2]
        omega
      · rcases mem_image.mp h2 with ⟨S, _, rfl⟩
        rw [card_insert_of_notMem (by simp), card_image_of_injective _ Sum.inl_injective,
          (hGraph 2 (k - 1)).2.edge_card S.1 S.2]
        omega
    · rcases mem_image.mp h3 with ⟨S, _, rfl⟩
      rw [card_image_of_injective _ fun _ _ h ↦ (Sum.inr.inj h |> Prod.ext_iff.mp).2,
        card_univ, Fintype.card_fin]

/-- Definitional unfolding of the edge set of `q2Graph`. -/
lemma q2Graph_def (k : ℕ) (hk : 3 ≤ k) :
    (q2Graph k hk).edges =
      ((univ : Finset ↥(hGraph 2 (k - 1)).2.edges).image fun S ↦
        insert (Sum.inr (S, ⟨0, by omega⟩)) (S.1.image Sum.inl)) ∪
      ((univ : Finset ↥(hGraph 2 (k - 1)).2.edges).image fun S ↦
        insert (Sum.inr (S, ⟨1, by omega⟩)) (S.1.image Sum.inl)) ∪
      ((univ : Finset ↥(hGraph 2 (k - 1)).2.edges).image fun S ↦
        (univ : Finset (Fin k)).image fun w ↦ Sum.inr (S, w)) := by rfl

/-- Membership characterization of edges in `q2Graph k hk`. -/
lemma mem_edges_q2Graph_iff {k : ℕ} (hk : 3 ≤ k)
    {e : Finset (Fin (hGraph 2 (k - 1)).1 ⊕ (↥(hGraph 2 (k - 1)).2.edges × Fin k))} :
    e ∈ (q2Graph k hk).edges ↔
      (∃ S : ↥(hGraph 2 (k - 1)).2.edges,
        e = insert (Sum.inr (S, ⟨0, by omega⟩)) (S.1.image Sum.inl)) ∨
      (∃ S : ↥(hGraph 2 (k - 1)).2.edges,
        e = insert (Sum.inr (S, ⟨1, by omega⟩)) (S.1.image Sum.inl)) ∨
      (∃ S : ↥(hGraph 2 (k - 1)).2.edges,
        e = (univ : Finset (Fin k)).image fun w ↦ Sum.inr (S, w)) := by
  simp only [q2Graph_def, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro ((⟨S, h⟩ | ⟨S, h⟩) | ⟨S, h⟩)
    · exact Or.inl ⟨S, h.symm⟩
    · exact Or.inr (Or.inl ⟨S, h.symm⟩)
    · exact Or.inr (Or.inr ⟨S, h.symm⟩)
  · rintro (⟨S, rfl⟩ | ⟨S, rfl⟩ | ⟨S, rfl⟩)
    · exact Or.inl (Or.inl ⟨S, rfl⟩)
    · exact Or.inl (Or.inr ⟨S, rfl⟩)
    · exact Or.inr ⟨S, rfl⟩

/-- `Fin`-indexed copy of `Q_2^k` for forbidden hypergraph family membership. -/
noncomputable def q2GraphFin (k : ℕ) (hk : 3 ≤ k) : Σ m : ℕ, UniformHypergraph k (Fin m) :=
  ⟨Fintype.card (Fin (hGraph 2 (k - 1)).1 ⊕ (↥(hGraph 2 (k - 1)).2.edges × Fin k)),
    (q2Graph k hk).mapEquiv (Fintype.equivFin _)⟩

/-- `q2Graph k hk` is isomorphic to `(q2GraphFin k hk).2`. -/
lemma q2Graph_isIso_q2GraphFin (k : ℕ) (hk : 3 ≤ k) :
    (q2Graph k hk).IsIso (q2GraphFin k hk).2 :=
  isIso_iff.mpr ⟨isoMapEquiv _ _⟩

/-- `Q_2^k` embeds as a subhypergraph of `H_2^k`. -/
theorem q2Graph_embeds_h2Graph {k : ℕ} (hk : 3 ≤ k) : (q2Graph k hk).Embeds (hGraph 2 k).2 := by
  rcases k with _ | _ | _ | k'
  · omega
  · omega
  · omega
  · have hiso := hGraph_step_isIso (r := 2) (k := k' + 3) (by omega) hk
    have hfst : (hGraph 1 (k' + 3)).1 = k' + 3 := congrArg Sigma.fst (hGraph_one (k' + 3))
    let castFin : Fin (k' + 3) ≃ Fin (hGraph 1 (k' + 3)).1 :=
      finCongr hfst.symm
    let g : Fin (hGraph 2 (k' + 2)).1 ⊕ (↥(hGraph 2 (k' + 2)).2.edges × Fin (k' + 3)) →
        Fin (hGraph 2 (k' + 2)).1 ⊕ (↥(hGraph 2 (k' + 2)).2.edges × Fin (hGraph 1 (k' + 3)).1) :=
      Sum.map id (Prod.map id castFin)
    have hginj : Function.Injective g := by
      rintro (u₁ | ⟨S₁, w₁⟩) (u₂ | ⟨S₂, w₂⟩) hEq
      · exact congrArg Sum.inl (Sum.inl.inj hEq)
      · exact absurd hEq Sum.inl_ne_inr
      · exact absurd hEq Sum.inr_ne_inl
      · rcases Prod.ext_iff.mp (Sum.inr.inj hEq) with ⟨rfl, hw⟩
        exact congrArg Sum.inr (Prod.ext rfl (castFin.injective hw))
    have hsub : (q2Graph (k' + 3) hk).Embeds
        (coreExtension (by omega : 1 ≤ k' + 3)
          (hGraph 2 (k' + 2)).2 (hGraph 1 (k' + 3)).2) := by
      refine embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
      rcases (mem_edges_q2Graph_iff hk).mp he with ⟨S, rfl⟩ | ⟨S, rfl⟩ | ⟨S, rfl⟩
      · have himg : (insert (Sum.inr (S, (⟨0, by omega⟩ : Fin (k' + 3))))
            (S.1.image Sum.inl)).image g =
            insert (Sum.inr (S, castFin ⟨0, by omega⟩)) (S.1.image Sum.inl) := by
          ext v; simp [g]
        rw [himg]
        exact coreExtension_cone_edge_mem _ _ _ S (castFin ⟨0, by omega⟩)
      · have himg : (insert (Sum.inr (S, (⟨1, by omega⟩ : Fin (k' + 3))))
            (S.1.image Sum.inl)).image g =
            insert (Sum.inr (S, castFin ⟨1, by omega⟩)) (S.1.image Sum.inl) := by
          ext v; simp [g]
        rw [himg]
        exact coreExtension_cone_edge_mem _ _ _ S (castFin ⟨1, by omega⟩)
      · have himg : ((univ : Finset (Fin (k' + 3))).image fun w ↦ Sum.inr (S, w)).image g =
            (univ : Finset (Fin (hGraph 1 (k' + 3)).1)).image fun w ↦ Sum.inr (S, w) := by
          ext v
          simp only [mem_image, mem_univ, true_and, g]
          constructor
          · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨castFin w, rfl⟩
          · rintro ⟨w, rfl⟩
            exact ⟨Sum.inr (S, castFin.symm w), ⟨castFin.symm w, rfl⟩, by simp⟩
        rw [himg]
        have huniv : (univ : Finset (Fin (hGraph 1 (k' + 3)).1)) ∈
            (hGraph 1 (k' + 3)).2.edges := by
          have h1 := hGraph_one (k' + 3)
          generalize hGraph 1 (k' + 3) = p at h1
          rcases p with ⟨m, H⟩
          cases h1
          exact mem_edges_complete.mpr (by rw [card_univ, Fintype.card_fin])
        exact coreExtension_copy_edge_mem _ _ _ S huniv
    exact hsub.trans (isIso_iff.mp hiso).some.isInducedEmbed.isEmbed.embeds

/-- Upper bound `γ^+(Q_2^k) ≤ 1 / 2`. -/
theorem q2Graph_gammaPlus_le_half {k : ℕ} (hk : 3 ≤ k) :
    singleMinPosCodegreeTuranDensity (q2Graph k hk) ≤ 1 / 2 := by
  have hle := singleMinPosCodegreeTuranDensity_mono_of_embeds (q2Graph_embeds_h2Graph hk)
  have hH := (hGraph_gammaPlus_and_not_isColorable (r := 2) (k := k) (by omega) (by omega)).2
  norm_num at hH
  linarith

/-- For `k ≥ 3`, `Q_2^k` is properly `2`-colorable. -/
theorem q2Graph_isColorable_two {k : ℕ} (hk : 3 ≤ k) : (q2Graph k hk).IsColorable 2 := by
  let c : Fin (hGraph 2 (k - 1)).1 ⊕ (↥(hGraph 2 (k - 1)).2.edges × Fin k) → Fin 2 :=
    Sum.elim (fun _ ↦ 0) fun p ↦ if p.2.val ≤ 1 then 1 else 0
  refine isColorable_iff.mpr ⟨c, fun e he ↦ ?_⟩
  rcases (mem_edges_q2Graph_iff hk).mp he with ⟨S, rfl⟩ | ⟨S, rfl⟩ | ⟨S, rfl⟩
  · have hS_pos : 0 < #S.1 := by
      rw [(hGraph 2 (k - 1)).2.edge_card S.1 S.2]; omega
    rcases card_pos.mp hS_pos with ⟨u, hu⟩
    refine ⟨Sum.inl u, mem_insert_of_mem (mem_image_of_mem _ hu),
      Sum.inr (S, ⟨0, by omega⟩), mem_insert_self _ _, ?_⟩
    simp [c]
  · have hS_pos : 0 < #S.1 := by
      rw [(hGraph 2 (k - 1)).2.edge_card S.1 S.2]; omega
    rcases card_pos.mp hS_pos with ⟨u, hu⟩
    refine ⟨Sum.inl u, mem_insert_of_mem (mem_image_of_mem _ hu),
      Sum.inr (S, ⟨1, by omega⟩), mem_insert_self _ _, ?_⟩
    simp [c]
  · refine ⟨Sum.inr (S, ⟨0, by omega⟩), mem_image_of_mem _ (mem_univ _),
      Sum.inr (S, ⟨2, by omega⟩), mem_image_of_mem _ (mem_univ _), ?_⟩
    simp [c]

/-- **Proposition (`pro:F graph`)**: for every `k ≥ 3`, `γ^+(Q_2^k) ≥ 1 / 2`. -/
theorem half_le_gammaPlus_q2Graph {k : ℕ} (hk : 3 ≤ k) :
    1 / 2 ≤ singleMinPosCodegreeTuranDensity (q2Graph k hk) := by
  rw [singleMinPosCodegreeTuranDensity_def]
  refine le_minPosCodegreeTuranDensity_of_seq fun ε hε ↦ ?_
  let n₀ : ℕ := max (2 * k) (Nat.ceil (((k : ℝ) + 1) / ε))
  have hn₀ : (k : ℝ) + 1 ≤ (n₀ : ℝ) * ε := (div_le_iff₀ hε).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right (2 * k) _)))
  refine (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩).frequently
  have h2k_le_n : 2 * k ≤ n := (le_max_left _ _).trans hn
  let A : Finset (Fin n) := univ.filter fun v ↦ v.val < n / 2
  let B : Finset (Fin n) := univ \ A
  have hA_card : #A = n / 2 := by
    rw [← Fintype.card_fin (n / 2), ← card_univ]
    symm
    refine card_bij (fun i _ ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.div_le_self n 2)⟩)
      (fun i _ ↦ mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
      (fun i j _ _ hEq ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) hEq)) (fun v hv ↦ ?_)
    have hv_lt : v.val < n / 2 := (mem_filter.mp hv).2
    exact ⟨⟨v.val, hv_lt⟩, mem_univ _, Fin.ext rfl⟩
  have hB_card : #B = n - n / 2 := by
    dsimp only [B]
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hA_card]
  let G : UniformHypergraph k (Fin n) :=
    ⟨(univ : Finset (Fin n)).powersetCard k |>.filter fun e ↦ #(e ∩ A) = 1,
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩
  have hG_mem : ∀ {e : Finset (Fin n)}, e ∈ G.edges ↔ #e = k ∧ #(e ∩ A) = 1 := fun {e} ↦ by
    simp [G, mem_filter, mem_powersetCard]
  have hG_free : G.IsFree (singletonFamily (q2Graph k hk)) := by
    rw [isFree_singletonFamily_iff]
    intro hemb
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    have hnot_col : ¬ (hGraph 2 (k - 1)).2.IsColorable 2 :=
      (hGraph_gammaPlus_and_not_isColorable (r := 2) (k := k - 1) (by omega) (by omega)).1
    let c : Fin (hGraph 2 (k - 1)).1 → Fin 2 :=
      fun u ↦ if f (Sum.inl u) ∈ A then 0 else 1
    have hnot_c : ¬ ∀ S ∈ (hGraph 2 (k - 1)).2.edges, ∃ u ∈ S, ∃ v ∈ S, c u ≠ c v := fun h ↦
      hnot_col (isColorable_iff.mpr ⟨c, h⟩)
    push Not at hnot_c
    rcases hnot_c with ⟨S, hSY, hmono⟩
    let S' : Finset (Fin n) := S.image (fun u ↦ f (Sum.inl u))
    let S_sub : ↥(hGraph 2 (k - 1)).2.edges := ⟨S, hSY⟩
    let x₁ : Fin n := f (Sum.inr (S_sub, ⟨0, by omega⟩))
    let x₂ : Fin n := f (Sum.inr (S_sub, ⟨1, by omega⟩))
    have hx₁₂ : x₁ ≠ x₂ := fun hEq ↦ by
      have hinj := hfinj hEq
      have h01 : (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ :=
        (Prod.ext_iff.mp (Sum.inr.inj hinj)).2
      have hval : (0 : ℕ) = 1 := congrArg Fin.val h01
      omega
    have hedge1 : insert x₁ S' ∈ G.edges := by
      have he1 : insert (Sum.inr (S_sub, ⟨0, by omega⟩)) (S.image Sum.inl) ∈ (q2Graph k hk).edges :=
        (mem_edges_q2Graph_iff hk).mpr (Or.inl ⟨S_sub, rfl⟩)
      have himg : (insert (Sum.inr (S_sub, ⟨0, by omega⟩)) (S.image Sum.inl)).image f =
          insert x₁ S' := by
        ext v; simp [x₁, S']
      exact himg ▸ (isHom_iff.mp hfhom) _ he1
    have hedge2 : insert x₂ S' ∈ G.edges := by
      have he2 : insert (Sum.inr (S_sub, ⟨1, by omega⟩)) (S.image Sum.inl) ∈ (q2Graph k hk).edges :=
        (mem_edges_q2Graph_iff hk).mpr (Or.inr (Or.inl ⟨S_sub, rfl⟩))
      have himg : (insert (Sum.inr (S_sub, ⟨1, by omega⟩)) (S.image Sum.inl)).image f =
          insert x₂ S' := by
        ext v; simp [x₂, S']
      exact himg ▸ (isHom_iff.mp hfhom) _ he2
    have hedge_copy : ((univ : Finset (Fin k)).image fun w ↦ f (Sum.inr (S_sub, w))) ∈ G.edges := by
      have he3 : ((univ : Finset (Fin k)).image fun w ↦ Sum.inr (S_sub, w)) ∈
          (q2Graph k hk).edges :=
        (mem_edges_q2Graph_iff hk).mpr (Or.inr (Or.inr ⟨S_sub, rfl⟩))
      have himg : ((univ : Finset (Fin k)).image fun w ↦ Sum.inr (S_sub, w)).image f =
          (univ : Finset (Fin k)).image fun w ↦ f (Sum.inr (S_sub, w)) := by
        ext v; simp
      exact himg ▸ (isHom_iff.mp hfhom) _ he3
    have hS'_card : #S' = k - 1 := by
      rw [card_image_of_injective _ (fun _ _ hEq ↦ Sum.inl.inj (hfinj hEq)),
        (hGraph 2 (k - 1)).2.edge_card S hSY]
    have hS'_inter_le : #(S' ∩ A) ≤ 1 := by
      have hsub : S' ∩ A ⊆ (insert x₁ S') ∩ A := fun z hz ↦
        mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
      exact (card_le_card hsub).trans_eq (hG_mem.mp hedge1).2
    have hS'_not_sub : ¬ S' ⊆ A := by
      intro hsub
      have hle : #S' ≤ 1 := by rwa [inter_eq_left.mpr hsub] at hS'_inter_le
      omega
    rcases Finset.not_subset.mp hS'_not_sub with ⟨y, hyS', hyA⟩
    rcases mem_image.mp hyS' with ⟨u₀, hu₀, rfl⟩
    have hS'_disj : S' ∩ A = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      rcases mem_inter.mp hz with ⟨hzS', hzA⟩
      rcases mem_image.mp hzS' with ⟨u, hu, rfl⟩
      have hcu : c u = c u₀ := hmono u hu u₀ hu₀
      simp only [c, hzA, hyA, ↓reduceIte] at hcu
      exact absurd (congrArg Fin.val hcu) (by decide)
    have hx₁A : x₁ ∈ A := by
      by_contra hx₁nA
      have hinter : (insert x₁ S') ∩ A = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro z hz
        rcases mem_inter.mp hz with ⟨hz_ins, hzA⟩
        rcases mem_insert.mp hz_ins with rfl | hzS'
        · exact hx₁nA hzA
        · exact (eq_empty_iff_forall_notMem.mp hS'_disj z) (mem_inter.mpr ⟨hzS', hzA⟩)
      have h1 := (hG_mem.mp hedge1).2
      rw [hinter, card_empty] at h1
      omega
    have hx₂A : x₂ ∈ A := by
      by_contra hx₂nA
      have hinter : (insert x₂ S') ∩ A = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro z hz
        rcases mem_inter.mp hz with ⟨hz_ins, hzA⟩
        rcases mem_insert.mp hz_ins with rfl | hzS'
        · exact hx₂nA hzA
        · exact (eq_empty_iff_forall_notMem.mp hS'_disj z) (mem_inter.mpr ⟨hzS', hzA⟩)
      have h1 := (hG_mem.mp hedge2).2
      rw [hinter, card_empty] at h1
      omega
    have hpair_sub : {x₁, x₂} ⊆
        ((univ : Finset (Fin k)).image fun w ↦ f (Sum.inr (S_sub, w))) ∩ A := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _), hx₁A⟩
      · rw [mem_singleton.mp hz']
        exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _), hx₂A⟩
    have h2_le : 2 ≤ #(((univ : Finset (Fin k)).image fun w ↦ f (Sum.inr (S_sub, w))) ∩ A) :=
      (card_pair hx₁₂).symm.trans_le (card_le_card hpair_sub)
    have h1_eq := (hG_mem.mp hedge_copy).2
    omega
  have hG_ne : G.edges.Nonempty := by
    let B₀ : Finset (Fin n) := (univ : Finset (Fin (k - 1))).image fun j ↦
      ⟨n / 2 + j.val, by have := j.isLt; omega⟩
    have hB₀_card : #B₀ = k - 1 := by
      rw [card_image_of_injective _ (fun a b hEq ↦ by
        simp only [Fin.mk.injEq] at hEq
        exact Fin.ext (by omega)), card_univ, Fintype.card_fin]
    have hB₀_sub : B₀ ⊆ B := fun v hv ↦ by
      rcases mem_image.mp hv with ⟨j, _, rfl⟩
      exact mem_sdiff.mpr ⟨mem_univ _, by simp [A]⟩
    let a₀ : Fin n := ⟨0, by omega⟩
    have ha₀A : a₀ ∈ A := mem_filter.mpr ⟨mem_univ _, by simp [a₀]; omega⟩
    have ha₀_notB₀ : a₀ ∉ B₀ := fun ha₀B ↦ (mem_sdiff.mp (hB₀_sub ha₀B)).2 ha₀A
    refine ⟨insert a₀ B₀, hG_mem.mpr ⟨?_, ?_⟩⟩
    · rw [card_insert_of_notMem ha₀_notB₀, hB₀_card]; omega
    · have hinter : (insert a₀ B₀) ∩ A = {a₀} := by
        ext v
        simp only [mem_inter, mem_insert, mem_singleton]
        refine ⟨fun ⟨hv, hvA⟩ ↦ hv.elim id fun hvB ↦ absurd hvA (mem_sdiff.mp (hB₀_sub hvB)).2, ?_⟩
        rintro rfl
        exact ⟨Or.inl rfl, ha₀A⟩
      rw [hinter, card_singleton]
  have hmin_ge : (n - n / 2) - (k - 2) ≤ G.minPosCodegree := by
    refine (le_minPosCodegree_iff_of_nonempty hG_ne).mpr fun S hS hSpos ↦ ?_
    rw [← G.card_neighborhood_eq_codegree (by omega) hS]
    rw [codegree_def] at hSpos
    rcases card_pos.mp hSpos with ⟨e, he⟩
    rcases mem_filter.mp he with ⟨heG, hSe⟩
    have hSeA : #(S ∩ A) ≤ 1 := by
      have hsub : S ∩ A ⊆ e ∩ A := fun z hz ↦
        mem_inter.mpr ⟨hSe (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
      exact (card_le_card hsub).trans_eq (hG_mem.mp heG).2
    by_cases hSA1 : #(S ∩ A) = 1
    · have hS_part : #(S ∩ A) + #(S ∩ B) = #S := by
        have hdisj : Disjoint (S ∩ A) (S ∩ B) := disjoint_left.mpr fun v h1 h2 ↦
          (Finset.mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        have hunion : (S ∩ A) ∪ (S ∩ B) = S := by
          ext v; simp only [mem_union, mem_inter, B, Finset.mem_sdiff, mem_univ, true_and]
          tauto
        rw [← card_union_of_disjoint hdisj, hunion]
      have hSB_card : #(S ∩ B) = k - 2 := by omega
      have hsub_nb : B \ S ⊆ G.neighborhood S := fun v hv ↦ by
        rcases Finset.mem_sdiff.mp hv with ⟨hvB, hvS⟩
        have hvA : v ∉ A := (Finset.mem_sdiff.mp hvB).2
        refine (G.mem_neighborhood_iff_insert (by omega) hS).mpr ⟨hvS, hG_mem.mpr ⟨?_, ?_⟩⟩
        · rw [card_insert_of_notMem hvS, hS]; omega
        · have hinter : (insert v S) ∩ A = S ∩ A := by
            ext x; simp only [mem_inter, mem_insert]
            exact ⟨fun ⟨hx, hxA⟩ ↦ ⟨hx.elim (fun h ↦ absurd (h ▸ hxA) hvA) id, hxA⟩,
              fun ⟨hxS, hxA⟩ ↦ ⟨Or.inr hxS, hxA⟩⟩
          rw [hinter, hSA1]
      have hcard_sdiff : #(B \ S) = (n - n / 2) - (k - 2) := by
        have heq : B \ S = B \ (S ∩ B) := by ext v; simp only [Finset.mem_sdiff, mem_inter]; tauto
        rw [heq, card_sdiff_of_subset inter_subset_right, hB_card, hSB_card]
      exact hcard_sdiff ▸ card_le_card hsub_nb
    · have hSA0 : S ∩ A = ∅ := by
        rw [← card_eq_zero]; omega
      have hsub_nb : A ⊆ G.neighborhood S := fun v hvA ↦ by
        have hvS : v ∉ S := fun hv ↦
          (eq_empty_iff_forall_notMem.mp hSA0 v) (mem_inter.mpr ⟨hv, hvA⟩)
        refine (G.mem_neighborhood_iff_insert (by omega) hS).mpr ⟨hvS, hG_mem.mpr ⟨?_, ?_⟩⟩
        · rw [card_insert_of_notMem hvS, hS]; omega
        · have hinter : (insert v S) ∩ A = {v} := by
            ext x; simp only [mem_inter, mem_insert, mem_singleton]
            refine ⟨fun ⟨hx, hxA⟩ ↦ hx.elim id fun hxS ↦
              absurd (mem_inter.mpr ⟨hxS, hxA⟩) (by rw [hSA0]; simp), ?_⟩
            rintro rfl
            exact ⟨Or.inl rfl, hvA⟩
          rw [hinter, card_singleton]
      have hle_half : (n - n / 2) - (k - 2) ≤ n / 2 := by omega
      exact hle_half.trans (hA_card ▸ card_le_card hsub_nb)
  refine ⟨G, hG_free, ?_⟩
  have hn_ge : (k : ℝ) + 1 ≤ (n : ℝ) * ε :=
    hn₀.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hε.le)
  have hdiv_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 :=
    (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self n 2)
  have hk2_le : k - 2 ≤ n - n / 2 := by omega
  have hreal1 : (n : ℝ) - ((n / 2 : ℕ) : ℝ) - ((k - 2 : ℕ) : ℝ) ≤ (G.minPosCodegree : ℝ) := by
    have := (by exact_mod_cast hmin_ge :
      (((n - n / 2) - (k - 2) : ℕ) : ℝ) ≤ (G.minPosCodegree : ℝ))
    rw [Nat.cast_sub hk2_le, Nat.cast_sub (Nat.div_le_self n 2)] at this
    exact this
  have hk2_real : ((k - 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 2
  linarith

/-- For every `k ≥ 3`, `γ^+(Q_2^k) = 1 / 2`. -/
theorem q2Graph_gammaPlus_eq_half {k : ℕ} (hk : 3 ≤ k) :
    singleMinPosCodegreeTuranDensity (q2Graph k hk) = 1 / 2 :=
  le_antisymm (q2Graph_gammaPlus_le_half hk) (half_le_gammaPlus_q2Graph hk)

/-! ### Balanced rainbow `m`-partite `k`-graphs and the `D_r^k` lower bound -/

/-- The balanced rainbow `m`-partite `k`-graph on `Fin n`: a `k`-subset belongs to its edge set
iff its elements occupy pairwise distinct residue classes modulo `m`. -/
def rainbowPartite (k m n : ℕ) : UniformHypergraph k (Fin n) where
  edges := (univ : Finset (Fin n)).powersetCard k |>.filter fun e ↦
    ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.val % m ≠ y.val % m
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Membership characterization for edges of `rainbowPartite k m n`. -/
lemma mem_edges_rainbowPartite_iff {k m n : ℕ} {e : Finset (Fin n)} :
    e ∈ (rainbowPartite k m n).edges ↔
      #e = k ∧ ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.val % m ≠ y.val % m := by
  simp [rainbowPartite, mem_filter, mem_powersetCard]

/-- Lower bound on the minimum positive codegree of `rainbowPartite k m n`: when `1 ≤ k ≤ m ≤ n`,
every `(k - 1)`-subset of positive codegree has codegree at least `(m - (k - 1)) * (n / m)`. -/
theorem rainbowPartite_minPosCodegree_ge {k m n : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    (rainbowPartite k m n).edges.Nonempty ∧
      (m - (k - 1)) * (n / m) ≤ (rainbowPartite k m n).minPosCodegree := by
  have hm_pos : 0 < m := by omega
  have hne : (rainbowPartite k m n).edges.Nonempty := by
    let e₀ : Finset (Fin n) := (univ : Finset (Fin k)).image fun i ↦
      ⟨i.val, lt_of_lt_of_le i.isLt (hkm.trans hmn)⟩
    refine ⟨e₀, mem_edges_rainbowPartite_iff.mpr ⟨?_, fun x hx y hy hxy ↦ ?_⟩⟩
    · rw [card_image_of_injective _ (fun a b hEq ↦ Fin.ext (by
        have := congrArg Fin.val hEq; omega)), card_univ, Fintype.card_fin]
    · rcases mem_image.mp hx with ⟨a, _, rfl⟩
      rcases mem_image.mp hy with ⟨b, _, rfl⟩
      have hab : a.val ≠ b.val := fun hEq ↦ hxy (Fin.ext hEq)
      have ha_mod : a.val % m = a.val := Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hkm)
      have hb_mod : b.val % m = b.val := Nat.mod_eq_of_lt (lt_of_lt_of_le b.isLt hkm)
      simpa [ha_mod, hb_mod] using hab
  refine ⟨hne, (le_minPosCodegree_iff_of_nonempty hne).mpr fun S hS hSpos ↦ ?_⟩
  rw [← (rainbowPartite k m n).card_neighborhood_eq_codegree hk hS]
  rw [codegree_def] at hSpos
  rcases card_pos.mp hSpos with ⟨e, he⟩
  rcases mem_filter.mp he with ⟨heR, hSe⟩
  let used : Finset (Fin m) := S.image fun x ↦ ⟨x.val % m, Nat.mod_lt _ hm_pos⟩
  let free : Finset (Fin m) := univ \ used
  have hused_le : #used ≤ k - 1 := card_image_le.trans_eq hS
  have hfree_ge : m - (k - 1) ≤ #free := by
    dsimp only [free]
    rw [card_sdiff_of_subset (subset_univ used), card_univ, Fintype.card_fin]
    exact Nat.sub_le_sub_left hused_le m
  let prodSet : Finset (Fin m × Fin (n / m)) := free ×ˢ univ
  have hsub : prodSet.card ≤ #((rainbowPartite k m n).neighborhood S) := by
    refine card_le_card_of_injOn
      (fun p ↦ ⟨p.2.val * m + p.1.val, by
        have h1 : (p.2.val + 1) * m ≤ (n / m) * m := Nat.mul_le_mul_right m p.2.isLt
        have h2 : p.2.val * m + p.1.val < (p.2.val + 1) * m := by
          have := p.1.isLt; rw [Nat.add_mul, one_mul]; omega
        exact lt_of_lt_of_le h2 (h1.trans (Nat.div_mul_le_self n m))⟩)
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ hEq ↦ ?_)
    · rcases mem_product.mp (mem_coe.mp hp) with ⟨hp_free, _⟩
      have hmod : (p.2.val * m + p.1.val) % m = p.1.val := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt p.1.isLt]
      have hp_not_used : p.1 ∉ used := (mem_sdiff.mp hp_free).2
      let v : Fin n := ⟨p.2.val * m + p.1.val, by
        have h1 : (p.2.val + 1) * m ≤ (n / m) * m := Nat.mul_le_mul_right m p.2.isLt
        have h2 : p.2.val * m + p.1.val < (p.2.val + 1) * m := by
          have := p.1.isLt; rw [Nat.add_mul, one_mul]; omega
        exact lt_of_lt_of_le h2 (h1.trans (Nat.div_mul_le_self n m))⟩
      have hvS : v ∉ S := fun hv ↦
        hp_not_used (mem_image.mpr ⟨v, hv, Fin.ext (by simpa [v] using hmod)⟩)
      refine mem_coe.mpr (((rainbowPartite k m n).mem_neighborhood_iff_insert hk hS).mpr
        ⟨hvS, mem_edges_rainbowPartite_iff.mpr ⟨by rw [card_insert_of_notMem hvS, hS]; omega, ?_⟩⟩)
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hxS <;> rcases mem_insert.mp hy with rfl | hyS
      · exact absurd rfl hxy
      · intro hmod_eq
        apply hp_not_used
        refine mem_image.mpr ⟨y, hyS, Fin.ext ?_⟩
        simpa [v, hmod] using hmod_eq.symm
      · intro hmod_eq
        apply hp_not_used
        refine mem_image.mpr ⟨x, hxS, Fin.ext ?_⟩
        simpa [v, hmod] using hmod_eq
      · exact (mem_edges_rainbowPartite_iff.mp heR).2 x (hSe hxS) y (hSe hyS) hxy
    · have hval : p₁.2.val * m + p₁.1.val = p₂.2.val * m + p₂.1.val := congrArg Fin.val hEq
      have hmod1 : (p₁.2.val * m + p₁.1.val) % m = p₁.1.val := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt p₁.1.isLt]
      have hmod2 : (p₂.2.val * m + p₂.1.val) % m = p₂.1.val := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt p₂.1.isLt]
      have hf1 : p₁.1 = p₂.1 := Fin.ext (by rw [← hmod1, ← hmod2, hval])
      have hdiv1 : (p₁.2.val * m + p₁.1.val) / m = p₁.2.val := by
        rw [mul_comm p₁.2.val m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt p₁.1.isLt, add_zero]
      have hdiv2 : (p₂.2.val * m + p₂.1.val) / m = p₂.2.val := by
        rw [mul_comm p₂.2.val m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt p₂.1.isLt, add_zero]
      have hf2 : p₁.2 = p₂.2 := Fin.ext (by rw [← hdiv1, ← hdiv2, hval])
      exact Prod.ext hf1 hf2
  calc (m - (k - 1)) * (n / m) ≤ #free * #(univ : Finset (Fin (n / m))) := by
        rw [card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ hfree_ge
    _ = prodSet.card := (card_product free univ).symm
    _ ≤ #((rainbowPartite k m n).neighborhood S) := hsub

/-- The `k`-uniform hypergraph `D_r^k` (`k ≥ 3`): vertex set `Fin (k - 2) ⊕ Fin r` (`Z ⊔ K`),
with edges `{Z ∪ W : W ∈ binom K 2}`. -/
def dGraph (r k : ℕ) (hk : 3 ≤ k) : UniformHypergraph k (Fin (k - 2) ⊕ Fin r) where
  edges := ((univ : Finset (Fin r)).powersetCard 2).image fun W ↦
    ((univ : Finset (Fin (k - 2))).image Sum.inl) ∪ (W.image Sum.inr)
  edge_card e he := by
    rcases mem_image.mp he with ⟨W, hW, rfl⟩
    have hdisj : Disjoint ((univ : Finset (Fin (k - 2))).image Sum.inl) (W.image Sum.inr) := by
      rw [disjoint_left]
      intro x hx hy
      rcases mem_image.mp hx with ⟨_, _, rfl⟩
      rcases mem_image.mp hy with ⟨_, _, hEq⟩
      exact Sum.inl_ne_inr hEq.symm
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin,
      (mem_powersetCard.mp hW).2]
    omega

/-- Definitional unfolding of the edge set of `dGraph`. -/
lemma dGraph_def (r k : ℕ) (hk : 3 ≤ k) :
    (dGraph r k hk).edges = ((univ : Finset (Fin r)).powersetCard 2).image fun W ↦
      ((univ : Finset (Fin (k - 2))).image Sum.inl) ∪ (W.image Sum.inr) := by rfl

/-- Membership characterization of edges in `dGraph r k hk`. -/
lemma mem_edges_dGraph_iff {r k : ℕ} (hk : 3 ≤ k) {e : Finset (Fin (k - 2) ⊕ Fin r)} :
    e ∈ (dGraph r k hk).edges ↔ ∃ W : Finset (Fin r), #W = 2 ∧
      e = ((univ : Finset (Fin (k - 2))).image Sum.inl) ∪ (W.image Sum.inr) := by
  simp only [dGraph_def, mem_image, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨W, hW, rfl⟩; exact ⟨W, hW, rfl⟩
  · rintro ⟨W, hW, rfl⟩; exact ⟨W, hW, rfl⟩

/-- `Fin`-indexed copy of `D_r^k` for forbidden hypergraph family membership. -/
noncomputable def dGraphFin (r k : ℕ) (hk : 3 ≤ k) : Σ m : ℕ, UniformHypergraph k (Fin m) :=
  ⟨Fintype.card (Fin (k - 2) ⊕ Fin r), (dGraph r k hk).mapEquiv (Fintype.equivFin _)⟩

/-- `dGraph r k hk` is isomorphic to `(dGraphFin r k hk).2`. -/
lemma dGraph_isIso_dGraphFin (r k : ℕ) (hk : 3 ≤ k) :
    (dGraph r k hk).IsIso (dGraphFin r k hk).2 :=
  isIso_iff.mpr ⟨isoMapEquiv _ _⟩

/-- Every pair of distinct vertices in `D_r^k` (`r ≥ 2`, `k ≥ 3`) lies in a common hyperedge
(`∂_2(D_r^k) = K_{k+r-2}`). -/
lemma dGraph_pair_mem_edge {r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k)
    {u v : Fin (k - 2) ⊕ Fin r} (huv : u ≠ v) :
    ∃ e ∈ (dGraph r k hk).edges, u ∈ e ∧ v ∈ e := by
  have hr_sub : ∃ i j : Fin r, i ≠ j :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by have hval : (0 : ℕ) = 1 := congrArg Fin.val h; omega⟩
  rcases u with a | i <;> rcases v with b | j
  · rcases hr_sub with ⟨i, j, hij⟩
    refine ⟨_, (mem_edges_dGraph_iff hk).mpr ⟨{i, j}, card_pair hij, rfl⟩,
      mem_union_left _ (mem_image_of_mem _ (mem_univ a)),
      mem_union_left _ (mem_image_of_mem _ (mem_univ b))⟩
  · have hj' : ∃ i' : Fin r, i' ≠ j := by
      rcases hr_sub with ⟨a₀, b₀, hab⟩
      by_cases h : a₀ = j
      · exact ⟨b₀, h ▸ hab.symm⟩
      · exact ⟨a₀, h⟩
    rcases hj' with ⟨i', hi'j⟩
    refine ⟨_, (mem_edges_dGraph_iff hk).mpr ⟨{i', j}, card_pair hi'j, rfl⟩,
      mem_union_left _ (mem_image_of_mem _ (mem_univ a)),
      mem_union_right _ (mem_image_of_mem _ (mem_insert_of_mem (mem_singleton_self j)))⟩
  · have hi' : ∃ j' : Fin r, i ≠ j' := by
      rcases hr_sub with ⟨a₀, b₀, hab⟩
      by_cases h : i = a₀
      · exact ⟨b₀, h ▸ hab⟩
      · exact ⟨a₀, h⟩
    rcases hi' with ⟨j', hij'⟩
    refine ⟨_, (mem_edges_dGraph_iff hk).mpr ⟨{i, j'}, card_pair hij', rfl⟩,
      mem_union_right _ (mem_image_of_mem _ (mem_insert_self i _)),
      mem_union_left _ (mem_image_of_mem _ (mem_univ b))⟩
  · have hij : i ≠ j := fun hEq ↦ huv (congrArg Sum.inr hEq)
    refine ⟨_, (mem_edges_dGraph_iff hk).mpr ⟨{i, j}, card_pair hij, rfl⟩,
      mem_union_right _ (mem_image_of_mem _ (mem_insert_self i _)),
      mem_union_right _ (mem_image_of_mem _ (mem_insert_of_mem (mem_singleton_self j)))⟩

/-- Every `D_r^k` (`r ≥ 2`, `k ≥ 3`) is absent from `rainbowPartite k m n` when
`0 < m < k - 2 + r`. -/
lemma not_dGraph_embeds_rainbowPartite {r k m n : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k)
    (hm_pos : 0 < m) (hm_lt : m < k - 2 + r) :
    ¬ (dGraph r k hk).Embeds (rainbowPartite k m n) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let col : Fin (k - 2) ⊕ Fin r → Fin m := fun z ↦ ⟨(f z).val % m, Nat.mod_lt _ hm_pos⟩
  have hcard_lt : Fintype.card (Fin m) < Fintype.card (Fin (k - 2) ⊕ Fin r) := by
    simpa [Fintype.card_sum, Fintype.card_fin] using hm_lt
  obtain ⟨u, v, huv, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt col hcard_lt
  obtain ⟨e, heD, hu, hv⟩ := dGraph_pair_mem_edge hr hk huv
  have heR : e.image f ∈ (rainbowPartite k m n).edges := (isHom_iff.mp hfhom) e heD
  have hmod : (f u).val % m = (f v).val % m := congrArg Fin.val hcol
  exact (mem_edges_rainbowPartite_iff.mp heR).2 (f u) (mem_image_of_mem f hu)
    (f v) (mem_image_of_mem f hv) (fun hEq ↦ huv (hfinj hEq)) hmod

/-- **Proposition (`pro:D graph`)**: for every `k ≥ 3` and `r ≥ 2`,
`γ^+(D_r^k) ≥ (r - 2) / (k + r - 3)`. -/
theorem le_gammaPlus_dGraph {r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) :
    ((r : ℝ) - 2) / ((k : ℝ) + (r : ℝ) - 3) ≤ singleMinPosCodegreeTuranDensity (dGraph r k hk) := by
  rcases eq_or_lt_of_le hr with rfl | hr3
  · have hzero : (((2 : ℕ) : ℝ) - 2) / ((k : ℝ) + ((2 : ℕ) : ℝ) - 3) = 0 := by norm_num
    rw [hzero]
    exact (singleMinCodegreeTuranDensity_nonneg _).trans
      (singleMinCodegreeTuranDensity_le_singleMinPosCodegreeTuranDensity _)
  · let m : ℕ := k + r - 3
    have hm_ge : k ≤ m := by dsimp only [m]; omega
    have hm_pos : 0 < m := by omega
    have hm_lt : m < k - 2 + r := by dsimp only [m]; omega
    rw [singleMinPosCodegreeTuranDensity_def]
    refine le_minPosCodegreeTuranDensity_of_seq fun ε hε ↦ ?_
    let n₀ : ℕ := max m (Nat.ceil (((r : ℝ) - 2) / ε))
    have hn₀ : (r : ℝ) - 2 ≤ (n₀ : ℝ) * ε := (div_le_iff₀ hε).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right m _)))
    refine (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩).frequently
    have hmn : m ≤ n := (le_max_left m _).trans hn
    refine ⟨rainbowPartite k m n, isFree_singletonFamily_iff.mpr
      (not_dGraph_embeds_rainbowPartite hr hk hm_pos hm_lt), ?_⟩
    have hmin_ge := (rainbowPartite_minPosCodegree_ge (by omega : 1 ≤ k) hm_ge hmn).2
    have hsub_eq : m - (k - 1) = r - 2 := by dsimp only [m]; omega
    rw [hsub_eq] at hmin_ge
    have hn_ge : (r : ℝ) - 2 ≤ (n : ℝ) * ε :=
      hn₀.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hε.le)
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hm_cast : (m : ℝ) = (k : ℝ) + (r : ℝ) - 3 := by
      dsimp only [m]
      have h1 : 3 ≤ k + r := by omega
      rw [Nat.cast_sub h1, Nat.cast_add]; norm_num
    have hdiv_gt : (n : ℝ) / (m : ℝ) - 1 < ((n / m : ℕ) : ℝ) := by
      have hlt : n < (n / m + 1) * m := by rw [mul_comm]; exact Nat.lt_mul_div_succ n hm_pos
      have hlt_real : (n : ℝ) < (((n / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hm_real_pos]
      exact hlt_real
    have hr2_real : (0 : ℝ) ≤ (r : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hmul_le : ((r : ℝ) - 2) * ((n : ℝ) / (m : ℝ) - 1) ≤
        ((rainbowPartite k m n).minPosCodegree : ℝ) := by
      have h1 : (((r - 2) * (n / m) : ℕ) : ℝ) ≤ ((rainbowPartite k m n).minPosCodegree : ℝ) := by
        exact_mod_cast hmin_ge
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat] at h1
      exact (mul_le_mul_of_nonneg_left hdiv_gt.le hr2_real).trans h1
    have hid : ((r : ℝ) - 2) * ((n : ℝ) / (m : ℝ) - 1) =
        (((r : ℝ) - 2) / (m : ℝ)) * (n : ℝ) - ((r : ℝ) - 2) := by ring
    rw [← hm_cast]
    linarith

end Papers.arxiv_2606_20494
