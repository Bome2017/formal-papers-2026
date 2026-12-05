module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeow Meng Chee, "A $G$-Invariant
   Erdős--Hanani Theorem with Applications to Optical Orthogonal and Constant-Weight Codes",
   arXiv:2610.10973, https://arxiv.org/abs/2610.10973. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.ChromaticIndex
public import Papers.arxiv_2610_10973.SeparationParameters

/-!
# Orbit Hypergraphs and Restricted Free `G`-Invariant Packings

Constructs the orbit hypergraph `orbitHypergraph` associated to any `G`-invariant family `F` of
`t`-separated `k`-subsets of a finite `G`-set `V`, together with the full orbit hypergraph
`fullOrbitHypergraph` on `tSeparatedFamily`. Vertices are `G`-orbits of free `t`-subsets of `V`,
and hyperedge indices are `G`-orbits of blocks in `F`, with incidence given by orbit shadows of
`t`-subsets.

All hypergraph constructions, counting identities, degree/codegree bounds, matching-to-packing
lifts, and concrete `ZMod 7` witnesses are proved under standard Lean axioms; the restricted
packing lower bound `le_freeInvariantPackingNumOn_of_restricted` invokes Kahn's asymptotic
chromatic index pillar (`MultiHypergraph.kahn_matching_card_ge`, derived from
`MultiHypergraph.kahn_chromaticIndex`).

## Main declarations

- `Papers.arxiv_2610_10973.tSeparatedFamily`, `Papers.arxiv_2610_10973.tSeparatedFamily_def`,
  `Papers.arxiv_2610_10973.mem_tSeparatedFamily_iff`,
  `Papers.arxiv_2610_10973.isInvariant_tSeparatedFamily`: the `G`-invariant family of all
  `t`-separated `k`-subsets of `V`.
- `Papers.arxiv_2610_10973.orbitHypergraph`, `Papers.arxiv_2610_10973.orbitHypergraph_verts`,
  `Papers.arxiv_2610_10973.orbitHypergraph_edges`,
  `Papers.arxiv_2610_10973.orbitHypergraph_inc_mk`,
  `Papers.arxiv_2610_10973.fullOrbitHypergraph`,
  `Papers.arxiv_2610_10973.fullOrbitHypergraph_def`: orbit multi-hypergraph construction and
  full `t`-separated specialization.
- `Papers.arxiv_2610_10973.card_orbitHypergraph_inc`,
  `Papers.arxiv_2610_10973.card_orbitHypergraph_inc_eq`,
  `Papers.arxiv_2610_10973.card_orbitHypergraph_edges_mul`,
  `Papers.arxiv_2610_10973.orbitHypergraph_degree_eq`,
  `Papers.arxiv_2610_10973.orbitHypergraph_degree_le`,
  `Papers.arxiv_2610_10973.orbitHypergraph_codegree_mk_le`,
  `Papers.arxiv_2610_10973.orbitHypergraph_codegree_le`: uniformity, edge count, degree, and
  codegree bounds for orbit hypergraphs.
- `Papers.arxiv_2610_10973.liftOrbitMatching`,
  `Papers.arxiv_2610_10973.liftOrbitMatching_def`,
  `Papers.arxiv_2610_10973.mem_liftOrbitMatching_iff`,
  `Papers.arxiv_2610_10973.isFreeInvariantTPacking_liftOrbitMatching`,
  `Papers.arxiv_2610_10973.card_liftOrbitMatching`: lifting a matching in `orbitHypergraph` to a
  free `G`-invariant `t`-packing.
- `Papers.arxiv_2610_10973.le_freeInvariantPackingNumOn_of_restricted`: asymptotic lower bound
  on the restricted free `G`-invariant packing number under degree and orbit-pair codegree bounds.
- `Papers.arxiv_2610_10973.isTSeparated_zmod_seven_triple`,
  `Papers.arxiv_2610_10973.orbitHypergraph_fano_witness`,
  `Papers.arxiv_2610_10973.not_isMatching_fullOrbitHypergraph_zmod_seven`: concrete Fano-plane
  matching and non-matching witnesses on `ZMod 7`.

## Source correspondence

- `G-invariant.tex` (`arXiv:2610.10973`), Section 4:
  definition of $\mathcal{H}_k$, `lem:matching-packing`, `prop:restricted`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_10973

open Finset MulAction MultiHypergraph
open scoped Finset Pointwise Multiplicative

private lemma quotient_mk_eq_iff {G α : Type*} [Group G] [MulAction G α] {a b : α} :
    (Quotient.mk'' a : MulAction.orbitRel.Quotient G α) = Quotient.mk'' b ↔
      ∃ g : G, g • b = a := by
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

private lemma quotient_mk_smul {G α : Type*} [Group G] [MulAction G α] (g : G) (a : α) :
    (Quotient.mk'' (g • a) : MulAction.orbitRel.Quotient G α) = Quotient.mk'' a :=
  MulAction.orbitRel.Quotient.quotient_smul_eq

/-- The `G`-invariant family of all `t`-separated `k`-element subsets of `V`. -/
noncomputable def tSeparatedFamily (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (k t : ℕ) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun B ↦ IsTSeparated G t B) (Classical.decPred _)
    ((univ : Finset V).powersetCard k)

/-- Definitional unfolding of `tSeparatedFamily`. -/
lemma tSeparatedFamily_def (G V : Type*) [Group G] [Fintype V] [DecidableEq V] [MulAction G V]
    (k t : ℕ) :
    tSeparatedFamily G V k t =
      @Finset.filter (Finset V) (fun B ↦ IsTSeparated G t B) (Classical.decPred _)
        ((univ : Finset V).powersetCard k) := by rfl

/-- Membership characterization for `tSeparatedFamily`. -/
@[simp, grind =]
lemma mem_tSeparatedFamily_iff {G V : Type*} [Group G] [Fintype V] [DecidableEq V] [MulAction G V]
    {k t : ℕ} {B : Finset V} :
    B ∈ tSeparatedFamily G V k t ↔ #B = k ∧ IsTSeparated G t B := by
  rw [tSeparatedFamily_def, @Finset.mem_filter _ _ (Classical.decPred _), mem_powersetCard]
  exact ⟨fun ⟨⟨_, hc⟩, hsep⟩ ↦ ⟨hc, hsep⟩, fun ⟨hc, hsep⟩ ↦ ⟨⟨subset_univ _, hc⟩, hsep⟩⟩

/-- `tSeparatedFamily G V k t` is `G`-invariant. -/
lemma isInvariant_tSeparatedFamily (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] (k t : ℕ) : (tSeparatedFamily G V k t).IsInvariant G := fun g B hB ↦ by
  rw [mem_tSeparatedFamily_iff] at hB ⊢
  exact ⟨by rw [card_smul_finset, hB.1], hB.2.smul g⟩

section OrbitHypergraphDef

variable {G V : Type*} [Group G] [Fintype V] [DecidableEq V] [MulAction G V]

/-- The *orbit hypergraph* `orbitHypergraph` associated to a `G`-invariant family `F` of
`t`-separated `k`-subsets of `V` (`t ≤ k`): its vertices are `G`-orbits of free `t`-subsets of
`V`, its hyperedges are `G`-orbits of blocks `B ∈ F`, and the incidence set of `[B]` is
`{[T] | T ⊆ B, #T = t}`. -/
noncomputable def orbitHypergraph {k t : ℕ} (_htk : t ≤ k) {F : Finset (Finset V)}
    (hF_inv : F.IsInvariant G) (_hF_card : ∀ B ∈ F, #B = k)
    (hF_sep : ∀ B ∈ F, IsTSeparated G t B) :
    MultiHypergraph (MulAction.orbitRel.Quotient G (Finset V))
      (MulAction.orbitRel.Quotient G (Finset V)) where
  verts := @Finset.image (Finset V) (MulAction.orbitRel.Quotient G (Finset V)) (Classical.decEq _)
    Quotient.mk'' (@Finset.filter (Finset V) (fun T ↦ MulAction.stabilizer G T = ⊥)
      (Classical.decPred _) ((Finset.univ : Finset V).powersetCard t))
  edges := @Finset.image (Finset V) (MulAction.orbitRel.Quotient G (Finset V)) (Classical.decEq _)
    Quotient.mk'' F
  inc e := Quotient.liftOn' e (fun B ↦ if B ∈ F then
      @Finset.image (Finset V) (MulAction.orbitRel.Quotient G (Finset V)) (Classical.decEq _)
        Quotient.mk'' (B.powersetCard t) else ∅) (fun B₁ B₂ hrel ↦ by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)
      have hiff : g • B₂ ∈ F ↔ B₂ ∈ F :=
        ⟨fun h ↦ by simpa using hF_inv.smul_mem g⁻¹ h, fun h ↦ hF_inv.smul_mem g h⟩
      have himg :
          @Finset.image (Finset V) (MulAction.orbitRel.Quotient G (Finset V)) (Classical.decEq _)
              Quotient.mk'' ((g • B₂).powersetCard t) =
            @Finset.image (Finset V) (MulAction.orbitRel.Quotient G (Finset V))
              (Classical.decEq _) Quotient.mk'' (B₂.powersetCard t) := by
        classical
        ext q; simp only [Finset.mem_image, Finset.mem_powersetCard]; constructor
        · rintro ⟨T, ⟨hTB, hTc⟩, rfl⟩
          exact ⟨g⁻¹ • T, ⟨(Finset.smul_finset_subset_smul_finset_iff (a := g)).mp
            (by simpa using hTB), by rw [Finset.card_smul_finset, hTc]⟩,
            MulAction.orbitRel.Quotient.quotient_smul_eq⟩
        · rintro ⟨T, ⟨hTB, hTc⟩, rfl⟩
          exact ⟨g • T, ⟨Finset.smul_finset_subset_smul_finset_iff.mpr hTB,
            by rw [Finset.card_smul_finset, hTc]⟩, MulAction.orbitRel.Quotient.quotient_smul_eq⟩
      by_cases hB₂ : B₂ ∈ F
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hB₂) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hB₂ h, himg]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hB₂,
          ite_eq_right_iff.mpr fun h ↦ absurd h hB₂])
  inc_subset_verts e he := by
    induction e using Quotient.inductionOn' with | _ B =>
    intro v hv
    rw [@Finset.mem_image _ _ (Classical.decEq _)] at he; rcases he with ⟨B₀, hB₀, hB₀B⟩
    rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hB₀B
    obtain ⟨g, hg⟩ := hB₀B
    have hB : B ∈ F := (by rw [← hg, inv_smul_smul] : g⁻¹ • B₀ = B) ▸ hF_inv.smul_mem g⁻¹ hB₀
    change v ∈ Quotient.liftOn' (Quotient.mk'' B) _ _ at hv
    rw [Quotient.liftOn'_mk'', ite_eq_left_iff.mpr fun h ↦ absurd hB h,
      @Finset.mem_image _ _ (Classical.decEq _)] at hv
    rcases hv with ⟨T, hT, rfl⟩; rw [Finset.mem_powersetCard] at hT
    exact (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨T,
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hT.2⟩, (hF_sep B hB).stabilizer_subset_eq_bot hT.1 hT.2⟩, rfl⟩
  inc_eq_empty_of_notMem e he := by
    induction e using Quotient.inductionOn' with | _ B =>
    rw [Quotient.liftOn'_mk'', ite_eq_right_iff.mpr fun h ↦ absurd
      ((@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mpr ⟨B, h, rfl⟩) he]

section OrbitHypergraphAPI

variable {k t : ℕ} (htk : t ≤ k) {F : Finset (Finset V)} (hF_inv : F.IsInvariant G)
  (hF_card : ∀ B ∈ F, #B = k) (hF_sep : ∀ B ∈ F, IsTSeparated G t B)

/-- The vertex set of `orbitHypergraph` consists of all `G`-orbits of free `t`-subsets of `V`. -/
@[simp, grind =]
lemma orbitHypergraph_verts :
    (orbitHypergraph htk hF_inv hF_card hF_sep).verts =
      @Finset.image (Finset V) (MulAction.orbitRel.Quotient G (Finset V)) (Classical.decEq _)
        Quotient.mk'' (@Finset.filter (Finset V) (fun T ↦ MulAction.stabilizer G T = ⊥)
          (Classical.decPred _) ((Finset.univ : Finset V).powersetCard t)) := by rfl

/-- The hyperedge set of `orbitHypergraph` consists of all `G`-orbits of blocks in `F`. -/
@[simp, grind =]
lemma orbitHypergraph_edges :
    (orbitHypergraph htk hF_inv hF_card hF_sep).edges =
      @Finset.image (Finset V) (MulAction.orbitRel.Quotient G (Finset V)) (Classical.decEq _)
        Quotient.mk'' F := by rfl

/-- Incidence evaluation of `orbitHypergraph` on an orbit class `Quotient.mk'' B`. -/
@[simp, grind =]
lemma orbitHypergraph_inc_mk (B : Finset V) :
    (orbitHypergraph htk hF_inv hF_card hF_sep).inc (Quotient.mk'' B) =
      if B ∈ F then
        @Finset.image (Finset V) (MulAction.orbitRel.Quotient G (Finset V)) (Classical.decEq _)
          Quotient.mk'' (B.powersetCard t)
      else ∅ := by rfl

private lemma mem_orbitHypergraph_edges_iff {e : MulAction.orbitRel.Quotient G (Finset V)} :
    e ∈ (orbitHypergraph htk hF_inv hF_card hF_sep).edges ↔ ∃ B ∈ F, Quotient.mk'' B = e := by
  rw [orbitHypergraph_edges, @Finset.mem_image _ _ (Classical.decEq _)]

private lemma mem_orbitHypergraph_inc_mk_iff {B : Finset V}
    {v : MulAction.orbitRel.Quotient G (Finset V)} :
    v ∈ (orbitHypergraph htk hF_inv hF_card hF_sep).inc (Quotient.mk'' B) ↔
      B ∈ F ∧ ∃ T ∈ B.powersetCard t, Quotient.mk'' T = v := by
  rw [orbitHypergraph_inc_mk]
  by_cases hB : B ∈ F
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hB h, @Finset.mem_image _ _ (Classical.decEq _)]
    exact ⟨fun h ↦ ⟨hB, h⟩, fun h ↦ h.2⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hB]
    exact ⟨fun h ↦ False.elim (Finset.notMem_empty _ h), fun h ↦ False.elim (hB h.1)⟩

/-- An orbit `Quotient.mk'' B` belongs to `(orbitHypergraph ...).edges` iff `B ∈ F`. -/
lemma mem_orbitHypergraph_edges_mk_iff {B : Finset V} :
    Quotient.mk'' B ∈ (orbitHypergraph htk hF_inv hF_card hF_sep).edges ↔ B ∈ F := by
  rw [mem_orbitHypergraph_edges_iff]
  refine ⟨fun ⟨B₀, hB₀, hEq⟩ ↦ ?_, fun hB ↦ ⟨B, hB, rfl⟩⟩
  obtain ⟨g, hg⟩ := quotient_mk_eq_iff.mp hEq
  exact (by rw [← hg, inv_smul_smul] : g⁻¹ • B₀ = B) ▸ hF_inv.smul_mem g⁻¹ hB₀

/-- Membership characterization for `(orbitHypergraph ...).verts`. -/
lemma mem_orbitHypergraph_verts_iff {v : MulAction.orbitRel.Quotient G (Finset V)} :
    v ∈ (orbitHypergraph htk hF_inv hF_card hF_sep).verts ↔
      ∃ T ∈ (Finset.univ : Finset V).powersetCard t,
        MulAction.stabilizer G T = ⊥ ∧ Quotient.mk'' T = v := by
  rw [orbitHypergraph_verts, @Finset.mem_image _ _ (Classical.decEq _)]
  exact ⟨fun ⟨T, hT, hEq⟩ ↦ by
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hT; exact ⟨T, hT.1, hT.2, hEq⟩,
    fun ⟨T, hT, hs, hEq⟩ ↦
      ⟨T, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hT, hs⟩, hEq⟩⟩

end OrbitHypergraphAPI

section OrbitHypergraphCounting

variable {k t : ℕ} {htk : t ≤ k} {F : Finset (Finset V)} {hF_inv : F.IsInvariant G}
  {hF_card : ∀ B ∈ F, #B = k} {hF_sep : ∀ B ∈ F, IsTSeparated G t B}

/-- Every hyperedge `[B]` (`B ∈ F`) in `orbitHypergraph` has cardinality `k.choose t`. -/
theorem card_orbitHypergraph_inc {B : Finset V} (hB : B ∈ F) :
    #((orbitHypergraph htk hF_inv hF_card hF_sep).inc (Quotient.mk'' B)) = k.choose t := by
  rw [orbitHypergraph_inc_mk, ite_eq_left_iff.mpr fun h ↦ absurd hB h,
    @Finset.card_image_of_injOn _ _ (B.powersetCard t) Quotient.mk'' (Classical.decEq _)]
  · rw [Finset.card_powersetCard, hF_card B hB]
  · intro T₁ hT₁ T₂ hT₂ hEq; rw [Finset.mem_coe, Finset.mem_powersetCard] at hT₁ hT₂
    obtain ⟨g, hg⟩ := quotient_mk_eq_iff.mp hEq; by_contra hne
    exact (hF_sep B hB).not_orbitRel_of_ne hT₂.1 hT₁.1 hT₁.2 (Ne.symm hne) g hg

/-- Every active hyperedge `e ∈ H.edges` in `orbitHypergraph` has cardinality `k.choose t`. -/
theorem card_orbitHypergraph_inc_eq {e : MulAction.orbitRel.Quotient G (Finset V)}
    (he : e ∈ (orbitHypergraph htk hF_inv hF_card hF_sep).edges) :
    #((orbitHypergraph htk hF_inv hF_card hF_sep).inc e) = k.choose t := by
  rcases (mem_orbitHypergraph_edges_iff htk hF_inv hF_card hF_sep).mp he with ⟨B, hB, rfl⟩
  exact card_orbitHypergraph_inc hB

/-- Edge-orbit counting identity: `#(orbitHypergraph ...).edges * Fintype.card G = #F`. -/
theorem card_orbitHypergraph_edges_mul [Fintype G] :
    #(orbitHypergraph htk hF_inv hF_card hF_sep).edges * Fintype.card G = #F := by
  classical
  let H := orbitHypergraph htk hF_inv hF_card hF_sep
  have hfib : ∀ e ∈ H.edges, #(F.filter (fun B ↦ Quotient.mk'' B = e)) = Fintype.card G := by
    intro e he
    rcases (mem_orbitHypergraph_edges_iff htk hF_inv hF_card hF_sep).mp he with ⟨B₀, hB₀, rfl⟩
    have hstab : MulAction.stabilizer G B₀ = ⊥ :=
      (hF_sep B₀ hB₀).stabilizer_eq_bot (htk.trans_eq (hF_card B₀ hB₀).symm)
    rw [← Finset.card_univ (α := G)]; symm
    refine Finset.card_nbij (fun g : G ↦ g • B₀) (fun g _ ↦ by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨hF_inv.smul_mem g hB₀, quotient_mk_smul g B₀⟩)
      (fun g₁ _ g₂ _ heq ↦ ?_) (fun B hB ↦ ?_)
    · dsimp only at heq
      have hmem : g₂⁻¹ * g₁ ∈ MulAction.stabilizer G B₀ := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, heq, inv_smul_smul]
      rw [hstab, Subgroup.mem_bot, inv_mul_eq_one] at hmem; exact hmem.symm
    · rw [Finset.mem_coe, Finset.mem_filter] at hB
      obtain ⟨g, hg⟩ := quotient_mk_eq_iff.mp hB.2
      exact ⟨g, Finset.mem_coe.mpr (Finset.mem_univ g), hg⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := (Quotient.mk'' : Finset V → _))
    (s := F) (t := H.edges) fun B hB ↦
      (mem_orbitHypergraph_edges_mk_iff htk hF_inv hF_card hF_sep).mpr hB
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum; exact hsum.symm

/-- Exact vertex degree formula in `orbitHypergraph`: for any `t`-subset `T`,
`(orbitHypergraph ...).degree (Quotient.mk'' T) = #(F.filter (T ⊆ ·))`. -/
theorem orbitHypergraph_degree_eq {T : Finset V} (hT : #T = t) :
    (orbitHypergraph htk hF_inv hF_card hF_sep).degree (Quotient.mk'' T) =
      #(F.filter (T ⊆ ·)) := by
  classical
  let H := orbitHypergraph htk hF_inv hF_card hF_sep
  rw [H.degree_def]; symm
  refine Finset.card_bij (fun B _ ↦ Quotient.mk'' B) (fun B hB ↦ ?_) (fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_)
    (fun e he ↦ ?_)
  · rw [Finset.mem_filter] at hB; rw [mem_incEdges_iff]
    exact ⟨(mem_orbitHypergraph_edges_mk_iff htk hF_inv hF_card hF_sep).mpr hB.1,
      (mem_orbitHypergraph_inc_mk_iff htk hF_inv hF_card hF_sep).mpr
        ⟨hB.1, T, Finset.mem_powersetCard.mpr ⟨hB.2, hT⟩, rfl⟩⟩
  · rw [Finset.mem_filter] at hB₁ hB₂; obtain ⟨g, hg⟩ := quotient_mk_eq_iff.mp hEq
    obtain rfl : g = 1 := (hF_sep B₂ hB₂.1).eq_one_of_subset_smul hB₂.2 hT (hg ▸ hB₁.2)
    rw [one_smul] at hg; exact hg.symm
  · rw [mem_incEdges_iff] at he; rcases he with ⟨he_edge, he_inc⟩
    rcases (mem_orbitHypergraph_edges_iff htk hF_inv hF_card hF_sep).mp he_edge with
      ⟨B₀, hB₀, rfl⟩
    obtain ⟨-, T', hT', hEq⟩ :=
      (mem_orbitHypergraph_inc_mk_iff htk hF_inv hF_card hF_sep).mp he_inc
    obtain ⟨g, hg⟩ := quotient_mk_eq_iff.mp hEq
    have hTsub : T ⊆ g⁻¹ • B₀ := by
      have hgT : g • T ⊆ B₀ := hg ▸ (Finset.mem_powersetCard.mp hT').1
      rwa [← Finset.smul_finset_subset_smul_finset_iff (a := g), smul_inv_smul]
    exact ⟨g⁻¹ • B₀, Finset.mem_filter.mpr ⟨hF_inv.smul_mem g⁻¹ hB₀, hTsub⟩,
      quotient_mk_smul g⁻¹ B₀⟩

/-- Vertex degree upper bound in `orbitHypergraph` transferred from `t`-subset containment counts
in `F`. -/
theorem orbitHypergraph_degree_le {D : ℝ}
    (hdeg : ∀ T ∈ (Finset.univ : Finset V).powersetCard t, (#(F.filter (T ⊆ ·)) : ℝ) ≤ D)
    {v : MulAction.orbitRel.Quotient G (Finset V)}
    (hv : v ∈ (orbitHypergraph htk hF_inv hF_card hF_sep).verts) :
    ((orbitHypergraph htk hF_inv hF_card hF_sep).degree v : ℝ) ≤ D := by
  obtain ⟨T, hT, -, rfl⟩ := (mem_orbitHypergraph_verts_iff htk hF_inv hF_card hF_sep).mp hv
  rw [orbitHypergraph_degree_eq (Finset.mem_powersetCard.mp hT).2]; exact hdeg T hT

/-- Pair codegree upper bound in `orbitHypergraph` at representatives `T, S`:
`codegree ⟦T⟧ ⟦S⟧ ≤ #(F.filter (fun B ↦ T ⊆ B ∧ ∃ g : G, g • S ⊆ B))`. -/
theorem orbitHypergraph_codegree_mk_le [Fintype G] (T S : Finset V) :
    (orbitHypergraph htk hF_inv hF_card hF_sep).codegree (Quotient.mk'' T) (Quotient.mk'' S) ≤
      #(F.filter (fun B ↦ T ⊆ B ∧ ∃ g : G, g • S ⊆ B)) := by
  classical
  let H := orbitHypergraph htk hF_inv hF_card hF_sep
  let A := F.filter (fun B ↦ T ⊆ B ∧ ∃ g : G, g • S ⊆ B)
  let C := @Finset.filter _ (fun e ↦ Quotient.mk'' T ∈ H.inc e ∧ Quotient.mk'' S ∈ H.inc e)
    (Classical.decPred _) H.edges
  have hsub : C ⊆ A.image Quotient.mk'' := by
    intro e he; rw [@Finset.mem_filter _ _ (Classical.decPred _)] at he
    rcases he with ⟨he_edge, heT, heS⟩
    rcases (mem_orbitHypergraph_edges_iff htk hF_inv hF_card hF_sep).mp he_edge with
      ⟨B₀, hB₀, rfl⟩
    obtain ⟨-, T', hT', hEqT⟩ := (mem_orbitHypergraph_inc_mk_iff htk hF_inv hF_card hF_sep).mp heT
    obtain ⟨g₁, hg₁⟩ := quotient_mk_eq_iff.mp hEqT
    let B := g₁⁻¹ • B₀
    have hTB : T ⊆ B := by
      have hgT : g₁ • T ⊆ B₀ := hg₁ ▸ (Finset.mem_powersetCard.mp hT').1
      rwa [← Finset.smul_finset_subset_smul_finset_iff (a := g₁), smul_inv_smul]
    rw [← quotient_mk_smul g₁⁻¹ B₀] at heS
    obtain ⟨-, S', hS', hEqS⟩ := (mem_orbitHypergraph_inc_mk_iff htk hF_inv hF_card hF_sep).mp heS
    obtain ⟨g₂, hg₂⟩ := quotient_mk_eq_iff.mp hEqS
    exact Finset.mem_image.mpr ⟨B, by
      rw [Finset.mem_filter]
      exact ⟨hF_inv.smul_mem g₁⁻¹ hB₀, hTB, g₂, hg₂ ▸ (Finset.mem_powersetCard.mp hS').1⟩,
      quotient_mk_smul g₁⁻¹ B₀⟩
  rw [H.codegree_def]; exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Distinct-vertex codegree upper bound in `orbitHypergraph` transferred from orbit-pair
containment bounds on `F`. -/
theorem orbitHypergraph_codegree_le [Fintype G] {C : ℝ}
    (hcodeg : ∀ T ∈ (Finset.univ : Finset V).powersetCard t,
      ∀ S ∈ (Finset.univ : Finset V).powersetCard t,
      (∀ g : G, g • S ≠ T) → (#(F.filter (fun B ↦ T ⊆ B ∧ ∃ g : G, g • S ⊆ B)) : ℝ) ≤ C)
    {u v : MulAction.orbitRel.Quotient G (Finset V)}
    (hu : u ∈ (orbitHypergraph htk hF_inv hF_card hF_sep).verts)
    (hv : v ∈ (orbitHypergraph htk hF_inv hF_card hF_sep).verts) (huv : u ≠ v) :
    ((orbitHypergraph htk hF_inv hF_card hF_sep).codegree u v : ℝ) ≤ C := by
  obtain ⟨T, hT, -, rfl⟩ := (mem_orbitHypergraph_verts_iff htk hF_inv hF_card hF_sep).mp hu
  obtain ⟨S, hS, -, rfl⟩ := (mem_orbitHypergraph_verts_iff htk hF_inv hF_card hF_sep).mp hv
  have horb : ∀ g : G, g • S ≠ T := fun g hg ↦ huv (by rw [← hg, quotient_mk_smul])
  exact (Nat.cast_le.mpr (orbitHypergraph_codegree_mk_le (htk := htk) (hF_inv := hF_inv)
    (hF_card := hF_card) (hF_sep := hF_sep) T S)).trans (hcodeg T hT S hS horb)

end OrbitHypergraphCounting

end OrbitHypergraphDef

/-- The full `k`-uniform `t`-separated orbit hypergraph $\mathcal{H}_k$ on `V` under `G`. -/
noncomputable def fullOrbitHypergraph (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] {k t : ℕ} (htk : t ≤ k) :
    MultiHypergraph (MulAction.orbitRel.Quotient G (Finset V))
      (MulAction.orbitRel.Quotient G (Finset V)) :=
  orbitHypergraph htk (isInvariant_tSeparatedFamily G V k t)
    (fun _ hB ↦ (mem_tSeparatedFamily_iff.mp hB).1)
    (fun _ hB ↦ (mem_tSeparatedFamily_iff.mp hB).2)

/-- Definitional unfolding of `fullOrbitHypergraph`. -/
lemma fullOrbitHypergraph_def (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] {k t : ℕ} (htk : t ≤ k) :
    fullOrbitHypergraph G V htk =
      orbitHypergraph htk (isInvariant_tSeparatedFamily G V k t)
        (fun _ hB ↦ (mem_tSeparatedFamily_iff.mp hB).1)
        (fun _ hB ↦ (mem_tSeparatedFamily_iff.mp hB).2) := by rfl

section MatchingLifting

variable {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]

/-- The block family obtained by lifting a set of orbit edges `M` in `orbitHypergraph` back to the
union of the corresponding `G`-orbits in `F`. -/
noncomputable def liftOrbitMatching (F : Finset (Finset V))
    (M : Finset (MulAction.orbitRel.Quotient G (Finset V))) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun B ↦ (Quotient.mk'' B : MulAction.orbitRel.Quotient G _) ∈ M)
    (Classical.decPred _) F

/-- Definitional unfolding of `liftOrbitMatching`. -/
lemma liftOrbitMatching_def (F : Finset (Finset V))
    (M : Finset (MulAction.orbitRel.Quotient G (Finset V))) :
    liftOrbitMatching F M = @Finset.filter (Finset V)
      (fun B ↦ (Quotient.mk'' B : MulAction.orbitRel.Quotient G _) ∈ M)
      (Classical.decPred _) F := by rfl

/-- Membership characterization for `liftOrbitMatching`. -/
@[simp, grind =]
lemma mem_liftOrbitMatching_iff {F : Finset (Finset V)}
    {M : Finset (MulAction.orbitRel.Quotient G (Finset V))} {B : Finset V} :
    B ∈ liftOrbitMatching F M ↔ B ∈ F ∧ (Quotient.mk'' B : MulAction.orbitRel.Quotient G _) ∈ M :=
  by rw [liftOrbitMatching_def]; exact @Finset.mem_filter _ _ (Classical.decPred _) F B

/-- Every lifted block belongs to the ambient family `F`. -/
lemma liftOrbitMatching_subset (F : Finset (Finset V))
    (M : Finset (MulAction.orbitRel.Quotient G (Finset V))) : liftOrbitMatching F M ⊆ F := by
  rw [liftOrbitMatching_def]; exact @Finset.filter_subset _ _ (Classical.decPred _) F

/-- Lifting the empty edge set gives the empty family. -/
@[simp]
lemma liftOrbitMatching_empty (F : Finset (Finset V)) :
    liftOrbitMatching F (∅ : Finset (MulAction.orbitRel.Quotient G (Finset V))) = ∅ := by
  ext B; simp

/-- Lifting any edge set `M` from a `G`-invariant family `F` yields a `G`-invariant family. -/
lemma isInvariant_liftOrbitMatching {F : Finset (Finset V)} (hF_inv : F.IsInvariant G)
    (M : Finset (MulAction.orbitRel.Quotient G (Finset V))) :
    (liftOrbitMatching F M).IsInvariant G := fun g B hB ↦ by
  rw [mem_liftOrbitMatching_iff] at hB ⊢
  exact ⟨hF_inv.smul_mem g hB.1, by rw [quotient_mk_smul]; exact hB.2⟩

/-- Lifting a matching `M` of `orbitHypergraph` produces a free `G`-invariant
`t`-`(Fintype.card V, k, 1)`-packing. -/
theorem isFreeInvariantTPacking_liftOrbitMatching [Fintype V] {k t : ℕ} {htk : t ≤ k}
    {F : Finset (Finset V)} {hF_inv : F.IsInvariant G} {hF_card : ∀ B ∈ F, #B = k}
    {hF_sep : ∀ B ∈ F, IsTSeparated G t B}
    {M : Finset (MulAction.orbitRel.Quotient G (Finset V))}
    (hM : (orbitHypergraph htk hF_inv hF_card hF_sep).IsMatching M) :
    (liftOrbitMatching F M).IsFreeInvariantTPacking G t (Fintype.card V) k := by
  rw [isFreeInvariantTPacking_iff]
  refine ⟨?_, isInvariant_liftOrbitMatching hF_inv M, fun B hB ↦ ?_⟩
  · rw [isTPacking_iff_pairwise_inter_card_lt]
    refine ⟨rfl, fun B hB ↦ hF_card B (mem_liftOrbitMatching_iff.mp hB).1,
      fun B₁ h₁ B₂ h₂ hne ↦ ?_⟩
    rw [Finset.mem_coe, mem_liftOrbitMatching_iff] at h₁ h₂; by_contra! hle
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hle
    have hT₁ := hTsub.trans inter_subset_left; have hT₂ := hTsub.trans inter_subset_right
    by_cases hq : (Quotient.mk'' B₁ : MulAction.orbitRel.Quotient G (Finset V)) = Quotient.mk'' B₂
    · obtain ⟨g, hg⟩ := quotient_mk_eq_iff.mp hq.symm
      have hg1 : g ≠ 1 := fun h1 ↦ hne (by simpa [h1] using hg)
      have hcard_le : t ≤ #(B₁ ∩ g • B₁) := hTcard ▸ card_le_card (subset_inter hT₁ (hg ▸ hT₂))
      have hlt := hF_sep B₁ h₁.1 g hg1; omega
    · exact Finset.disjoint_left.mp (hM.pairwiseDisjoint h₁.2 h₂.2 hq)
        ((mem_orbitHypergraph_inc_mk_iff htk hF_inv hF_card hF_sep).mpr
          ⟨h₁.1, T, mem_powersetCard.mpr ⟨hT₁, hTcard⟩, rfl⟩)
        ((mem_orbitHypergraph_inc_mk_iff htk hF_inv hF_card hF_sep).mpr
          ⟨h₂.1, T, mem_powersetCard.mpr ⟨hT₂, hTcard⟩, rfl⟩)
  · have hBF := (mem_liftOrbitMatching_iff.mp hB).1
    exact (hF_sep B hBF).stabilizer_eq_bot (htk.trans_eq (hF_card B hBF).symm)

/-- Cardinality of a lifted matching: `#(liftOrbitMatching F M) = Fintype.card G * #M`. -/
theorem card_liftOrbitMatching [Fintype G] [Fintype V] {k t : ℕ} {htk : t ≤ k}
    {F : Finset (Finset V)} {hF_inv : F.IsInvariant G} {hF_card : ∀ B ∈ F, #B = k}
    {hF_sep : ∀ B ∈ F, IsTSeparated G t B}
    {M : Finset (MulAction.orbitRel.Quotient G (Finset V))}
    (hM : (orbitHypergraph htk hF_inv hF_card hF_sep).IsMatching M) :
    #(liftOrbitMatching F M) = Fintype.card G * #M := by
  let L := liftOrbitMatching F M
  have hL_inv := isInvariant_liftOrbitMatching hF_inv M
  have hL_card : ∀ B ∈ L, #B = k := fun B hB ↦ hF_card B (mem_liftOrbitMatching_iff.mp hB).1
  have hL_sep : ∀ B ∈ L, IsTSeparated G t B :=
    fun B hB ↦ hF_sep B (mem_liftOrbitMatching_iff.mp hB).1
  have hEdges : (orbitHypergraph htk hL_inv hL_card hL_sep).edges = M := by
    ext e; rw [mem_orbitHypergraph_edges_iff]
    refine ⟨fun ⟨B, hB, hEq⟩ ↦ hEq ▸ (mem_liftOrbitMatching_iff.mp hB).2, fun heM ↦ ?_⟩
    rcases (mem_orbitHypergraph_edges_iff htk hF_inv hF_card hF_sep).mp
      (hM.subset_edges heM) with ⟨B, hBF, rfl⟩
    exact ⟨B, mem_liftOrbitMatching_iff.mpr ⟨hBF, heM⟩, rfl⟩
  have hmul := card_orbitHypergraph_edges_mul (htk := htk) (hF_inv := hL_inv)
    (hF_card := hL_card) (hF_sep := hL_sep)
  rw [hEdges, mul_comm] at hmul; exact hmul.symm

end MatchingLifting

section RestrictedPackings

private lemma choose_ge_two_of_two_le_lt {k t : ℕ} (ht : 2 ≤ t) (htk : t < k) :
    2 ≤ k.choose t := by
  have h1 : 2 ≤ (t + 1).choose t := by rw [Nat.choose_succ_self_right]; omega
  exact h1.trans (Nat.choose_le_choose t htk)

/-- **Restricted packings bound**: for fixed `k > t ≥ 2` and `ε > 0`, there exists `δ > 0` such
that any `G`-invariant family `F` of `t`-separated `k`-subsets of `V` in which every `t`-subset
lies in at most `D > 0` blocks and every pair of `t`-subsets from distinct orbits lies in at most
`δ * D` blocks (up to translating the second) satisfies
`(#F : ℝ) / ((1 + ε) * D) ≤ (freeInvariantPackingNumOn G k t F : ℝ)`. -/
theorem le_freeInvariantPackingNumOn_of_restricted.{u, v} (k t : ℕ) (ht : 2 ≤ t) (htk : t < k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {G : Type u} {V : Type v} [Group G] [Fintype G] [Fintype V] [DecidableEq V]
        [MulAction G V] (F : Finset (Finset V)),
        F.IsInvariant G →
        (∀ B ∈ F, #B = k ∧ IsTSeparated G t B) →
        ∀ {D : ℝ}, 0 < D →
          (∀ T ∈ (univ : Finset V).powersetCard t, (#(F.filter (T ⊆ ·)) : ℝ) ≤ D) →
          (∀ T ∈ (univ : Finset V).powersetCard t, ∀ S ∈ (univ : Finset V).powersetCard t,
            (∀ g : G, g • S ≠ T) →
            (#(F.filter (fun B ↦ T ⊆ B ∧ ∃ g : G, g • S ⊆ B)) : ℝ) ≤ δ * D) →
          (#F : ℝ) / ((1 + ε) * D) ≤ (freeInvariantPackingNumOn G k t F : ℝ) := by
  have hs : 2 ≤ k.choose t := choose_ge_two_of_two_le_lt ht htk
  obtain ⟨δ, hδ, hkahn⟩ := MultiHypergraph.kahn_matching_card_ge.{v, v} (k.choose t) hs ε hε
  refine ⟨δ, hδ, fun {G} {V} _ _ _ _ _ F hF_inv hF_sep {D} hD hdeg hcodeg ↦ ?_⟩
  let hF_card : ∀ B ∈ F, #B = k := fun B hB ↦ (hF_sep B hB).1
  let hF_tsep : ∀ B ∈ F, IsTSeparated G t B := fun B hB ↦ (hF_sep B hB).2
  let H := orbitHypergraph htk.le hF_inv hF_card hF_tsep
  have hedge : ∀ e ∈ H.edges, (H.inc e).Nonempty ∧ #(H.inc e) ≤ k.choose t := fun e he ↦ by
    have hcard := card_orbitHypergraph_inc_eq (htk := htk.le) (hF_inv := hF_inv)
      (hF_card := hF_card) (hF_sep := hF_tsep) he
    exact ⟨Finset.card_pos.mp (hcard ▸ Nat.lt_of_lt_of_le (by decide : 0 < 2) hs), hcard.le⟩
  obtain ⟨M, hM, hMcard⟩ := hkahn H hD hedge
    (fun _ hu ↦ orbitHypergraph_degree_le (htk := htk.le) (hF_inv := hF_inv)
      (hF_card := hF_card) (hF_sep := hF_tsep) hdeg hu)
    (fun _ hu _ hv huv ↦ orbitHypergraph_codegree_le (htk := htk.le)
      (hF_inv := hF_inv) (hF_card := hF_card) (hF_sep := hF_tsep) hcodeg hu hv huv)
  have hB := isFreeInvariantTPacking_liftOrbitMatching hM
  have hcard_B := card_liftOrbitMatching hM
  have hcard_edges : #H.edges * Fintype.card G = #F := card_orbitHypergraph_edges_mul
  have hnum_le : (#F : ℝ) / ((1 + ε) * D) ≤ (#(liftOrbitMatching F M) : ℝ) := by
    calc (#F : ℝ) / ((1 + ε) * D)
        = ((#H.edges : ℝ) * Fintype.card G) / ((1 + ε) * D) := by rw [← Nat.cast_mul, hcard_edges]
      _ = (#H.edges / ((1 + ε) * D)) * Fintype.card G := by rw [div_mul_eq_mul_div]
      _ ≤ (#M : ℝ) * Fintype.card G := mul_le_mul_of_nonneg_right hMcard (Nat.cast_nonneg _)
      _ = #(liftOrbitMatching F M) := by rw [mul_comm, ← Nat.cast_mul, ← hcard_B]
  exact hnum_le.trans (Nat.cast_le.mpr (hB.card_le_freeInvariantPackingNumOn
    (liftOrbitMatching_subset F M)))

end RestrictedPackings

section ConcreteWitnesses

private lemma smul_ofAdd_zmod7 (x : ZMod 7) (B : Finset (ZMod 7)) :
    (Multiplicative.ofAdd x) • B = B.image (fun y ↦ x + y) := by
  ext z; simp only [mem_smul_finset, mem_image]; rfl

private lemma isTSeparated_zmod7 {B : Finset (ZMod 7)}
    (h : ∀ x ∈ (univ : Finset (ZMod 7)).erase 0, #(B ∩ B.image (x + ·)) < 2) :
    IsTSeparated (Multiplicative (ZMod 7)) 2 B := by
  intro g hg; obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g
  rw [smul_ofAdd_zmod7]; exact h x (mem_erase.mpr ⟨fun hx ↦ hg (by rw [hx]; rfl), mem_univ _⟩)

/-- On `ZMod 7` under translation by `Multiplicative (ZMod 7)`, the difference set `{0, 1, 3}` is
`2`-separated. -/
theorem isTSeparated_zmod_seven_triple :
    IsTSeparated (Multiplicative (ZMod 7)) 2 ({0, 1, 3} : Finset (ZMod 7)) := by
  exact isTSeparated_zmod7 (by decide)

private lemma isTSeparated_zmod_seven_complement_triple :
    IsTSeparated (Multiplicative (ZMod 7)) 2 ({0, 4, 6} : Finset (ZMod 7)) := by
  exact isTSeparated_zmod7 (by decide)

/-- On `ZMod 7`, the `Multiplicative (ZMod 7)`-orbit hypergraph of `{0, 1, 3}` has `1` hyperedge,
and lifting `{Quotient.mk'' {0, 1, 3}}` yields the Fano plane as a free `ZMod 7`-invariant
`2`-`(7, 3, 1)`-packing of size `7`. -/
theorem orbitHypergraph_fano_witness :
    let B₀ : Finset (ZMod 7) := {0, 1, 3}
    let F := (univ : Finset (Multiplicative (ZMod 7))).image (· • B₀)
    ∃ (hF_inv : F.IsInvariant (Multiplicative (ZMod 7))) (hF_card : ∀ B ∈ F, #B = 3)
      (hF_sep : ∀ B ∈ F, IsTSeparated (Multiplicative (ZMod 7)) 2 B),
      let H := orbitHypergraph (t := 2) (k := 3) (by decide) hF_inv hF_card hF_sep
      let M : Finset (MulAction.orbitRel.Quotient (Multiplicative (ZMod 7)) (Finset (ZMod 7))) :=
        {Quotient.mk'' B₀}
      #H.edges = 1 ∧ H.IsMatching M ∧
        (liftOrbitMatching F M).IsFreeInvariantTPacking (Multiplicative (ZMod 7)) 2 7 3 ∧
        #(liftOrbitMatching F M) = 7 := by
  intro B₀ F
  have hF_inv : F.IsInvariant (Multiplicative (ZMod 7)) := fun g B hB ↦ by
    rcases mem_image.mp hB with ⟨h, -, rfl⟩
    rw [← mul_smul]; exact mem_image_of_mem _ (mem_univ _)
  have hF_card : ∀ B ∈ F, #B = 3 := fun B hB ↦ by
    rcases mem_image.mp hB with ⟨g, -, rfl⟩; rw [card_smul_finset]; decide
  have hF_sep : ∀ B ∈ F, IsTSeparated (Multiplicative (ZMod 7)) 2 B := fun B hB ↦ by
    rcases mem_image.mp hB with ⟨g, -, rfl⟩; exact isTSeparated_zmod_seven_triple.smul g
  let H := orbitHypergraph (t := 2) (k := 3) (by decide) hF_inv hF_card hF_sep
  let M : Finset (MulAction.orbitRel.Quotient (Multiplicative (ZMod 7)) _) := {Quotient.mk'' B₀}
  have hEdges_eq : H.edges = M := by
    classical
    ext e; rw [mem_orbitHypergraph_edges_iff, mem_singleton]
    refine ⟨fun ⟨B, hB, hEq⟩ ↦ ?_, fun hEq ↦ ⟨B₀, mem_image.mpr ⟨1, mem_univ _, one_smul _ _⟩,
      hEq.symm⟩⟩
    rcases mem_image.mp hB with ⟨g, -, rfl⟩; exact hEq ▸ quotient_mk_smul g B₀
  have hMatch : H.IsMatching M :=
    MultiHypergraph.isMatching_singleton (hEdges_eq.symm ▸ mem_singleton_self _)
  have hPack := (isFreeInvariantTPacking_liftOrbitMatching hMatch).of_card_ground_eq (ZMod.card 7)
  have hCard := card_liftOrbitMatching hMatch
  rw [Fintype.card_multiplicative, ZMod.card, card_singleton, mul_one] at hCard
  exact ⟨hF_inv, hF_card, hF_sep, by rw [hEdges_eq, card_singleton], hMatch, hPack, hCard⟩

/-- Constructive decidable equality on orbit quotients of a finite group acting on a type with
decidable equality. -/
scoped instance instDecidableEqOrbitRelQuotient {G α : Type*} [Group G] [Fintype G]
    [MulAction G α] [DecidableEq α] : DecidableEq (MulAction.orbitRel.Quotient G α) :=
  fun q₁ q₂ ↦ Quotient.recOnSubsingleton₂' q₁ q₂ fun a b ↦
    decidable_of_iff (∃ g : G, g • b = a)
      (by rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff])

/-- On `ZMod 7`, `{0, 1, 3}` and `{0, 4, 6}` are `2`-separated `3`-subsets in distinct
`Multiplicative (ZMod 7)`-orbits, yet `{Quotient.mk'' {0, 1, 3}, Quotient.mk'' {0, 4, 6}}` has
cardinality `2` and is not a matching in `fullOrbitHypergraph` because both incident vertex sets
contain `Quotient.mk'' {1, 3}`. -/
theorem not_isMatching_fullOrbitHypergraph_zmod_seven :
    let M : Finset (MulAction.orbitRel.Quotient (Multiplicative (ZMod 7)) (Finset (ZMod 7))) :=
      {Quotient.mk'' ({0, 1, 3} : Finset (ZMod 7)), Quotient.mk'' ({0, 4, 6} : Finset (ZMod 7))}
    #M = 2 ∧
      ¬ (fullOrbitHypergraph (Multiplicative (ZMod 7)) (ZMod 7)
        (k := 3) (t := 2) (by decide)).IsMatching M := by
  intro M
  let B₀ : Finset (ZMod 7) := {0, 1, 3}
  let B₁ : Finset (ZMod 7) := {0, 4, 6}
  have hne : (Quotient.mk'' B₀ : MulAction.orbitRel.Quotient (Multiplicative (ZMod 7)) _) ≠
      Quotient.mk'' B₁ := by
    intro hEq; obtain ⟨g, hg⟩ := quotient_mk_eq_iff.mp hEq
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g; rw [smul_ofAdd_zmod7] at hg
    exact absurd (Eq.symm hg) (by revert x; decide)
  refine ⟨card_pair hne, fun hM ↦ ?_⟩
  have hdisj := hM.pairwiseDisjoint (mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton_self _)) hne
  have hT₀ : (Quotient.mk'' ({1, 3} : Finset (ZMod 7)) :
      MulAction.orbitRel.Quotient (Multiplicative (ZMod 7)) _) ∈
      (fullOrbitHypergraph (Multiplicative (ZMod 7)) (ZMod 7)
        (k := 3) (t := 2) (by decide)).inc (Quotient.mk'' B₀) := by
    rw [fullOrbitHypergraph_def, mem_orbitHypergraph_inc_mk_iff]
    exact ⟨mem_tSeparatedFamily_iff.mpr ⟨by decide, isTSeparated_zmod_seven_triple⟩,
      {1, 3}, mem_powersetCard.mpr ⟨by decide, by decide⟩, rfl⟩
  have hT₁ : (Quotient.mk'' ({1, 3} : Finset (ZMod 7)) :
      MulAction.orbitRel.Quotient (Multiplicative (ZMod 7)) _) ∈
      (fullOrbitHypergraph (Multiplicative (ZMod 7)) (ZMod 7)
        (k := 3) (t := 2) (by decide)).inc (Quotient.mk'' B₁) := by
    rw [fullOrbitHypergraph_def, mem_orbitHypergraph_inc_mk_iff]
    refine ⟨mem_tSeparatedFamily_iff.mpr ⟨by decide, isTSeparated_zmod_seven_complement_triple⟩,
      {4, 6}, mem_powersetCard.mpr ⟨by decide, by decide⟩, ?_⟩
    have hshift : (Multiplicative.ofAdd (3 : ZMod 7)) • ({1, 3} : Finset (ZMod 7)) = {4, 6} := by
      rw [smul_ofAdd_zmod7]; decide
    rw [← hshift, quotient_mk_smul]
  exact Finset.disjoint_left.mp hdisj hT₀ hT₁

end ConcreteWitnesses

end Papers.arxiv_2610_10973
