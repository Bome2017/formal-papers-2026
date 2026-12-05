module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam D. W. Clay, Tibor Jordán, "Removable
   trees and matchings in $k$-connected and $k$-edge-connected graphs", arXiv:2608.03643v1,
   https://arxiv.org/abs/2608.03643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03643.MaxAdjacency

/-!
# Section 3 (Part 1): Removable Trees and Hasunuma's Conjecture (`arXiv:2608.03643v1`)

This module formalizes Section 3 (Part 1, lines 334–435 and 508–529) of Clay and Jordán,
*Removable trees and matchings in $k$-connected and $k$-edge-connected graphs*
(`arXiv:2608.03643v1`):

1. **Tree extension step and partial copy extension**: growing an induced subtree `U ⊆ V(T)` one
   leaf at a time and extending injective homomorphisms `T[U] ↪ G'`.
2. **Greedy tree-embedding algorithm and Claim 3.1** (Equation (3), ,
   Equations (4)–(5), , ).
3. **Theorem 1.3, Theorem 1.1, single-vertex-avoiding corollary, Theorem 3.2** (local
   $k$-(edge-)connectivity certificates), and the unconditional proof of
   `SimpleGraph.ClayJordanRemovableTreeHypothesis`.
-/

public section

namespace Papers.arxiv_2608_03643

open Finset SimpleGraph

variable {V W : Type*}

/-! ### 1. Tree Extension Step and Partial Copy Extension -/

/-- If `U` is a connected vertex subset of an acyclic graph `T` and `s ∉ U`, then `s` has at most
one neighbor in `U`. -/
theorem adj_unique_of_connected_induce
    {T : SimpleGraph W} (hT : T.IsAcyclic) {U : Finset W}
    (hU : (T.induce (U : Set W)).Connected) {s : W} (hs : s ∉ U)
    {t₁ t₂ : W} (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) (h₁ : T.Adj t₁ s) (h₂ : T.Adj t₂ s) :
    t₁ = t₂ := by
  classical
  obtain ⟨p, hp⟩ := hU.exists_isPath ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
  let emb : T.induce (U : Set W) →g T := ⟨Subtype.val, id⟩
  let p' : T.Walk t₁ t₂ := p.map emb
  have hp' : p'.IsPath := hp.map Subtype.val_injective
  have hs_notMem : s ∉ p'.support := by
    intro hmem
    dsimp [p'] at hmem
    rw [Walk.support_map, List.mem_map] at hmem
    rcases hmem with ⟨u, _, rfl⟩
    exact hs u.2
  have hpath₁ : (Walk.cons h₁.symm p').IsPath :=
    (Walk.cons_isPath_iff h₁.symm p').mpr ⟨hp', hs_notMem⟩
  simpa using (hT.eq_snd_of_adj_start hpath₁ h₂.symm (Walk.end_mem_support _)).symm

/-- If `U` is a proper connected vertex subset of a finite tree `T`, then there exist `t ∈ U` and
`s ∉ U` such that `T.Adj t s`, `t` is the unique neighbor of `s` in `U`, and `T.induce (insert s U)`
is connected. -/
theorem exists_tree_extension_vertex [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} (hT : T.IsTree) {U : Finset W}
    (hU : (T.induce (U : Set W)).Connected) (hlt : #U < Fintype.card W) :
    ∃ t ∈ U, ∃ s ∉ U, T.Adj t s ∧ (∀ u ∈ U, T.Adj u s → u = t) ∧
      (T.induce ((insert s U : Finset W) : Set W)).Connected := by
  obtain ⟨⟨r, hr⟩⟩ := hU.nonempty
  have hnot_univ : ∃ z : W, z ∉ U := by
    by_contra! hall
    have hEq : U = Finset.univ := eq_univ_iff_forall.mpr hall
    rw [hEq, card_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨z, hz⟩ := hnot_univ
  obtain ⟨p⟩ := hT.connected r z
  obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart (U : Set W) hr hz
  refine ⟨d.fst, hd₁, d.snd, hd₂, d.adj,
    fun u hu hadj ↦ adj_unique_of_connected_induce hT.isAcyclic hU hd₂ hu hd₁ hadj d.adj, ?_⟩
  let s := d.snd
  let t := d.fst
  let U₁ : Finset W := insert s U
  have ht_ins : t ∈ U₁ := mem_insert_of_mem hd₁
  let φ : T.induce (U : Set W) →g T.induce (U₁ : Set W) :=
    { toFun := fun u ↦ ⟨u.1, mem_insert_of_mem u.2⟩
      map_rel' := id }
  have hreach_t : ∀ x : ↥(U₁ : Set W),
      (T.induce (U₁ : Set W)).Reachable ⟨t, ht_ins⟩ x := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ insert s U := hx
    rcases mem_insert.mp hx' with rfl | hxU
    · exact Adj.reachable d.adj
    · exact (hU.preconnected ⟨t, hd₁⟩ ⟨x, hxU⟩).map φ
  have : Nonempty ↥(U₁ : Set W) := ⟨⟨t, ht_ins⟩⟩
  exact Connected.mk fun x y ↦ (hreach_t x).symm.trans (hreach_t y)

/-- Extending a copy `f : (T.induce U).Copy H` by one leaf `s ∉ U` with unique neighbor `t ∈ U`
to a copy of `T.induce (insert s U)` in `H`. -/
theorem extend_induce_copy [DecidableEq W] [DecidableEq V]
    {T : SimpleGraph W} {H : SimpleGraph V} {U : Finset W}
    {t s : W} (ht : t ∈ U) (hs : s ∉ U)
    (huniq : ∀ u ∈ U, T.Adj u s → u = t)
    (f : (T.induce (U : Set W)).Copy H) {s' : V}
    (hs'_notMem : s' ∉ Finset.univ.image f) (hadj : H.Adj (f ⟨t, ht⟩) s') :
    ∃ f' : (T.induce ((insert s U : Finset W) : Set W)).Copy H,
      (∀ u : ↥(U : Set W), f' ⟨u.1, mem_insert_of_mem u.2⟩ = f u) ∧
      f' ⟨s, mem_insert_self s U⟩ = s' ∧
      Finset.univ.image f' = insert s' (Finset.univ.image f) := by
  let U₁ : Finset W := insert s U
  let gFun : ↥(U₁ : Set W) → V := fun x ↦
    if hx : x.1 ∈ U then f ⟨x.1, hx⟩ else s'
  have hg_adj : ∀ {x y : ↥(U₁ : Set W)},
      (T.induce (U₁ : Set W)).Adj x y → H.Adj (gFun x) (gFun y) := by
    intro x y hxy
    change T.Adj x.1 y.1 at hxy
    have hx_mem : x.1 ∈ insert s U := x.2
    have hy_mem : y.1 ∈ insert s U := y.2
    by_cases hx : x.1 ∈ U <;> by_cases hy : y.1 ∈ U
    · simp only [gFun, hx, hy, ↓reduceDIte]
      exact f.toHom.map_rel (show (T.induce (U : Set W)).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hxy)
    · simp only [gFun, hx, hy, ↓reduceDIte]
      have hy_eq : y.1 = s := (mem_insert.mp hy_mem).resolve_right hy
      have hx_eq : x.1 = t := huniq x.1 hx (hy_eq ▸ hxy)
      have hsub : (⟨x.1, hx⟩ : ↥(U : Set W)) = ⟨t, ht⟩ := Subtype.ext hx_eq
      exact hsub ▸ hadj
    · simp only [gFun, hx, hy, ↓reduceDIte]
      have hx_eq : x.1 = s := (mem_insert.mp hx_mem).resolve_right hx
      have hy_eq : y.1 = t := huniq y.1 hy (hx_eq ▸ hxy.symm)
      have hsub : (⟨y.1, hy⟩ : ↥(U : Set W)) = ⟨t, ht⟩ := Subtype.ext hy_eq
      exact hsub ▸ hadj.symm
    · have hx_eq : x.1 = s := (mem_insert.mp hx_mem).resolve_right hx
      have hy_eq : y.1 = s := (mem_insert.mp hy_mem).resolve_right hy
      rw [hx_eq, hy_eq] at hxy
      exact absurd hxy (T.loopless.irrefl s)
  have hg_inj : Function.Injective gFun := by
    intro x y hxy
    have hx_mem : x.1 ∈ insert s U := x.2
    have hy_mem : y.1 ∈ insert s U := y.2
    by_cases hx : x.1 ∈ U <;> by_cases hy : y.1 ∈ U
    · simp only [gFun, hx, hy, ↓reduceDIte] at hxy
      exact Subtype.ext (congrArg (Subtype.val : ↥(U : Set W) → W) (f.injective hxy))
    · simp only [gFun, hx, hy, ↓reduceDIte] at hxy
      have hmem : f ⟨x.1, hx⟩ ∈ Finset.univ.image f :=
        mem_image_of_mem f (mem_univ (⟨x.1, hx⟩ : ↥(U : Set W)))
      exact absurd (hxy ▸ hmem) hs'_notMem
    · simp only [gFun, hx, hy, ↓reduceDIte] at hxy
      have hmem : f ⟨y.1, hy⟩ ∈ Finset.univ.image f :=
        mem_image_of_mem f (mem_univ (⟨y.1, hy⟩ : ↥(U : Set W)))
      exact absurd (hxy.symm ▸ hmem) hs'_notMem
    · have hx_eq : x.1 = s := (mem_insert.mp hx_mem).resolve_right hx
      have hy_eq : y.1 = s := (mem_insert.mp hy_mem).resolve_right hy
      exact Subtype.ext (hx_eq.trans hy_eq.symm)
  let f' : (T.induce (U₁ : Set W)).Copy H := ⟨⟨gFun, hg_adj⟩, hg_inj⟩
  have hf'_u : ∀ u : ↥(U : Set W), f' ⟨u.1, mem_insert_of_mem u.2⟩ = f u := fun u ↦ by
    have hu : u.1 ∈ U := u.2
    change gFun ⟨u.1, mem_insert_of_mem u.2⟩ = f u
    simp only [gFun, hu, ↓reduceDIte]
  have hf'_s : f' ⟨s, mem_insert_self s U⟩ = s' := by
    change gFun ⟨s, mem_insert_self s U⟩ = s'
    simp only [gFun, hs, ↓reduceDIte]
  refine ⟨f', hf'_u, hf'_s, ?_⟩
  ext v
  simp only [mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x.1 ∈ U
    · exact Or.inr ⟨⟨x.1, hx⟩, (hf'_u ⟨x.1, hx⟩).symm⟩
    · have hx_eq : x = ⟨s, mem_insert_self s U⟩ :=
        Subtype.ext ((mem_insert.mp (show x.1 ∈ insert s U from x.2)).resolve_right hx)
      exact Or.inl (hx_eq ▸ hf'_s)
  · rintro (rfl | ⟨u, rfl⟩)
    · exact ⟨⟨s, mem_insert_self s U⟩, hf'_s⟩
    · exact ⟨⟨u.1, mem_insert_of_mem u.2⟩, hf'_u u⟩

/-! ### 2. Greedy Tree-Embedding Algorithm and Claim 3.1 -/

/-- **Claim 3.1 invariant (Equation (3), , Section 3, p. 6)**:
after iteration `i` of the greedy tree-embedding algorithm with vertex image `U' : Finset V`,
every embedded vertex `t' ∈ U'` satisfies
`m - i + #(N⁻(t') ∩ U') + #(N⁻(t') ∩ X) ≤ backDegree (maResidualGraph G v k) v (v.symm t') + q`,
where `N⁻(t') = prefixFinset v (v.symm t').val`. -/
def HasClaimBackDegreeBound [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (k : ℕ)
    [DecidableRel (maResidualGraph G v k).Adj]
    (X U' : Finset V) (q m i : ℕ) : Prop :=
  ∀ t' ∈ U',
    m - i + #(prefixFinset v (v.symm t').val ∩ U') + #(prefixFinset v (v.symm t').val ∩ X) ≤
      backDegree (maResidualGraph G v k) v (v.symm t') + q

@[simp]
theorem hasClaimBackDegreeBound_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (k : ℕ)
    [DecidableRel (maResidualGraph G v k).Adj]
    (X U' : Finset V) (q m i : ℕ) :
    HasClaimBackDegreeBound G v k X U' q m i ↔
      ∀ t' ∈ U',
        m - i + #(prefixFinset v (v.symm t').val ∩ U') + #(prefixFinset v (v.symm t').val ∩ X) ≤
          backDegree (maResidualGraph G v k) v (v.symm t') + q :=
  Iff.rfl

/-- If `prefixFinset v q ⊆ X` and `u ∉ X`, then
`prefixFinset v q ⊆ prefixFinset v (v.symm u).val ∩ X` and
`q ≤ #(prefixFinset v (v.symm u).val ∩ X)`. -/
theorem prefixFinset_subset_inter_of_notMem [DecidableEq V]
    {n : ℕ} (v : Fin n ≃ V) {X : Finset V} {q : ℕ} (hqn : q ≤ n)
    (hqX : prefixFinset v q ⊆ X) {u : V} (hu : u ∉ X) :
    prefixFinset v q ⊆ prefixFinset v (v.symm u).val ∩ X ∧
      q ≤ #(prefixFinset v (v.symm u).val ∩ X) := by
  have hqu : q ≤ (v.symm u).val := by
    by_contra! hlt
    exact hu (hqX ((mem_prefixFinset_iff v).mpr hlt))
  have hsub : prefixFinset v q ⊆ prefixFinset v (v.symm u).val ∩ X := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_prefixFinset_iff v).mpr
      (lt_of_lt_of_le ((mem_prefixFinset_iff v).mp hx) hqu), hqX hx⟩
  refine ⟨hsub, ?_⟩
  calc q = #(prefixFinset v q) := (card_prefixFinset v hqn).symm
    _ ≤ #(prefixFinset v (v.symm u).val ∩ X) := card_le_card hsub

/-- **Base case $i = 1$ of Claim 3.1** (Section 3, lines 391–399, p. 6):
if `r' ∉ X` is the rightmost vertex of `V \ X` in the ordering `v : Fin n ≃ V` and
`k + (m - 1) + #X ≤ G.degree r' + q`, then `HasClaimBackDegreeBound G v k X {r'} q m 1` holds. -/
theorem claim_backDegree_lower_bound_base [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V) (k : ℕ)
    [DecidableRel (maResidualGraph G v k).Adj]
    {X : Finset V} {r' : V} (hr'X : r' ∉ X)
    (hright : ∀ u ∉ X, v.symm u ≤ v.symm r')
    {q m : ℕ} (hdeg : k + (m - 1) + #X ≤ G.degree r' + q) :
    HasClaimBackDegreeBound G v k X {r'} q m 1 := by
  rw [hasClaimBackDegreeBound_iff]
  intro t' ht'
  rw [mem_singleton.mp ht']
  let N_left := prefixFinset v (v.symm r').val
  let R := Finset.univ.filter fun u : V ↦ v.symm r' < v.symm u
  have hW₁_zero : #(N_left ∩ ({r'} : Finset V)) = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      rcases mem_inter.mp hx with ⟨hleft, hsing⟩
      rw [mem_singleton.mp hsing] at hleft
      exact lt_irrefl _ ((mem_prefixFinset_iff v).mp hleft))
  have hR_sub_X : R ⊆ X := by
    intro u hu
    by_contra huX
    exact not_le_of_gt (mem_filter.mp hu).2 (hright u huX)
  have hX_part : X = (N_left ∩ X) ∪ R := by
    ext u
    simp only [N_left, R, mem_union, mem_inter, mem_prefixFinset_iff, mem_filter, mem_univ,
      true_and]
    refine ⟨fun huX ↦ ?_, fun h ↦ h.elim And.right (fun huR ↦ hR_sub_X (by simp [R, huR]))⟩
    rcases lt_trichotomy (v.symm u) (v.symm r') with hlt | heq | hgt
    · exact Or.inl ⟨hlt, huX⟩
    · exact absurd (v.symm.injective heq ▸ huX) hr'X
    · exact Or.inr hgt
  have hX_disj : Disjoint (N_left ∩ X) R := by
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have h1 : (v.symm u).val < (v.symm r').val :=
      (mem_prefixFinset_iff v).mp (mem_inter.mp hu₁).1
    have h2 : v.symm r' < v.symm u := (mem_filter.mp hu₂).2
    exact not_lt_of_gt h1 h2
  have hX_card : #X = #(N_left ∩ X) + #R := by
    conv_lhs => rw [hX_part]
    exact card_union_of_disjoint hX_disj
  have hdeg_le : G.degree r' ≤ backDegree G v (v.symm r') + #R := by
    rw [← card_neighborFinset_eq_degree, backDegree_def, setDegree_def, Equiv.apply_symm_apply]
    have hsub : G.neighborFinset r' ⊆ (G.neighborFinset r' ∩ N_left) ∪ R := by
      intro u hu
      rcases lt_trichotomy (v.symm u) (v.symm r') with hlt | heq | hgt
      · exact mem_union_left _ (mem_inter.mpr ⟨hu, (mem_prefixFinset_iff v).mpr hlt⟩)
      · exact absurd (v.symm.injective heq ▸ (mem_neighborFinset G r' u).mp hu)
          (G.loopless.irrefl r')
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hgt⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hback_res : backDegree (maResidualGraph G v k) v (v.symm r') =
      backDegree G v (v.symm r') - k :=
    backDegree_maResidualGraph G v k (v.symm r')
  change m - 1 + #(N_left ∩ {r'}) + #(N_left ∩ X) ≤
    backDegree (maResidualGraph G v k) v (v.symm r') + q
  rw [hW₁_zero, hback_res]
  omega

/-- **Existence of a rightmost free left neighbor from Claim 3.1** (Section 3, lines 375–388 & 408,
p. 6): if `q ≤ k`, `prefixFinset v q ⊆ X`, `Disjoint U' X`, and
`HasClaimBackDegreeBound G v k X U' q m i` holds with `t' ∈ U'`, then the set of free left
neighbors of `t'` in `G' = maResidualGraph G v k` has size at least `m - i`. -/
theorem card_free_left_neighbors_ge_of_claim [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) {k : ℕ}
    [DecidableRel (maResidualGraph G v k).Adj]
    {X U' : Finset V} {q m i : ℕ} (hqk : q ≤ k) (hqn : q ≤ n)
    (hqX : prefixFinset v q ⊆ X) (hdisj : Disjoint U' X)
    (hclaim : HasClaimBackDegreeBound G v k X U' q m i) {t' : V} (ht' : t' ∈ U') :
    m - i ≤ #(((maResidualGraph G v k).neighborFinset t' ∩
      prefixFinset v (v.symm t').val) \ (U' ∪ X)) := by
  let G' := maResidualGraph G v k
  let N_left := prefixFinset v (v.symm t').val
  let L := G'.neighborFinset t' ∩ N_left
  have hL_card : #L = backDegree G' v (v.symm t') := by
    rw [backDegree_def, setDegree_def, Equiv.apply_symm_apply]
  have ht'X : t' ∉ X := Finset.disjoint_left.mp hdisj ht'
  obtain ⟨hq_sub, hq_le⟩ := prefixFinset_subset_inter_of_notMem v hqn hqX ht'X
  have hq_le' : q ≤ #(N_left ∩ X) := hq_le
  have hL_disj_q : Disjoint L (prefixFinset v q) := by
    rw [Finset.disjoint_left]
    intro z hzL hzq
    have hzk : (v.symm z).val < k := lt_of_lt_of_le ((mem_prefixFinset_iff v).mp hzq) hqk
    have hadj : G'.Adj t' z := (mem_neighborFinset G' t' z).mp (mem_inter.mp hzL).1
    exact not_adj_maResidualGraph_of_lt G v hzk t' (by simpa using hadj.symm)
  have hLX_sub : L ∩ X ⊆ (N_left ∩ X) \ prefixFinset v q := by
    intro z hz
    rcases mem_inter.mp hz with ⟨hzL, hzX⟩
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hzL).2, hzX⟩,
      Finset.disjoint_left.mp hL_disj_q hzL⟩
  have hLX_card : #(L ∩ X) ≤ #(N_left ∩ X) - q := by
    calc #(L ∩ X) ≤ #((N_left ∩ X) \ prefixFinset v q) := card_le_card hLX_sub
      _ = #(N_left ∩ X) - #(prefixFinset v q) := card_sdiff_of_subset hq_sub
      _ = #(N_left ∩ X) - q := by rw [card_prefixFinset v hqn]
  have hLU'_card : #(L ∩ U') ≤ #(N_left ∩ U') :=
    card_le_card (inter_subset_inter_right inter_subset_right)
  have hL_union : #(L ∩ (U' ∪ X)) ≤ #(L ∩ U') + #(L ∩ X) := by
    rw [inter_union_distrib_left]
    exact card_union_le _ _
  have hL_sdiff : #L ≤ #(L \ (U' ∪ X)) + #(L ∩ (U' ∪ X)) := by
    rw [add_comm, card_inter_add_card_sdiff]
  have hbound : m - i + #(N_left ∩ U') + #(N_left ∩ X) ≤
      backDegree G' v (v.symm t') + q := hclaim t' ht'
  change m - i ≤ #(L \ (U' ∪ X))
  omega

/-- **Inductive step of Claim 3.1** (Equations (4)–(5), , , Section 3,
lines 401–428, pp. 6–7): if `v` is an MA ordering of `G`, `HasClaimBackDegreeBound G v k X U' q m i`
holds with `i < m`, `t' ∈ U'`, and `s'` is the rightmost free left neighbor of `t'` in
`G' = maResidualGraph G v k`, then `HasClaimBackDegreeBound G v k X (insert s' U') q m (i + 1)`
holds. -/
theorem claim_backDegree_lower_bound_step [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) (k : ℕ) [DecidableRel (maResidualGraph G v k).Adj]
    {X U' : Finset V} {q m i : ℕ} (hi_lt : i < m)
    (hclaim : HasClaimBackDegreeBound G v k X U' q m i)
    {t' s' : V} (ht' : t' ∈ U') (hs'_lt : v.symm s' < v.symm t')
    (hs'_notU' : s' ∉ U')
    (hrightmost : ∀ z : V, v.symm s' < v.symm z → v.symm z < v.symm t' →
      (maResidualGraph G v k).Adj t' z → z ∈ U' ∪ X) :
    HasClaimBackDegreeBound G v k X (insert s' U') q m (i + 1) := by
  let G' := maResidualGraph G v k
  let U₁' := insert s' U'
  have hv' : IsMAOrdering G' v := isMAOrdering_maResidualGraph hv k
  have hstep_old : ∀ u' ∈ U',
      m - (i + 1) + #(prefixFinset v (v.symm u').val ∩ U₁') +
        #(prefixFinset v (v.symm u').val ∩ X) ≤
        backDegree G' v (v.symm u') + q := by
    intro u' hu'
    have h1 : m - i + #(prefixFinset v (v.symm u').val ∩ U') +
        #(prefixFinset v (v.symm u').val ∩ X) ≤
        backDegree G' v (v.symm u') + q := hclaim u' hu'
    have h2 : #(prefixFinset v (v.symm u').val ∩ U₁') ≤
        #(prefixFinset v (v.symm u').val ∩ U') + 1 := by
      have hsub : prefixFinset v (v.symm u').val ∩ insert s' U' ⊆
          insert s' (prefixFinset v (v.symm u').val ∩ U') := by
        intro z hz
        rcases mem_inter.mp hz with ⟨hz₁, hz₂⟩
        rcases mem_insert.mp hz₂ with hzs | hzU'
        · rw [hzs]; exact mem_insert_self s' _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hz₁, hzU'⟩)
      exact (card_le_card hsub).trans (card_insert_le _ _)
    omega
  have ht'_eq : #(prefixFinset v (v.symm t').val ∩ U₁') =
      #(prefixFinset v (v.symm t').val ∩ U') + 1 := by
    have hins : prefixFinset v (v.symm t').val ∩ insert s' U' =
        insert s' (prefixFinset v (v.symm t').val ∩ U') := by
      ext z
      simp only [mem_inter, mem_insert, mem_prefixFinset_iff]
      have hlt : (v.symm s').val < (v.symm t').val := hs'_lt
      exact ⟨fun ⟨h1, h2⟩ ↦ h2.elim Or.inl (fun h3 ↦ Or.inr ⟨h1, h3⟩),
        fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hlt, Or.inl h1⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩)⟩
    rw [hins, card_insert_of_notMem (fun h ↦ hs'_notU' (mem_inter.mp h).2)]
  have ht'_bound :
      m - (i + 1) + #(prefixFinset v (v.symm t').val ∩ U₁') +
        #(prefixFinset v (v.symm t').val ∩ X) ≤
        backDegree G' v (v.symm t') + q := by
    have h1 : m - i + #(prefixFinset v (v.symm t').val ∩ U') +
        #(prefixFinset v (v.symm t').val ∩ X) ≤
        backDegree G' v (v.symm t') + q := hclaim t' ht'
    omega
  rw [hasClaimBackDegreeBound_iff]
  intro u' hu'
  rcases mem_insert.mp hu' with hu's | hu'U'
  · rw [hu's]
    let N_s := prefixFinset v (v.symm s').val
    let N_t := prefixFinset v (v.symm t').val
    have hNs_sub_Nt : N_s ⊆ N_t := fun z hz ↦
      (mem_prefixFinset_iff v).mpr (lt_trans ((mem_prefixFinset_iff v).mp hz) hs'_lt)
    let Y := G'.neighborFinset t' ∩ (N_t \ N_s)
    have hback_t_split : backDegree G' v (v.symm t') = setDegree G' t' N_s + #Y := by
      rw [backDegree_def, setDegree_def, setDegree_def, Equiv.apply_symm_apply]
      have hunion : G'.neighborFinset t' ∩ N_t =
          (G'.neighborFinset t' ∩ N_s) ∪ Y := by
        ext z
        simp only [Y, mem_union, mem_inter, mem_sdiff]
        exact ⟨fun ⟨h1, h2⟩ ↦ by by_cases h3 : z ∈ N_s <;> tauto,
          fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, hNs_sub_Nt h2⟩) (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)⟩
      have hdisj : Disjoint (G'.neighborFinset t' ∩ N_s) Y := by
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        exact (mem_sdiff.mp (mem_inter.mp hz₂).2).2 (mem_inter.mp hz₁).2
      rw [hunion, card_union_of_disjoint hdisj]
    have hma_st : setDegree G' t' N_s ≤ backDegree G' v (v.symm s') := by
      rw [backDegree_def, Equiv.apply_symm_apply]
      rcases Nat.eq_zero_or_pos (v.symm s').val with h0 | hpos
      · simp [N_s, h0]
      · simpa [N_s] using isMAOrdering_iff.mp hv' (v.symm s') (v.symm t') hpos hs'_lt.le
    have hY_sub : Y ⊆ ((N_t ∩ U₁') \ (N_s ∩ U₁')) ∪ ((N_t ∩ X) \ (N_s ∩ X)) := by
      intro z hz
      rcases mem_inter.mp hz with ⟨hadj_tz, hdiff⟩
      rcases mem_sdiff.mp hdiff with ⟨hz_Nt, hz_not_Ns⟩
      have hzt : v.symm z < v.symm t' := (mem_prefixFinset_iff v).mp hz_Nt
      have hsz : v.symm s' ≤ v.symm z := not_lt.mp ((mem_prefixFinset_iff v).not.mp hz_not_Ns)
      have hz_mem : z ∈ U₁' ∪ X := by
        rcases eq_or_lt_of_le hsz with heq | hlt
        · have hzs : z = s' := v.symm.injective heq.symm
          exact mem_union_left _ (hzs ▸ mem_insert_self s' U')
        · have h := hrightmost z hlt hzt ((mem_neighborFinset G' t' z).mp hadj_tz)
          rcases mem_union.mp h with hzU' | hzX
          · exact mem_union_left _ (mem_insert_of_mem hzU')
          · exact mem_union_right _ hzX
      rcases mem_union.mp hz_mem with hzU₁' | hzX
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hz_Nt, hzU₁'⟩,
          fun h ↦ hz_not_Ns (mem_inter.mp h).1⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hz_Nt, hzX⟩,
          fun h ↦ hz_not_Ns (mem_inter.mp h).1⟩)
    have hY_card : #Y + #(N_s ∩ U₁') + #(N_s ∩ X) ≤ #(N_t ∩ U₁') + #(N_t ∩ X) := by
      have h1 : #Y ≤ #((N_t ∩ U₁') \ (N_s ∩ U₁')) + #((N_t ∩ X) \ (N_s ∩ X)) :=
        (card_le_card hY_sub).trans (card_union_le _ _)
      have h2 := card_sdiff_add_card_eq_card (inter_subset_inter_right hNs_sub_Nt : N_s ∩ U₁' ⊆ _)
      have h3 := card_sdiff_add_card_eq_card (inter_subset_inter_right hNs_sub_Nt : N_s ∩ X ⊆ _)
      omega
    change m - (i + 1) + #(N_s ∩ U₁') + #(N_s ∩ X) ≤ backDegree G' v (v.symm s') + q
    change m - (i + 1) + #(N_t ∩ U₁') + #(N_t ∩ X) ≤ backDegree G' v (v.symm t') + q at ht'_bound
    omega
  · exact hstep_old u' hu'U'

/-- **Iterative greedy tree-embedding theorem with Claim 3.1 invariant** (Section 3, lines 346–434,
pp. 5–7): for any finite tree `T : SimpleGraph W` (`hT : T.IsTree`) of order `m = Fintype.card W`,
any chosen root `r : W`, any MA ordering `v : Fin n ≃ V` of `G` with `prefixFinset v q ⊆ X`,
`q ≤ k`, and rightmost vertex `r' ∉ X` of `V \ X` satisfying `k + (m - 1) + #X ≤ G.degree r' + q`,
at every step `1 ≤ i ≤ m` there exist a connected induced subtree `U ⊆ V(T)` of order `i`
containing `r` and a copy `f : (T.induce U).Copy (maResidualGraph G v k)` mapping `r` to `r'` into
`V \ X` satisfying `HasClaimBackDegreeBound G v k X (Finset.univ.image f) q m i`. -/
theorem exists_rooted_induce_copy_with_claim_bound [Fintype V] [DecidableEq V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) (k : ℕ) [DecidableRel (maResidualGraph G v k).Adj]
    {X : Finset V} {q : ℕ} (hqk : q ≤ k) (hqn : q ≤ n) (hqX : prefixFinset v q ⊆ X)
    {r' : V} (hr'X : r' ∉ X) (hright : ∀ u ∉ X, v.symm u ≤ v.symm r')
    {T : SimpleGraph W} (hT : T.IsTree) (r : W)
    (hdeg : k + (Fintype.card W - 1) + #X ≤ G.degree r' + q)
    {i : ℕ} (hi_pos : 1 ≤ i) (hi_le : i ≤ Fintype.card W) :
    ∃ (U : Finset W) (hr : r ∈ U) (f : (T.induce (U : Set W)).Copy (maResidualGraph G v k)),
      #U = i ∧ (T.induce (U : Set W)).Connected ∧
      f ⟨r, hr⟩ = r' ∧ Disjoint (Finset.univ.image f) X ∧
      HasClaimBackDegreeBound G v k X (Finset.univ.image f) q (Fintype.card W) i := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = d + 1 := Nat.exists_eq_add_of_le' hi_pos
  clear hi_pos
  revert hi_le
  induction d with
  | zero =>
    intro _
    let U : Finset W := {r}
    have hr : r ∈ U := mem_singleton_self r
    have hsub : Subsingleton ↥(U : Set W) :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)⟩
    have hne : Nonempty ↥(U : Set W) := ⟨⟨r, hr⟩⟩
    let f : (T.induce (U : Set W)).Copy (maResidualGraph G v k) :=
      ⟨⟨fun _ ↦ r', fun {x y} hxy ↦ absurd (Subsingleton.elim x y) hxy.ne⟩,
        Function.injective_of_subsingleton _⟩
    have himg : Finset.univ.image f = {r'} := by
      ext z
      simp only [f, mem_image, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨r, hr⟩, h.symm⟩⟩
    refine ⟨U, hr, f, card_singleton r, Connected.of_subsingleton, rfl, ?_, ?_⟩
    · rw [himg, disjoint_singleton_left]; exact hr'X
    · rw [himg]
      exact claim_backDegree_lower_bound_base G v k hr'X hright hdeg
  | succ d ih =>
    intro hi_le
    obtain ⟨U, hr, f, hU_card, hU_conn, hfr, hdisj, hclaim⟩ := ih (by omega)
    have hlt : #U < Fintype.card W := by omega
    obtain ⟨t, htU, s, hsU, hts, huniq, hconn'⟩ :=
      exists_tree_extension_vertex hT hU_conn hlt
    let t' := f ⟨t, htU⟩
    have ht'_mem : t' ∈ Finset.univ.image f :=
      mem_image_of_mem f (mem_univ (⟨t, htU⟩ : ↥(U : Set W)))
    let G' := maResidualGraph G v k
    let U' := Finset.univ.image f
    let L_free := (G'.neighborFinset t' ∩ prefixFinset v (v.symm t').val) \ (U' ∪ X)
    have hfree_card : Fintype.card W - (d + 1) ≤ #L_free :=
      card_free_left_neighbors_ge_of_claim G v hqk hqn hqX hdisj hclaim ht'_mem
    have hfree_ne : L_free.Nonempty := card_pos.mp (by omega)
    let idxSet := L_free.image v.symm
    have hidx_ne : idxSet.Nonempty := hfree_ne.image v.symm
    let j_max := idxSet.max' hidx_ne
    let s' := v j_max
    have hs'_mem_free : s' ∈ L_free := by
      obtain ⟨z, hz, hzj⟩ := mem_image.mp (max'_mem idxSet hidx_ne)
      have hzs : z = s' := by dsimp [s', j_max]; rw [← hzj, Equiv.apply_symm_apply]
      exact hzs ▸ hz
    rcases mem_sdiff.mp hs'_mem_free with ⟨hs'_L, hs'_not_UX⟩
    rcases mem_inter.mp hs'_L with ⟨hs'_nbr, hs'_left⟩
    have hs'_notU' : s' ∉ U' := fun h ↦ hs'_not_UX (mem_union_left _ h)
    have hs'_notX : s' ∉ X := fun h ↦ hs'_not_UX (mem_union_right _ h)
    have hs'_adj : G'.Adj t' s' := (mem_neighborFinset G' t' s').mp hs'_nbr
    have hs'_lt : v.symm s' < v.symm t' := (mem_prefixFinset_iff v).mp hs'_left
    have hrightmost : ∀ z : V, v.symm s' < v.symm z → v.symm z < v.symm t' →
        G'.Adj t' z → z ∈ U' ∪ X := by
      intro z hsz hzt hadj_tz
      by_contra hnot_UX
      have hz_free : z ∈ L_free :=
        mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_neighborFinset G' t' z).mpr hadj_tz,
          (mem_prefixFinset_iff v).mpr hzt⟩, hnot_UX⟩
      have hle : v.symm z ≤ v.symm s' := by
        simpa [s', j_max] using le_max' idxSet (v.symm z) (mem_image_of_mem _ hz_free)
      exact not_le_of_gt hsz hle
    obtain ⟨f', hf'_old, _, hf'_img⟩ :=
      extend_induce_copy htU hsU huniq f hs'_notU' hs'_adj
    refine ⟨insert s U, mem_insert_of_mem hr, f', ?_, hconn', ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hsU, hU_card]
    · rw [hf'_old ⟨r, hr⟩, hfr]
    · rw [hf'_img, disjoint_insert_left]
      exact ⟨hs'_notX, hdisj⟩
    · rw [hf'_img]
      exact claim_backDegree_lower_bound_step hv k (by omega) hclaim ht'_mem hs'_lt hs'_notU'
        hrightmost

/-- **Rooted tree copy in `maResidualGraph G v k` avoiding `X`** (Section 3, lines 346–434 &
485–498): for any finite tree `T : SimpleGraph W` (`hT : T.IsTree`) with root `r : W`, any MA
ordering `v : Fin n ≃ V` of `G` with `prefixFinset v q ⊆ X`, `q ≤ k`, and rightmost vertex
`r' ∉ X` of `V \ X` satisfying `k + (Fintype.card W - 1) + #X ≤ G.degree r' + q`, there exists a
copy `f : T.Copy (maResidualGraph G v k)` such that `f r = r'`, `Disjoint (Finset.univ.image f) X`,
and `HasClaimBackDegreeBound G v k X (Finset.univ.image f) q (Fintype.card W) (Fintype.card W)`. -/
theorem exists_rooted_copy_maResidualGraph [Fintype V] [DecidableEq V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) (k : ℕ) [DecidableRel (maResidualGraph G v k).Adj]
    {X : Finset V} {q : ℕ} (hqk : q ≤ k) (hqn : q ≤ n) (hqX : prefixFinset v q ⊆ X)
    {r' : V} (hr'X : r' ∉ X) (hright : ∀ u ∉ X, v.symm u ≤ v.symm r')
    {T : SimpleGraph W} (hT : T.IsTree) (r : W)
    (hdeg : k + (Fintype.card W - 1) + #X ≤ G.degree r' + q) :
    ∃ f : T.Copy (maResidualGraph G v k),
      f r = r' ∧ Disjoint (Finset.univ.image f) X ∧
      HasClaimBackDegreeBound G v k X (Finset.univ.image f) q
        (Fintype.card W) (Fintype.card W) := by
  classical
  have := hT.connected.nonempty
  have hm_pos : 1 ≤ Fintype.card W := Fintype.card_pos
  obtain ⟨U, hr, f₀, hU_card, _, hfr, hdisj, hclaim⟩ :=
    exists_rooted_induce_copy_with_claim_bound hv k hqk hqn hqX hr'X hright hT r hdeg hm_pos le_rfl
  have hU_univ : U = Finset.univ := eq_univ_of_card U hU_card
  let toInduce : T.Copy (T.induce (U : Set W)) :=
    ⟨⟨fun w ↦ ⟨w, hU_univ ▸ mem_univ w⟩, fun h ↦ h⟩,
      fun a b h ↦ congrArg Subtype.val h⟩
  let f : T.Copy (maResidualGraph G v k) := f₀.comp toInduce
  have himg : Finset.univ.image f = Finset.univ.image f₀ := by
    ext z
    simp only [f, toInduce, Copy.comp_apply, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨⟨w, hU_univ ▸ mem_univ w⟩, hw⟩, fun ⟨⟨w, _⟩, hw⟩ ↦ ⟨w, hw⟩⟩
  refine ⟨f, hfr, himg ▸ hdisj, himg ▸ hclaim⟩

/-! ### 3. Theorem 1.3, Theorem 1.1, Single-Vertex-Avoiding Corollary, and Theorem 3.2 -/

/-- Any proper subset `X ≠ Finset.univ` admits a rightmost vertex `r' ∉ X` with respect to an
ordering `v : Fin n ≃ V`. -/
theorem exists_rightmost_notMem [Fintype V]
    {n : ℕ} (v : Fin n ≃ V) {X : Finset V} (hX : X ≠ Finset.univ) :
    ∃ r' ∉ X, ∀ u ∉ X, v.symm u ≤ v.symm r' := by
  classical
  have hne : (Finset.univ \ X).Nonempty :=
    sdiff_nonempty.mpr fun h ↦ hX (eq_univ_iff_forall.mpr fun u ↦ h (mem_univ u))
  let idxSet := (Finset.univ \ X).image v.symm
  have hidx_ne : idxSet.Nonempty := hne.image v.symm
  let r' := v (idxSet.max' hidx_ne)
  have hr'_mem : r' ∈ Finset.univ \ X := by
    obtain ⟨z, hz, hzr⟩ := mem_image.mp (max'_mem idxSet hidx_ne)
    have hEq : z = r' := by dsimp [r']; rw [← hzr, Equiv.apply_symm_apply]
    exact hEq ▸ hz
  refine ⟨r', (mem_sdiff.mp hr'_mem).2, fun u huX ↦ ?_⟩
  simpa [r'] using le_max' idxSet (v.symm u)
    (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ u, huX⟩))

/-- Monotonicity of `IsLocalVertexConnCert` with respect to intermediate spanning subgraphs
`H₁ ≤ H₂ ≤ G`. -/
theorem IsLocalVertexConnCert.mono {G H₁ H₂ : SimpleGraph V} {k : ℕ}
    (hcert : IsLocalVertexConnCert G H₁ k) (h₁₂ : H₁ ≤ H₂) (h₂G : H₂ ≤ G) :
    IsLocalVertexConnCert G H₂ k :=
  isLocalVertexConnCert_iff.mpr ⟨h₂G, fun u v l hlk hG ↦
    ((isLocalVertexConnCert_iff.mp hcert).2 u v l hlk hG).mono h₁₂⟩

/-- Monotonicity of `IsLocalEdgeConnCert` with respect to intermediate spanning subgraphs
`H₁ ≤ H₂ ≤ G`. -/
theorem IsLocalEdgeConnCert.mono {G H₁ H₂ : SimpleGraph V} {k : ℕ}
    (hcert : IsLocalEdgeConnCert G H₁ k) (h₁₂ : H₁ ≤ H₂) (h₂G : H₂ ≤ G) :
    IsLocalEdgeConnCert G H₂ k :=
  isLocalEdgeConnCert_iff.mpr ⟨h₂G, fun u v l hlk hG ↦
    ((isLocalEdgeConnCert_iff.mp hcert).2 u v l hlk hG).mono h₁₂⟩

/-- **Theorem 1.3 (Local connectivity-certificate version,
, Section 1 p. 2 & Section 3 pp. 5–8)**: let `G` be a
finite simple graph, `T` be a tree of order `m = Fintype.card W`, `X ≠ Finset.univ`, and `q ≤ k`.
If `G[X]` contains a clique `S` of size `q` (`S ⊆ X` and `G.IsNClique q S`) and
`k + (m - 1) + #X ≤ G.degree u + q` for all `u ∉ X`, then there exists a copy `f : T.Copy G`
avoiding `X` (`∀ w, f w ∉ X`) such that `G.deleteEdges f.edgeSet` is both a local `k`-connectivity
certificate and a local `k`-edge-connectivity certificate of `G`. -/
theorem exists_copy_avoiding_isLocalConnCert_deleteEdges [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : SimpleGraph W} (hT : T.IsTree)
    {X S : Finset V} (hX : X ≠ Finset.univ) (hSX : S ⊆ X)
    {k q : ℕ} (hqk : q ≤ k) (hclique : G.IsNClique q S)
    (hdeg : ∀ u ∉ X, k + (Fintype.card W - 1) + #X ≤ G.degree u + q) :
    ∃ f : T.Copy G, (∀ w : W, f w ∉ X) ∧
      IsLocalVertexConnCert G (G.deleteEdges f.edgeSet) k ∧
      IsLocalEdgeConnCert G (G.deleteEdges f.edgeSet) k := by
  classical
  obtain ⟨v, hv, hpref⟩ := exists_isMAOrdering_extending_clique G S hclique.isClique
  have hqn : q ≤ Fintype.card V := by
    rw [← hclique.card_eq]
    exact card_le_univ S
  have hqX : prefixFinset v q ⊆ X := by
    rw [← hclique.card_eq, hpref]
    exact hSX
  obtain ⟨r', hr'X, hright⟩ := exists_rightmost_notMem v hX
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨f₀, _, hdisj, _⟩ :=
    exists_rooted_copy_maResidualGraph hv k hqk hqn hqX hr'X hright hT r (hdeg r' hr'X)
  let f : T.Copy G :=
    ⟨⟨f₀, fun h ↦ maResidualGraph_le G v k (f₀.toHom.map_rel h)⟩, f₀.injective⟩
  have hf_notX : ∀ w : W, f w ∉ X := fun w ↦
    Finset.disjoint_left.mp hdisj (mem_image_of_mem f₀ (mem_univ w))
  have hf_sub : f.edgeSet ⊆ (maResidualGraph G v k).edgeSet :=
    PaperLib.SimpleGraph.Copy.edgeSet_subset f₀
  have hspan_le : maSpanningSubgraph G v k ≤ G.deleteEdges f.edgeSet :=
    maSpanningSubgraph_le_deleteEdges_of_subset_maResidualGraph G v k hf_sub
  exact ⟨f, hf_notX,
    (isLocalVertexConnCert_maSpanningSubgraph hv k).mono hspan_le (deleteEdges_le _),
    (isLocalEdgeConnCert_maSpanningSubgraph hv k).mono hspan_le (deleteEdges_le _)⟩

/-- **Theorem 1.3 (Vertex-connected version, , Section 1,
p. 2 & Section 3, p. 5)**: let `G` be a `k`-connected graph, `T` be a tree of order
`m = Fintype.card W`, `X ≠ Finset.univ`, and `q ≤ k`. If `G[X]` contains a clique `S ⊆ X` of size
`q` and `k + m - 1 + #X - q ≤ G.degree u` for all `u ∉ X`, then there exists a copy `f : T.Copy G`
avoiding `X` such that `G.deleteEdges f.edgeSet` is `k`-connected. -/
theorem exists_copy_avoiding_isVertexConnected_deleteEdges [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsVertexConnected k)
    {T : SimpleGraph W} (hT : T.IsTree) {X S : Finset V} (hX : X ≠ Finset.univ) (hSX : S ⊆ X)
    {q : ℕ} (hqk : q ≤ k) (hclique : G.IsNClique q S)
    (hdeg : ∀ u ∉ X, k + Fintype.card W - 1 + #X - q ≤ G.degree u) :
    ∃ f : T.Copy G, (∀ w : W, f w ∉ X) ∧ (G.deleteEdges f.edgeSet).IsVertexConnected k := by
  have := hT.connected.nonempty
  have hm_pos : 1 ≤ Fintype.card W := Fintype.card_pos
  have hq_le_X : q ≤ #X := hclique.card_eq ▸ card_le_card hSX
  obtain ⟨f, hfX, hcert, _⟩ :=
    exists_copy_avoiding_isLocalConnCert_deleteEdges (G := G) hT hX hSX hqk hclique
      (fun u hu ↦ by have := hdeg u hu; omega)
  exact ⟨f, hfX, hcert.isVertexConnected hG⟩

/-- **Theorem 1.3 (Edge-connected version, , Section 1,
p. 2 & Section 3, p. 5)**: let `G` be a `k`-edge-connected graph, `T` be a tree of order
`m = Fintype.card W`, `X ≠ Finset.univ`, and `q ≤ k`. If `G[X]` contains a clique `S ⊆ X` of size
`q` and `k + m - 1 + #X - q ≤ G.degree u` for all `u ∉ X`, then there exists a copy `f : T.Copy G`
avoiding `X` such that `G.deleteEdges f.edgeSet` is `k`-edge-connected. -/
theorem exists_copy_avoiding_isEdgeConnected_deleteEdges [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsEdgeConnected k)
    {T : SimpleGraph W} (hT : T.IsTree) {X S : Finset V} (hX : X ≠ Finset.univ) (hSX : S ⊆ X)
    {q : ℕ} (hqk : q ≤ k) (hclique : G.IsNClique q S)
    (hdeg : ∀ u ∉ X, k + Fintype.card W - 1 + #X - q ≤ G.degree u) :
    ∃ f : T.Copy G, (∀ w : W, f w ∉ X) ∧ (G.deleteEdges f.edgeSet).IsEdgeConnected k := by
  have := hT.connected.nonempty
  have hm_pos : 1 ≤ Fintype.card W := Fintype.card_pos
  have hq_le_X : q ≤ #X := hclique.card_eq ▸ card_le_card hSX
  obtain ⟨f, hfX, _, hcert⟩ :=
    exists_copy_avoiding_isLocalConnCert_deleteEdges (G := G) hT hX hSX hqk hclique
      (fun u hu ↦ by have := hdeg u hu; omega)
  exact ⟨f, hfX, hcert.isEdgeConnected hG⟩

/-- **Theorem 3.2 (Local connectivity certificate strengthening of Hasunuma's conjecture,
Section 3, p. 8)**: let `G` be a finite nonempty simple graph and `T` be a tree of order
`m = Fintype.card W`. If `k + m - 1 ≤ G.minDegree`, then `G` contains a copy `f : T.Copy G` such
that `G.deleteEdges f.edgeSet` is both a local `k`-connectivity certificate and a local
`k`-edge-connectivity certificate of `G`. -/
theorem exists_copy_isLocalConnCert_deleteEdges [Fintype V] [Nonempty V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {T : SimpleGraph W} (hT : T.IsTree)
    (hmin : k + Fintype.card W - 1 ≤ G.minDegree) :
    ∃ f : T.Copy G,
      IsLocalVertexConnCert G (G.deleteEdges f.edgeSet) k ∧
      IsLocalEdgeConnCert G (G.deleteEdges f.edgeSet) k := by
  have := hT.connected.nonempty
  have hm_pos : 1 ≤ Fintype.card W := Fintype.card_pos
  have hX : (∅ : Finset V) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  obtain ⟨f, _, hcert_v, hcert_e⟩ :=
    exists_copy_avoiding_isLocalConnCert_deleteEdges (G := G) hT hX (Subset.refl ∅)
      (Nat.zero_le k) (isNClique_empty.mpr rfl) (fun u _ ↦ by
        have hdu : k + Fintype.card W - 1 ≤ G.degree u := hmin.trans (G.minDegree_le_degree u)
        simp only [card_empty, add_zero]
        omega)
  exact ⟨f, hcert_v, hcert_e⟩

/-- **Theorem 3.2 (Local `k`-connectivity certificate version, Section 3, p. 8)**. -/
theorem exists_copy_isLocalVertexConnCert_deleteEdges [Fintype V] [Nonempty V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {T : SimpleGraph W} (hT : T.IsTree)
    (hmin : k + Fintype.card W - 1 ≤ G.minDegree) :
    ∃ f : T.Copy G, IsLocalVertexConnCert G (G.deleteEdges f.edgeSet) k := by
  obtain ⟨f, hcert, _⟩ := exists_copy_isLocalConnCert_deleteEdges hT hmin
  exact ⟨f, hcert⟩

/-- **Theorem 3.2 (Local `k`-edge-connectivity certificate version, Section 3, p. 8)**. -/
theorem exists_copy_isLocalEdgeConnCert_deleteEdges [Fintype V] [Nonempty V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {T : SimpleGraph W} (hT : T.IsTree)
    (hmin : k + Fintype.card W - 1 ≤ G.minDegree) :
    ∃ f : T.Copy G, IsLocalEdgeConnCert G (G.deleteEdges f.edgeSet) k := by
  obtain ⟨f, _, hcert⟩ := exists_copy_isLocalConnCert_deleteEdges hT hmin
  exact ⟨f, hcert⟩

/-- **Theorem 1.1 (Hasunuma's conjecture, Vertex-connected version,
, Section 1 p. 1 & Section 3 p. 5)**: if `G` is a `k`-connected
graph, `T` is a tree of order `m = Fintype.card W`, and `k + m - 1 ≤ G.minDegree`, then `G`
contains a copy `f : T.Copy G` such that `G.deleteEdges f.edgeSet` is `k`-connected. -/
theorem exists_copy_isVertexConnected_deleteEdges [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsVertexConnected k)
    {T : SimpleGraph W} (hT : T.IsTree)
    (hmin : k + Fintype.card W - 1 ≤ G.minDegree) :
    ∃ f : T.Copy G, (G.deleteEdges f.edgeSet).IsVertexConnected k := by
  have := hG.nonempty
  obtain ⟨f, hcert⟩ := exists_copy_isLocalVertexConnCert_deleteEdges hT hmin
  exact ⟨f, hcert.isVertexConnected hG⟩

/-- **Theorem 1.1 (Hasunuma's conjecture, Edge-connected version,
, Section 1 p. 1 & Section 3 p. 5)**: if `G` is a nonempty
`k`-edge-connected graph, `T` is a tree of order `m = Fintype.card W`, and
`k + m - 1 ≤ G.minDegree`, then `G` contains a copy `f : T.Copy G` such that
`G.deleteEdges f.edgeSet` is `k`-edge-connected. -/
theorem exists_copy_isEdgeConnected_deleteEdges [Fintype V] [Nonempty V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : G.IsEdgeConnected k)
    {T : SimpleGraph W} (hT : T.IsTree)
    (hmin : k + Fintype.card W - 1 ≤ G.minDegree) :
    ∃ f : T.Copy G, (G.deleteEdges f.edgeSet).IsEdgeConnected k := by
  obtain ⟨f, hcert⟩ := exists_copy_isLocalEdgeConnCert_deleteEdges hT hmin
  exact ⟨f, hcert.isEdgeConnected hG⟩

/-- **Single-vertex-avoiding corollary of Theorem 1.3 (Vertex-connected version, Section 1,
lines 193–195, p. 2)**: if `G` is a `k`-connected graph (`k ≥ 1`), `T` is a tree of order
`m = Fintype.card W`, `k + m - 1 ≤ G.minDegree`, and `v₀ : V` is any given vertex, then `G`
contains a copy `f : T.Copy G` avoiding `v₀` (`∀ w, f w ≠ v₀`) such that
`G.deleteEdges f.edgeSet` is `k`-connected. -/
theorem exists_copy_avoiding_vertex_isVertexConnected_deleteEdges [Fintype V]
    [Fintype W] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hG : G.IsVertexConnected k) {T : SimpleGraph W} (hT : T.IsTree)
    (hmin : k + Fintype.card W - 1 ≤ G.minDegree) (v₀ : V) :
    ∃ f : T.Copy G, (∀ w : W, f w ≠ v₀) ∧ (G.deleteEdges f.edgeSet).IsVertexConnected k := by
  classical
  have hcard : k + 1 ≤ Fintype.card V := by
    have h := hG.add_one_le_card
    rw [ENat.card_eq_coe_fintype_card] at h
    exact_mod_cast h
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hX : ({v₀} : Finset V) ≠ Finset.univ := by
    obtain ⟨u, hu⟩ := exists_ne v₀
    exact fun hEq ↦ hu (mem_singleton.mp (hEq ▸ mem_univ u))
  obtain ⟨f, hf, hconn⟩ :=
    exists_copy_avoiding_isVertexConnected_deleteEdges hG hT hX (Subset.refl {v₀}) hk
      (isNClique_singleton.mpr rfl) (fun u _ ↦ by
        simpa [card_singleton] using hmin.trans (G.minDegree_le_degree u))
  exact ⟨f, fun w hw ↦ hf w (mem_singleton.mpr hw), hconn⟩

/-- **Single-vertex-avoiding corollary of Theorem 1.3 (Edge-connected version, Section 1,
lines 193–195, p. 2)**: if `G` is a `k`-edge-connected graph (`k ≥ 1`), `T` is a tree of order
`m = Fintype.card W`, `k + m - 1 ≤ G.minDegree`, and `v₀ : V` is any given vertex, then `G`
contains a copy `f : T.Copy G` avoiding `v₀` (`∀ w, f w ≠ v₀`) such that
`G.deleteEdges f.edgeSet` is `k`-edge-connected. -/
theorem exists_copy_avoiding_vertex_isEdgeConnected_deleteEdges [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hG : G.IsEdgeConnected k) {T : SimpleGraph W} (hT : T.IsTree)
    (hmin : k + Fintype.card W - 1 ≤ G.minDegree) (v₀ : V) :
    ∃ f : T.Copy G, (∀ w : W, f w ≠ v₀) ∧ (G.deleteEdges f.edgeSet).IsEdgeConnected k := by
  classical
  have hW_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hdeg_pos : 1 ≤ G.degree v₀ := by
    have h1 := G.minDegree_le_degree v₀
    omega
  have hlt := G.degree_lt_card_verts v₀
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hX : ({v₀} : Finset V) ≠ Finset.univ := by
    obtain ⟨u, hu⟩ := exists_ne v₀
    exact fun hEq ↦ hu (mem_singleton.mp (hEq ▸ mem_univ u))
  obtain ⟨f, hf, hconn⟩ :=
    exists_copy_avoiding_isEdgeConnected_deleteEdges hG hT hX (Subset.refl {v₀}) hk
      (isNClique_singleton.mpr rfl) (fun u _ ↦ by
        simpa [card_singleton] using hmin.trans (G.minDegree_le_degree u))
  exact ⟨f, fun w hw ↦ hf w (mem_singleton.mpr hw), hconn⟩

def _root_.SimpleGraph.ClayJordanRemovableTreeHypothesis : Prop :=
  ∀ (n s k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : SimpleGraph (Fin s)) [DecidableRel T.Adj],
    G.IsVertexConnected k → (∀ v : Fin n, k + s - 1 ≤ G.degree v) → T.IsTree →
    ∃ f : T.Copy G, (G.deleteEdges (Sym2.map f '' T.edgeSet)).IsVertexConnected k

/-- **Unconditional proof of `SimpleGraph.ClayJordanRemovableTreeHypothesis`** under standard Lean
axioms (Theorem 1.1, ). -/
theorem clayJordanRemovableTreeHypothesis_holds :
    SimpleGraph.ClayJordanRemovableTreeHypothesis := by
  intro n s k G _ T _ hG hdeg hT
  have := hG.nonempty
  have := hT.connected.nonempty
  have hs_pos : 1 ≤ s := Fintype.card_pos.trans_eq (Fintype.card_fin s)
  have hmin : k + Fintype.card (Fin s) - 1 ≤ G.minDegree := by
    obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
    have hd := hdeg v₀
    rw [Fintype.card_fin]
    omega
  obtain ⟨f, hf⟩ := exists_copy_isVertexConnected_deleteEdges hG hT hmin
  exact ⟨f, by simpa [PaperLib.SimpleGraph.Copy.edgeSet_def] using hf⟩

end Papers.arxiv_2608_03643
