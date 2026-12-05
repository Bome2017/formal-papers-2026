module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyun Ding, Xu Wang, "On the complexity
   of extensions of non-archimedean Polish groups admitting a compatible complete left-invariant
   metric", arXiv:2605.24379, https://arxiv.org/abs/2605.24379. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Topology.Algebra.Group.Perm
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.OpenSubgroupBasis
public import TauCeti.Topology.Algebra.Nonarchimedean.Pi
public import TauCeti.Topology.Algebra.Nonarchimedean.Quotient
public import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
public import PaperLib.Topology.Algebra.Group.RaikovCompletion

import PaperLib.Topology.Algebra.Group.OpenMapping

/-!
# Foundations of Non-Archimedean Polish, CLI, TSI, and Balanced Groups

This module develops in Lean with standard axioms the topological-group foundations for
`arXiv:2605.24379v1`:

1. **Decreasing group neighborhood bases (`IsDGNB`)**: existence on first-countable non-archimedean
   groups, closure under subgroups, shifts, normal quotients, binary and countable products, and
   topological group isomorphisms across universes, plus the canonical basis on `Equiv.Perm ℕ`.
2. **Continuous cross-sections and Polish quotients**: every quotient `G ⧸ H` of a non-archimedean
   Polish group `G` by a closed subgroup `H` admits a continuous section `G ⧸ H → G` and is Polish.
3. **Becker–Kechris embedding**: a Polish topological group is non-archimedean if and only if it is
   topologically isomorphic to a closed subgroup of `Equiv.Perm ℕ`.
4. **CLI and TSI groups (`IsCLIGroup`, `IsTSIGroup`)**: left-uniformity characterization of CLI
   groups, automatic bilateral completeness of completely metrizable groups, two-sided metric
   characterization of Polish TSI groups, TSI/CLI structure on commutative Polish groups, and
   permanence under topological isomorphisms, closed subgroups, countable products, and quotients
   by closed normal subgroups.
5. **Allison–Panagiotopoulos neighborhood rank (`nhdsRankLE`, `nhdsRank`, `groupRk`,
   `IsBalancedGroup`)**: transfinite ordinal rank, monotonicity, conjugation invariance, finite
   intersection bounds, and universe-polymorphic isomorphism invariance of $\alpha$-balancedness.

## Main declarations

- `IsDGNB`, `exists_isDGNB`, `IsDGNB.comap_subgroup`, `IsDGNB.shift`, `IsDGNB.map_quotient`,
  `IsDGNB.prod`, `IsDGNB.pi_nat`, `IsDGNB.comap_continuousMulEquiv`, `isDGNB_permNatOpenSubgroup`.
- `exists_continuous_section_quotientGroup`, `polishSpace_quotientGroup_of_isClosed`.
- `nonarchimedeanGroup_of_continuousMulEquiv`, `exists_closedSubgroup_permNat_continuousMulEquiv`,
  `nonarchimedeanGroup_iff_exists_closedSubgroup_permNat`.
- `IsCLIGroup`, `IsTSIGroup`, `isCLIGroup_iff_completeSpace_leftUniformSpace`,
  `completeSpace_twoSidedUniformSpace_of_isCompletelyMetrizableSpace`,
  `isTSIGroup_iff_exists_twoSidedInvariant_metricSpace`, `isTSIGroup_of_commGroup_polishSpace`,
  `IsCLIGroup.closedSubgroup`, `IsCLIGroup.pi_nat`, `IsCLIGroup.quotientGroup`.
- `IsOpenNhdsOne`, `nhdsRankLE`, `nhdsRank`, `groupRk`, `IsBalancedGroup`, `nhdsRank_anti_mono`,
  `nhdsRank_conj`, `nhdsRank_inter_le_max`, `nhdsRank_biInter_finset_le`.

## Source correspondence

- `manuV1.tex` §1 (line 163), §2 (lines 354, 408), §3 (line 633): `dgnb(G)`, Becker–Kechris
  characterization, and CLI/TSI permanence properties.
- `manuV1.tex` §2, Proposition 2.7 (`\label{basic property of rk}`, lines 414–436): `rk(V, U)`,
  `rk(G)`, and $\alpha$-balanced groups.

## Formalization Notes

In Section 2 (line 417 of `manuV1.tex`), the preliminary summary writes
`∀ g ∈ G (rk(V, g W g⁻¹) < β)` when recalling Allison and Panagiotopoulos's inductive clause for
`rk(V, U) ≤ β`, whereas Allison and Panagiotopoulos [Section 2, Proposition 2.3] and the authors'
own proofs in Section 3 (Lemma 3.3, line 489) quantify over `g ∈ U` and intersect with `U`:
`∀ g ∈ U, rk(V, U ∩ g W g⁻¹) < β`. We formalize the standard Allison–Panagiotopoulos definition
`nhdsRankLE`, under which Proposition 2.7 and Section 3 hold unconditionally.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped Pointwise Uniformity

namespace Papers.arxiv_2605_24379

universe u v w

/-! ### Non-Archimedean Permutation Groups and Decreasing Group Neighborhood Bases -/

/-- The symmetric group `Equiv.Perm α` of a discrete space `α` is non-archimedean. -/
scoped instance instNonarchimedeanGroupPerm (α : Type u) [TopologicalSpace α] [DiscreteTopology α] :
    NonarchimedeanGroup (Equiv.Perm α) where
  is_nonarchimedean U hU := by
    obtain ⟨s, hs, hsU⟩ := Equiv.Perm.hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hU
    exact ⟨⟨fixingSubgroup (Equiv.Perm α) s, Equiv.Perm.isOpen_fixingSubgroup hs⟩, hsU⟩

/-- Transport `NonarchimedeanGroup` across a topological group isomorphism `e : G ≃ₜ* H`. -/
theorem nonarchimedeanGroup_of_continuousMulEquiv {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [NonarchimedeanGroup H] (e : G ≃ₜ* H) :
    NonarchimedeanGroup G :=
  NonarchimedeanGroup.nonarchimedean_of_isOpenMap e.symm.toMonoidHom
    e.symm.continuous.continuousAt e.symm.toHomeomorph.isOpenMap

/-- A sequence `G_seq : ℕ → OpenSubgroup G` is a **decreasing group neighborhood basis** (`IsDGNB`)
if `G_seq 0 = ⊤`, `G_seq` is antitone, and `(G_seq n : Set G)` forms a basis of `𝓝 (1 : G)`. -/
@[mk_iff]
structure IsDGNB {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) : Prop where
  /-- The initial open subgroup is the entire ambient group `⊤`. -/
  zero_eq_top : G_seq 0 = ⊤
  /-- The sequence of open subgroups is decreasing with respect to inclusion. -/
  antitone : Antitone G_seq
  /-- The carriers of `G_seq` form a neighborhood basis of the identity `1 : G`. -/
  hasBasis : (𝓝 (1 : G)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (G_seq n : Set G))

/-- Every `IsDGNB` sequence forms an antitone neighborhood basis of `𝓝 (1 : G)`. -/
theorem IsDGNB.hasAntitoneBasis {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (h : IsDGNB G_seq) :
    (𝓝 (1 : G)).HasAntitoneBasis (fun n ↦ (G_seq n : Set G)) :=
  ⟨h.hasBasis, fun _ _ hmn ↦ h.antitone hmn⟩

/-- Every identity neighborhood contains some member of an `IsDGNB` sequence. -/
theorem IsDGNB.exists_subset {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (h : IsDGNB G_seq) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ n : ℕ, (G_seq n : Set G) ⊆ U := by
  obtain ⟨n, -, hn⟩ := h.hasBasis.mem_iff.mp hU
  exact ⟨n, hn⟩

/-- Every open subgroup of `G` contains some member of an `IsDGNB` sequence. -/
theorem IsDGNB.exists_le_openSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (h : IsDGNB G_seq) (V : OpenSubgroup G) :
    ∃ n : ℕ, G_seq n ≤ V :=
  h.exists_subset V.mem_nhds_one

/-- Every first-countable non-archimedean topological group admits an `IsDGNB` sequence. -/
theorem exists_isDGNB (G : Type u) [Group G] [TopologicalSpace G]
    [FirstCountableTopology G] [NonarchimedeanGroup G] :
    ∃ G_seq : ℕ → OpenSubgroup G, IsDGNB G_seq := by
  obtain ⟨V, -, hV⟩ :=
    (NonarchimedeanGroup.nhds_one_hasBasis_openSubgroup G).exists_antitone_subbasis
  let G_seq : ℕ → OpenSubgroup G | 0 => ⊤ | n + 1 => V n
  refine ⟨G_seq, rfl, fun m n hmn ↦ ?_, Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ ?_, ?_⟩⟩
  · cases m with
    | zero => cases n <;> exact le_top
    | succ m =>
      cases n with
      | zero => cases Nat.not_succ_le_zero m hmn
      | succ n => exact hV.antitone (Nat.le_of_succ_le_succ hmn)
  · obtain ⟨n, -, hn⟩ := hV.toHasBasis.mem_iff.mp hS
    exact ⟨n + 1, trivial, hn⟩
  · exact fun ⟨n, _, hn⟩ ↦ mem_of_superset (G_seq n).mem_nhds_one hn

/-- Restricting an `IsDGNB` sequence of `G` to any subgroup `H : Subgroup G` yields an `IsDGNB`. -/
theorem IsDGNB.comap_subgroup {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (h : IsDGNB G_seq) (H : Subgroup G) :
    IsDGNB (fun n ↦ (G_seq n).comap H.subtype continuous_subtype_val) where
  zero_eq_top := by ext x; rw [h.zero_eq_top]; exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  antitone _ _ hmn _ hx := h.antitone hmn hx
  hasBasis := by rw [nhds_induced]; exact h.hasBasis.comap ((↑) : H → G)

/-- Shifting an `IsDGNB` sequence by `k : ℕ` yields an `IsDGNB` on the open subgroup `G_seq k`. -/
theorem IsDGNB.shift {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (h : IsDGNB G_seq) (k : ℕ) :
    IsDGNB (fun n ↦ (G_seq (k + n)).comap (G_seq k : Subgroup G).subtype
      continuous_subtype_val) where
  zero_eq_top := by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
  antitone _ _ hmn _ hx := h.antitone (Nat.add_le_add_left hmn k) hx
  hasBasis := by
    rw [nhds_induced]
    refine Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ ?_, fun ⟨n, _, hn⟩ ↦ ?_⟩
    · obtain ⟨U, hU, hUS⟩ := Filter.mem_comap.mp hS
      obtain ⟨m, hm⟩ := h.exists_subset hU
      exact ⟨m, trivial, fun x hx ↦ hUS (hm (h.antitone (Nat.le_add_left m k) hx))⟩
    · exact Filter.mem_comap.mpr ⟨(G_seq (k + n) : Set G), (G_seq (k + n)).mem_nhds_one, hn⟩

/-- Pushing an `IsDGNB` sequence forward to `G ⧸ N` by a normal subgroup `N` yields an `IsDGNB`. -/
theorem IsDGNB.map_quotient {G : Type u} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {G_seq : ℕ → OpenSubgroup G} (h : IsDGNB G_seq)
    (N : Subgroup G) [N.Normal] :
    IsDGNB (fun n ↦ N.quotientOpenSubgroup (G_seq n)) where
  zero_eq_top := by
    ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← OpenSubgroup.mem_toSubgroup, N.toSubgroup_quotientOpenSubgroup, h.zero_eq_top]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨g, trivial, rfl⟩⟩
  antitone m n hmn := by
    rw [← OpenSubgroup.toSubgroup_le, N.toSubgroup_quotientOpenSubgroup,
      N.toSubgroup_quotientOpenSubgroup]
    exact Subgroup.map_mono (h.antitone hmn)
  hasBasis := by
    have hnhds : 𝓝 (1 : G ⧸ N) = Filter.map (QuotientGroup.mk' N) (𝓝 (1 : G)) :=
      QuotientGroup.nhds_eq N 1
    rw [hnhds]
    convert h.hasBasis.map (QuotientGroup.mk' N) using 1
    funext n
    rw [← OpenSubgroup.coe_toSubgroup, N.toSubgroup_quotientOpenSubgroup, Subgroup.coe_map,
      OpenSubgroup.coe_toSubgroup]

/-- Componentwise products of two `IsDGNB` sequences form an `IsDGNB` sequence on `G × H`. -/
theorem IsDGNB.prod {G : Type u} {H : Type v} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] {G_seq : ℕ → OpenSubgroup G} {H_seq : ℕ → OpenSubgroup H}
    (hG : IsDGNB G_seq) (hH : IsDGNB H_seq) :
    IsDGNB (fun n ↦ (G_seq n).prod (H_seq n)) where
  zero_eq_top := by
    ext ⟨x, y⟩; rw [hG.zero_eq_top, hH.zero_eq_top]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, trivial⟩⟩
  antitone _ _ hmn := Set.prod_mono (hG.antitone hmn) (hH.antitone hmn)
  hasBasis := by
    rw [nhds_prod_eq]
    refine Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ ?_, fun ⟨n, _, hn⟩ ↦ ?_⟩
    · obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hS
      obtain ⟨n₁, hn₁⟩ := hG.exists_subset hA
      obtain ⟨n₂, hn₂⟩ := hH.exists_subset hB
      have h₁ : (G_seq (max n₁ n₂) : Set G) ⊆ A :=
        (SetLike.coe_subset_coe.mpr (hG.antitone (le_max_left n₁ n₂))).trans hn₁
      have h₂ : (H_seq (max n₁ n₂) : Set H) ⊆ B :=
        (SetLike.coe_subset_coe.mpr (hH.antitone (le_max_right n₁ n₂))).trans hn₂
      exact ⟨max n₁ n₂, trivial, (Set.prod_mono h₁ h₂).trans hAB⟩
    · exact mem_of_superset
        (Filter.prod_mem_prod (G_seq n).mem_nhds_one (H_seq n).mem_nhds_one) hn

/-- The `n`-th diagonal product open subgroup `∏_{i < n} G_seq i n × ∏_{i ≥ n} G i`. -/
def piNatOpenSubgroup {G : ℕ → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (G_seq : ∀ i : ℕ, ℕ → OpenSubgroup (G i)) (n : ℕ) : OpenSubgroup (∀ i : ℕ, G i) where
  toSubgroup := Subgroup.pi (Finset.range n : Set ℕ) (fun i ↦ (G_seq i n).toSubgroup)
  isOpen' := isOpen_set_pi (Finset.range n).finite_toSet (fun i _ ↦ (G_seq i n).isOpen)

/-- Definitional characterization of membership in `piNatOpenSubgroup`. -/
@[simp, grind =]
theorem mem_piNatOpenSubgroup_iff {G : ℕ → Type u} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] {G_seq : ∀ i : ℕ, ℕ → OpenSubgroup (G i)}
    {n : ℕ} {f : ∀ i : ℕ, G i} :
    f ∈ piNatOpenSubgroup G_seq n ↔ ∀ i < n, f i ∈ G_seq i n := by
  change f ∈ Subgroup.pi (Finset.range n : Set ℕ) (fun i ↦ (G_seq i n).toSubgroup) ↔ _
  simp [Subgroup.mem_pi]

/-- Diagonal products of `IsDGNB` sequences form an `IsDGNB` on `∀ i : ℕ, G i`. -/
theorem IsDGNB.pi_nat {G : ℕ → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    {G_seq : ∀ i : ℕ, ℕ → OpenSubgroup (G i)} (hG : ∀ i, IsDGNB (G_seq i)) :
    IsDGNB (piNatOpenSubgroup G_seq) where
  zero_eq_top := by ext f; simp
  antitone m n hmn f hf := by
    rw [mem_piNatOpenSubgroup_iff] at hf ⊢
    exact fun i hi ↦ (hG i).antitone hmn (hf i (hi.trans_le hmn))
  hasBasis := by
    rw [nhds_pi]
    refine Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ ?_, fun ⟨n, _, hn⟩ ↦ ?_⟩
    · obtain ⟨F, t, ht, htS⟩ := Filter.mem_pi'.mp hS
      choose m hm using fun i : ℕ ↦ (hG i).exists_subset (ht i)
      let N : ℕ := F.sup (fun i ↦ max (i + 1) (m i))
      refine ⟨N, trivial, fun f hf ↦ htS fun i hi ↦ ?_⟩
      have hmax : max (i + 1) (m i) ≤ N := Finset.le_sup (f := fun j ↦ max (j + 1) (m j)) hi
      have hiN : i < N := Nat.lt_of_succ_le ((le_max_left _ _).trans hmax)
      exact hm i ((hG i).antitone ((le_max_right _ _).trans hmax)
        ((mem_piNatOpenSubgroup_iff.mp hf) i hiN))
    · have hmem : (piNatOpenSubgroup G_seq n : Set (∀ i, G i)) ∈
          Filter.pi fun i ↦ 𝓝 (1 : G i) := by
        rw [← nhds_pi]; exact (piNatOpenSubgroup G_seq n).mem_nhds_one
      exact mem_of_superset hmem hn

/-- Pulling back an `IsDGNB` sequence along `e : G ≃ₜ* H` across arbitrary universes. -/
theorem IsDGNB.comap_continuousMulEquiv {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {H_seq : ℕ → OpenSubgroup H} (hH : IsDGNB H_seq) (e : G ≃ₜ* H) :
    IsDGNB (fun n ↦ (H_seq n).comap e.toMonoidHom e.continuous) where
  zero_eq_top := by ext x; rw [hH.zero_eq_top]; exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  antitone _ _ hmn _ hx := hH.antitone hmn hx
  hasBasis := by
    have h := e.toHomeomorph.nhds_eq_comap (1 : G)
    change 𝓝 (1 : G) = (𝓝 (e 1)).comap e at h
    rw [map_one] at h; rw [h]; exact hH.hasBasis.comap e

/-- Pushing an `IsDGNB` sequence forward along `e : G ≃ₜ* H` across arbitrary universes. -/
theorem IsDGNB.map_continuousMulEquiv {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (e : G ≃ₜ* H) :
    IsDGNB (fun n ↦ (G_seq n).comap e.symm.toMonoidHom e.symm.continuous) :=
  hG.comap_continuousMulEquiv e.symm

/-- In a `T0Space` topological group, the intersection of an `IsDGNB` sequence is `{1}`. -/
theorem IsDGNB.iInter_eq_singleton_one {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T0Space G] {G_seq : ℕ → OpenSubgroup G} (h : IsDGNB G_seq) :
    (⋂ n : ℕ, (G_seq n : Set G)) = {1} := by
  ext x; simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h1 ↦ h1 ▸ fun n ↦ (G_seq n).one_mem⟩
  by_contra hx1
  obtain ⟨n, hn⟩ := h.exists_subset (isOpen_compl_singleton.mem_nhds (Ne.symm hx1))
  exact hn (hx n) rfl

/-- The `n`-th pointwise stabilizer open subgroup `{σ ∈ Equiv.Perm ℕ | ∀ i < n, σ i = i}`. -/
def permNatOpenSubgroup (n : ℕ) : OpenSubgroup (Equiv.Perm ℕ) where
  toSubgroup := fixingSubgroup (Equiv.Perm ℕ) (Finset.range n : Set ℕ)
  isOpen' := Equiv.Perm.isOpen_fixingSubgroup (Finset.range n).finite_toSet

/-- Membership in `permNatOpenSubgroup n` means fixing every natural number `< n`. -/
@[simp, grind =]
theorem mem_permNatOpenSubgroup_iff {n : ℕ} {σ : Equiv.Perm ℕ} :
    σ ∈ permNatOpenSubgroup n ↔ ∀ i < n, σ i = i := by
  change σ ∈ fixingSubgroup (Equiv.Perm ℕ) (Finset.range n : Set ℕ) ↔ _
  simp [mem_fixingSubgroup_iff, Equiv.Perm.smul_def]

/-- Finite initial-segment stabilizers form an `IsDGNB` on `Equiv.Perm ℕ`. -/
theorem isDGNB_permNatOpenSubgroup : IsDGNB permNatOpenSubgroup where
  zero_eq_top := by ext σ; simp
  antitone m n hmn σ hσ := by
    rw [mem_permNatOpenSubgroup_iff] at hσ ⊢
    exact fun i hi ↦ hσ i (hi.trans_le hmn)
  hasBasis := Filter.hasBasis_iff.mpr fun S ↦
    ⟨fun hS ↦ by
      obtain ⟨s, hs, hsS⟩ := Equiv.Perm.hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hS
      let F : Finset ℕ := hs.toFinset
      refine ⟨F.sup (· + 1), trivial, fun σ hσ ↦ hsS ?_⟩
      rw [SetLike.mem_coe, mem_fixingSubgroup_iff]
      intro i hi
      exact (mem_permNatOpenSubgroup_iff.mp hσ) i
        (Nat.lt_of_succ_le (Finset.le_sup (f := (· + 1)) (hs.mem_toFinset.mpr hi))),
     fun ⟨n, _, hn⟩ ↦ mem_of_superset (permNatOpenSubgroup n).mem_nhds_one hn⟩

/-! ### Continuous Cross-Sections and Polishness of Non-Archimedean Quotients -/

private structure GoodCoset (G : Type u) [Group G] [TopologicalSpace G] where
  carrier : Set G
  exists_coset : ∃ (g : G) (V : OpenSubgroup G), carrier = g • (V : Set G)

private theorem GoodCoset.isOpen {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] (C : GoodCoset G) : IsOpen C.carrier := by
  obtain ⟨g, V, hC⟩ := C.exists_coset; rw [hC]; exact V.isOpen.smul g

private theorem GoodCoset.isClosed {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (C : GoodCoset G) : IsClosed C.carrier := by
  obtain ⟨g, V, hC⟩ := C.exists_coset; rw [hC]
  exact (Homeomorph.mulLeft g).isClosed_image.mpr V.isClosed

private theorem GoodCoset.nonempty {G : Type u} [Group G] [TopologicalSpace G]
    (C : GoodCoset G) : C.carrier.Nonempty := by
  obtain ⟨g, V, hC⟩ := C.exists_coset; rw [hC]
  exact ⟨g * 1, Set.mem_smul_set.mpr ⟨1, V.one_mem, rfl⟩⟩

private theorem GoodCoset.isClopen_image_mk {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (C : GoodCoset G) :
    IsClopen ((QuotientGroup.mk : G → G ⧸ H) '' C.carrier) := by
  obtain ⟨g, V, hC⟩ := C.exists_coset
  have himg : (QuotientGroup.mk : G → G ⧸ H) '' (g • (V : Set G)) =
      (Homeomorph.smul g : G ⧸ H ≃ₜ G ⧸ H) ''
        ((QuotientGroup.mk : G → G ⧸ H) '' (V : Set G)) := by
    ext q; constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨(v : G ⧸ H), ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨g * v, ⟨v, hv, rfl⟩, rfl⟩
  rw [hC, himg]
  exact ⟨(Homeomorph.smul g).isClosed_image.mpr (V.isClopen_image_mk (N := H)).1,
    (Homeomorph.smul g).isOpen_image.mpr (V.isClopen_image_mk (N := H)).2⟩

private lemma exists_goodCoset_subcover {G : Type u} [Group G] [MetricSpace G]
    [SecondCountableTopology G] [NonarchimedeanGroup G] (C : GoodCoset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : ℕ → GoodCoset G,
      (∀ j, (W j).carrier ⊆ C.carrier) ∧
      (∀ j, ∀ u ∈ (W j).carrier, ∀ v ∈ (W j).carrier, dist u v < ε) ∧
      (⋃ j : ℕ, (W j).carrier) = C.carrier := by
  have hpoint : ∀ x : C.carrier, ∃ Cx : GoodCoset G,
      (x : G) ∈ Cx.carrier ∧ Cx.carrier ⊆ C.carrier ∧
        ∀ u ∈ Cx.carrier, ∀ v ∈ Cx.carrier, dist u v < ε := by
    rintro ⟨x, hxC⟩
    have hnhds : (fun z : G ↦ x * z) ⁻¹' (C.carrier ∩ Metric.ball x (ε / 2)) ∈ 𝓝 (1 : G) :=
      (continuous_const_mul x).continuousAt.preimage_mem_nhds <| by
        rw [mul_one]
        exact Filter.inter_mem (C.isOpen.mem_nhds hxC) (Metric.ball_mem_nhds x (half_pos hε))
    obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean _ hnhds
    refine ⟨⟨x • (V : Set G), ⟨x, V, rfl⟩⟩, ⟨1, V.one_mem, mul_one x⟩, ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩; exact (hV hv).1
    · rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
      calc dist (x * v₁) (x * v₂)
          ≤ dist (x * v₁) x + dist x (x * v₂) := dist_triangle _ _ _
        _ = dist (x * v₁) x + dist (x * v₂) x := by rw [dist_comm x (x * v₂)]
        _ < ε / 2 + ε / 2 := add_lt_add (hV hv₁).2 (hV hv₂).2
        _ = ε := add_halves ε
  choose Cx hx_mem hCx_sub hCx_diam using hpoint
  have hcov : (⋃ x : C.carrier, (Cx x).carrier) = C.carrier :=
    Subset.antisymm (iUnion_subset hCx_sub) fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hx_mem ⟨y, hy⟩⟩
  obtain ⟨T, hT_cnt, hT_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : C.carrier ↦ (Cx x).carrier)
      (fun x ↦ (Cx x).isOpen)
  rw [hcov] at hT_eq
  obtain ⟨y₀, hy₀⟩ := C.nonempty
  rw [← hT_eq] at hy₀
  obtain ⟨x₀, hx₀T, -⟩ := mem_iUnion₂.mp hy₀
  obtain ⟨f, rfl⟩ := hT_cnt.exists_eq_range ⟨x₀, hx₀T⟩
  refine ⟨fun j ↦ Cx (f j), fun j ↦ hCx_sub (f j), fun j ↦ hCx_diam (f j), ?_⟩
  simpa only [biUnion_range] using hT_eq

/-- Every quotient `G ⧸ H` of a non-archimedean Polish group `G` by a closed subgroup `H` admits a
continuous cross-section `s : G ⧸ H → G` satisfying `QuotientGroup.mk (s q) = q`. -/
theorem exists_continuous_section_quotientGroup {G : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ s : G ⧸ H → G, Continuous s ∧ ∀ q : G ⧸ H, QuotientGroup.mk (s q) = q := by
  classical
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable G
  let π : G → G ⧸ H := QuotientGroup.mk
  choose W hW_sub hW_diam hW_cov using
    fun (k : ℕ) (C : GoodCoset G) ↦ exists_goodCoset_subcover C (ε := (1 / 2 : ℝ) ^ (k + 1))
      (by positivity)
  let C₀ : GoodCoset G := ⟨Set.univ, ⟨1, ⊤, by simp⟩⟩
  let step : ℕ → ∀ q : G ⧸ H, { C : GoodCoset G // q ∈ π '' C.carrier } →
      { C : GoodCoset G // q ∈ π '' C.carrier } := fun k q ⟨C, hqC⟩ ↦
    have hex : ∃ j : ℕ, q ∈ π '' (W k C j).carrier := by
      obtain ⟨x, hxC, rfl⟩ := hqC; rw [← hW_cov k C] at hxC
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxC; exact ⟨j, x, hj, rfl⟩
    ⟨W k C (Nat.find hex), Nat.find_spec hex⟩
  let U : ℕ → ∀ q : G ⧸ H, { C : GoodCoset G // q ∈ π '' C.carrier } :=
    Nat.rec (fun q ↦ ⟨C₀, ⟨Quotient.out q, trivial, Quotient.out_eq q⟩⟩)
      (fun k ih q ↦ step k q (ih q))
  have hU_mono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ q, (U n q).1.carrier ⊆ (U m q).1.carrier := by
    intro m n hmn q
    induction n, hmn using Nat.le_induction with
    | base => exact Subset.rfl
    | succ k _ hk => exact (hW_sub k (U k q).1 _).trans hk
  have hU_diam : ∀ k q, ∀ u ∈ (U (k + 1) q).1.carrier, ∀ v ∈ (U (k + 1) q).1.carrier,
      dist u v < (1 / 2 : ℝ) ^ (k + 1) := fun k q ↦ hW_diam k (U k q).1 _
  have hU_loc : ∀ k q, ∃ O : Set (G ⧸ H), IsOpen O ∧ q ∈ O ∧
      ∀ q' ∈ O, (U k q').1 = (U k q).1 := by
    intro k; induction k with
    | zero => exact fun q ↦ ⟨Set.univ, isOpen_univ, trivial, fun _ _ ↦ rfl⟩
    | succ k ih =>
      intro q
      obtain ⟨O₀, hO₀_open, hqO₀, hO₀_eq⟩ := ih q
      let C := (U k q).1
      have hex_q : ∃ j : ℕ, q ∈ π '' (W k C j).carrier := by
        obtain ⟨x, hxC, rfl⟩ := (U k q).2; rw [← hW_cov k C] at hxC
        obtain ⟨j, hj⟩ := mem_iUnion.mp hxC; exact ⟨j, x, hj, rfl⟩
      let m := Nat.find hex_q
      let O : Set (G ⧸ H) := O₀ ∩ (π '' (W k C m).carrier) ∩
        ⋂ i ∈ Finset.range m, (π '' (W k C i).carrier)ᶜ
      have hO_open : IsOpen O :=
        (hO₀_open.inter ((W k C m).isClopen_image_mk H).2).inter <|
          (Finset.range m).finite_toSet.isOpen_biInter fun i _ ↦
            ((W k C i).isClopen_image_mk H).1.isOpen_compl
      have hqO : q ∈ O := ⟨⟨hqO₀, Nat.find_spec hex_q⟩, mem_iInter₂.mpr fun i hi ↦
        Nat.find_min hex_q (Finset.mem_range.mp hi)⟩
      refine ⟨O, hO_open, hqO, fun q' ⟨⟨hq'O₀, hq'm⟩, hq'lt⟩ ↦ ?_⟩
      have hq'C : q' ∈ π '' C.carrier := by dsimp only [C]; rw [← hO₀_eq q' hq'O₀]; exact (U k q').2
      have hCk : U k q' = ⟨C, hq'C⟩ := Subtype.ext (hO₀_eq q' hq'O₀)
      change (step k q' (U k q')).1 = W k C m
      rw [hCk]; dsimp only [step]; congr 1; rw [Nat.find_eq_iff]
      exact ⟨hq'm, fun i hi ↦ mem_iInter₂.mp hq'lt i (Finset.mem_range.mpr hi)⟩
  choose x hx_mem hx_mk using fun k (q : G ⧸ H) ↦ (U k q).2
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hx_cauchy : ∀ q : G ⧸ H, CauchySeq (fun k ↦ x k q) := fun q ↦
    Metric.cauchySeq_iff'.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      exact (hU_diam N q _ (hU_mono hn q (hx_mem n q)) _ (hx_mem (N + 1) q)).trans
        (by simpa using hN N le_rfl)
  choose s hs_lim using fun q : G ⧸ H ↦ cauchySeq_tendsto_of_complete (hx_cauchy q)
  have hs_in_U : ∀ k q, s q ∈ (U k q).1.carrier := fun k q ↦
    (U k q).1.isClosed.mem_of_tendsto (hs_lim q) <| by
      filter_upwards [eventually_ge_atTop k] with n hn using hU_mono hn q (hx_mem n q)
  have hs_mk : ∀ q : G ⧸ H, π (s q) = q := fun q ↦ by
    let y₀ : G := Quotient.out q
    have hy₀ : π y₀ = q := Quotient.out_eq q
    have hfib_closed : IsClosed { g : G | q = π g } := by
      have heq : { g : G | q = π g } = (fun g : G ↦ y₀⁻¹ * g) ⁻¹' (H : Set G) := by
        ext g
        simp only [Set.mem_ofPred_eq, ← hy₀, π, QuotientGroup.eq, mem_preimage, SetLike.mem_coe]
      rw [heq]; exact hH.preimage (continuous_const_mul y₀⁻¹)
    exact (hfib_closed.mem_of_tendsto (hs_lim q)
      (Eventually.of_forall fun k ↦ (hx_mk k q).symm)).symm
  refine ⟨s, continuous_iff_continuousAt.mpr fun q ↦ Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_, hs_mk⟩
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hpow) δ hδ
  obtain ⟨Om, hOm_open, hqOm, hOm_eq⟩ := hU_loc (m + 1) q
  refine mem_of_superset (hOm_open.mem_nhds hqOm) fun q' hq' ↦ ?_
  have hsq' : s q' ∈ (U (m + 1) q).1.carrier := by
    rw [← hOm_eq q' hq']; exact hs_in_U (m + 1) q'
  exact (hU_diam m q (s q') hsq' (s q) (hs_in_U (m + 1) q)).trans (by simpa using hm m le_rfl)

/-- Every quotient `G ⧸ H` of a non-archimedean Polish group `G` by a closed subgroup `H` is
Polish. -/
theorem polishSpace_quotientGroup_of_isClosed {G : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    PolishSpace (G ⧸ H) := by
  obtain ⟨s, hs_cont, hs_sec⟩ := exists_continuous_section_quotientGroup H hH
  have hleft : Function.LeftInverse (QuotientGroup.mk : G → G ⧸ H) s := hs_sec
  exact (hleft.isClosedEmbedding QuotientGroup.continuous_mk hs_cont).polishSpace

/-! ### Becker–Kechris Closed-Subgroup Characterization of Non-Archimedean Polish Groups -/

/-- Every non-archimedean Polish group `G` is topologically isomorphic (`≃ₜ*`) to a closed subgroup
of `Equiv.Perm ℕ`. -/
theorem exists_closedSubgroup_permNat_continuousMulEquiv (G : Type u) [Group G]
    [TopologicalSpace G] [PolishSpace G] [NonarchimedeanGroup G] :
    ∃ H : Subgroup (Equiv.Perm ℕ), IsClosed (H : Set (Equiv.Perm ℕ)) ∧ Nonempty (G ≃ₜ* H) := by
  obtain ⟨G_seq, hG⟩ := exists_isDGNB G
  have hdisc : ∀ n : ℕ, DiscreteTopology (G ⧸ (G_seq n).toSubgroup) :=
    fun n ↦ QuotientGroup.discreteTopology (G_seq n).isOpen
  have _ : ∀ n : ℕ, Countable (G ⧸ (G_seq n).toSubgroup) := fun n ↦ by
    have _ := hdisc n
    exact (TopologicalSpace.separableSpace_iff_countable
      (α := G ⧸ (G_seq n).toSubgroup)).mp inferInstance
  let Y := (Σ n : ℕ, G ⧸ (G_seq n).toSubgroup) × ℕ
  have _ : Nonempty (Σ n : ℕ, G ⧸ (G_seq n).toSubgroup) :=
    ⟨⟨0, ((1 : G) : G ⧸ (G_seq 0).toSubgroup)⟩⟩
  have _ : Infinite Y := Prod.infinite_of_right
  obtain ⟨f_inj, hf_inj⟩ := Countable.exists_injective_nat Y
  obtain ⟨f_bij, hf_bij⟩ :=
    Function.Embedding.schroeder_bernstein hf_inj (Infinite.natEmbedding Y).injective
  let eY : Y ≃ ℕ := Equiv.ofBijective f_bij hf_bij
  let actPerm : G →* Equiv.Perm Y :=
    { toFun g :=
        { toFun := fun ⟨⟨n, q⟩, k⟩ ↦ (⟨n, g • q⟩, k)
          invFun := fun ⟨⟨n, q⟩, k⟩ ↦ (⟨n, g⁻¹ • q⟩, k)
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
      map_one' := by ext ⟨⟨n, q⟩, k⟩ <;> simp
      map_mul' g₁ g₂ := by ext ⟨⟨n, q⟩, k⟩ <;> simp [mul_smul] }
  let conjPerm : Equiv.Perm Y →* Equiv.Perm ℕ :=
    { toFun σ := eY.symm.trans (σ.trans eY)
      map_one' := by ext m; simp
      map_mul' σ₁ σ₂ := by ext m; simp [Equiv.Perm.mul_def] }
  let Ψ : G →* Equiv.Perm ℕ := conjPerm.comp actPerm
  have hΨ_inj : Injective Ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    have hmem : g ∈ ⋂ n : ℕ, (G_seq n : Set G) := Set.mem_iInter.mpr fun n ↦ by
      let q₁ : G ⧸ (G_seq n).toSubgroup := ((1 : G) : G ⧸ (G_seq n).toSubgroup)
      have hfix : Ψ g (eY (⟨n, q₁⟩, 0)) = eY (⟨n, q₁⟩, 0) := by
        rw [MonoidHom.mem_ker.mp hg]; rfl
      have hact : eY (⟨n, g • q₁⟩, 0) = eY (⟨n, q₁⟩, 0) := by
        simpa [Ψ, conjPerm, actPerm] using hfix
      have hsig : (⟨n, g • q₁⟩ : Σ k, G ⧸ (G_seq k).toSubgroup) = ⟨n, q₁⟩ :=
        congrArg Prod.fst (eY.injective hact)
      have hsmul : g • q₁ = q₁ := eq_of_heq (Sigma.mk.inj hsig).2
      have hq : ((g : G) : G ⧸ (G_seq n).toSubgroup) = q₁ := by simpa [q₁] using hsmul
      simpa [q₁] using QuotientGroup.eq.mp hq.symm
    exact Set.mem_singleton_iff.mp (hG.iInter_eq_singleton_one ▸ hmem)
  have hΨ_cont : Continuous Ψ := Equiv.Perm.continuous_iff_apply.mpr fun m ↦ by
    rcases hy : eY.symm m with ⟨⟨n, q⟩, k⟩
    have _ := hdisc n
    have hsmul : Continuous (fun g : G ↦ g • q) :=
      Subgroup.continuous_smul_const (G_seq n).toSubgroup q
    have hmap : Continuous (fun x : G ⧸ (G_seq n).toSubgroup ↦ eY (⟨n, x⟩, k)) :=
      continuous_of_discreteTopology
    exact (hmap.comp hsmul).congr fun g ↦ by simp [Ψ, conjPerm, actPerm, hy]
  have hΨ_ind : IsInducing Ψ := isInducing_iff_nhds.mpr fun g₀ ↦
    le_antisymm (Filter.map_le_iff_le_comap.mp (hΨ_cont.tendsto g₀)) fun U hU ↦ by
      have hU₁ : (fun x : G ↦ g₀ * x) ⁻¹' U ∈ 𝓝 (1 : G) :=
        (continuous_const_mul g₀).continuousAt.preimage_mem_nhds (by rwa [mul_one])
      obtain ⟨n, hn⟩ := hG.exists_subset hU₁
      let q₁ : G ⧸ (G_seq n).toSubgroup := ((1 : G) : G ⧸ (G_seq n).toSubgroup)
      let m₀ : ℕ := eY (⟨n, q₁⟩, 0)
      let W : Set (Equiv.Perm ℕ) := { σ | σ m₀ = Ψ g₀ m₀ }
      have hW_nhds : W ∈ 𝓝 (Ψ g₀) :=
        ((isOpen_discrete ({Ψ g₀ m₀} : Set ℕ)).preimage
          (Equiv.Perm.continuous_apply m₀)).mem_nhds rfl
      refine Filter.mem_comap.mpr ⟨W, hW_nhds, fun g hg ↦ ?_⟩
      have hg' : Ψ g m₀ = Ψ g₀ m₀ := hg
      have hfix : Ψ (g₀⁻¹ * g) m₀ = m₀ := by
        rw [map_mul, map_inv]
        change (Ψ g₀).symm (Ψ g m₀) = m₀
        rw [hg', Equiv.symm_apply_apply]
      have hact : eY (⟨n, (g₀⁻¹ * g) • q₁⟩, 0) = eY (⟨n, q₁⟩, 0) := by
        simpa [Ψ, conjPerm, actPerm, m₀] using hfix
      have hsig : (⟨n, (g₀⁻¹ * g) • q₁⟩ : Σ k, G ⧸ (G_seq k).toSubgroup) = ⟨n, q₁⟩ :=
        congrArg Prod.fst (eY.injective hact)
      have hsmul : (g₀⁻¹ * g) • q₁ = q₁ := eq_of_heq (Sigma.mk.inj hsig).2
      have hq : ((g₀⁻¹ * g : G) : G ⧸ (G_seq n).toSubgroup) = q₁ := by simpa [q₁] using hsmul
      have hmem : g₀⁻¹ * g ∈ G_seq n := by simpa [q₁] using QuotientGroup.eq.mp hq.symm
      have hmul : g₀ * (g₀⁻¹ * g) ∈ U := hn hmem
      rwa [mul_inv_cancel_left] at hmul
  have hΨ_emb : IsEmbedding Ψ := ⟨hΨ_ind, hΨ_inj⟩
  let H : Subgroup (Equiv.Perm ℕ) := Ψ.range
  let hHomeo : G ≃ₜ H := hΨ_emb.toHomeomorph.trans (Homeomorph.setCongr Ψ.coe_range.symm)
  let eGH : G ≃ₜ* H :=
    { hHomeo.toEquiv with
      map_mul' x y := Subtype.ext (map_mul Ψ x y)
      continuous_toFun := hHomeo.continuous
      continuous_invFun := hHomeo.symm.continuous }
  have _ : TopologicalSpace.IsCompletelyMetrizableSpace H :=
    hHomeo.symm.isClosedEmbedding.IsCompletelyMetrizableSpace
  exact ⟨H, Subgroup.isClosed_of_isCompletelyMetrizableSpace, ⟨eGH⟩⟩

/-- **Becker–Kechris characterization**: a Polish topological group is non-archimedean if and only
if it is topologically isomorphic to a closed subgroup of `Equiv.Perm ℕ`. -/
theorem nonarchimedeanGroup_iff_exists_closedSubgroup_permNat (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] :
    NonarchimedeanGroup G ↔
      ∃ H : Subgroup (Equiv.Perm ℕ), IsClosed (H : Set (Equiv.Perm ℕ)) ∧ Nonempty (G ≃ₜ* H) :=
  ⟨fun _ ↦ exists_closedSubgroup_permNat_continuousMulEquiv G,
   fun ⟨_, _, ⟨e⟩⟩ ↦ nonarchimedeanGroup_of_continuousMulEquiv e⟩

/-! ### CLI and TSI Topological Groups -/

/-- A topological group `G` is **CLI** (`IsCLIGroup`) if it admits a compatible complete
left-invariant metric. -/
def IsCLIGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ m : MetricSpace G,
    m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace G› ∧
      TopologicalGroup.IsLeftInvariantDist (@dist G m.toDist) ∧
        @CompleteSpace G m.toUniformSpace

/-- Definitional unfolding of `IsCLIGroup`. -/
lemma isCLIGroup_def (G : Type u) [Group G] [TopologicalSpace G] :
    IsCLIGroup G ↔ ∃ m : MetricSpace G, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace G› ∧
      TopologicalGroup.IsLeftInvariantDist (@dist G m.toDist) ∧
        @CompleteSpace G m.toUniformSpace := Iff.rfl

@[simp, grind =]
theorem isCLIGroup_iff {G : Type u} [Group G] [TopologicalSpace G] :
    IsCLIGroup G ↔ ∃ m : MetricSpace G, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace G› ∧
      TopologicalGroup.IsLeftInvariantDist (@dist G m.toDist) ∧
        @CompleteSpace G m.toUniformSpace := Iff.rfl

/-- A topological group `G` is **TSI** (`IsTSIGroup`) if it admits a compatible complete two-sided
invariant metric. -/
def IsTSIGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ m : MetricSpace G, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace G› ∧
    TopologicalGroup.IsLeftInvariantDist (@dist G m.toDist) ∧
      TopologicalGroup.IsRightInvariantDist (@dist G m.toDist) ∧ @CompleteSpace G m.toUniformSpace

/-- Definitional unfolding of `IsTSIGroup`. -/
lemma isTSIGroup_def (G : Type u) [Group G] [TopologicalSpace G] :
    IsTSIGroup G ↔ ∃ m : MetricSpace G, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace G› ∧
      TopologicalGroup.IsLeftInvariantDist (@dist G m.toDist) ∧
        TopologicalGroup.IsRightInvariantDist (@dist G m.toDist) ∧
          @CompleteSpace G m.toUniformSpace := Iff.rfl

@[simp, grind =]
theorem isTSIGroup_iff {G : Type u} [Group G] [TopologicalSpace G] :
    IsTSIGroup G ↔ ∃ m : MetricSpace G, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace G› ∧
      TopologicalGroup.IsLeftInvariantDist (@dist G m.toDist) ∧
        TopologicalGroup.IsRightInvariantDist (@dist G m.toDist) ∧
          @CompleteSpace G m.toUniformSpace := Iff.rfl

/-- Every TSI group is a CLI group. -/
theorem IsTSIGroup.isCLIGroup {G : Type u} [Group G] [TopologicalSpace G] (h : IsTSIGroup G) :
    IsCLIGroup G := by
  obtain ⟨m, htop, hleft, -, hcomp⟩ := h
  exact ⟨m, htop, hleft, hcomp⟩

/-- For a left-invariant pseudometric `m` on `(G, t)`, `m.toUniformSpace` equals
`IsTopologicalGroup.leftUniformSpace G` iff `m.toUniformSpace.toTopologicalSpace = t`. -/
theorem toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq {G : Type u} [Group G]
    [t : TopologicalSpace G] [IsTopologicalGroup G] (m : PseudoMetricSpace G)
    (hd : TopologicalGroup.IsLeftInvariantDist (@dist G m.toDist)) :
    m.toUniformSpace = IsTopologicalGroup.leftUniformSpace G ↔
      m.toUniformSpace.toTopologicalSpace = t := by
  refine ⟨fun h ↦ h ▸ rfl, fun htop ↦ UniformSpace.ext ?_⟩
  have hnhds : @nhds G t 1 = @nhds G m.toUniformSpace.toTopologicalSpace 1 := by rw [htop]
  have hbasis_left :
      (𝓤[IsTopologicalGroup.leftUniformSpace G]).HasBasis (fun ε : ℝ ↦ 0 < ε)
        fun ε ↦ { p : G × G | @dist G m.toDist (p.1⁻¹ * p.2) 1 < ε } := by
    change (comap (fun p : G × G ↦ p.1⁻¹ * p.2) (@nhds G t 1)).HasBasis _ _
    rw [hnhds]; exact (@Metric.nhds_basis_ball G m 1).comap (fun p : G × G ↦ p.1⁻¹ * p.2)
  have hdist_eq : ∀ p : G × G, @dist G m.toDist p.1 p.2 = @dist G m.toDist (p.1⁻¹ * p.2) 1 :=
    fun p ↦ by
      calc @dist G m.toDist p.1 p.2
          = @dist G m.toDist (p.1 * 1) (p.1 * (p.1⁻¹ * p.2)) := by simp
        _ = @dist G m.toDist 1 (p.1⁻¹ * p.2) := hd 1 (p.1⁻¹ * p.2) p.1
        _ = @dist G m.toDist (p.1⁻¹ * p.2) 1 := @dist_comm G m 1 (p.1⁻¹ * p.2)
  simpa only [hdist_eq] using (@Metric.uniformity_basis_dist G m).eq_of_same_basis
    (by simpa only [← hdist_eq] using hbasis_left)

/-- Metric-space specialization of
`toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq`. -/
theorem metricSpace_toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq {G : Type u}
    [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G] (m : MetricSpace G)
    (hd : TopologicalGroup.IsLeftInvariantDist (@dist G m.toDist)) :
    m.toUniformSpace = IsTopologicalGroup.leftUniformSpace G ↔
      m.toUniformSpace.toTopologicalSpace = t :=
  toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq m.toPseudoMetricSpace hd

/-- A first-countable `T0Space` topological group is CLI iff `leftUniformSpace G` is complete. -/
theorem isCLIGroup_iff_completeSpace_leftUniformSpace {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [FirstCountableTopology G] [T0Space G] :
    IsCLIGroup G ↔ @CompleteSpace G (IsTopologicalGroup.leftUniformSpace G) := by
  refine ⟨fun ⟨m, htop, hleft, hcomp⟩ ↦ ?_, fun hcomp ↦ ?_⟩
  · exact ((metricSpace_toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq m
      hleft).mpr htop) ▸ hcomp
  · obtain ⟨m, hm_unif, hm_left⟩ := TopologicalGroup.exists_leftInvariant_metricSpace (G := G)
    exact ⟨m, (metricSpace_toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq m
      hm_left).mp hm_unif, hm_left, hm_unif.symm ▸ hcomp⟩

/-- Every completely metrizable topological group is complete with respect to its bilateral
uniformity `IsTopologicalGroup.twoSidedUniformSpace G` (Raïkov-complete). -/
theorem completeSpace_twoSidedUniformSpace_of_isCompletelyMetrizableSpace (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.IsCompletelyMetrizableSpace G] :
    @CompleteSpace G (IsTopologicalGroup.twoSidedUniformSpace G) := by
  let ι : G →ₜ* RaikovCompletion G := RaikovCompletion.coeHom G
  have hdense_ind : IsDenseInducing ι := RaikovCompletion.isDenseInducing_coeHom G
  obtain ⟨B, hB⟩ := (𝓝 (1 : G)).exists_antitone_basis
  have hbas : (𝓝 (1 : RaikovCompletion G)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ closure (ι '' B n)) :=
    Filter.hasBasis_iff.mpr fun W ↦ ⟨fun hW ↦ by
      obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hCW⟩ :=
        (closed_nhds_basis (1 : RaikovCompletion G)).mem_iff.mp hW
      have hpre : ι ⁻¹' C ∈ 𝓝 (1 : G) :=
        (map_continuous ι).continuousAt.preimage_mem_nhds (by rwa [map_one])
      obtain ⟨n, -, hnB⟩ := hB.toHasBasis.mem_iff.mp hpre
      exact ⟨n, trivial, (closure_minimal (Set.image_subset_iff.mpr hnB) hC_closed).trans hCW⟩,
     fun ⟨n, _, hn⟩ ↦ by
      have hint : interior (B n) ∈ 𝓝 (1 : G) := interior_mem_nhds.mpr (hB.mem n)
      obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp
        (hdense_ind.isInducing.eq_induced ▸ isOpen_interior :
          IsOpen[TopologicalSpace.induced ι _] (interior (B n)))
      have h1U : (1 : RaikovCompletion G) ∈ U := by
        have h1pre : (1 : G) ∈ ι ⁻¹' U := hU_pre ▸ mem_of_mem_nhds hint
        have h1 : ι 1 = 1 := map_one ι; exact h1 ▸ h1pre
      refine mem_of_superset (hU_open.mem_nhds h1U) (Subset.trans (fun y hyU ↦ ?_) hn)
      rw [_root_.mem_closure_iff]
      intro O hO hyO
      obtain ⟨_, ⟨hzO, hzU⟩, x, rfl⟩ :=
        hdense_ind.dense.inter_open_nonempty (O ∩ U) (hO.inter hU_open) ⟨y, hyO, hyU⟩
      exact ⟨ι x, hzO, x, interior_subset (hU_pre ▸ hzU), rfl⟩⟩
  have _ : (𝓝 (1 : RaikovCompletion G)).IsCountablyGenerated := hbas.isCountablyGenerated
  have _ : FirstCountableTopology (RaikovCompletion G) :=
    ⟨fun y ↦ map_mul_left_nhds_one y ▸ Filter.map.isCountablyGenerated _ _⟩
  have _ : TopologicalSpace.MetrizableSpace (RaikovCompletion G) :=
    TopologicalGroup.firstCountableTopology_iff_metrizableSpace.mp inferInstance
  let H : Subgroup (RaikovCompletion G) := ι.toMonoidHom.range
  let hHomeo : G ≃ₜ H := (RaikovCompletion.isEmbedding_coeHom G).toHomeomorph.trans
    (Homeomorph.setCongr ι.toMonoidHom.coe_range.symm)
  have _ : TopologicalSpace.IsCompletelyMetrizableSpace H :=
    hHomeo.symm.isClosedEmbedding.IsCompletelyMetrizableSpace
  have hH_closed : IsClosed (H : Set (RaikovCompletion G)) :=
    Subgroup.isClosed_of_isCompletelyMetrizableSpace
  have hH_univ : (H : Set (RaikovCompletion G)) = Set.univ :=
    hH_closed.closure_eq ▸ hdense_ind.dense.closure_eq
  have hsurj : Surjective ι := fun y ↦ by
    have hy : y ∈ (H : Set (RaikovCompletion G)) := by rw [hH_univ]; trivial
    exact hy
  have huemb := RaikovCompletion.isUniformEmbedding_coeHom G
  let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  rw [completeSpace_iff_isComplete_range huemb.isUniformInducing, hsurj.range_eq]
  exact isComplete_univ

/-- For a Polish topological group `G`, `IsTSIGroup G` holds iff `G` admits a compatible two-sided
invariant metric (completeness is automatic). -/
theorem isTSIGroup_iff_exists_twoSidedInvariant_metricSpace {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] :
    IsTSIGroup G ↔
      ∃ m : MetricSpace G,
        m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace G› ∧
          TopologicalGroup.IsLeftInvariantDist (@dist G m.toDist) ∧
            TopologicalGroup.IsRightInvariantDist (@dist G m.toDist) := by
  refine ⟨fun ⟨m, htop, hleft, hright, _⟩ ↦ ⟨m, htop, hleft, hright⟩,
    fun ⟨m, htop, hleft, hright⟩ ↦ ⟨m, htop, hleft, hright, ?_⟩⟩
  have hL := (metricSpace_toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq m
    hleft).mpr htop
  have hR :=
    (TopologicalGroup.metricSpace_toUniformSpace_eq_rightUniformSpace_iff_toTopologicalSpace_eq
      m hright).mpr htop
  have htwo : m.toUniformSpace = IsTopologicalGroup.twoSidedUniformSpace G := by
    rw [IsTopologicalGroup.twoSidedUniformSpace_eq_inf, ← hL, ← hR, inf_idem]
  exact htwo ▸ completeSpace_twoSidedUniformSpace_of_isCompletelyMetrizableSpace G

/-- Every commutative Polish topological group is TSI (`IsTSIGroup`). -/
theorem isTSIGroup_of_commGroup_polishSpace (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] : IsTSIGroup G := by
  rw [isTSIGroup_iff_exists_twoSidedInvariant_metricSpace]
  obtain ⟨m, htop, hright⟩ :=
    TopologicalGroup.exists_rightInvariant_metricSpace_toTopologicalSpace (G := G)
  exact ⟨m, htop, TopologicalGroup.isLeftInvariantDist_iff_isRightInvariantDist.mpr hright, hright⟩

/-- Every commutative Polish topological group is CLI (`IsCLIGroup`). -/
theorem isCLIGroup_of_commGroup_polishSpace (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] : IsCLIGroup G :=
  (isTSIGroup_of_commGroup_polishSpace G).isCLIGroup

private lemma induced_metricSpace_complete_of_isClosed_range {X : Type u} {Y : Type v}
    [tY : TopologicalSpace Y] (m : MetricSpace Y)
    (htop : m.toUniformSpace.toTopologicalSpace = tY) {f : X → Y} (hf : Injective f)
    (hcomp : @CompleteSpace Y m.toUniformSpace) (hclosed : IsClosed (Set.range f)) :
    @CompleteSpace X (MetricSpace.induced f hf m).toUniformSpace := by
  let _ : MetricSpace Y := m
  let _ : MetricSpace X := MetricSpace.induced f hf m
  have huind : IsUniformInducing f := ⟨rfl⟩
  have hcl' : @IsClosed Y m.toUniformSpace.toTopologicalSpace (Set.range f) := htop.symm ▸ hclosed
  exact (completeSpace_iff_isComplete_range huind).mpr hcl'.isComplete

/-- Pulling back `IsCLIGroup` across `e : G ≃ₜ* H` between arbitrary universes. -/
theorem IsCLIGroup.of_continuousMulEquiv {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (hH : IsCLIGroup H) (e : G ≃ₜ* H) : IsCLIGroup G := by
  obtain ⟨m, htop, hleft, hcomp⟩ := hH
  refine ⟨MetricSpace.induced e e.injective m, ?_, fun x y g ↦ ?_, ?_⟩
  · change TopologicalSpace.induced e m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace G›
    rw [htop]; exact e.toHomeomorph.isInducing.eq_induced.symm
  · change @dist H m.toDist (e (g * x)) (e (g * y)) = @dist H m.toDist (e x) (e y)
    rw [map_mul, map_mul]; exact hleft (e x) (e y) (e g)
  · exact induced_metricSpace_complete_of_isClosed_range m htop e.injective hcomp
      (e.surjective.range_eq ▸ isClosed_univ)

/-- Invariance of `IsCLIGroup` under topological group isomorphisms across arbitrary universes. -/
theorem isCLIGroup_iff_of_continuousMulEquiv {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    IsCLIGroup G ↔ IsCLIGroup H :=
  ⟨fun hG ↦ hG.of_continuousMulEquiv e.symm, fun hH ↦ hH.of_continuousMulEquiv e⟩

/-- Pulling back `IsTSIGroup` across `e : G ≃ₜ* H` between arbitrary universes. -/
theorem IsTSIGroup.of_continuousMulEquiv {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (hH : IsTSIGroup H) (e : G ≃ₜ* H) : IsTSIGroup G := by
  obtain ⟨m, htop, hleft, hright, hcomp⟩ := hH
  refine ⟨MetricSpace.induced e e.injective m, ?_, fun x y g ↦ ?_, fun x y g ↦ ?_, ?_⟩
  · change TopologicalSpace.induced e m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace G›
    rw [htop]; exact e.toHomeomorph.isInducing.eq_induced.symm
  · change @dist H m.toDist (e (g * x)) (e (g * y)) = @dist H m.toDist (e x) (e y)
    rw [map_mul, map_mul]; exact hleft (e x) (e y) (e g)
  · change @dist H m.toDist (e (x * g)) (e (y * g)) = @dist H m.toDist (e x) (e y)
    rw [map_mul, map_mul]; exact hright (e x) (e y) (e g)
  · exact induced_metricSpace_complete_of_isClosed_range m htop e.injective hcomp
      (e.surjective.range_eq ▸ isClosed_univ)

/-- Invariance of `IsTSIGroup` under topological group isomorphisms across arbitrary universes. -/
theorem isTSIGroup_iff_of_continuousMulEquiv {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    IsTSIGroup G ↔ IsTSIGroup H :=
  ⟨fun hG ↦ hG.of_continuousMulEquiv e.symm, fun hH ↦ hH.of_continuousMulEquiv e⟩

/-- Every closed subgroup of a CLI group is CLI. -/
theorem IsCLIGroup.closedSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    (hG : IsCLIGroup G) (H : Subgroup G) (hH : IsClosed (H : Set G)) : IsCLIGroup H := by
  obtain ⟨m, htop, hleft, hcomp⟩ := hG
  refine ⟨MetricSpace.induced ((↑) : H → G) Subtype.val_injective m, ?_,
    fun x y g ↦ hleft (x : G) (y : G) (g : G), ?_⟩
  · change TopologicalSpace.induced ((↑) : H → G) m.toUniformSpace.toTopologicalSpace = _
    rw [htop]; rfl
  · exact induced_metricSpace_complete_of_isClosed_range m htop Subtype.val_injective hcomp
      (Subtype.range_coe_subtype ▸ hH)

/-- Every closed subgroup of a TSI group is TSI. -/
theorem IsTSIGroup.closedSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    (hG : IsTSIGroup G) (H : Subgroup G) (hH : IsClosed (H : Set G)) : IsTSIGroup H := by
  obtain ⟨m, htop, hleft, hright, hcomp⟩ := hG
  refine ⟨MetricSpace.induced ((↑) : H → G) Subtype.val_injective m, ?_,
    fun x y g ↦ hleft (x : G) (y : G) (g : G), fun x y g ↦ hright (x : G) (y : G) (g : G), ?_⟩
  · change TopologicalSpace.induced ((↑) : H → G) m.toUniformSpace.toTopologicalSpace = _
    rw [htop]; rfl
  · exact induced_metricSpace_complete_of_isClosed_range m htop Subtype.val_injective hcomp
      (Subtype.range_coe_subtype ▸ hH)

/-- Countable products `∀ i : ℕ, G i` of CLI groups are CLI. -/
theorem IsCLIGroup.pi_nat {G : ℕ → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (hG : ∀ i : ℕ, IsCLIGroup (G i)) : IsCLIGroup (∀ i : ℕ, G i) := by
  choose m htop hleft hcomp using hG
  let _ : ∀ i, MetricSpace (G i) := m
  let mPi : MetricSpace (∀ i : ℕ, G i) := PiCountable.metricSpace
  refine ⟨mPi, ?_, fun x y g ↦ ?_, @Pi.complete ℕ G (fun i ↦ (m i).toUniformSpace) hcomp⟩
  · change @Pi.topologicalSpace ℕ G (fun i ↦ (m i).toUniformSpace.toTopologicalSpace) =
      Pi.topologicalSpace
    congr 1; funext i; exact htop i
  · simp only [mPi, PiCountable.dist_eq_tsum, Pi.mul_apply]
    congr 1; funext i; rw [hleft i (x i) (y i) (g i)]

/-- Countable products `∀ i : ℕ, G i` of TSI groups are TSI. -/
theorem IsTSIGroup.pi_nat {G : ℕ → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (hG : ∀ i : ℕ, IsTSIGroup (G i)) : IsTSIGroup (∀ i : ℕ, G i) := by
  choose m htop hleft hright hcomp using hG
  let _ : ∀ i, MetricSpace (G i) := m
  let mPi : MetricSpace (∀ i : ℕ, G i) := PiCountable.metricSpace
  refine ⟨mPi, ?_, fun x y g ↦ ?_, fun x y g ↦ ?_,
    @Pi.complete ℕ G (fun i ↦ (m i).toUniformSpace) hcomp⟩
  · change @Pi.topologicalSpace ℕ G (fun i ↦ (m i).toUniformSpace.toTopologicalSpace) =
      Pi.topologicalSpace
    congr 1; funext i; exact htop i
  · simp only [mPi, PiCountable.dist_eq_tsum, Pi.mul_apply]
    congr 1; funext i; rw [hleft i (x i) (y i) (g i)]
  · simp only [mPi, PiCountable.dist_eq_tsum, Pi.mul_apply]
    congr 1; funext i; rw [hright i (x i) (y i) (g i)]

private lemma quotient_inf_dist_bddBelow {G : Type u} [Group G] (m : MetricSpace G)
    (N : Subgroup G) (x y : G) :
    BddBelow (Set.range fun n : N ↦ @dist G m.toDist x (y * (n : G))) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact @dist_nonneg G m.toPseudoMetricSpace x (y * (n : G))⟩

private lemma quotient_inf_dist_congr {G : Type u} [Group G] (m : MetricSpace G)
    (hleft : TopologicalGroup.IsLeftInvariantDist (@dist G m.toDist))
    (N : Subgroup G) [hNorm : N.Normal] {x₁ x₂ y₁ y₂ : G}
    (hx : x₁⁻¹ * x₂ ∈ N) (hy : y₁⁻¹ * y₂ ∈ N) :
    (⨅ n : N, @dist G m.toDist x₁ (y₁ * (n : G))) =
      ⨅ n : N, @dist G m.toDist x₂ (y₂ * (n : G)) := by
  let a : G := x₁⁻¹ * x₂
  let b : G := y₁⁻¹ * y₂
  let c : G := x₁⁻¹ * y₁
  have ha' : c⁻¹ * a⁻¹ * c ∈ N := by simpa [mul_assoc] using hNorm.conj_mem a⁻¹ (N.inv_mem hx) c⁻¹
  let φ : N ≃ N :=
    { toFun n := ⟨(c⁻¹ * a⁻¹ * c) * b * (n : G), N.mul_mem (N.mul_mem ha' hy) n.2⟩
      invFun n := ⟨((c⁻¹ * a⁻¹ * c) * b)⁻¹ * (n : G),
        N.mul_mem (N.inv_mem (N.mul_mem ha' hy)) n.2⟩
      left_inv n := by ext; simp [mul_assoc]
      right_inv n := by ext; simp [mul_assoc] }
  refine (φ.surjective.iInf_congr φ fun n ↦ ?_).symm
  have hx₂ : x₂ = x₁ * a := by simp [a]
  have hy₂ : y₂ = y₁ * b := by simp [b]
  have h1 : @dist G m.toDist x₂ (y₂ * (n : G)) = @dist G m.toDist 1 (a⁻¹ * c * b * (n : G)) := by
    rw [hx₂, hy₂]; exact (hleft _ _ (x₁ * a)⁻¹).symm.trans (by simp [c, mul_assoc])
  have h2 : @dist G m.toDist x₁ (y₁ * (φ n : G)) = @dist G m.toDist 1 (c * (φ n : G)) :=
    (hleft _ _ x₁⁻¹).symm.trans (by simp [c, mul_assoc])
  have h3 : c * (φ n : G) = a⁻¹ * c * b * (n : G) := by
    change c * ((c⁻¹ * a⁻¹ * c) * b * (n : G)) = a⁻¹ * c * b * (n : G); group
  rw [h1, h2, h3]

private lemma quotient_inf_dist_comm {G : Type u} [Group G] (m : MetricSpace G)
    (hleft : TopologicalGroup.IsLeftInvariantDist (@dist G m.toDist))
    (N : Subgroup G) [hNorm : N.Normal] (x y : G) :
    (⨅ n : N, @dist G m.toDist x (y * (n : G))) =
      ⨅ n : N, @dist G m.toDist y (x * (n : G)) := by
  let c : G := x⁻¹ * y
  let ψ : N ≃ N :=
    { toFun n := ⟨c⁻¹ * (n : G)⁻¹ * c, by
        simpa [mul_assoc] using hNorm.conj_mem (n : G)⁻¹ (N.inv_mem n.2) c⁻¹⟩
      invFun n := ⟨c * (n : G)⁻¹ * c⁻¹, hNorm.conj_mem (n : G)⁻¹ (N.inv_mem n.2) c⟩
      left_inv n := by ext; group
      right_inv n := by ext; group }
  refine (ψ.surjective.iInf_congr ψ fun n ↦ ?_).symm
  have heq : x⁻¹ * (y * (ψ n : G)) = (x * (n : G))⁻¹ * y := by
    change x⁻¹ * (y * (c⁻¹ * (n : G)⁻¹ * c)) = (x * (n : G))⁻¹ * y; simp only [c]; group
  calc @dist G m.toDist x (y * (ψ n : G))
      = @dist G m.toDist (x⁻¹ * x) (x⁻¹ * (y * (ψ n : G))) := (hleft _ _ x⁻¹).symm
    _ = @dist G m.toDist ((x * (n : G))⁻¹ * (x * (n : G))) ((x * (n : G))⁻¹ * y) := by
        rw [inv_mul_cancel, inv_mul_cancel, heq]
    _ = @dist G m.toDist (x * (n : G)) y := hleft _ _ (x * (n : G))⁻¹
    _ = @dist G m.toDist y (x * (n : G)) := @dist_comm G m.toPseudoMetricSpace _ _

/-- The quotient `G ⧸ N` of a CLI topological group `G` by a closed normal subgroup `N` is CLI. -/
theorem IsCLIGroup.quotientGroup {G : Type u} [Group G] [tG : TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsCLIGroup G) (N : Subgroup G) [hNorm : N.Normal]
    (hN : IsClosed (N : Set G)) : IsCLIGroup (G ⧸ N) := by
  obtain ⟨m, htop, hleft, hcomp⟩ := hG
  let π : G → G ⧸ N := QuotientGroup.mk
  let D : G ⧸ N → G ⧸ N → ℝ :=
    Quotient.lift₂ (fun x y : G ↦ ⨅ n : N, @dist G m.toDist x (y * (n : G)))
      fun x₁ y₁ x₂ y₂ hx hy ↦ quotient_inf_dist_congr m hleft N
        (QuotientGroup.leftRel_apply.mp hx) (QuotientGroup.leftRel_apply.mp hy)
  have hD_mk : ∀ x y : G, D (π x) (π y) = ⨅ n : N, @dist G m.toDist x (y * (n : G)) :=
    fun _ _ ↦ rfl
  have hD_self : ∀ q : G ⧸ N, D q q = 0 := by
    rintro q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    refine le_antisymm ((ciInf_le (quotient_inf_dist_bddBelow m N x x) (1 : N)).trans_eq ?_)
      (le_ciInf fun n ↦ @dist_nonneg G m.toPseudoMetricSpace x (x * (n : G)))
    simpa only [Subgroup.coe_one, mul_one] using @dist_self G m.toPseudoMetricSpace x
  have hD_comm : ∀ p q : G ⧸ N, D p q = D q p := fun p q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    exact quotient_inf_dist_comm m hleft N x y
  have hD_tri : ∀ p q r : G ⧸ N, D p r ≤ D p q + D q r := fun p q r ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective r
    change (⨅ n : N, @dist G m.toDist x (z * (n : G))) ≤
      (⨅ n₁ : N, @dist G m.toDist x (y * (n₁ : G))) + ⨅ n₂ : N, @dist G m.toDist y (z * (n₂ : G))
    rw [← sub_le_iff_le_add']
    refine le_ciInf fun n₂ ↦ sub_le_iff_le_add'.mpr ?_
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun n₁ ↦ sub_le_iff_le_add.mpr ?_
    let c : G := y⁻¹ * z
    have hconj : c⁻¹ * (n₁ : G) * c ∈ N := by
      simpa [mul_assoc] using hNorm.conj_mem (n₁ : G) n₁.2 c⁻¹
    let k : N := ⟨(c⁻¹ * (n₁ : G) * c) * (n₂ : G), N.mul_mem hconj n₂.2⟩
    have hstep : @dist G m.toDist (y * (n₁ : G)) (z * (k : G)) =
        @dist G m.toDist y (z * (n₂ : G)) := by
      have heq : (y * (n₁ : G))⁻¹ * (z * (k : G)) = y⁻¹ * (z * (n₂ : G)) := by
        change (y * (n₁ : G))⁻¹ * (z * ((c⁻¹ * (n₁ : G) * c) * (n₂ : G))) = _
        simp only [c]; group
      calc @dist G m.toDist (y * (n₁ : G)) (z * (k : G))
          = @dist G m.toDist ((y * (n₁ : G))⁻¹ * (y * (n₁ : G)))
              ((y * (n₁ : G))⁻¹ * (z * (k : G))) := (hleft _ _ (y * (n₁ : G))⁻¹).symm
        _ = @dist G m.toDist (y⁻¹ * y) (y⁻¹ * (z * (n₂ : G))) := by
            rw [inv_mul_cancel, inv_mul_cancel, heq]
        _ = @dist G m.toDist y (z * (n₂ : G)) := hleft _ _ y⁻¹
    have htri := @dist_triangle G m.toPseudoMetricSpace x (y * (n₁ : G)) (z * (k : G))
    rw [hstep] at htri
    exact (ciInf_le (quotient_inf_dist_bddBelow m N x z) k).trans htri
  have hD_eq : ∀ p q : G ⧸ N, D p q = 0 → p = q := fun p q hpq ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    have hex : ∀ k : ℕ, ∃ n : N, @dist G m.toDist x (y * (n : G)) < (1 / 2 : ℝ) ^ k := fun k ↦ by
      have hlt : (⨅ n : N, @dist G m.toDist x (y * (n : G))) < (1 / 2 : ℝ) ^ k := by
        change D (π x) (π y) < _; rw [hpq]; positivity
      exact exists_lt_of_ciInf_lt hlt
    choose n hn using hex
    have htend : Tendsto (fun k ↦ (n k : G)) atTop
        (@nhds G m.toUniformSpace.toTopologicalSpace (y⁻¹ * x)) := by
      rw [@Metric.tendsto_atTop G ℕ m.toPseudoMetricSpace]
      intro ε hε
      have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
      refine ⟨K, fun k hk ↦ ?_⟩
      have h1 : @dist G m.toDist (n k : G) (y⁻¹ * x) = @dist G m.toDist x (y * (n k : G)) :=
        (hleft _ _ y).symm.trans (by rw [mul_inv_cancel_left, @dist_comm G m.toPseudoMetricSpace])
      exact (h1.trans_lt (hn k)).trans (by simpa using hK k hk)
    rw [htop] at htend
    exact QuotientGroup.eq.mpr
      (by simpa using N.inv_mem (hN.mem_of_tendsto htend (Eventually.of_forall fun k ↦ (n k).2)))
  have hball_eq : ∀ (x : G) (r : ℝ),
      { q : G ⧸ N | D (π x) q < r } = π '' @Metric.ball G m.toPseudoMetricSpace x r := by
    intro x r; ext q; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    rw [Set.mem_ofPred_eq, hD_mk, ciInf_lt_iff (quotient_inf_dist_bddBelow m N x y)]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨y * (n : G), ?_, QuotientGroup.eq.mpr (by simp)⟩,
      fun ⟨z, hz, hzy⟩ ↦ ⟨⟨y⁻¹ * z, QuotientGroup.eq.mp hzy.symm⟩, ?_⟩⟩
    · change @dist G m.toDist (y * (n : G)) x < r; rwa [@dist_comm G m.toPseudoMetricSpace]
    · change @dist G m.toDist x (y * (y⁻¹ * z)) < r
      rwa [mul_inv_cancel_left, @dist_comm G m.toPseudoMetricSpace]
  let pmQ : PseudoMetricSpace (G ⧸ N) :=
    PseudoMetricSpace.ofDistTopology D hD_self hD_comm hD_tri fun U ↦ by
      refine ⟨fun hU q hq ↦ ?_, fun hU ↦ isOpen_iff_forall_mem_open.mpr fun q hq ↦ ?_⟩
      · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        have hpre : IsOpen (π ⁻¹' U) := hU.preimage QuotientGroup.continuous_mk
        rw [← htop] at hpre
        obtain ⟨r, hr, hball⟩ := (@Metric.isOpen_iff G m.toPseudoMetricSpace).mp hpre x hq
        refine ⟨r, hr, ?_⟩
        change { y : G ⧸ N | D (π x) y < r } ⊆ U
        rw [hball_eq x r]; exact Set.image_subset_iff.mpr hball
      · obtain ⟨r, hr, hsub⟩ := hU q hq
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        refine ⟨{ p : G ⧸ N | D (π x) p < r }, hsub, ?_, ?_⟩
        · rw [hball_eq x r]
          have hb_open : @IsOpen G tG (@Metric.ball G m.toPseudoMetricSpace x r) := by
            rw [← htop]; exact @Metric.isOpen_ball G m.toPseudoMetricSpace x r
          exact QuotientGroup.isOpenMap_coe _ hb_open
        · change D (π x) (π x) < r; rwa [hD_self]
  let mQ : MetricSpace (G ⧸ N) := { pmQ with eq_of_dist_eq_zero := @hD_eq }
  have hleftQ : TopologicalGroup.IsLeftInvariantDist (@dist (G ⧸ N) mQ.toDist) := fun p q g ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective g
    change D (π (z * x)) (π (z * y)) = D (π x) (π y)
    rw [hD_mk, hD_mk]; congr 1; funext n
    simpa only [mul_assoc] using hleft x (y * (n : G)) z
  have hcompQ : @CompleteSpace (G ⧸ N) mQ.toUniformSpace := by
    let _ : MetricSpace G := m
    let _ : MetricSpace (G ⧸ N) := mQ
    refine Metric.complete_of_convergent_controlled_sequences (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)
      (fun k ↦ by positivity) fun u hu ↦ ?_
    have hstep_ex : ∀ (k : ℕ) (xk : { x : G // π x = u k }),
        ∃ xnext : { x : G // π x = u (k + 1) }, dist xnext.1 xk.1 < (1 / 2 : ℝ) ^ k := by
      rintro k ⟨xk, hxk⟩
      have hmem : u (k + 1) ∈ { q | D (π xk) q < (1 / 2 : ℝ) ^ k } :=
        hxk ▸ hu k k (k + 1) le_rfl (Nat.le_succ k)
      rw [hball_eq xk ((1 / 2 : ℝ) ^ k)] at hmem
      obtain ⟨xnext, hxball, hπnext⟩ := hmem
      exact ⟨⟨xnext, hπnext⟩, hxball⟩
    let xseq : ∀ k : ℕ, { x : G // π x = u k } :=
      Nat.rec ⟨Quotient.out (u 0), Quotient.out_eq (u 0)⟩ fun k xk ↦ (hstep_ex k xk).choose
    have hx_cauchy : CauchySeq (fun k ↦ (xseq k).1) :=
      cauchySeq_of_dist_le_of_summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)
        (fun k ↦ le_of_lt <| by
          rw [@dist_comm G m.toPseudoMetricSpace]; exact (hstep_ex k (xseq k)).choose_spec)
        summable_geometric_two
    obtain ⟨xlim, hxlim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    have hπ_cont : @Continuous G (G ⧸ N) m.toUniformSpace.toTopologicalSpace
        mQ.toUniformSpace.toTopologicalSpace π := by
      change @Continuous G (G ⧸ N) m.toUniformSpace.toTopologicalSpace
        (QuotientGroup.instTopologicalSpace N) π
      rw [htop]; exact QuotientGroup.continuous_mk
    refine ⟨π xlim, ?_⟩
    simpa only [Function.comp_def, fun k ↦ (xseq k).2] using
      (@Continuous.tendsto G (G ⧸ N) m.toUniformSpace.toTopologicalSpace
        mQ.toUniformSpace.toTopologicalSpace π hπ_cont xlim).comp hxlim
  exact ⟨mQ, rfl, hleftQ, hcompQ⟩

/-! ### Allison–Panagiotopoulos Neighborhood Rank, Group Rank, and Balanced Groups -/

/-- A subset `V : Set G` is an **open neighborhood of the identity** (`IsOpenNhdsOne V`) if
`IsOpen V` and `(1 : G) ∈ V`. -/
def IsOpenNhdsOne {G : Type u} [One G] [TopologicalSpace G] (V : Set G) : Prop :=
  IsOpen V ∧ (1 : G) ∈ V

/-- Definitional unfolding of `IsOpenNhdsOne`. -/
lemma isOpenNhdsOne_def {G : Type u} [One G] [TopologicalSpace G] (V : Set G) :
    IsOpenNhdsOne V ↔ IsOpen V ∧ (1 : G) ∈ V := Iff.rfl

@[simp, grind =]
theorem isOpenNhdsOne_iff {G : Type u} [One G] [TopologicalSpace G] {V : Set G} :
    IsOpenNhdsOne V ↔ IsOpen V ∧ (1 : G) ∈ V := Iff.rfl

/-- The whole group `Set.univ` is an open neighborhood of `1`. -/
theorem IsOpenNhdsOne.univ (G : Type u) [One G] [TopologicalSpace G] :
    IsOpenNhdsOne (Set.univ : Set G) :=
  ⟨isOpen_univ, trivial⟩

/-- Finite intersections preserve `IsOpenNhdsOne`. -/
theorem IsOpenNhdsOne.inter {G : Type u} [One G] [TopologicalSpace G] {V W : Set G}
    (hV : IsOpenNhdsOne V) (hW : IsOpenNhdsOne W) : IsOpenNhdsOne (V ∩ W) :=
  ⟨hV.1.inter hW.1, hV.2, hW.2⟩

/-- Every open subgroup carrier satisfies `IsOpenNhdsOne`. -/
theorem isOpenNhdsOne_coe_openSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) : IsOpenNhdsOne (U : Set G) :=
  ⟨U.isOpen, U.one_mem⟩

/-- Every `IsOpenNhdsOne` set belongs to `𝓝 (1 : G)`. -/
theorem IsOpenNhdsOne.mem_nhds_one {G : Type u} [One G] [TopologicalSpace G] {V : Set G}
    (hV : IsOpenNhdsOne V) : V ∈ 𝓝 (1 : G) :=
  hV.1.mem_nhds hV.2

/-- Transfinite predicate `nhdsRankLE V U β` (`rk(V, U) ≤ β`) defined by well-founded recursion on
`β : Ordinal.{v}`: `U ⊆ V` at `β = 0`, and at `0 < β` existence of `W` with `IsOpenNhdsOne W` such
that `∀ g ∈ U, ∃ γ < β, nhdsRankLE V (U ∩ g W g⁻¹) γ`. -/
def nhdsRankLE {G : Type u} [Group G] [TopologicalSpace G] (V U : Set G)
    (β : Ordinal.{v}) : Prop :=
  @WellFounded.fix Ordinal.{v} (fun _ ↦ Set G → Prop) (· < ·) wellFounded_lt
    (fun β ih U' ↦
      if β = 0 then U' ⊆ V
      else ∃ W : Set G, IsOpenNhdsOne W ∧
        ∀ g ∈ U', ∃ (γ : Ordinal.{v}) (hγ : γ < β),
          ih γ hγ (U' ∩ ((fun x ↦ g * x * g⁻¹) '' W)))
    β U

/-- Base characterization of `nhdsRankLE` at ordinal `0`. -/
@[simp, grind =]
theorem nhdsRankLE_zero_iff {G : Type u} [Group G] [TopologicalSpace G] (V U : Set G) :
    nhdsRankLE V U (0 : Ordinal.{v}) ↔ U ⊆ V := by
  rw [nhdsRankLE, WellFounded.fix_eq]; simp

/-- Inductive characterization of `nhdsRankLE` at any positive ordinal `0 < β`. -/
theorem nhdsRankLE_pos_iff {G : Type u} [Group G] [TopologicalSpace G] (V U : Set G)
    {β : Ordinal.{v}} (hβ : 0 < β) :
    nhdsRankLE V U β ↔
      ∃ W : Set G, IsOpenNhdsOne W ∧
        ∀ g ∈ U, ∃ γ < β, nhdsRankLE V (U ∩ ((fun x ↦ g * x * g⁻¹) '' W)) γ := by
  rw [nhdsRankLE, WellFounded.fix_eq]; simp only [hβ.ne', ↓reduceIte, exists_prop]; rfl

/-- Monotonicity of `nhdsRankLE V U β` in the ordinal bound `β`. -/
theorem nhdsRankLE_mono {G : Type u} [Group G] [TopologicalSpace G] {V U : Set G}
    {α β : Ordinal.{v}} (hαβ : α ≤ β) (h : nhdsRankLE V U α) : nhdsRankLE V U β := by
  rcases eq_or_ne α 0 with rfl | hα0
  · rw [nhdsRankLE_zero_iff] at h
    rcases eq_or_ne β 0 with rfl | hβ0
    · rwa [nhdsRankLE_zero_iff]
    · have hβ_pos : 0 < β := lt_of_le_of_ne zero_le hβ0.symm
      rw [nhdsRankLE_pos_iff V U hβ_pos]
      exact ⟨Set.univ, IsOpenNhdsOne.univ G, fun g _ ↦
        ⟨0, hβ_pos, (nhdsRankLE_zero_iff _ _).mpr (inter_subset_left.trans h)⟩⟩
  · have hα_pos : 0 < α := lt_of_le_of_ne zero_le hα0.symm
    have hβ_pos : 0 < β := hα_pos.trans_le hαβ
    obtain ⟨W, hW, hall⟩ := (nhdsRankLE_pos_iff V U hα_pos).mp h
    exact (nhdsRankLE_pos_iff V U hβ_pos).mpr
      ⟨W, hW, fun g hg ↦ let ⟨γ, hγ, hγrk⟩ := hall g hg; ⟨γ, hγ.trans_le hαβ, hγrk⟩⟩

/-- Universe-lift invariance of `nhdsRankLE` under `Ordinal.lift.{w}`. -/
@[simp, grind =]
theorem nhdsRankLE_lift_iff {G : Type u} [Group G] [TopologicalSpace G] (V U : Set G)
    (β : Ordinal.{v}) :
    nhdsRankLE V U (Ordinal.lift.{w} β) ↔ nhdsRankLE V U β := by
  induction β using WellFoundedLT.induction generalizing U with
  | ind β ih =>
    rcases eq_or_ne β 0 with rfl | hβ0
    · simp
    · have hβ : 0 < β := lt_of_le_of_ne zero_le hβ0.symm
      have hlift_pos : 0 < Ordinal.lift.{w} β :=
        (Ordinal.lift_zero.{v, w} : Ordinal.lift.{w} (0 : Ordinal.{v}) = 0) ▸
          Ordinal.lift_lt.mpr hβ
      rw [nhdsRankLE_pos_iff V U hlift_pos, nhdsRankLE_pos_iff V U hβ]
      refine exists_congr fun W ↦ and_congr_right fun _ ↦ forall₂_congr fun g _ ↦
        ⟨fun ⟨γ', hγ', hγ'rk⟩ ↦ ?_, fun ⟨γ, hγ, hγrk⟩ ↦ ?_⟩
      · obtain ⟨γ, hγ, rfl⟩ := Ordinal.lt_lift_iff.mp hγ'
        exact ⟨γ, hγ, (ih γ hγ _).mp hγ'rk⟩
      · exact ⟨Ordinal.lift.{w} γ, Ordinal.lift_lt.mpr hγ, (ih γ hγ _).mpr hγrk⟩

/-- Invariance of `nhdsRankLE` along `e : G ≃ₜ* H` across arbitrary universes. -/
theorem nhdsRankLE_image_continuousMulEquiv_iff {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) (V U : Set G) (β : Ordinal.{w}) :
    nhdsRankLE (e '' V) (e '' U) β ↔ nhdsRankLE V U β := by
  induction β using WellFoundedLT.induction generalizing V U with
  | ind β ih =>
    rcases eq_or_ne β 0 with rfl | hβ0
    · simp [Set.image_subset_image_iff e.injective]
    · have hβ : 0 < β := lt_of_le_of_ne zero_le hβ0.symm
      rw [nhdsRankLE_pos_iff _ _ hβ, nhdsRankLE_pos_iff V U hβ]
      have hconj_img : ∀ (g : G) (W : Set G),
          (e '' U) ∩ ((fun y ↦ e g * y * (e g)⁻¹) '' (e '' W)) =
            e '' (U ∩ ((fun x ↦ g * x * g⁻¹) '' W)) := fun g W ↦ by
        have h1 : (fun y ↦ e g * y * (e g)⁻¹) '' (e '' W) =
            e '' ((fun x ↦ g * x * g⁻¹) '' W) := by
          ext y; constructor
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            exact ⟨g * w * g⁻¹, ⟨w, hw, rfl⟩, by simp [map_mul, map_inv]⟩
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            exact ⟨e w, ⟨w, hw, rfl⟩, by simp [map_mul, map_inv]⟩
        rw [h1, ← Set.image_inter e.injective]
      constructor
      · rintro ⟨W', hW', hall⟩
        refine ⟨e ⁻¹' W', ⟨hW'.1.preimage e.continuous,
          by simpa only [mem_preimage, map_one] using hW'.2⟩, fun g hg ↦ ?_⟩
        obtain ⟨γ, hγ, hγrk⟩ := hall (e g) ⟨g, hg, rfl⟩
        have hW'_eq : W' = e '' (e ⁻¹' W') := (e.surjective.image_preimage W').symm
        rw [hW'_eq, hconj_img g (e ⁻¹' W')] at hγrk
        exact ⟨γ, hγ, (ih γ hγ _ _).mp hγrk⟩
      · rintro ⟨W, hW, hall⟩
        refine ⟨e '' W, ⟨e.toHomeomorph.isOpenMap W hW.1, ⟨1, hW.2, map_one e⟩⟩, ?_⟩
        rintro _ ⟨g, hg, rfl⟩
        obtain ⟨γ, hγ, hγrk⟩ := hall g hg
        exact ⟨γ, hγ, hconj_img g W ▸ (ih γ hγ _ _).mpr hγrk⟩

/-- Contravariant/covariant monotonicity of `nhdsRankLE` in `(V, U)`. -/
theorem nhdsRankLE.anti_mono {G : Type u} [Group G] [TopologicalSpace G]
    {V V' U U' : Set G} (hV : V' ⊆ V) (hU : U ⊆ U') {β : Ordinal.{v}}
    (h : nhdsRankLE V' U' β) : nhdsRankLE V U β := by
  induction β using WellFoundedLT.induction generalizing U U' with
  | ind β ih =>
    rcases eq_or_ne β 0 with rfl | hβ0
    · rw [nhdsRankLE_zero_iff] at h ⊢; exact hU.trans (h.trans hV)
    · have hβ : 0 < β := lt_of_le_of_ne zero_le hβ0.symm
      rw [nhdsRankLE_pos_iff _ _ hβ] at h ⊢
      obtain ⟨W, hW, hall⟩ := h
      exact ⟨W, hW, fun g hg ↦ let ⟨γ, hγ, hγrk⟩ := hall g (hU hg);
        ⟨γ, hγ, ih γ hγ (Set.inter_subset_inter_left _ hU) hγrk⟩⟩

/-- Binary intersection compatibility of `nhdsRankLE`. -/
theorem nhdsRankLE.inter {G : Type u} [Group G] [TopologicalSpace G]
    {V V' U : Set G} {β : Ordinal.{v}} (h₁ : nhdsRankLE V U β) (h₂ : nhdsRankLE V' U β) :
    nhdsRankLE (V ∩ V') U β := by
  induction β using WellFoundedLT.induction generalizing U with
  | ind β ih =>
    rcases eq_or_ne β 0 with rfl | hβ0
    · rw [nhdsRankLE_zero_iff] at h₁ h₂ ⊢; exact Set.subset_inter h₁ h₂
    · have hβ : 0 < β := lt_of_le_of_ne zero_le hβ0.symm
      rw [nhdsRankLE_pos_iff _ _ hβ] at h₁ h₂ ⊢
      obtain ⟨W₁, hW₁, hall₁⟩ := h₁
      obtain ⟨W₂, hW₂, hall₂⟩ := h₂
      refine ⟨W₁ ∩ W₂, hW₁.inter hW₂, fun g hg ↦ ?_⟩
      obtain ⟨γ₁, hγ₁, hrk₁⟩ := hall₁ g hg
      obtain ⟨γ₂, hγ₂, hrk₂⟩ := hall₂ g hg
      refine ⟨max γ₁ γ₂, max_lt hγ₁ hγ₂, ih (max γ₁ γ₂) (max_lt hγ₁ hγ₂) ?_ ?_⟩
      · exact nhdsRankLE_mono (le_max_left γ₁ γ₂)
          (hrk₁.anti_mono Subset.rfl (Set.inter_subset_inter_right U
            (Set.image_mono inter_subset_left)))
      · exact nhdsRankLE_mono (le_max_right γ₁ γ₂)
          (hrk₂.anti_mono Subset.rfl (Set.inter_subset_inter_right U
            (Set.image_mono inter_subset_right)))

/-- The **Allison–Panagiotopoulos neighborhood rank** `nhdsRank G V U : WithTop Ordinal.{u}`, equal
to `↑(sInf {β | nhdsRankLE V U β})` if some such `β` exists, and `⊤` otherwise. -/
noncomputable def nhdsRank (G : Type u) [Group G] [TopologicalSpace G]
    (V U : Set G) : WithTop Ordinal.{u} := by
  classical
  exact if _ : ∃ β : Ordinal.{u}, nhdsRankLE V U β then
    ↑(sInf { β : Ordinal.{u} | nhdsRankLE V U β })
  else ⊤

/-- Definitional unfolding of `nhdsRank`. -/
lemma nhdsRank_def (G : Type u) [Group G] [TopologicalSpace G] (V U : Set G) :
    nhdsRank G V U = by
      classical
      exact if _ : ∃ β : Ordinal.{u}, nhdsRankLE V U β then
        ↑(sInf { β : Ordinal.{u} | nhdsRankLE V U β })
      else ⊤ := rfl

/-- `nhdsRank G V U ≤ ↑β` holds if and only if `nhdsRankLE V U β`. -/
@[simp, grind =]
theorem nhdsRank_le_coe_iff {G : Type u} [Group G] [TopologicalSpace G]
    {V U : Set G} {β : Ordinal.{u}} :
    nhdsRank G V U ≤ (β : WithTop Ordinal.{u}) ↔ nhdsRankLE V U β := by
  classical
  rw [nhdsRank_def]; split_ifs with h
  · rw [WithTop.coe_le_coe]
    have hne : { α : Ordinal.{u} | nhdsRankLE V U α }.Nonempty := h
    exact ⟨fun hle ↦ nhdsRankLE_mono hle (csInf_mem hne),
      fun hβ ↦ csInf_le (OrderBot.bddBelow _) hβ⟩
  · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
    exact fun hβ ↦ h ⟨β, hβ⟩

/-- `nhdsRank G V U < ↑β` holds iff `nhdsRankLE V U γ` holds for some `γ < β`. -/
theorem nhdsRank_lt_coe_iff {G : Type u} [Group G] [TopologicalSpace G]
    {V U : Set G} {β : Ordinal.{u}} :
    nhdsRank G V U < (β : WithTop Ordinal.{u}) ↔ ∃ γ < β, nhdsRankLE V U γ := by
  classical
  rw [nhdsRank_def]; split_ifs with h
  · rw [WithTop.coe_lt_coe]
    have hne : { α : Ordinal.{u} | nhdsRankLE V U α }.Nonempty := h
    exact ⟨fun hlt ↦ ⟨_, hlt, csInf_mem hne⟩,
      fun ⟨γ, hγ, hγrk⟩ ↦ (csInf_le (OrderBot.bddBelow _) hγrk).trans_lt hγ⟩
  · simp only [not_top_lt, false_iff]
    exact fun ⟨γ, _, hγ⟩ ↦ h ⟨γ, hγ⟩

/-- `nhdsRank G V U = 0` holds if and only if `U ⊆ V`. -/
@[simp, grind =]
theorem nhdsRank_eq_zero_iff {G : Type u} [Group G] [TopologicalSpace G] {V U : Set G} :
    nhdsRank G V U = 0 ↔ U ⊆ V := by
  rw [← nonpos_iff_eq_zero]
  change nhdsRank G V U ≤ ((0 : Ordinal.{u}) : WithTop Ordinal.{u}) ↔ U ⊆ V
  rw [nhdsRank_le_coe_iff, nhdsRankLE_zero_iff]

/-- Inductive inequality characterization of `nhdsRank G V U ≤ ↑β` for `0 < β`. -/
theorem nhdsRank_le_coe_pos_iff {G : Type u} [Group G] [TopologicalSpace G]
    {V U : Set G} {β : Ordinal.{u}} (hβ : 0 < β) :
    nhdsRank G V U ≤ (β : WithTop Ordinal.{u}) ↔
      ∃ W : Set G, IsOpenNhdsOne W ∧
        ∀ g ∈ U, nhdsRank G V (U ∩ ((fun x ↦ g * x * g⁻¹) '' W)) < (β : WithTop Ordinal.{u}) := by
  rw [nhdsRank_le_coe_iff, nhdsRankLE_pos_iff V U hβ]; simp only [nhdsRank_lt_coe_iff]

/-- Monotonicity of `nhdsRank`: if `V' ⊆ V` and `U ⊆ U'`, then
`nhdsRank G V U ≤ nhdsRank G V' U'`. -/
theorem nhdsRank_anti_mono {G : Type u} [Group G] [TopologicalSpace G]
    {V V' U U' : Set G} (hV : V' ⊆ V) (hU : U ⊆ U') :
    nhdsRank G V U ≤ nhdsRank G V' U' := by
  cases hr : nhdsRank G V' U' with
  | top => exact le_top
  | coe β =>
    exact nhdsRank_le_coe_iff.mpr ((nhdsRank_le_coe_iff.mp (hr ▸ le_rfl)).anti_mono hV hU)

/-- Same-universe topological group isomorphisms preserve `nhdsRank`. -/
theorem nhdsRank_image_continuousMulEquiv {G G' : Type u} [Group G] [TopologicalSpace G]
    [Group G'] [TopologicalSpace G'] (e : G ≃ₜ* G') (V U : Set G) :
    nhdsRank G' (e '' V) (e '' U) = nhdsRank G V U := by
  apply le_antisymm
  · cases hr : nhdsRank G V U with
    | top => exact le_top
    | coe β =>
      rw [nhdsRank_le_coe_iff, nhdsRankLE_image_continuousMulEquiv_iff e]
      exact nhdsRank_le_coe_iff.mp (hr ▸ le_rfl)
  · cases hr : nhdsRank G' (e '' V) (e '' U) with
    | top => exact le_top
    | coe β =>
      rw [nhdsRank_le_coe_iff, ← nhdsRankLE_image_continuousMulEquiv_iff e]
      exact nhdsRank_le_coe_iff.mp (hr ▸ le_rfl)

/-- Conjugation invariance of `nhdsRank`: conjugating both arguments by `h : G` leaves
`nhdsRank G` unchanged. -/
theorem nhdsRank_conj {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (h : G) (V U : Set G) :
    nhdsRank G ((fun x ↦ h * x * h⁻¹) '' V) ((fun x ↦ h * x * h⁻¹) '' U) =
      nhdsRank G V U := by
  let conjEquiv : G ≃ₜ* G :=
    { MulAut.conj h with
      continuous_toFun := by change Continuous (fun x : G ↦ h * x * h⁻¹); fun_prop
      continuous_invFun := by change Continuous (fun x : G ↦ h⁻¹ * x * h); fun_prop }
  exact nhdsRank_image_continuousMulEquiv conjEquiv V U

/-- Adjoint conjugation identity `nhdsRank G (h⁻¹ V h) U = nhdsRank G V (h U h⁻¹)`. -/
theorem nhdsRank_conj_inv_left {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (h : G) (V U : Set G) :
    nhdsRank G ((fun x ↦ h⁻¹ * x * h) '' V) U =
      nhdsRank G V ((fun x ↦ h * x * h⁻¹) '' U) := by
  rw [← nhdsRank_conj h ((fun x ↦ h⁻¹ * x * h) '' V) U]
  congr 1; ext x; constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; simpa [mul_assoc] using hv
  · intro hx; exact ⟨h⁻¹ * x * h, ⟨x, hx, rfl⟩, by group⟩

/-- Conjugating the stabilizer of a point `a` by `h⁻¹` gives the stabilizer of `h⁻¹ • a`. -/
theorem inv_conj_stabilizer_eq {G : Type u} {α : Type v} [Group G] [MulAction G α]
    (h : G) (a : α) :
    ((fun x : G ↦ h⁻¹ * x * h) '' (MulAction.stabilizer G a : Set G)) =
      (MulAction.stabilizer G (h⁻¹ • a) : Set G) := by
  ext y; simp only [Set.mem_image, SetLike.mem_coe, MulAction.mem_stabilizer_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← mul_smul, mul_inv_cancel_right, mul_smul, hx]
  · intro hy
    refine ⟨h * y * h⁻¹, ?_, by group⟩
    have hhy : h • (y • (h⁻¹ • a)) = h • (h⁻¹ • a) := congrArg (h • ·) hy
    simpa [mul_smul] using hhy

/-- Binary intersection subadditivity of `nhdsRank`:
`nhdsRank G (V ∩ V') U ≤ max (nhdsRank G V U) (nhdsRank G V' U)`. -/
theorem nhdsRank_inter_le_max {G : Type u} [Group G] [TopologicalSpace G]
    (V V' U : Set G) :
    nhdsRank G (V ∩ V') U ≤ max (nhdsRank G V U) (nhdsRank G V' U) := by
  cases h₁ : nhdsRank G V U with
  | top => simp
  | coe β₁ =>
    cases h₂ : nhdsRank G V' U with
    | top => simp
    | coe β₂ =>
      rw [← WithTop.coe_max, nhdsRank_le_coe_iff]
      exact (nhdsRankLE_mono (le_max_left β₁ β₂) (nhdsRank_le_coe_iff.mp (h₁ ▸ le_rfl))).inter
        (nhdsRankLE_mono (le_max_right β₁ β₂) (nhdsRank_le_coe_iff.mp (h₂ ▸ le_rfl)))

/-- Iterated `Finset` intersection bound for `nhdsRank` on any nonempty `s : Finset ι`. -/
theorem nhdsRank_biInter_finset_le {G : Type u} {ι : Type v} [Group G] [TopologicalSpace G]
    {s : Finset ι} (hs : s.Nonempty) (V : ι → Set G) (U : Set G) :
    nhdsRank G (⋂ i ∈ s, V i) U ≤ s.sup' hs (fun i ↦ nhdsRank G (V i) U) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    have heq : (⋂ i ∈ Finset.cons a t hat, V i) = V a ∩ ⋂ i ∈ t, V i := by ext x; simp
    rw [heq, Finset.sup'_cons ht]
    exact (nhdsRank_inter_le_max (V a) (⋂ i ∈ t, V i) U).trans (sup_le le_sup_left
      (ih.trans le_sup_right))

/-- Specialization of `nhdsRank_biInter_finset_le` to `Finset.range m` for `0 < m`. -/
theorem nhdsRank_biInter_range_le {G : Type u} [Group G] [TopologicalSpace G]
    {m : ℕ} (hm : 0 < m) (V : ℕ → Set G) (U : Set G) :
    nhdsRank G (⋂ i ∈ Finset.range m, V i) U ≤
      (Finset.range m).sup' (Finset.nonempty_range_iff.mpr hm.ne')
        (fun i ↦ nhdsRank G (V i) U) :=
  nhdsRank_biInter_finset_le _ V U

/-- The **Allison–Panagiotopoulos group rank** `groupRk G : WithTop Ordinal.{u}`, defined as
`⨆ V : {V : Set G // IsOpenNhdsOne V}, (nhdsRank G V.1 Set.univ + 1)`. -/
noncomputable def groupRk (G : Type u) [Group G] [TopologicalSpace G] : WithTop Ordinal.{u} :=
  ⨆ V : { V : Set G // IsOpenNhdsOne V }, (nhdsRank G V.1 Set.univ + 1)

/-- Definitional unfolding of `groupRk`. -/
lemma groupRk_def (G : Type u) [Group G] [TopologicalSpace G] :
    groupRk G = ⨆ V : { V : Set G // IsOpenNhdsOne V }, (nhdsRank G V.1 Set.univ + 1) := rfl

/-- A topological group `G` is **$\alpha$-balanced** (`IsBalancedGroup G α`) if
`groupRk G ≤ (α : WithTop Ordinal.{u})`. -/
def IsBalancedGroup (G : Type u) [Group G] [TopologicalSpace G] (α : Ordinal.{u}) : Prop :=
  groupRk G ≤ (α : WithTop Ordinal.{u})

/-- Definitional unfolding of `IsBalancedGroup`. -/
lemma isBalancedGroup_def (G : Type u) [Group G] [TopologicalSpace G] (α : Ordinal.{u}) :
    IsBalancedGroup G α ↔ groupRk G ≤ (α : WithTop Ordinal.{u}) := Iff.rfl

@[simp, grind =]
theorem isBalancedGroup_iff {G : Type u} [Group G] [TopologicalSpace G] {α : Ordinal.{u}} :
    IsBalancedGroup G α ↔ groupRk G ≤ (α : WithTop Ordinal.{u}) := Iff.rfl

/-- Characterization of `IsBalancedGroup G α` directly in terms of `nhdsRankLE`. -/
theorem isBalancedGroup_iff_forall_isOpenNhdsOne {G : Type u} [Group G] [TopologicalSpace G]
    {α : Ordinal.{u}} :
    IsBalancedGroup G α ↔ ∀ V : Set G, IsOpenNhdsOne V → ∃ β < α, nhdsRankLE V Set.univ β := by
  rw [isBalancedGroup_def, groupRk_def, iSup_le_iff]
  refine ⟨fun h V hV ↦ ?_, fun h ⟨V, hV⟩ ↦ ?_⟩
  · have hle := h ⟨V, hV⟩
    cases hr : nhdsRank G V Set.univ with
    | top => rw [hr, WithTop.top_add, top_le_iff] at hle; exact absurd hle WithTop.coe_ne_top
    | coe β =>
      rw [hr, ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe, Order.add_one_le_iff] at hle
      exact ⟨β, hle, nhdsRank_le_coe_iff.mp (hr ▸ le_rfl)⟩
  · obtain ⟨β, hβ, hβrk⟩ := h V hV
    have hsucc : (β : WithTop Ordinal.{u}) + 1 ≤ (α : WithTop Ordinal.{u}) := by
      rwa [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe, Order.add_one_le_iff]
    exact (add_le_add_left (nhdsRank_le_coe_iff.mpr hβrk) 1).trans hsucc

/-- Monotonicity of `IsBalancedGroup G α` in the ordinal `α`. -/
theorem IsBalancedGroup.mono {G : Type u} [Group G] [TopologicalSpace G]
    {α β : Ordinal.{u}} (hαβ : α ≤ β) (h : IsBalancedGroup G α) : IsBalancedGroup G β :=
  h.trans (WithTop.coe_le_coe.mpr hαβ)

/-- Universe-polymorphic invariance of `IsBalancedGroup` across `e : G ≃ₜ* H` whenever
`Ordinal.lift.{v} αG = Ordinal.lift.{u} αH`. -/
theorem isBalancedGroup_iff_of_lift_eq {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) {αG : Ordinal.{u}} {αH : Ordinal.{v}}
    (hα : Ordinal.lift.{v} αG = Ordinal.lift.{u} αH) :
    IsBalancedGroup G αG ↔ IsBalancedGroup H αH := by
  simp only [isBalancedGroup_iff_forall_isOpenNhdsOne]
  have huniv : (Set.univ : Set H) = e '' Set.univ := by rw [Set.image_univ, e.surjective.range_eq]
  constructor
  · intro hG W hW
    obtain ⟨βG, hβG, hrkG⟩ := hG (e ⁻¹' W)
      ⟨hW.1.preimage e.continuous, by simpa only [mem_preimage, map_one] using hW.2⟩
    obtain ⟨βH, hβH, hβeq⟩ := Ordinal.lt_lift_iff.mp (hα ▸ Ordinal.lift_lt.mpr hβG)
    refine ⟨βH, hβH, ?_⟩
    rw [← nhdsRankLE_lift_iff W Set.univ βH, hβeq, ← e.surjective.image_preimage W, huniv,
      nhdsRankLE_image_continuousMulEquiv_iff e, nhdsRankLE_lift_iff]
    exact hrkG
  · intro hH V hV
    obtain ⟨βH, hβH, hrkH⟩ := hH (e '' V)
      ⟨e.toHomeomorph.isOpenMap V hV.1, ⟨1, hV.2, map_one e⟩⟩
    obtain ⟨βG, hβG, hβeq⟩ := Ordinal.lt_lift_iff.mp (hα.symm ▸ Ordinal.lift_lt.mpr hβH)
    refine ⟨βG, hβG, ?_⟩
    rw [← nhdsRankLE_lift_iff V Set.univ βG, hβeq, ← nhdsRankLE_image_continuousMulEquiv_iff e,
      ← huniv, nhdsRankLE_lift_iff]
    exact hrkH

/-- Universe-polymorphic invariance of `IsBalancedGroup` for ordinals lifted from `Ordinal.{0}`
(such as countable ordinals `< ω₁`) across `e : G ≃ₜ* H`. -/
theorem isBalancedGroup_lift_iff {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) (α : Ordinal.{0}) :
    IsBalancedGroup G (Ordinal.lift.{u} α) ↔ IsBalancedGroup H (Ordinal.lift.{v} α) :=
  isBalancedGroup_iff_of_lift_eq e (by simp)

/-- Same-universe invariance of `IsBalancedGroup` across `e : G ≃ₜ* G'`. -/
theorem isBalancedGroup_iff_of_continuousMulEquiv {G G' : Type u}
    [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    (e : G ≃ₜ* G') (α : Ordinal.{u}) :
    IsBalancedGroup G α ↔ IsBalancedGroup G' α :=
  isBalancedGroup_iff_of_lift_eq e rfl

end Papers.arxiv_2605_24379
