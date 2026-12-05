module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Lukomskii, "Construction of step
   scaling functions in the Vilenkin group", arXiv:2608.16516, https://arxiv.org/abs/2608.16516v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Discrete

/-!
# Locally Compact Vilenkin Group, Basic Chain, and Basic System

This module formalizes the foundational structure of the locally compact $p$-adic Vilenkin group
$G = \prod_{k \in \mathbb{Z}}' (\mathbb{Z}/p\mathbb{Z}, H_k)$ (with $H_k = \{0\}$ for $k < 0$
and $H_k = \mathbb{Z}/p\mathbb{Z}$ for $k \ge 0$), its basic chain of compact open subgroups
$(G_n)_{n \in \mathbb{Z}}$, the basic system $(g_n)_{n \in \mathbb{Z}}$ with $p g_n = 0$, and the
unique base-$p$ series expansion \eqref{eq1.1}--\eqref{eq1.2}.

## Main declarations

- `Papers.arxiv_2608_16516.vilenkinSubgroup`, `Papers.arxiv_2608_16516.VilenkinGroup`:
  compact open reference subgroups $H_k \le \mathbb{Z}/p\mathbb{Z}$ and the restricted product
  Vilenkin group $G$.
- `Papers.arxiv_2608_16516.filtrationSubgroup`,
  `Papers.arxiv_2608_16516.filtrationSubgroup_anti`,
  `Papers.arxiv_2608_16516.isOpen_filtrationSubgroup`,
  `Papers.arxiv_2608_16516.isClosed_filtrationSubgroup`,
  `Papers.arxiv_2608_16516.isClopen_filtrationSubgroup`,
  `Papers.arxiv_2608_16516.isCompact_filtrationSubgroup`,
  `Papers.arxiv_2608_16516.measurableSet_filtrationSubgroup`,
  `Papers.arxiv_2608_16516.nhds_zero_hasBasis_filtrationSubgroup`,
  `Papers.arxiv_2608_16516.exists_lower_bound`,
  `Papers.arxiv_2608_16516.iUnion_filtrationSubgroup`,
  `Papers.arxiv_2608_16516.iInter_filtrationSubgroup`,
  `Papers.arxiv_2608_16516.filtrationSubgroupQuotEquiv`,
  `Papers.arxiv_2608_16516.natCard_filtrationSubgroup_quot`: basic chain of subgroups
  $G_n = \{x \in G : \forall k < n,\, x_k = 0\}$ and its index-$p$ quotients $G_n / G_{n+1}$.
- `Papers.arxiv_2608_16516.basicElem`,
  `Papers.arxiv_2608_16516.basicElem_mem_filtrationSubgroup`,
  `Papers.arxiv_2608_16516.basicElem_notMem_filtrationSubgroup_succ`,
  `Papers.arxiv_2608_16516.nsmul_basicElem_eq_zero`,
  `Papers.arxiv_2608_16516.hasSum_basicElem`,
  `Papers.arxiv_2608_16516.eq_of_hasSum_basicElem`,
  `Papers.arxiv_2608_16516.hasSum_basicElem_unique`: basic system $(g_n)_{n \in \mathbb{Z}}$
  and unique base-$p$ series expansion.

## Source correspondence

Corresponds to `VilenkStepRefFunc.tex` (Section 2, lines 68--139).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise RestrictedProduct

namespace Papers.arxiv_2608_16516

/-! ### Concrete Locally Compact Vilenkin Group -/

/-- Reference subgroup of `ZMod p` at coordinate `k : ℤ`, equal to `⊥` for `k < 0` and `⊤` for
`0 ≤ k`. -/
def vilenkinSubgroup (p : ℕ) (k : ℤ) : AddSubgroup (ZMod p) :=
  if k < 0 then ⊥ else ⊤

/-- Definitional unfolding of `vilenkinSubgroup`. -/
theorem vilenkinSubgroup_def (p : ℕ) (k : ℤ) :
    vilenkinSubgroup p k = if k < 0 then ⊥ else ⊤ :=
  rfl

/-- At negative coordinates `k < 0`, `vilenkinSubgroup p k` is the trivial subgroup `⊥`. -/
@[simp]
theorem vilenkinSubgroup_of_neg (p : ℕ) {k : ℤ} (hk : k < 0) :
    vilenkinSubgroup p k = ⊥ :=
  ite_eq_left hk

/-- At nonnegative coordinates `0 ≤ k`, `vilenkinSubgroup p k` is the full subgroup `⊤`. -/
@[simp]
theorem vilenkinSubgroup_of_nonneg (p : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    vilenkinSubgroup p k = ⊤ :=
  ite_eq_right (not_lt.mpr hk)

/-- Membership in `vilenkinSubgroup p k` requires vanishing at negative coordinates `k < 0`. -/
@[simp, grind =]
theorem mem_vilenkinSubgroup_iff (p : ℕ) (k : ℤ) (a : ZMod p) :
    a ∈ vilenkinSubgroup p k ↔ (k < 0 → a = 0) := by
  by_cases hk : k < 0 <;> simp [vilenkinSubgroup, hk]

/-- The locally compact $p$-adic Vilenkin group, realized as the restricted product of `ZMod p`
over `ℤ` relative to `vilenkinSubgroup p k`. -/
abbrev VilenkinGroup (p : ℕ) :=
  Πʳ k : ℤ, [ZMod p, vilenkinSubgroup p k]

/-- Every reference subgroup `vilenkinSubgroup p k` is open in the discrete group `ZMod p`. -/
instance instFactIsOpenVilenkinSubgroup (p : ℕ) :
    Fact (∀ k : ℤ, IsOpen (vilenkinSubgroup p k : Set (ZMod p))) :=
  ⟨fun _ ↦ isOpen_discrete _⟩

/-- For cofinally many `k : ℤ`, `vilenkinSubgroup p (k + m)` maps into `vilenkinSubgroup p k`. -/
lemma mapsTo_vilenkinSubgroup_shift (p : ℕ) (m : ℤ) :
    ∀ᶠ k in Filter.cofinite,
      Set.MapsTo id (vilenkinSubgroup p (k + m) : Set (ZMod p))
        (vilenkinSubgroup p k : Set (ZMod p)) := by
  rw [Filter.eventually_cofinite]
  refine (Set.finite_Icc (min 0 (-m)) (max 0 (-m))).subset fun k hk ↦ ?_
  rw [Set.mem_ofPred_eq, Set.MapsTo] at hk
  push Not at hk
  obtain ⟨a, ha_mem, ha_not⟩ := hk
  rw [SetLike.mem_coe, mem_vilenkinSubgroup_iff] at ha_mem ha_not
  push Not at ha_not
  rcases ha_not with ⟨hk0, ha_ne⟩
  have hkm : 0 ≤ k + m := by
    by_contra hlt
    push Not at hlt
    exact ha_ne (ha_mem hlt)
  rw [Set.mem_Icc]
  exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans hk0.le (le_max_left _ _)⟩

/-- Coordinate shift `k ↦ k + m` as a homeomorphism of `VilenkinGroup p`. -/
noncomputable def shiftHomeomorph (p : ℕ) (m : ℤ) :
    VilenkinGroup p ≃ₜ VilenkinGroup p where
  toFun :=
    RestrictedProduct.mapAlong _ _ (fun k : ℤ ↦ k + m)
      (add_left_injective m).tendsto_cofinite (fun _ ↦ id) (mapsTo_vilenkinSubgroup_shift p m)
  invFun :=
    RestrictedProduct.mapAlong _ _ (fun k : ℤ ↦ k + (-m))
      (add_left_injective (-m)).tendsto_cofinite (fun _ ↦ id)
      (mapsTo_vilenkinSubgroup_shift p (-m))
  left_inv x := by
    ext k
    simp
  right_inv x := by
    ext k
    simp
  continuous_toFun :=
    RestrictedProduct.mapAlong_continuous _ _ _ _ _ _ fun _ ↦ continuous_id
  continuous_invFun :=
    RestrictedProduct.mapAlong_continuous _ _ _ _ _ _ fun _ ↦ continuous_id

/-- Evaluation of `shiftHomeomorph` at coordinate `k`. -/
@[simp]
theorem shiftHomeomorph_apply (p : ℕ) (m : ℤ) (x : VilenkinGroup p) (k : ℤ) :
    shiftHomeomorph p m x k = x (k + m) :=
  rfl

private abbrev vilenkinStructureMap (p : ℕ) :
    (Π k : ℤ, vilenkinSubgroup p k) → VilenkinGroup p :=
  RestrictedProduct.structureMap (fun _ : ℤ ↦ ZMod p)
    (fun k ↦ (vilenkinSubgroup p k : Set (ZMod p))) Filter.cofinite

private lemma range_vilenkinStructureMap (p : ℕ) :
    Set.range (vilenkinStructureMap p) = {x : VilenkinGroup p | ∀ k < 0, x k = 0} := by
  rw [RestrictedProduct.range_structureMap]
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_vilenkinSubgroup_iff]
  exact ⟨fun h k hk ↦ h k hk, fun h k hk ↦ h k hk⟩

private lemma isOpen_zeroCylinder (p : ℕ) :
    IsOpen {x : VilenkinGroup p | ∀ k < 0, x k = 0} := by
  rw [← range_vilenkinStructureMap]
  exact (RestrictedProduct.isOpenEmbedding_structureMap fun _ ↦ isOpen_discrete _).isOpen_range

/-- `VilenkinGroup p` has a second-countable topology. -/
instance instSecondCountableTopologyVilenkinGroup (p : ℕ) :
    SecondCountableTopology (VilenkinGroup p) := by
  have : Countable (ZMod p) := by
    cases p with
    | zero => exact (inferInstance : Countable ℤ)
    | succ n => infer_instance
  have : ∀ k : ℤ, SecondCountableTopology (vilenkinSubgroup p k) := fun k ↦
    ⟨⟨Set.range Set.singleton, Set.countable_range _, by
      convert (isTopologicalBasis_singletons (vilenkinSubgroup p k)).eq_generateFrom using 2
      ext s
      simp only [Set.mem_range, Set.mem_ofPred_eq, eq_comm]
      rfl⟩⟩
  let U : ℤ → Set (VilenkinGroup p) := fun n ↦ (shiftHomeomorph p (-n)) '' {x | ∀ k < 0, x k = 0}
  have hU_open : ∀ n : ℤ, IsOpen (U n) := fun n ↦
    (shiftHomeomorph p (-n)).isOpenMap _ (isOpen_zeroCylinder p)
  have h0_sc : SecondCountableTopology {x : VilenkinGroup p | ∀ k < 0, x k = 0} := by
    let e0 : (Π k : ℤ, vilenkinSubgroup p k) ≃ₜ Set.range (vilenkinStructureMap p) :=
      (RestrictedProduct.isEmbedding_structureMap).toHomeomorph
    have hsc_range : SecondCountableTopology (Set.range (vilenkinStructureMap p)) :=
      e0.symm.isInducing.secondCountableTopology
    exact (Homeomorph.setCongr
      (range_vilenkinStructureMap p)).symm.isInducing.secondCountableTopology
  have hU_sc : ∀ n : ℤ, SecondCountableTopology (U n) := fun n ↦ by
    let en : {x : VilenkinGroup p | ∀ k < 0, x k = 0} ≃ₜ U n :=
      (Equiv.Set.image (shiftHomeomorph p (-n)) _
        (shiftHomeomorph p (-n)).injective).toHomeomorphOfIsInducing
        (IsInducing.subtypeVal.of_comp_iff.mp
          ((shiftHomeomorph p (-n)).isInducing.comp IsInducing.subtypeVal))
    exact en.symm.isInducing.secondCountableTopology
  have hU_cover : ⋃ n : ℤ, U n = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, ∀ k ∉ S, x k ∈ vilenkinSubgroup p k := by
      have hfin : {k : ℤ | ¬ x k ∈ vilenkinSubgroup p k}.Finite := Filter.eventually_cofinite.mp x.2
      exact ⟨hfin.toFinset, fun k hk ↦ by simpa using hk⟩
    let n : ℤ := S.fold min 0 id
    refine Set.mem_iUnion.mpr ⟨n, shiftHomeomorph p n x, fun k hk ↦ ?_, ?_⟩
    · have hn0 : n ≤ 0 := (Finset.fold_min_le 0).mpr (Or.inl le_rfl)
      have hkn : k + n < 0 := by linarith
      have hk_not_mem : k + n ∉ S := fun hkS ↦ by
        have hn_le : n ≤ k + n :=
          (Finset.fold_min_le (k + n)).mpr (Or.inr ⟨k + n, hkS, le_rfl⟩)
        linarith
      exact (mem_vilenkinSubgroup_iff p (k + n) (x (k + n))).mp (hS (k + n) hk_not_mem) hkn
    · ext k
      simp
  exact TopologicalSpace.secondCountableTopology_of_countable_cover hU_open hU_cover

/-- The canonical Borel measurable space on `VilenkinGroup p`. -/
instance instMeasurableSpaceVilenkinGroup (p : ℕ) : MeasurableSpace (VilenkinGroup p) :=
  borel (VilenkinGroup p)

/-- `VilenkinGroup p` is a Borel space. -/
instance instBorelSpaceVilenkinGroup (p : ℕ) : BorelSpace (VilenkinGroup p) :=
  ⟨rfl⟩

/-! ### Basic Chain of Open Subgroups -/

/-- The $n$-th filtration subgroup $G_n = \{x \in G : \forall k < n,\, x_k = 0\}$
($n \in \mathbb{Z}$) of `VilenkinGroup p`. -/
def filtrationSubgroup (p : ℕ) (n : ℤ) : AddSubgroup (VilenkinGroup p) where
  carrier := {x | ∀ k < n, x k = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  neg_mem' hx k hk := by simp [hx k hk]

/-- Definitional carrier of `filtrationSubgroup p n`. -/
theorem filtrationSubgroup_def (p : ℕ) (n : ℤ) :
    (filtrationSubgroup p n : Set (VilenkinGroup p)) = {x | ∀ k < n, x k = 0} :=
  rfl

/-- Membership characterization for `filtrationSubgroup p n`. -/
@[simp, grind =]
theorem mem_filtrationSubgroup_iff (p : ℕ) (n : ℤ) (x : VilenkinGroup p) :
    x ∈ filtrationSubgroup p n ↔ ∀ k < n, x k = 0 :=
  Iff.rfl

/-- The filtration subgroups form a descending chain: `m ≤ n → G_n ≤ G_m`. -/
theorem filtrationSubgroup_anti (p : ℕ) {m n : ℤ} (hmn : m ≤ n) :
    filtrationSubgroup p n ≤ filtrationSubgroup p m :=
  fun _ hx k hk ↦ hx k (lt_of_lt_of_le hk hmn)

private lemma image_shiftHomeomorph_zeroCylinder (p : ℕ) (n : ℤ) :
    (shiftHomeomorph p (-n)) '' {x : VilenkinGroup p | ∀ k < 0, x k = 0} =
      (filtrationSubgroup p n : Set (VilenkinGroup p)) := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, SetLike.mem_coe, mem_filtrationSubgroup_iff]
  refine ⟨?_, fun hy ↦ ⟨shiftHomeomorph p n y, fun k hk ↦ hy (k + n) (by linarith), ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩ k hk
    simpa [sub_eq_add_neg] using hx (k - n) (by linarith)
  · ext k
    simp

/-- Every filtration subgroup `filtrationSubgroup p n` is open in `VilenkinGroup p`. -/
theorem isOpen_filtrationSubgroup (p : ℕ) (n : ℤ) :
    IsOpen (filtrationSubgroup p n : Set (VilenkinGroup p)) := by
  rw [← image_shiftHomeomorph_zeroCylinder]
  exact (shiftHomeomorph p (-n)).isOpenMap _ (isOpen_zeroCylinder p)

/-- Every filtration subgroup `filtrationSubgroup p n` is closed in `VilenkinGroup p`. -/
theorem isClosed_filtrationSubgroup (p : ℕ) (n : ℤ) :
    IsClosed (filtrationSubgroup p n : Set (VilenkinGroup p)) :=
  (filtrationSubgroup p n).isClosed_of_isOpen (isOpen_filtrationSubgroup p n)

/-- Every filtration subgroup `filtrationSubgroup p n` is clopen in `VilenkinGroup p`. -/
theorem isClopen_filtrationSubgroup (p : ℕ) (n : ℤ) :
    IsClopen (filtrationSubgroup p n : Set (VilenkinGroup p)) :=
  ⟨isClosed_filtrationSubgroup p n, isOpen_filtrationSubgroup p n⟩

/-- When `p ≠ 0`, every filtration subgroup `filtrationSubgroup p n` is compact. -/
theorem isCompact_filtrationSubgroup (p : ℕ) [NeZero p] (n : ℤ) :
    IsCompact (filtrationSubgroup p n : Set (VilenkinGroup p)) := by
  rw [← image_shiftHomeomorph_zeroCylinder, ← range_vilenkinStructureMap]
  exact (isCompact_range RestrictedProduct.isEmbedding_structureMap.continuous).image
    (shiftHomeomorph p (-n)).continuous

/-- Every filtration subgroup `filtrationSubgroup p n` is Borel measurable. -/
@[measurability]
theorem measurableSet_filtrationSubgroup (p : ℕ) (n : ℤ) :
    MeasurableSet (filtrationSubgroup p n : Set (VilenkinGroup p)) :=
  (isOpen_filtrationSubgroup p n).measurableSet

/-- The filtration subgroups `(filtrationSubgroup p n)_{n ∈ ℤ}` form a neighborhood basis at `0`. -/
theorem nhds_zero_hasBasis_filtrationSubgroup (p : ℕ) :
    (𝓝 (0 : VilenkinGroup p)).HasBasis (fun _ : ℤ ↦ True)
      (fun n ↦ (filtrationSubgroup p n : Set (VilenkinGroup p))) := by
  refine Filter.hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, ?_⟩
  · have h0 : vilenkinStructureMap p 0 = 0 := by
      ext k
      rfl
    have hU' : vilenkinStructureMap p ⁻¹' U ∈ 𝓝 (0 : Π k : ℤ, vilenkinSubgroup p k) := by
      have hnhds := RestrictedProduct.nhds_zero_eq_map_structureMap
        (R := fun _ : ℤ ↦ ZMod p) (B := vilenkinSubgroup p) (fun _ ↦ isOpen_discrete _)
      simp only [h0] at hnhds
      rw [hnhds] at hU
      exact hU
    rw [nhds_pi, Filter.mem_pi] at hU'
    obtain ⟨I, hI_fin, t, ht_nhds, ht_sub⟩ := hU'
    have h0_mem : ∀ k : ℤ, (0 : vilenkinSubgroup p k) ∈ t k := fun k ↦
      mem_of_mem_nhds (ht_nhds k)
    let F : Finset ℤ := hI_fin.toFinset
    let n : ℤ := 1 + F.sum fun k ↦ max k 0
    refine ⟨n, trivial, fun x hx ↦ ?_⟩
    have hn_nonneg : 0 ≤ n := by
      have hsum : 0 ≤ F.sum fun k ↦ max k 0 := Finset.sum_nonneg fun k _ ↦ le_max_right k 0
      linarith
    have hx0 : ∀ k : ℤ, x k ∈ vilenkinSubgroup p k := fun k ↦ by
      rw [mem_vilenkinSubgroup_iff]
      intro hk
      exact hx k (lt_of_lt_of_le hk hn_nonneg)
    let y : Π k : ℤ, vilenkinSubgroup p k := fun k ↦ ⟨x k, hx0 k⟩
    have hy_eq : vilenkinStructureMap p y = x := by
      ext k
      rfl
    rw [← hy_eq]
    refine ht_sub fun k hkI ↦ ?_
    have hkF : k ∈ F := hI_fin.mem_toFinset.mpr hkI
    have hk_le : max k 0 ≤ F.sum fun j ↦ max j 0 :=
      Finset.single_le_sum (fun j _ ↦ le_max_right j 0) hkF
    have hkn : k < n := by
      have := le_max_left k 0
      linarith
    have hyk0 : y k = 0 := Subtype.ext (hx k hkn)
    rw [hyk0]
    exact h0_mem k
  · rintro ⟨n, -, hnU⟩
    exact Filter.mem_of_superset ((isOpen_filtrationSubgroup p n).mem_nhds (zero_mem _)) hnU

/-- Every element `x : VilenkinGroup p` vanishes below some integer index `m`. -/
theorem exists_lower_bound {p : ℕ} (x : VilenkinGroup p) :
    ∃ m : ℤ, ∀ k < m, x k = 0 := by
  have hfin : {k : ℤ | ¬ x k ∈ vilenkinSubgroup p k}.Finite := Filter.eventually_cofinite.mp x.2
  let S : Finset ℤ := hfin.toFinset
  refine ⟨S.fold min 0 id, fun k hk ↦ ?_⟩
  have hk_not_mem : k ∉ S := fun hkS ↦ by
    have hle : S.fold min 0 id ≤ k := (Finset.fold_min_le k).mpr (Or.inr ⟨k, hkS, le_rfl⟩)
    linarith
  have hn0 : S.fold min 0 id ≤ 0 := (Finset.fold_min_le 0).mpr (Or.inl le_rfl)
  have hk0 : k < 0 := lt_of_lt_of_le hk hn0
  have hx_mem : x k ∈ vilenkinSubgroup p k := by
    simpa [S] using hk_not_mem
  exact (mem_vilenkinSubgroup_iff p k (x k)).mp hx_mem hk0

/-- The filtration subgroups cover the entire Vilenkin group: `⋃ n, G_n = univ`. -/
theorem iUnion_filtrationSubgroup (p : ℕ) :
    ⋃ n : ℤ, (filtrationSubgroup p n : Set (VilenkinGroup p)) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨m, hm⟩ := exists_lower_bound x
  exact Set.mem_iUnion.mpr ⟨m, hm⟩

/-- The filtration subgroups have trivial intersection: `⋂ n, G_n = {0}`. -/
theorem iInter_filtrationSubgroup (p : ℕ) :
    ⋂ n : ℤ, (filtrationSubgroup p n : Set (VilenkinGroup p)) = {0} := by
  ext x
  simp only [Set.mem_iInter, SetLike.mem_coe, mem_filtrationSubgroup_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx n k _ ↦ by simp [hx]⟩
  ext k
  exact hx (k + 1) k (lt_add_one k)

/-- Quotient isomorphism `G_n / G_{n+1} ≃+ ZMod p` induced by evaluation at coordinate `n`. -/
noncomputable def filtrationSubgroupQuotEquiv (p : ℕ) (n : ℤ) :
    (filtrationSubgroup p n ⧸
      (filtrationSubgroup p (n + 1)).comap (filtrationSubgroup p n).subtype) ≃+ ZMod p := by
  let φ : filtrationSubgroup p n →+ ZMod p :=
    (RestrictedProduct.evalAddMonoidHom (fun _ : ℤ ↦ ZMod p) n).comp
      (filtrationSubgroup p n).subtype
  have hsurj : Function.Surjective φ := fun a ↦ by
    let x : VilenkinGroup p := RestrictedProduct.single (vilenkinSubgroup p) n a
    have hx : x ∈ filtrationSubgroup p n := fun k hk ↦
      RestrictedProduct.single_eq_of_ne (vilenkinSubgroup p) a (ne_of_lt hk)
    refine ⟨⟨x, hx⟩, ?_⟩
    dsimp only [φ]
    exact RestrictedProduct.single_eq_same (vilenkinSubgroup p) n a
  have hker : φ.ker = (filtrationSubgroup p (n + 1)).comap (filtrationSubgroup p n).subtype := by
    ext ⟨x, hx⟩
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, AddSubgroup.coe_subtype,
      mem_filtrationSubgroup_iff]
    refine ⟨fun hxn k hk ↦ ?_, fun h ↦ h n (lt_add_one n)⟩
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hk) with hlt | rfl
    · exact hx k hlt
    · exact hxn
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Evaluation of `filtrationSubgroupQuotEquiv` on a coset representative. -/
theorem filtrationSubgroupQuotEquiv_mk (p : ℕ) (n : ℤ)
    (x : filtrationSubgroup p n) :
    filtrationSubgroupQuotEquiv p n (QuotientAddGroup.mk x) = x.1 n :=
  rfl

/-- Each quotient `G_n / G_{n+1}` has cardinality `p`. -/
theorem natCard_filtrationSubgroup_quot (p : ℕ) (n : ℤ) :
    Nat.card (filtrationSubgroup p n ⧸
      (filtrationSubgroup p (n + 1)).comap (filtrationSubgroup p n).subtype) = p := by
  rw [Nat.card_congr (filtrationSubgroupQuotEquiv p n).toEquiv, Nat.card_zmod]

/-! ### Basic System and Series Representation -/

/-- The $n$-th basic element $g_n \in G_n \setminus G_{n+1}$, having `1` at coordinate `n` and `0`
elsewhere. -/
def basicElem (p : ℕ) (n : ℤ) : VilenkinGroup p :=
  RestrictedProduct.single (vilenkinSubgroup p) n 1

/-- Definitional unfolding of `basicElem`. -/
theorem basicElem_def (p : ℕ) (n : ℤ) :
    basicElem p n = RestrictedProduct.single (vilenkinSubgroup p) n 1 :=
  rfl

/-- At coordinate `n`, `basicElem p n` equals `1`. -/
@[simp, grind =]
theorem basicElem_apply_self (p : ℕ) (n : ℤ) :
    basicElem p n n = 1 :=
  RestrictedProduct.single_eq_same (vilenkinSubgroup p) n 1

/-- At coordinates `k ≠ n`, `basicElem p n` equals `0`. -/
@[simp, grind =]
theorem basicElem_apply_of_ne (p : ℕ) {n k : ℤ} (hkn : k ≠ n) :
    basicElem p n k = 0 :=
  RestrictedProduct.single_eq_of_ne (vilenkinSubgroup p) 1 hkn

/-- Evaluation of `a • basicElem p n` at coordinate `n`. -/
@[simp]
theorem nsmul_basicElem_apply_self (p : ℕ) (a : ℕ) (n : ℤ) :
    (a • basicElem p n) n = (a : ZMod p) := by
  rw [RestrictedProduct.nsmul_apply, basicElem_apply_self, nsmul_eq_mul, mul_one]

/-- Evaluation of `a • basicElem p n` at coordinate `k ≠ n`. -/
@[simp]
theorem nsmul_basicElem_apply_of_ne (p : ℕ) (a : ℕ) {n k : ℤ} (hkn : k ≠ n) :
    (a • basicElem p n) k = 0 := by
  rw [RestrictedProduct.nsmul_apply, basicElem_apply_of_ne p hkn, smul_zero]

/-- Each basic element `basicElem p n` lies in `filtrationSubgroup p n`. -/
theorem basicElem_mem_filtrationSubgroup (p : ℕ) (n : ℤ) :
    basicElem p n ∈ filtrationSubgroup p n :=
  fun _ hk ↦ basicElem_apply_of_ne p (ne_of_lt hk)

/-- For `1 < p`, `basicElem p n` does not lie in `filtrationSubgroup p (n + 1)`. -/
theorem basicElem_notMem_filtrationSubgroup_succ (p : ℕ) (hp : 1 < p) (n : ℤ) :
    basicElem p n ∉ filtrationSubgroup p (n + 1) := by
  have : Fact (1 < p) := ⟨hp⟩
  intro h
  have h1 := h n (lt_add_one n)
  rw [basicElem_apply_self] at h1
  exact one_ne_zero h1

/-- Every basic element satisfies `p • basicElem p n = 0`. -/
theorem nsmul_basicElem_eq_zero (p : ℕ) (n : ℤ) :
    p • basicElem p n = 0 := by
  ext k
  rw [RestrictedProduct.nsmul_apply, RestrictedProduct.zero_apply, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul]

/-- Unconditional series expansion $x = \sum_{n \in \mathbb{Z}} x_n g_n$ in `VilenkinGroup p`. -/
theorem hasSum_basicElem (p : ℕ) [NeZero p] (x : VilenkinGroup p) :
    HasSum (fun n : ℤ ↦ (x n).val • basicElem p n) x := by
  rw [HasSum, ← tendsto_sub_nhds_zero_iff,
    (nhds_zero_hasBasis_filtrationSubgroup p).tendsto_right_iff]
  rintro N -
  obtain ⟨m, hm⟩ := exists_lower_bound x
  rw [SummationFilter.unconditional_filter, Filter.eventually_atTop]
  refine ⟨Finset.Ico m N, fun s hs k hk ↦ ?_⟩
  rw [RestrictedProduct.sub_apply, sub_eq_zero]
  have heval_sum :
      (∑ n ∈ s, (x n).val • basicElem p n) k =
        ∑ n ∈ s, ((x n).val • basicElem p n) k :=
    map_sum (RestrictedProduct.evalAddMonoidHom (fun _ : ℤ ↦ ZMod p) k) _ s
  rw [heval_sum]
  by_cases hkm : k < m
  · rw [hm k hkm]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rcases eq_or_ne k n with rfl | hkn
    · simp [hm k hkm]
    · simp [hkn]
  · have hk_mem : k ∈ s := hs (Finset.mem_Ico.mpr ⟨not_lt.mp hkm, hk⟩)
    rw [Finset.sum_eq_single k]
    · simp
    · intro n _ hnk
      exact nsmul_basicElem_apply_of_ne p (x n).val hnk.symm
    · intro hk_not
      exact absurd hk_mem hk_not

/-- Uniqueness of the $n$-th coefficient in a base-$p$ series expansion over `basicElem`. -/
theorem eq_of_hasSum_basicElem {p : ℕ} {a : ℤ → ℕ} {x : VilenkinGroup p}
    (ha : ∀ n : ℤ, a n < p) (hx : HasSum (fun n : ℤ ↦ a n • basicElem p n) x) (n : ℤ) :
    a n = (x n).val := by
  have heval : HasSum (fun k : ℤ ↦ (a k • basicElem p k) n) (x n) :=
    hx.map (RestrictedProduct.evalAddMonoidHom (fun _ : ℤ ↦ ZMod p) n)
      (RestrictedProduct.continuous_eval n)
  have hsingle : HasSum (fun k : ℤ ↦ (a k • basicElem p k) n) (a n : ZMod p) := by
    have h0 : ∀ k : ℤ, k ≠ n → (a k • basicElem p k) n = 0 := fun k hkn ↦
      nsmul_basicElem_apply_of_ne p (a k) hkn.symm
    simpa using hasSum_single n h0
  have hcast : (a n : ZMod p) = x n := hsingle.unique heval
  rw [← hcast, ZMod.val_natCast_of_lt (ha n)]

/-- Uniqueness of the entire coefficient sequence in a base-$p$ series expansion over
`basicElem`. -/
theorem hasSum_basicElem_unique {p : ℕ} {a b : ℤ → ℕ} {x : VilenkinGroup p}
    (ha : ∀ n : ℤ, a n < p) (hb : ∀ n : ℤ, b n < p)
    (hxa : HasSum (fun n : ℤ ↦ a n • basicElem p n) x)
    (hxb : HasSum (fun n : ℤ ↦ b n • basicElem p n) x) :
    a = b :=
  funext fun n ↦ (eq_of_hasSum_basicElem ha hxa n).trans (eq_of_hasSum_basicElem hb hxb n).symm

end Papers.arxiv_2608_16516
