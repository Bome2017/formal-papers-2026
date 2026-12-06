module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chuck Akemann,
"Thick Difference Sets of Haar Null Compact Sets in Locally Compact Groups",
arXiv:2603.27479 (v1), https://arxiv.org/abs/2603.27479.
Original paper copyright (c) 2026 Chuck Akemann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Solvable
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.MeasureTheory.Group.TypeTags

import PaperLib.GroupTheory.DifferenceBasis.Basic
import PaperLib.GroupTheory.DifferenceBasis.KozmaLev
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Finite Difference Bases and the Profinite Case of Thick Haar-Null Compact Sets

This module formalizes Section 4 ("Profinite case") of Chuck Akemann, *Thick Difference Sets of
Haar Null Compact Sets in Locally Compact Groups* (`arXiv:2603.27479v1`):

1. **Finite difference bases**: for the absolute constant $A = 4 / \sqrt{3}$ and every finite group
   $F$, there exists a subset $T \subseteq F$ satisfying $TT^{-1} = F$ and
   $|T| \le A \sqrt{|F|}$ (deduced from Kozma and Lev, *Arch. Math.* **58** (1992), Theorem 1, via
   `PaperLib.GroupTheory.DifferenceBasis`).
2. **Infinite compact totally disconnected (profinite) groups**: for every infinite compact totally
   disconnected topological group $G$ equipped with a Borel Haar measure $m$ and every identity
   neighborhood $O \in \mathcal{N}(1)$, there exists a compact subset $K \subseteq O$ with
   $m(K) = 0$ such that $KK^{-1} \in \mathcal{N}(1)$.

To construct $K$, we build a descending sequence of open normal subgroups
$N_0 \ge N_1 \ge N_2 \ge \cdots$ with $N_0 \subseteq O$ and $[N_k : N_{k+1}] \ge 22$ for every
$k$, recursively lift difference bases $T_k \subseteq N_k / N_{k+1}$ of cardinality
$|T_k| \le (4 / \sqrt{3}) \sqrt{[N_k : N_{k+1}]} \le [N_k : N_{k+1}] / 2$ to finite subsets
$R_k \subseteq G$, and take $K := \bigcap_{k \ge 0} R_k N_k$. Normality of $N_{k+1}$ preserves
$(R_k N_k)(R_k N_k)^{-1} = N_0$ at every stage, Cantor's intersection theorem on the compact
fibers $K_k \cap g K_k$ yields $N_0 \subseteq KK^{-1}$, and left invariance of $m$ gives
$2^k m(K) \le m(N_0) < \infty$ for all $k$, forcing $m(K) = 0$.

Factoring the projective coset-lifting argument over an arbitrary step-basis witness also yields
unconditional specializations under standard Lean axioms alone (`propext`, `Classical.choice`,
`Quot.sound`) whenever $G$ is solvable or commutative, illustrated on the Cantor group
$\mathbb{N} \to \mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$, alongside sharpness witnesses
showing `[Infinite G]` cannot be omitted.

## Main declarations

- `Group.exists_finset_mul_inv_eq_univ_card_le`, `Group.exists_mul_inv_eq_univ_natCard_le`,
  `Group.exists_const_forall_exists_mul_inv_eq_univ_natCard_le`: finite difference bases of size at
  most $(4 / \sqrt{3}) \sqrt{|F|}$ for every finite group $F$.
- `TopologicalGroup.exists_openNormalSubgroup_le_and_relIndex_ge`: index-skipping lemma producing
  an open normal subgroup $M \le N$ of arbitrarily large relative index $[N : M]$ in an infinite
  compact totally disconnected group.
- `TopologicalGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_profinite`: profinite
  case theorem producing a compact Haar-null subset $K \subseteq O$ with
  $KK^{-1} \in \mathcal{N}(1)$ in any infinite compact totally disconnected Borel group.
- `TopologicalGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_profinite_isSolvable`
  and
  `TopologicalGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_profinite_commGroup`:
  solvable and commutative profinite specializations proved under standard Lean axioms.
- `MeasureTheory.exists_compact_haar_eq_zero_mul_inv_mem_nhds_one_cantorGroup`: concrete non-vacuity
  witness on $\mathbb{N} \to \mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$ in Lean with
  standard axioms.
- `MeasureTheory.not_exists_compact_haar_eq_zero_mul_inv_mem_nhds_one_of_finite`,
  `MeasureTheory.not_exists_compact_haar_eq_zero_mul_inv_mem_nhds_one_zmod_two`: sharpness
  witnesses showing `[Infinite G]` is essential.

## Source correspondence

- `G_G_final.tex`, Section 4, Lemma `[Finite difference bases]`
  (lines 120–130): `Group.exists_finset_mul_inv_eq_univ_card_le`,
  `Group.exists_mul_inv_eq_univ_natCard_le`,
  `Group.exists_const_forall_exists_mul_inv_eq_univ_natCard_le`.
- `G_G_final.tex`, Section 4, Lemma (profinite case) and proof
  (lines 132–228): `TopologicalGroup.exists_openNormalSubgroup_le_and_relIndex_ge`,
  `TopologicalGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_profinite`,
 `TopologicalGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_profinite_isSolvable`,
  `TopologicalGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_profinite_commGroup`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Group

section FiniteDifferenceBases

/-- Every finite group $F$ admits a finite subset $T \subseteq F$ whose difference set covers $F$
($TT^{-1} = F$) with $|T| \le (4 / \sqrt{3}) \sqrt{|F|}$. -/
theorem exists_finset_mul_inv_eq_univ_card_le (F : Type*) [Group F] [Finite F] :
    ∃ T : Finset F, (T : Set F) * (T : Set F)⁻¹ = Set.univ ∧
      (T.card : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card F) := by
  obtain ⟨T, hT, hle⟩ := exists_finset_isDifferenceBasis_card_le F
  exact ⟨T, isDifferenceBasis_iff.mp hT, hle⟩

/-- Every finite group $F$ admits a subset $T \subseteq F$ satisfying $TT^{-1} = F$ and
$\mathrm{card}(T) \le (4 / \sqrt{3}) \sqrt{|F|}$. -/
theorem exists_mul_inv_eq_univ_natCard_le (F : Type*) [Group F] [Finite F] :
    ∃ T : Set F, T * T⁻¹ = Set.univ ∧
      (Nat.card T : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card F) := by
  obtain ⟨T, hT, hle⟩ := exists_isDifferenceBasis_natCard_le F
  exact ⟨T, isDifferenceBasis_iff.mp hT, hle⟩

universe u in
/-- Explicit constant formulation of the Kozma–Lev finite difference basis bound: there exists an
absolute constant $A = 4 / \sqrt{3}$ such that every finite group $F$ contains a subset
$T \subseteq F$ with $TT^{-1} = F$ and $|T| \le A \sqrt{|F|}$. -/
theorem exists_const_forall_exists_mul_inv_eq_univ_natCard_le :
    ∃ A : ℝ, A = 4 / Real.sqrt 3 ∧
      ∀ (F : Type u) [Group F] [Finite F],
        ∃ T : Set F, T * T⁻¹ = Set.univ ∧
          (Nat.card T : ℝ) ≤ A * Real.sqrt (Nat.card F) :=
  ⟨4 / Real.sqrt 3, rfl, fun F _ _ ↦ exists_mul_inv_eq_univ_natCard_le F⟩

end FiniteDifferenceBases

end Group

namespace TopologicalGroup

section ProfiniteTower

private lemma t2Space_of_totallyDisconnectedSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G] : T2Space G := by
  rw [IsTopologicalGroup.t2Space_iff_one_closed,
    ← totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance (1 : G)]
  exact isClosed_connectedComponent

private lemma finiteIndex_openSubgroup_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    H.FiniteIndex := by
  have : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology hH
  have : Finite (G ⧸ H) := finite_of_compact_of_discrete
  exact Subgroup.finiteIndex_of_finite_quotient

private lemma finite_relQuotient_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {M N : Subgroup G} (hMN : M ≤ N)
    (hM : IsOpen (M : Set G)) :
    Finite (↥N ⧸ M.subgroupOf N) := by
  have hMfi : M.FiniteIndex := finiteIndex_openSubgroup_of_compactSpace M hM
  have hrel_ne : M.relIndex N ≠ 0 := fun h0 ↦ by
    have hmul := Subgroup.relIndex_mul_index hMN
    rw [h0, zero_mul] at hmul
    exact hMfi.index_ne_zero hmul.symm
  have : (M.subgroupOf N).FiniteIndex := ⟨hrel_ne⟩
  infer_instance

private lemma two_mul_le_of_le_four_div_sqrt_three_mul_sqrt {c q : ℕ} (hq : 22 ≤ q)
    (hc : (c : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (q : ℝ)) :
    2 * c ≤ q := by
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have h2c : 2 * (c : ℝ) ≤ 2 * ((4 / Real.sqrt 3) * Real.sqrt (q : ℝ)) :=
    mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2)
  have h2c_nonneg : (0 : ℝ) ≤ 2 * (c : ℝ) := by positivity
  have hsq_lhs : (2 * (c : ℝ)) ^ 2 ≤ (2 * ((4 / Real.sqrt 3) * Real.sqrt (q : ℝ))) ^ 2 :=
    pow_le_pow_left₀ h2c_nonneg h2c 2
  have hsq_rhs : (2 * ((4 / Real.sqrt 3) * Real.sqrt (q : ℝ))) ^ 2 = (64 / 3) * (q : ℝ) := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt hq_nonneg]
    ring
  have hq22 : (22 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsq_le : (2 * (c : ℝ)) ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
  have h_le : ((2 * c : ℕ) : ℝ) ≤ (q : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast h_le

private lemma relIndex_mul_haar_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [m.IsMulLeftInvariant] {M N : Subgroup G} (hMN : M ≤ N)
    (hM : IsOpen (M : Set G)) :
    (M.relIndex N : ℝ≥0∞) * m (M : Set G) ≤ m (N : Set G) := by
  classical
  have : Finite (↥N ⧸ M.subgroupOf N) := finite_relQuotient_of_compactSpace hMN hM
  cases nonempty_fintype (↥N ⧸ M.subgroupOf N)
  let Q := ↥N ⧸ M.subgroupOf N
  let coset : Q → Set G := fun q ↦ (((Quotient.out q : ↥N) : G) * ·) '' (M : Set G)
  have hdisj : Set.PairwiseDisjoint ( ↑(Finset.univ : Finset Q) : Set Q) coset := by
    intro q₁ _ q₂ _ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, heq⟩
    apply hne
    have hmem : (Quotient.out q₁ : ↥N)⁻¹ * Quotient.out q₂ ∈ M.subgroupOf N := by
      dsimp only at heq
      rw [Subgroup.mem_subgroupOf]
      have hmul : ((Quotient.out q₁ : ↥N) : G)⁻¹ * ((Quotient.out q₂ : ↥N) : G) =
          m₁ * m₂⁻¹ := by
        calc ((Quotient.out q₁ : ↥N) : G)⁻¹ * ((Quotient.out q₂ : ↥N) : G)
            = ((Quotient.out q₁ : ↥N) : G)⁻¹ *
                ((((Quotient.out q₂ : ↥N) : G) * m₂) * m₂⁻¹) := by group
          _ = ((Quotient.out q₁ : ↥N) : G)⁻¹ *
                ((((Quotient.out q₁ : ↥N) : G) * m₁) * m₂⁻¹) := by rw [heq]
          _ = m₁ * m₂⁻¹ := by group
      change ((Quotient.out q₁ : ↥N) : G)⁻¹ * ((Quotient.out q₂ : ↥N) : G) ∈ M
      rw [hmul]
      exact M.mul_mem hm₁ (M.inv_mem hm₂)
    have hq_eq : QuotientGroup.mk (s := M.subgroupOf N) (Quotient.out q₁) =
        QuotientGroup.mk (s := M.subgroupOf N) (Quotient.out q₂) :=
      QuotientGroup.eq.mpr hmem
    simpa only [Quotient.out_eq] using hq_eq
  have hmeas : ∀ q ∈ (Finset.univ : Finset Q), MeasurableSet (coset q) := fun q _ ↦
    ((isOpenMap_mul_left ((Quotient.out q : ↥N) : G)) _ hM).measurableSet
  have hsub : (⋃ q ∈ (Finset.univ : Finset Q), coset q) ⊆ (N : Set G) := by
    refine Set.iUnion₂_subset fun q _ ↦ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact N.mul_mem (Quotient.out q).2 (hMN hx)
  have hcoset_meas : ∀ q : Q, m (coset q) = m (M : Set G) := fun q ↦ by
    have hpre : coset q = (((Quotient.out q : ↥N) : G)⁻¹ * ·) ⁻¹' (M : Set G) := by
      ext y
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
        fun hy ↦ ⟨((Quotient.out q : ↥N) : G)⁻¹ * y, hy, mul_inv_cancel_left _ y⟩⟩
    rw [hpre, measure_preimage_mul]
  have hcard : (Finset.univ : Finset Q).card = M.relIndex N := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  calc (M.relIndex N : ℝ≥0∞) * m (M : Set G)
      = ∑ q ∈ (Finset.univ : Finset Q), m (coset q) := by
          simp [hcoset_meas, hcard]
    _ = m (⋃ q ∈ (Finset.univ : Finset Q), coset q) :=
          (measure_biUnion_finset hdisj hmeas).symm
    _ ≤ m (N : Set G) := measure_mono hsub

/-- **Index-skipping lemma for infinite compact totally disconnected groups.**
Given an open normal subgroup $N$ of an infinite compact totally disconnected topological group $G$
and any bound $B \in \mathbb{N}$, there exists an open normal subgroup $M \le N$ of $G$ whose
relative index $[N : M]$ is at least $B$. -/
theorem exists_openNormalSubgroup_le_and_relIndex_ge {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G]
    (N : OpenNormalSubgroup G) (B : ℕ) :
    ∃ M : OpenNormalSubgroup G,
      M.toSubgroup ≤ N.toSubgroup ∧ B ≤ M.toSubgroup.relIndex N.toSubgroup := by
  classical
  have : T2Space G := t2Space_of_totallyDisconnectedSpace
  have hNfi : N.toSubgroup.FiniteIndex :=
    finiteIndex_openSubgroup_of_compactSpace N.toSubgroup N.isOpen
  have : Infinite N.toSubgroup := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hpos : 0 < Nat.card N.toSubgroup * N.toSubgroup.index :=
      Nat.mul_pos Nat.card_pos (Nat.pos_of_ne_zero hNfi.index_ne_zero)
    rw [Subgroup.card_mul_index, Nat.card_eq_zero_of_infinite] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨s, hs_card⟩ := Infinite.exists_subset_card_eq N.toSubgroup B
  let D : Finset G :=
    ((s ×ˢ s).filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ (p.1 : G)⁻¹ * (p.2 : G))
  have h1D : (1 : G) ∉ (D : Set G) := by
    simp only [D, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    rintro ⟨⟨a, b⟩, ⟨_, hne⟩, hab⟩
    exact hne (Subtype.ext (inv_mul_eq_one.mp hab))
  have hVopen : IsOpen ((N : Set G) ∩ (D : Set G)ᶜ) :=
    N.isOpen.inter D.finite_toSet.isClosed.isOpen_compl
  obtain ⟨M, hMV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    hVopen ⟨N.one_mem, h1D⟩
  have hMN : M.toSubgroup ≤ N.toSubgroup := fun x hx ↦ (hMV hx).1
  refine ⟨M, hMN, ?_⟩
  let Q := ↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup
  have : Finite Q := finite_relQuotient_of_compactSpace hMN M.isOpen
  cases nonempty_fintype Q
  let π : ↥N.toSubgroup → Q := QuotientGroup.mk
  have hinj : Set.InjOn π (s : Set ↥N.toSubgroup) := by
    intro a ha b hb hab
    by_contra hne
    have hmemM : (a : G)⁻¹ * (b : G) ∈ M := by
      have hq : a⁻¹ * b ∈ M.toSubgroup.subgroupOf N.toSubgroup := QuotientGroup.eq.mp hab
      exact Subgroup.mem_subgroupOf.mp hq
    have hnotD : (a : G)⁻¹ * (b : G) ∉ (D : Set G) := (hMV hmemM).2
    apply hnotD
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hne⟩, rfl⟩)
  have hcard_img : (s.image π).card = B := by
    rw [Finset.card_image_of_injOn hinj, hs_card]
  have hle_univ : (s.image π).card ≤ (Finset.univ : Finset Q).card :=
    Finset.card_le_univ (s.image π)
  rw [hcard_img, Finset.card_univ, ← Nat.card_eq_fintype_card] at hle_univ
  exact hle_univ

private lemma exists_compact_subset_haar_eq_zero_of_step_basis {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [Infinite G] [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsHaarMeasure]
    {O : Set G} (hO : O ∈ 𝓝 (1 : G))
    (hbasis : ∀ (N M : OpenNormalSubgroup G), M.toSubgroup ≤ N.toSubgroup →
      let Q := ↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup
      ∃ T : Finset Q, Group.IsDifferenceBasis (T : Set Q) ∧
        (T.card : ℝ) ≤ (4 / Real.sqrt 3) * Real.sqrt (Nat.card Q)) :
    ∃ K ⊆ O, IsCompact K ∧ m K = 0 ∧ K * K⁻¹ ∈ 𝓝 (1 : G) := by
  classical
  have : T2Space G := t2Space_of_totallyDisconnectedSpace
  obtain ⟨U₀, hU₀O, hU₀open, h1U₀⟩ := mem_nhds_iff.mp hO
  obtain ⟨N₀, hN₀U₀⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU₀open h1U₀
  have hN₀O : (N₀ : Set G) ⊆ O := hN₀U₀.trans hU₀O
  let nextN : OpenNormalSubgroup G → OpenNormalSubgroup G := fun M ↦
    (exists_openNormalSubgroup_le_and_relIndex_ge M 22).choose
  let N : ℕ → OpenNormalSubgroup G := Nat.rec N₀ (fun _ M ↦ nextN M)
  have hN_step : ∀ k : ℕ, (N (k + 1)).toSubgroup ≤ (N k).toSubgroup ∧
      22 ≤ (N (k + 1)).toSubgroup.relIndex (N k).toSubgroup :=
    fun k ↦ (exists_openNormalSubgroup_le_and_relIndex_ge (N k) 22).choose_spec
  have hN_le : ∀ k : ℕ, (N (k + 1)).toSubgroup ≤ (N k).toSubgroup := fun k ↦ (hN_step k).1
  have hN_idx : ∀ k : ℕ, 22 ≤ (N (k + 1)).toSubgroup.relIndex (N k).toSubgroup :=
    fun k ↦ (hN_step k).2
  have hN_le_zero : ∀ k : ℕ, (N k).toSubgroup ≤ (N 0).toSubgroup := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hN_le k).trans ih
  let T (k : ℕ) := (hbasis (N k) (N (k + 1)) (hN_le k)).choose
  have hT_spec (k : ℕ) := (hbasis (N k) (N (k + 1)) (hN_le k)).choose_spec
  let L (k : ℕ) : Finset G :=
    (T k).image (fun q ↦ ((Quotient.out q : ↥(N k).toSubgroup) : G))
  have hL_sub : ∀ k : ℕ, (L k : Set G) ⊆ ((N k).toSubgroup : Set G) := by
    intro k x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨q, _, rfl⟩
    exact (Quotient.out q).2
  have hL_two_card : ∀ k : ℕ,
      2 * (L k).card ≤ (N (k + 1)).toSubgroup.relIndex (N k).toSubgroup := by
    intro k
    have hcard_le : ((L k).card : ℝ) ≤ ((T k).card : ℝ) := by exact_mod_cast Finset.card_image_le
    exact two_mul_le_of_le_four_div_sqrt_three_mul_sqrt (hN_idx k) (hcard_le.trans (hT_spec k).2)
  have hL_cover : ∀ k : ℕ, ∀ x ∈ ((N k).toSubgroup : Set G),
      ∃ l₁ ∈ L k, ∃ l₂ ∈ L k, ∃ m' ∈ ((N (k + 1)).toSubgroup : Set G), x = l₁ * l₂⁻¹ * m' := by
    intro k x hx
    let q : ↥(N k).toSubgroup ⧸ (N (k + 1)).toSubgroup.subgroupOf (N k).toSubgroup :=
      QuotientGroup.mk ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Group.isDifferenceBasis_iff_forall.mp (hT_spec k).1 q
    let u : ↥(N k).toSubgroup := Quotient.out a
    let v : ↥(N k).toSubgroup := Quotient.out b
    have hmk_eq : QuotientGroup.mk (s := (N (k + 1)).toSubgroup.subgroupOf (N k).toSubgroup)
        (u * v⁻¹) = q := by
      change QuotientGroup.mk u * (QuotientGroup.mk v)⁻¹ = q
      have hu : (QuotientGroup.mk u :
          ↥(N k).toSubgroup ⧸ (N (k + 1)).toSubgroup.subgroupOf (N k).toSubgroup) = a :=
        Quotient.out_eq a
      have hv : (QuotientGroup.mk v :
          ↥(N k).toSubgroup ⧸ (N (k + 1)).toSubgroup.subgroupOf (N k).toSubgroup) = b :=
        Quotient.out_eq b
      rw [hu, hv, hab]
    have hmem_sub : (u * v⁻¹)⁻¹ * ⟨x, hx⟩ ∈
        (N (k + 1)).toSubgroup.subgroupOf (N k).toSubgroup :=
      QuotientGroup.eq.mp hmk_eq
    have hm' : ((u : G) * (v : G)⁻¹)⁻¹ * x ∈ ((N (k + 1)).toSubgroup : Set G) :=
      Subgroup.mem_subgroupOf.mp hmem_sub
    refine ⟨(u : G), Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      (v : G), Finset.mem_image.mpr ⟨b, hb, rfl⟩,
      ((u : G) * (v : G)⁻¹)⁻¹ * x, hm', ?_⟩
    group
  let R : ℕ → Finset G := Nat.rec ({1} : Finset G) (fun k Rk ↦ Rk * L k)
  let Kseq (k : ℕ) : Set G := SetLike.coe (R k) * SetLike.coe (N k).toSubgroup
  have hK0_eq : Kseq 0 = ((N 0).toSubgroup : Set G) := by
    ext x
    constructor
    · rintro ⟨r, hr, n, hn, rfl⟩
      have hr1 : r = 1 := Finset.mem_singleton.mp (Finset.mem_coe.mp hr)
      simpa [hr1] using hn
    · intro hx
      exact ⟨1, Finset.mem_coe.mpr (Finset.mem_singleton_self 1), x, hx, one_mul x⟩
  have hK_anti : ∀ k : ℕ, Kseq (k + 1) ⊆ Kseq k := by
    intro k z hz
    rcases hz with ⟨rl, hrl, n, hn, rfl⟩
    rw [show R (k + 1) = R k * L k from rfl, Finset.coe_mul] at hrl
    rcases hrl with ⟨r, hr, l, hl, rfl⟩
    exact ⟨r, hr, l * n, (N k).toSubgroup.mul_mem (hL_sub k hl) (hN_le k hn),
      (mul_assoc r l n).symm⟩
  have hK_comp : ∀ k : ℕ, IsCompact (Kseq k) := fun k ↦
    (R k).finite_toSet.isCompact.mul (N k).isClosed.isCompact
  have hK_diff : ∀ k : ℕ, Kseq k * (Kseq k)⁻¹ = ((N 0).toSubgroup : Set G) := by
    intro k
    induction k with
    | zero =>
      rw [hK0_eq]
      ext x
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact (N 0).toSubgroup.mul_mem ha ((N 0).toSubgroup.inv_mem_iff.mp (Set.mem_inv.mp hb))
      · intro hx
        refine ⟨x, hx, 1, ?_, mul_one x⟩
        change (1 : G)⁻¹ ∈ (N 0).toSubgroup
        rw [inv_one]
        exact (N 0).one_mem
    | succ k ih =>
      rw [← ih]
      refine Set.Subset.antisymm
        (Set.mul_subset_mul (hK_anti k) (Set.inv_subset_inv.mpr (hK_anti k))) ?_
      rintro z ⟨x, ⟨r₁, hr₁, n₁, hn₁, rfl⟩, y, hy, rfl⟩
      rcases Set.mem_inv.mp hy with ⟨r₂, hr₂, n₂, hn₂, hy_eq⟩
      have hn12 : n₁ * n₂⁻¹ ∈ ((N k).toSubgroup : Set G) :=
        (N k).toSubgroup.mul_mem hn₁ ((N k).toSubgroup.inv_mem hn₂)
      obtain ⟨l₁, hl₁, l₂, hl₂, m', hm', hn_eq⟩ := hL_cover k (n₁ * n₂⁻¹) hn12
      have hconj : l₂⁻¹ * m' * (l₂⁻¹)⁻¹ ∈ ((N (k + 1)).toSubgroup : Set G) :=
        (N (k + 1)).isNormal'.conj_mem m' hm' l₂⁻¹
      have hx' : (r₁ * l₁) * (l₂⁻¹ * m' * (l₂⁻¹)⁻¹) ∈ Kseq (k + 1) :=
        ⟨r₁ * l₁, Finset.mem_coe.mpr (Finset.mul_mem_mul (Finset.mem_coe.mp hr₁) hl₁),
          l₂⁻¹ * m' * (l₂⁻¹)⁻¹, hconj, rfl⟩
      have hy' : (r₂ * l₂) * 1 ∈ Kseq (k + 1) :=
        ⟨r₂ * l₂, Finset.mem_coe.mpr (Finset.mul_mem_mul (Finset.mem_coe.mp hr₂) hl₂),
          1, (N (k + 1)).one_mem, rfl⟩
      refine ⟨(r₁ * l₁) * (l₂⁻¹ * m' * (l₂⁻¹)⁻¹), hx',
        ((r₂ * l₂) * 1)⁻¹, Set.inv_mem_inv.mpr hy', ?_⟩
      have hy_inv : y = n₂⁻¹ * r₂⁻¹ := by
        dsimp only at hy_eq
        calc y = (y⁻¹)⁻¹ := (inv_inv y).symm
          _ = (r₂ * n₂)⁻¹ := by rw [← hy_eq]
          _ = n₂⁻¹ * r₂⁻¹ := mul_inv_rev r₂ n₂
      calc (r₁ * l₁) * (l₂⁻¹ * m' * (l₂⁻¹)⁻¹) * ((r₂ * l₂) * 1)⁻¹
          = r₁ * (l₁ * l₂⁻¹ * m') * r₂⁻¹ := by group
        _ = r₁ * (n₁ * n₂⁻¹) * r₂⁻¹ := by rw [← hn_eq]
        _ = r₁ * n₁ * (n₂⁻¹ * r₂⁻¹) := by group
        _ = r₁ * n₁ * y := by rw [← hy_inv]
  have hR_bound : ∀ k : ℕ,
      2 ^ k * (R k).card ≤ (N k).toSubgroup.relIndex (N 0).toSubgroup := by
    intro k
    induction k with
    | zero => simp [R]
    | succ k ih =>
      have hcard_mul : (R (k + 1)).card ≤ (R k).card * (L k).card := Finset.card_mul_le
      have hrel : (N (k + 1)).toSubgroup.relIndex (N k).toSubgroup *
          (N k).toSubgroup.relIndex (N 0).toSubgroup =
          (N (k + 1)).toSubgroup.relIndex (N 0).toSubgroup :=
        Subgroup.relIndex_mul_relIndex _ _ _ (hN_le k) (hN_le_zero k)
      calc 2 ^ (k + 1) * (R (k + 1)).card
          ≤ 2 ^ (k + 1) * ((R k).card * (L k).card) := Nat.mul_le_mul_left _ hcard_mul
        _ = (2 ^ k * (R k).card) * (2 * (L k).card) := by ring
        _ ≤ (N k).toSubgroup.relIndex (N 0).toSubgroup *
              (N (k + 1)).toSubgroup.relIndex (N k).toSubgroup :=
            Nat.mul_le_mul ih (hL_two_card k)
        _ = (N (k + 1)).toSubgroup.relIndex (N 0).toSubgroup := by rw [mul_comm, hrel]
  have hKseq_meas_le : ∀ k : ℕ,
      m (Kseq k) ≤ ((R k).card : ℝ≥0∞) * m ((N k).toSubgroup : Set G) := by
    intro k
    have hK_un : Kseq k = ⋃ r ∈ R k, (r * ·) '' ((N k).toSubgroup : Set G) := by
      ext z
      simp only [Kseq, Set.mem_mul, Set.mem_iUnion, Set.mem_image, exists_prop]
      exact ⟨fun ⟨r, hr, n, hn, h⟩ ↦ ⟨r, hr, n, hn, h⟩,
        fun ⟨r, hr, n, hn, h⟩ ↦ ⟨r, hr, n, hn, h⟩⟩
    have hshift : ∀ r : G,
        m ((r * ·) '' ((N k).toSubgroup : Set G)) = m ((N k).toSubgroup : Set G) := fun r ↦ by
      have hpre : (r * ·) '' ((N k).toSubgroup : Set G) =
          (r⁻¹ * ·) ⁻¹' ((N k).toSubgroup : Set G) := by
        ext y
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
          fun hy ↦ ⟨r⁻¹ * y, hy, mul_inv_cancel_left r y⟩⟩
      rw [hpre, measure_preimage_mul]
    rw [hK_un]
    calc m (⋃ r ∈ R k, (r * ·) '' ((N k).toSubgroup : Set G))
        ≤ ∑ r ∈ R k, m ((r * ·) '' ((N k).toSubgroup : Set G)) :=
          measure_biUnion_finset_le (R k) _
      _ = ∑ _r ∈ R k, m ((N k).toSubgroup : Set G) :=
          Finset.sum_congr rfl fun r _ ↦ hshift r
      _ = ((R k).card : ℝ≥0∞) * m ((N k).toSubgroup : Set G) := by simp
  let K : Set G := ⋂ k : ℕ, Kseq k
  have hKO : K ⊆ O := (Set.iInter_subset Kseq 0).trans (hK0_eq.symm ▸ hN₀O)
  have hKcomp : IsCompact K :=
    (hK_comp 0).of_isClosed_subset (isClosed_iInter fun k ↦ (hK_comp k).isClosed)
      (Set.iInter_subset Kseq 0)
  have hmK : m K = 0 := by
    have hN0_lt_top : m ((N 0).toSubgroup : Set G) < ∞ :=
      (N 0).isClosed.isCompact.measure_lt_top
    have h2k_bound : ∀ k : ℕ, (2 ^ k : ℝ≥0∞) * m K ≤ m ((N 0).toSubgroup : Set G) := by
      intro k
      calc (2 ^ k : ℝ≥0∞) * m K
          ≤ (2 ^ k : ℝ≥0∞) * m (Kseq k) := by gcongr; exact Set.iInter_subset Kseq k
        _ ≤ (2 ^ k : ℝ≥0∞) * (((R k).card : ℝ≥0∞) * m ((N k).toSubgroup : Set G)) := by
            gcongr; exact hKseq_meas_le k
        _ = ((2 ^ k * (R k).card : ℕ) : ℝ≥0∞) * m ((N k).toSubgroup : Set G) := by
            push_cast; ring
        _ ≤ (((N k).toSubgroup.relIndex (N 0).toSubgroup : ℕ) : ℝ≥0∞) *
              m ((N k).toSubgroup : Set G) := by
            gcongr; exact_mod_cast hR_bound k
        _ ≤ m ((N 0).toSubgroup : Set G) :=
            relIndex_mul_haar_le m (hN_le_zero k) (N k).isOpen
    by_contra hmK_ne
    have hmK_lt_top : m K < ∞ :=
      (measure_mono (Set.iInter_subset Kseq 0)).trans_lt (hK0_eq.symm ▸ hN0_lt_top)
    have hmK_pos : 0 < (m K).toReal := ENNReal.toReal_pos hmK_ne hmK_lt_top.ne
    obtain ⟨k, hk⟩ := exists_nat_gt ((m ((N 0).toSubgroup : Set G)).toReal / (m K).toReal)
    have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self
    have hmul_gt : (m ((N 0).toSubgroup : Set G)).toReal < (2 : ℝ) ^ k * (m K).toReal := by
      have hdiv := (div_lt_iff₀ hmK_pos).mp hk
      nlinarith
    have hmul_le : (2 : ℝ) ^ k * (m K).toReal ≤ (m ((N 0).toSubgroup : Set G)).toReal := by
      have h_enn := ENNReal.toReal_mono hN0_lt_top.ne (h2k_bound k)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h_enn
    linarith
  have hN0_sub_diff : ((N 0).toSubgroup : Set G) ⊆ K * K⁻¹ := by
    intro g hg
    let F : ℕ → Set G := fun k ↦ Kseq k ∩ ((g * ·) '' Kseq k)
    have hF_anti : ∀ k : ℕ, F (k + 1) ⊆ F k := fun k ↦
      Set.inter_subset_inter (hK_anti k) (Set.image_mono (hK_anti k))
    have hF_nonempty : ∀ k : ℕ, (F k).Nonempty := by
      intro k
      have hg_k : g ∈ Kseq k * (Kseq k)⁻¹ := by rwa [hK_diff k]
      rcases hg_k with ⟨a, ha, b, hb, hab⟩
      dsimp only at hab
      refine ⟨a, ha, b⁻¹, Set.mem_inv.mp hb, ?_⟩
      calc g * b⁻¹ = (a * b) * b⁻¹ := by rw [← hab]
        _ = a := mul_inv_cancel_right a b
    have hF_comp : ∀ k : ℕ, IsCompact (F k) := fun k ↦
      (hK_comp k).inter ((hK_comp k).image (continuous_const_mul g))
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      hF_anti hF_nonempty (hF_comp 0) (fun k ↦ (hF_comp k).isClosed)
    have hxK : x ∈ K := Set.mem_iInter.mpr fun k ↦ (Set.mem_iInter.mp hx k).1
    have hgxK : g⁻¹ * x ∈ K := Set.mem_iInter.mpr fun k ↦ by
      rcases (Set.mem_iInter.mp hx k).2 with ⟨y, hy, hgy⟩
      have hy_eq : g⁻¹ * x = y := by rw [← hgy, inv_mul_cancel_left]
      rwa [hy_eq]
    refine ⟨x, hxK, (g⁻¹ * x)⁻¹, Set.inv_mem_inv.mpr hgxK, ?_⟩
    group
  exact ⟨K, hKO, hKcomp, hmK,
    Filter.mem_of_superset ((N 0).isOpen.mem_nhds (N 0).one_mem) hN0_sub_diff⟩

/-- **Profinite case of thick Haar-null compact difference sets.**
In any infinite compact totally disconnected Borel topological group $G$ equipped with a Haar
measure $m$, every identity neighborhood $O \in \mathcal{N}(1)$ contains a compact subset
$K \subseteq O$ with $m(K) = 0$ whose difference set $KK^{-1}$ is a neighborhood of $1 \in G$. -/
theorem exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_profinite
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G]
    [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsHaarMeasure]
    {O : Set G} (hO : O ∈ 𝓝 (1 : G)) :
    ∃ K ⊆ O, IsCompact K ∧ m K = 0 ∧ K * K⁻¹ ∈ 𝓝 (1 : G) :=
  exists_compact_subset_haar_eq_zero_of_step_basis m hO fun N M hMN ↦ by
    have : Finite (↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup) :=
      finite_relQuotient_of_compactSpace hMN M.isOpen
    exact Group.exists_finset_isDifferenceBasis_card_le _

/-- **Unconditional solvable profinite specialization (under standard Lean axioms).**
In any infinite compact totally disconnected solvable Borel topological group $G$ equipped with a
Haar measure $m$, every identity neighborhood $O \in \mathcal{N}(1)$ contains a compact subset
$K \subseteq O$ with $m(K) = 0$ and $KK^{-1} \in \mathcal{N}(1)$, proved without invoking the
Classification of Finite Simple Groups. -/
theorem exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_profinite_isSolvable
    {G : Type*} [Group G] [Group.IsSolvable G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G]
    [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsHaarMeasure]
    {O : Set G} (hO : O ∈ 𝓝 (1 : G)) :
    ∃ K ⊆ O, IsCompact K ∧ m K = 0 ∧ K * K⁻¹ ∈ 𝓝 (1 : G) :=
  exists_compact_subset_haar_eq_zero_of_step_basis m hO fun N M hMN ↦ by
    have : Finite (↥N.toSubgroup ⧸ M.toSubgroup.subgroupOf N.toSubgroup) :=
      finite_relQuotient_of_compactSpace hMN M.isOpen
    exact Group.exists_isDifferenceBasis_card_le_of_isSolvable

/-- **Unconditional commutative profinite specialization (under standard Lean axioms).**
In any infinite compact totally disconnected commutative Borel topological group $G$ equipped with
a Haar measure $m$, every identity neighborhood $O \in \mathcal{N}(1)$ contains a compact subset
$K \subseteq O$ with $m(K) = 0$ and $KK^{-1} \in \mathcal{N}(1)$. -/
theorem exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_profinite_commGroup
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G]
    [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsHaarMeasure]
    {O : Set G} (hO : O ∈ 𝓝 (1 : G)) :
    ∃ K ⊆ O, IsCompact K ∧ m K = 0 ∧ K * K⁻¹ ∈ 𝓝 (1 : G) :=
  exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_profinite_isSolvable m hO

end ProfiniteTower

end TopologicalGroup

namespace MeasureTheory

section Benchmarks

/-- Concrete non-vacuity benchmark on the Cantor group
$\mathbb{N} \to \mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$ under standard Lean axioms:
every identity neighborhood $O$ contains a compact subset $K \subseteq O$ of `Measure.haar`-measure
zero whose difference set $KK^{-1}$ is a neighborhood of $1$. -/
theorem exists_compact_haar_eq_zero_mul_inv_mem_nhds_one_cantorGroup
    {O : Set (ℕ → Multiplicative (ZMod 2))}
    (hO : O ∈ 𝓝 (1 : ℕ → Multiplicative (ZMod 2))) :
    ∃ K ⊆ O, IsCompact K ∧
      (Measure.haar : Measure (ℕ → Multiplicative (ZMod 2))) K = 0 ∧
      K * K⁻¹ ∈ 𝓝 (1 : ℕ → Multiplicative (ZMod 2)) :=
  TopologicalGroup.exists_compact_subset_haar_eq_zero_mul_inv_mem_nhds_one_of_profinite_commGroup
    Measure.haar hO

/-- Sharpness of `[Infinite G]`: in any finite totally disconnected topological group $G$
equipped with a Haar measure $m$, no subset $K \subseteq G$ satisfies $m(K) = 0$ and
$KK^{-1} \in \mathcal{N}(1)$ simultaneously. -/
theorem not_exists_compact_haar_eq_zero_mul_inv_mem_nhds_one_of_finite
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TotallyDisconnectedSpace G] [Finite G] [MeasurableSpace G]
    (m : Measure G) [m.IsHaarMeasure] :
    ¬ ∃ K : Set G, IsCompact K ∧ m K = 0 ∧ K * K⁻¹ ∈ 𝓝 (1 : G) := by
  have : T2Space G := by
    rw [IsTopologicalGroup.t2Space_iff_one_closed,
      ← totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance (1 : G)]
    exact isClosed_connectedComponent
  have : DiscreteTopology G := Finite.instDiscreteTopology
  rintro ⟨K, _, hmK, hdiff⟩
  have hKempty : K = ∅ := by
    refine Set.not_nonempty_iff_eq_empty.mp fun ⟨x, hx⟩ ↦ ?_
    have hpos : 0 < m ({x} : Set G) :=
      (isOpen_discrete ({x} : Set G)).measure_pos m (Set.singleton_nonempty x)
    have hle : m ({x} : Set G) ≤ m K := measure_mono (Set.singleton_subset_iff.mpr hx)
    exact (hpos.trans_le (hle.trans hmK.le)).false
  rw [hKempty, Set.empty_mul] at hdiff
  exact Filter.empty_notMem (𝓝 (1 : G)) hdiff

/-- Concrete sharpness witness on the finite compact totally disconnected group
$\mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$: dropping `[Infinite G]` makes the profinite
thick-difference theorem false. -/
theorem not_exists_compact_haar_eq_zero_mul_inv_mem_nhds_one_zmod_two :
    ¬ ∃ K : Set (Multiplicative (ZMod 2)),
      IsCompact K ∧
      (Measure.haar : Measure (Multiplicative (ZMod 2))) K = 0 ∧
      K * K⁻¹ ∈ 𝓝 (1 : Multiplicative (ZMod 2)) :=
  not_exists_compact_haar_eq_zero_mul_inv_mem_nhds_one_of_finite Measure.haar

end Benchmarks

end MeasureTheory
