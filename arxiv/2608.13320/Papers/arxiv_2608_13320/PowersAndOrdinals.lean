module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David V. Feldman, Alexander Wilce, "A Note
   on Compactness and Clique Size", arXiv:2608.13320, https://arxiv.org/abs/2608.13320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_13320.Defs

import PaperLib.Topology.Compactness.CorsonSigma

/-!
# Cliques, Countable Powers, and the First Uncountable Ordinal

This module formalizes Section 3 (*Cliques and Powers*) and the $\omega_1$ strictness results from
Section 1 and Section 5 of David V. Feldman and Alexander Wilce, *A Note on Compactness and Clique
Size* (`arXiv:2608.13320`).

We prove that countable compactness of the countable power $X^\omega$ (`ℕ → X`) implies that $X$
has bounded cliques (`BoundedCliqueSpace X`) with no separation axioms on $X$, deduce bounded
cliques for sequentially compact spaces, $\omega$-bounded spaces, and $\mathfrak{u}$-compact spaces
along free ultrafilters $\mathfrak{u}$ on $\mathbb{N}$, establish homeomorphism invariance of
`BoundedCliqueSpace` and `FiniteOpenChromaticSpace`, formalize the Ginsburg--Saks separation
criteria when a higher power fails countable compactness, and analyze the first uncountable ordinal
`TopologicalSpace.FirstUncountableOrdinal` ($\omega_1$) under standard Lean axioms. On $\omega_1$,
we establish explicit order-tail disjointness for every closed irreflexive relation, the resulting
explicit clique-supremum bound via restriction to $[0, \alpha]$, clopenness and compactness of
closed initial segments $[0, \alpha]$, finiteness of all open chromatic numbers
(`FiniteOpenChromaticSpace FirstUncountableOrdinal`), non-compact Hausdorff strictness witnesses in
`Type`, and the cofinal closed orthogonality relation showing that tail disjointness cannot be
strengthened to order-boundedness of the relation itself.

## Main declarations (in `namespace Papers.arxiv_2608_13320`)

- `boundedCliqueSpace_of_countablyCompactSpace_nat_fun`: countable compactness of `ℕ → X` implies
  `BoundedCliqueSpace X` without separation axioms.
- `instBoundedCliqueSpaceOfSeqCompactSpace`, `boundedCliqueSpace_of_seqCompactSpace`,
  `boundedCliqueSpace_of_omegaBoundedSpace`,
  `boundedCliqueSpace_of_ultrafilterCompactSpace_le_cofinite`,
  `boundedCliqueSpace_of_ultrafilterCompactSpace_mem_remainderSet`: sufficient conditions for
  `BoundedCliqueSpace`.
- `finiteOpenChromaticSpace_congr`, `boundedCliqueSpace_congr`: homeomorphism invariance of
  `FiniteOpenChromaticSpace` and `BoundedCliqueSpace`.
- `boundedCliqueSpace_and_forall_not_ultrafilterCompactSpace_of_not_countablyCompactSpace_power`:
  any space $X$ with `ℕ → X` countably compact and some power `κ → X` not countably compact has
  bounded cliques yet fails $\mathfrak{u}$-compactness for every free ultrafilter $\mathfrak{u}$.
- `zeroFirstUncountableOrdinal`, `boundedCliqueSpace_firstUncountableOrdinal`,
  `exists_disjoint_Ioi_prod_of_isClosed_of_irrefl_firstUncountableOrdinal`,
  `IsClosedOrthogonality.exists_disjoint_Ioi_prod_firstUncountableOrdinal`,
  `isClopen_Iic_firstUncountableOrdinal`, `isCompact_Iic_firstUncountableOrdinal`,
  `cliqueSupremum_le_restrict_Iic_add_one_of_disjoint_Ioi_prod_firstUncountableOrdinal`: bounded
  cliques, tail-freeness of closed orthogonalities, clopen compact initial segments, and explicit
  clique bounds on $\omega_1$.
- `finiteOpenChromaticSpace_firstUncountableOrdinal`,
  `exists_t2Space_finiteOpenChromaticSpace_not_compactSpace`,
  `exists_t2Space_boundedCliqueSpace_not_compactSpace`: $\omega_1$ has finite open chromatic
  number, strictly separating compactness from `FiniteOpenChromaticSpace` and `BoundedCliqueSpace`
  among Hausdorff spaces.
- `cofinalOrthogonalityFirstUncountableOrdinal`,
  `isClosedOrthogonality_cofinalOrthogonalityFirstUncountableOrdinal`,
  `forall_exists_gt_mem_cofinalOrthogonalityFirstUncountableOrdinal`,
  `cliqueSupremum_cofinalOrthogonalityFirstUncountableOrdinal`,
  `openChromaticNumber_cofinalOrthogonalityFirstUncountableOrdinal`: the cofinal closed
  orthogonality $(\{0\} \times (0, \omega_1)) \cup ((0, \omega_1) \times \{0\})$ with clique
  supremum and open chromatic number equal to $2$.

## Source correspondence

- Section 3, Theorem 1:
  `boundedCliqueSpace_of_countablyCompactSpace_nat_fun`.
- Section 3, Corollary 4:
  `instBoundedCliqueSpaceOfSeqCompactSpace`, `boundedCliqueSpace_of_seqCompactSpace`,
  `boundedCliqueSpace_of_omegaBoundedSpace`,
  `boundedCliqueSpace_of_ultrafilterCompactSpace_le_cofinite`,
  `boundedCliqueSpace_of_ultrafilterCompactSpace_mem_remainderSet`.
- Section 3, Remark 4:
  `boundedCliqueSpace_and_forall_not_ultrafilterCompactSpace_of_not_countablyCompactSpace_power`.
- Section 1 (lines 155--156), Section 3, Remark 5, and Section 5 (lines
  351--353): `zeroFirstUncountableOrdinal`, `boundedCliqueSpace_firstUncountableOrdinal`,
  `exists_t2Space_boundedCliqueSpace_not_compactSpace`,
  `exists_disjoint_Ioi_prod_of_isClosed_of_irrefl_firstUncountableOrdinal`,
  `IsClosedOrthogonality.exists_disjoint_Ioi_prod_firstUncountableOrdinal`,
  `isClopen_Iic_firstUncountableOrdinal`, `isCompact_Iic_firstUncountableOrdinal`,
  `cliqueSupremum_le_restrict_Iic_add_one_of_disjoint_Ioi_prod_firstUncountableOrdinal`,
  `finiteOpenChromaticSpace_firstUncountableOrdinal`,
  `exists_t2Space_finiteOpenChromaticSpace_not_compactSpace`,
  `cofinalOrthogonalityFirstUncountableOrdinal`,
  `isClosedOrthogonality_cofinalOrthogonalityFirstUncountableOrdinal`,
  `forall_exists_gt_mem_cofinalOrthogonalityFirstUncountableOrdinal`,
  `cliqueSupremum_cofinalOrthogonalityFirstUncountableOrdinal`,
  `openChromaticNumber_cofinalOrthogonalityFirstUncountableOrdinal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13320

open Filter Function Set Topology TopologicalSpace

universe u v

/-! ### 1. Countable powers and sufficient conditions for bounded cliques -/

section CountablePower

private lemma exists_fin_embedding_isRelClique_of_not_hasBoundedCliques {X : Type*}
    {R : Set (X × X)} (hunb : ¬ HasBoundedCliques R) (n : ℕ) :
    ∃ c : Fin (n + 1) ↪ X, IsRelClique R (range c) := by
  classical
  rw [hasBoundedCliques_iff_finite_ncard] at hunb; push Not at hunb
  obtain ⟨A, hA_clique, hA_fin, hA_gt⟩ := hunb n
  let F : Finset X := hA_fin.toFinset
  have hcard : n + 1 ≤ F.card := by
    have hncard : A.ncard = F.card := by rw [← hA_fin.coe_toFinset, Set.ncard_coe_finset]
    omega
  let emb : Fin (n + 1) ↪ X :=
    (Fin.castLEEmb hcard).trans (F.equivFin.symm.toEmbedding.trans (Embedding.subtype _))
  refine ⟨emb, hA_clique.subset ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hA_fin.mem_toFinset.mp ((F.equivFin.symm (Fin.castLE hcard i)).2)

/-- If the countable Cartesian power `ℕ → X` of a topological space $X$ is countably compact, then
$X$ has bounded cliques (with no separation axiom assumed on $X$). -/
theorem boundedCliqueSpace_of_countablyCompactSpace_nat_fun {X : Type*} [TopologicalSpace X]
    [CountablyCompactSpace (ℕ → X)] : BoundedCliqueSpace X := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · refine boundedCliqueSpace_iff.mpr fun R _ ↦ hasBoundedCliques_iff.mpr ⟨0, fun A _ ↦ ?_⟩
    simp [Set.eq_empty_of_isEmpty A]
  · have hsurj : Surjective (fun f : ℕ → X ↦ f 0) := fun x ↦ ⟨fun _ ↦ x, rfl⟩
    have hccX : CountablyCompactSpace X := isCountablyCompact_univ_iff.mp
      (image_univ_of_surjective hsurj ▸
        CountablyCompactSpace.isCountablyCompact_univ.image (continuous_apply 0))
    have hfcX : FiniteCliqueSpace X := inferInstance
    refine boundedCliqueSpace_iff.mpr fun R hR ↦ ?_
    by_contra hunb
    choose c hc using exists_fin_embedding_isRelClique_of_not_hasBoundedCliques hunb
    let y : ℕ → ℕ → X := fun n i ↦ c n ⟨min i n, Nat.lt_succ_of_le (Nat.min_le_right i n)⟩
    have hrange_y : ∀ n : ℕ, range (y n) = range (c n) := fun n ↦ by
      ext x; simp only [mem_range, y]
      refine ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨k, hk⟩ ↦ ⟨k.1, ?_⟩⟩
      simpa [Nat.min_eq_left (Nat.lt_succ_iff.mp k.2)] using hk
    have hncard_y : ∀ n : ℕ, (range (y n)).ncard = n + 1 := fun n ↦ by
      rw [hrange_y n, Set.ncard_range_of_injective (c n).injective, Nat.card_fin]
    have hy_inj : Injective y := fun m n hmn ↦ by
      have hcard_eq : (range (y m)).ncard = (range (y n)).ncard := by rw [hmn]
      rw [hncard_y m, hncard_y n] at hcard_eq; omega
    have hω : OmegaLimitPointCompactSpace (ℕ → X) :=
      omegaLimitPointCompactSpace_of_countablyCompactSpace
    obtain ⟨q, hq⟩ := hω.exists_isOmegaLimitPt (range y) (infinite_range_of_injective hy_inj)
    have hq_rel : ∀ ⦃i j : ℕ⦄, i ≠ j → (q i, q j) ∈ R := fun i j hij ↦ by
      suffices (q i, q j) ∈ closure R by rwa [hR.isClosed.closure_eq] at this
      refine mem_closure_iff.mpr fun W hWo hqW ↦ ?_
      obtain ⟨U, V, hUo, hVo, hqiU, hqjV, hUV⟩ := isOpen_prod_iff.mp hWo (q i) (q j) hqW
      let O : Set (ℕ → X) := (Function.eval i ⁻¹' U) ∩ (Function.eval j ⁻¹' V)
      have hOo : IsOpen O :=
        (hUo.preimage (continuous_apply i)).inter (hVo.preimage (continuous_apply j))
      have hinf_O : (O ∩ range y).Infinite := isOmegaLimitPt_iff.mp hq O hOo ⟨hqiU, hqjV⟩
      have hfin_init : (y '' {k : ℕ | k < max i j}).Finite := (finite_lt_nat (max i j)).image y
      obtain ⟨_, ⟨⟨hzU, hzV⟩, ⟨n, rfl⟩⟩, hnot_init⟩ := (hinf_O.sdiff hfin_init).nonempty
      have hn_ge : max i j ≤ n := by
        by_contra hlt; exact hnot_init ⟨n, Nat.lt_of_not_ge hlt, rfl⟩
      have hi_le : i ≤ n := (le_max_left i j).trans hn_ge
      have hj_le : j ≤ n := (le_max_right i j).trans hn_ge
      have hyi : y n i = c n ⟨i, Nat.lt_succ_of_le hi_le⟩ := by simp [y, Nat.min_eq_left hi_le]
      have hyj : y n j = c n ⟨j, Nat.lt_succ_of_le hj_le⟩ := by simp [y, Nat.min_eq_left hj_le]
      have hy_ne : y n i ≠ y n j := by
        rw [hyi, hyj]; exact fun heq ↦ hij (congrArg Fin.val ((c n).injective heq))
      have hmemR : (y n i, y n j) ∈ R :=
        isRelClique_iff.mp (hc n) (hyi ▸ mem_range_self _) (hyj ▸ mem_range_self _) hy_ne
      exact ⟨(y n i, y n j), hUV ⟨hzU, hzV⟩, hmemR⟩
    have hq_inj : Injective q := fun i j hij_eq ↦ by
      by_contra hij_ne; exact hR.ne_of_mem (hq_rel hij_ne) hij_eq
    have hq_clique : IsRelClique R (range q) := by
      rw [isRelClique_iff]; rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact hq_rel fun hij ↦ hne (congrArg q hij)
    exact (infinite_range_of_injective hq_inj)
      (hasFiniteCliques_iff.mp
        (hfcX.forall_isClosedOrthogonality_hasFiniteCliques hR) (range q) hq_clique)

/-- Every sequentially compact topological space has bounded cliques (with no separation axiom
required). -/
instance (priority := 100) instBoundedCliqueSpaceOfSeqCompactSpace {X : Type*}
    [TopologicalSpace X] [SeqCompactSpace X] : BoundedCliqueSpace X :=
  have : SeqCompactSpace (ℕ → X) := seqCompactSpace_pi_countable
  boundedCliqueSpace_of_countablyCompactSpace_nat_fun

/-- Every sequentially compact space has bounded cliques. -/
theorem boundedCliqueSpace_of_seqCompactSpace {X : Type*} [TopologicalSpace X]
    [SeqCompactSpace X] : BoundedCliqueSpace X :=
  inferInstance

/-- Every $\omega$-bounded topological space (`OmegaBoundedSpace X`) has bounded cliques (with no
separation axiom required). -/
theorem boundedCliqueSpace_of_omegaBoundedSpace {X : Type*} [TopologicalSpace X]
    (hX : OmegaBoundedSpace X) : BoundedCliqueSpace X :=
  have : CountablyCompactSpace (ℕ → X) := countablyCompactSpace_fun_nat_of_omegaBoundedSpace hX
  boundedCliqueSpace_of_countablyCompactSpace_nat_fun

/-- Every topological space that is $u$-compact along a free ultrafilter $u$ on $\mathbb{N}$
($(u : \mathrm{Filter}\ \mathbb{N}) \le \mathrm{cofinite}$) has bounded cliques. -/
theorem boundedCliqueSpace_of_ultrafilterCompactSpace_le_cofinite {u : Ultrafilter ℕ}
    {X : Type*} [TopologicalSpace X] [UltrafilterCompactSpace u X]
    (hu : (u : Filter ℕ) ≤ Filter.cofinite) : BoundedCliqueSpace X :=
  have : CountablyCompactSpace (ℕ → X) := countablyCompactSpace_fun_of_ultrafilterCompactSpace hu
  boundedCliqueSpace_of_countablyCompactSpace_nat_fun

/-- Every topological space that is $u$-compact for a free ultrafilter
$u \in \mathrm{Ultrafilter.remainderSet}\ \mathbb{N}$ has bounded cliques. -/
theorem boundedCliqueSpace_of_ultrafilterCompactSpace_mem_remainderSet {u : Ultrafilter ℕ}
    {X : Type*} [TopologicalSpace X] [UltrafilterCompactSpace u X]
    (hu : u ∈ Ultrafilter.remainderSet ℕ) : BoundedCliqueSpace X :=
  boundedCliqueSpace_of_ultrafilterCompactSpace_le_cofinite
    (ultrafilter_mem_remainderSet_iff_le_cofinite.mp hu)

end CountablePower

/-! ### 2. Homeomorphism invariance of bounded cliques and finite open chromatic number -/

section HomeomorphTransfer

private lemma finiteOpenChromaticSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) [FiniteOpenChromaticSpace X] :
    FiniteOpenChromaticSpace Y := by
  refine finiteOpenChromaticSpace_iff.mpr fun R hR ↦ ?_
  have hR' : IsClosedOrthogonality (Prod.map e e ⁻¹' R) := hR.preimage_prodMap e.continuous
  have hlt : openChromaticNumber (Prod.map e e ⁻¹' R) < ⊤ :=
    FiniteOpenChromaticSpace.forall_isClosedOrthogonality_openChromaticNumber_lt_top hR'
  rw [openChromaticNumber_def] at hlt
  have hex : ∃ 𝒞 : Set (Set X),
      (𝒞 ⊆ orthogonalityCov (Prod.map e e ⁻¹' R) ∧ ⋃₀ 𝒞 = univ) ∧ 𝒞.encard < ⊤ := by
    by_contra! hge
    exact hlt.not_ge (le_sInf fun b hb ↦ by rcases hb with ⟨𝒞, h𝒞, rfl⟩; exact hge 𝒞 h𝒞)
  obtain ⟨𝒞, ⟨h𝒞_sub, h𝒞_cov⟩, h𝒞_lt⟩ := hex
  let 𝒞' : Set (Set Y) := (fun U ↦ e '' U) '' 𝒞
  have h𝒞'_sub : 𝒞' ⊆ orthogonalityCov R := by
    rintro _ ⟨U, hU, rfl⟩
    obtain ⟨hUo, hUdisj⟩ := mem_orthogonalityCov_iff.mp (h𝒞_sub hU)
    refine mem_orthogonalityCov_iff.mpr ⟨e.isOpenMap U hUo, disjoint_left.mpr ?_⟩
    rintro ⟨_, _⟩ ⟨⟨x, hxU, rfl⟩, ⟨y, hyU, rfl⟩⟩ hxyR
    have hxyR' : (x, y) ∈ Prod.map e e ⁻¹' R := hxyR
    exact disjoint_left.mp hUdisj ⟨hxU, hyU⟩ hxyR'
  have h𝒞'_cov : ⋃₀ 𝒞' = univ := eq_univ_iff_forall.mpr fun b ↦ by
    obtain ⟨U, hU, hbU⟩ := mem_sUnion.mp (h𝒞_cov ▸ mem_univ (e.symm b))
    exact mem_sUnion.mpr ⟨e '' U, ⟨U, hU, rfl⟩, e.symm b, hbU, e.apply_symm_apply b⟩
  calc openChromaticNumber R ≤ 𝒞'.encard := by
        rw [openChromaticNumber_def]; exact sInf_le ⟨𝒞', ⟨h𝒞'_sub, h𝒞'_cov⟩, rfl⟩
    _ ≤ 𝒞.encard := encard_image_le _ _
    _ < ⊤ := h𝒞_lt

/-- Homeomorphisms preserve and reflect `FiniteOpenChromaticSpace`. -/
theorem finiteOpenChromaticSpace_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : FiniteOpenChromaticSpace X ↔ FiniteOpenChromaticSpace Y :=
  ⟨fun _ ↦ finiteOpenChromaticSpace_of_homeomorph e,
    fun _ ↦ finiteOpenChromaticSpace_of_homeomorph e.symm⟩

private lemma boundedCliqueSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) [BoundedCliqueSpace X] : BoundedCliqueSpace Y := by
  refine boundedCliqueSpace_iff.mpr fun R hR ↦ ?_
  obtain ⟨n, hn⟩ := hasBoundedCliques_iff.mp
    (BoundedCliqueSpace.forall_isClosedOrthogonality_hasBoundedCliques
      (hR.preimage_prodMap e.continuous))
  refine hasBoundedCliques_iff.mpr ⟨n, fun S hS ↦ ?_⟩
  have hS' : IsRelClique (Prod.map e e ⁻¹' R) (e ⁻¹' S) :=
    isRelClique_iff.mpr fun _ hx _ hy hxy ↦
      isRelClique_iff.mp hS hx hy fun heq ↦ hxy (e.injective heq)
  have himg : e '' (e ⁻¹' S) = S := image_preimage_eq S e.surjective
  calc S.encard = (e '' (e ⁻¹' S)).encard := himg.symm ▸ rfl
    _ ≤ (e ⁻¹' S).encard := encard_image_le _ _
    _ ≤ n := hn (e ⁻¹' S) hS'

/-- Homeomorphisms preserve and reflect `BoundedCliqueSpace`. -/
theorem boundedCliqueSpace_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : BoundedCliqueSpace X ↔ BoundedCliqueSpace Y :=
  ⟨fun _ ↦ boundedCliqueSpace_of_homeomorph e,
    fun _ ↦ boundedCliqueSpace_of_homeomorph e.symm⟩

end HomeomorphTransfer

/-! ### 3. Ginsburg--Saks power separation -/

/-- If `ℕ → X` is countably compact while some Cartesian power `κ → X` is not countably compact,
then $X$ has bounded cliques yet is not $u$-compact for any free ultrafilter
$u \in \mathrm{Ultrafilter.remainderSet}\ \mathbb{N}$. -/
theorem
    boundedCliqueSpace_and_forall_not_ultrafilterCompactSpace_of_not_countablyCompactSpace_power
    {X : Type u} [TopologicalSpace X] {κ : Type v} [CountablyCompactSpace (ℕ → X)]
    (hκ : ¬ CountablyCompactSpace (κ → X)) :
    BoundedCliqueSpace X ∧ ∀ u ∈ Ultrafilter.remainderSet ℕ, ¬ UltrafilterCompactSpace u X :=
  ⟨boundedCliqueSpace_of_countablyCompactSpace_nat_fun, fun u hu huX ↦
    hκ (@countablyCompactSpace_fun_of_ultrafilterCompactSpace_mem_remainderSet u κ X _ huX hu)⟩

/-! ### 4. The first uncountable ordinal $\omega_1$ -/

section FirstUncountableOrdinal

private lemma succ_lt_aleph_one_ord (α : FirstUncountableOrdinal) :
    Order.succ α.1 < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
  (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt α.2

/-- Least element $0$ of `FirstUncountableOrdinal`. -/
def zeroFirstUncountableOrdinal : FirstUncountableOrdinal :=
  ⟨0, by rw [Cardinal.ord_aleph]; exact Ordinal.omega_pos 1⟩
lemma zeroFirstUncountableOrdinal_def :
    zeroFirstUncountableOrdinal = ⟨0, by rw [Cardinal.ord_aleph]; exact Ordinal.omega_pos 1⟩ := by
  rfl
/-- The underlying ordinal of `zeroFirstUncountableOrdinal` is $0$. -/
@[simp, grind =] theorem coe_zeroFirstUncountableOrdinal :
    (zeroFirstUncountableOrdinal : Ordinal.{0}) = 0 := by rfl
/-- `zeroFirstUncountableOrdinal` is less than or equal to every countable ordinal. -/
@[simp] theorem zeroFirstUncountableOrdinal_le (α : FirstUncountableOrdinal) :
    zeroFirstUncountableOrdinal ≤ α := Subtype.coe_le_coe.mp (zero_le (a := α.1))
/-- Every element of `FirstUncountableOrdinal` equals $0$ or is strictly positive. -/
theorem eq_zeroFirstUncountableOrdinal_or_pos (α : FirstUncountableOrdinal) :
    α = zeroFirstUncountableOrdinal ∨ zeroFirstUncountableOrdinal < α :=
  (zeroFirstUncountableOrdinal_le α).eq_or_lt.imp Eq.symm id
/-- The closed initial segment below `zeroFirstUncountableOrdinal` is `{0}`. -/
@[simp] theorem Iic_zeroFirstUncountableOrdinal :
    Set.Iic zeroFirstUncountableOrdinal = {zeroFirstUncountableOrdinal} := by
  ext α; simp only [mem_Iic, mem_singleton_iff]
  exact ⟨fun h ↦ le_antisymm h (zeroFirstUncountableOrdinal_le α), fun h ↦ h ▸ le_rfl⟩

/-- The space of countable ordinals `FirstUncountableOrdinal` ($\omega_1$) has bounded cliques. -/
theorem boundedCliqueSpace_firstUncountableOrdinal :
    BoundedCliqueSpace FirstUncountableOrdinal :=
  have : SeqCompactSpace FirstUncountableOrdinal := seqCompactSpace_firstUncountableOrdinal
  inferInstance

/-- On `FirstUncountableOrdinal`, every closed irreflexive binary relation $R$ misses an open upper
tail square $(\alpha, \omega_1) \times (\alpha, \omega_1)$. -/
theorem exists_disjoint_Ioi_prod_of_isClosed_of_irrefl_firstUncountableOrdinal
    {R : Set (FirstUncountableOrdinal × FirstUncountableOrdinal)} (hcl : IsClosed R)
    (hirr : ∀ x : FirstUncountableOrdinal, (x, x) ∉ R) :
    ∃ α : FirstUncountableOrdinal, Disjoint (Set.Ioi α ×ˢ Set.Ioi α) R := by
  by_contra hno
  have hex : ∀ α : FirstUncountableOrdinal,
      ∃ p : FirstUncountableOrdinal × FirstUncountableOrdinal,
        α < p.1 ∧ α < p.2 ∧ p ∈ R := fun α ↦ by
    rw [not_exists] at hno
    obtain ⟨p, hpIoi, hpR⟩ := Set.not_disjoint_iff.mp (hno α)
    exact ⟨p, hpIoi.1, hpIoi.2, hpR⟩
  choose next hnext_fst hnext_snd hnext_mem using hex
  let p : ℕ → FirstUncountableOrdinal × FirstUncountableOrdinal :=
    Nat.rec (next zeroFirstUncountableOrdinal) fun _ q ↦ next (max q.1 q.2)
  let a : ℕ → FirstUncountableOrdinal := fun n ↦ (p n).1
  let b : ℕ → FirstUncountableOrdinal := fun n ↦ (p n).2
  have hp_mem : ∀ n : ℕ, (a n, b n) ∈ R := by
    rintro (_ | n)
    · exact hnext_mem zeroFirstUncountableOrdinal
    · exact hnext_mem (max (p n).1 (p n).2)
  have hlt_a : ∀ n : ℕ, max (a n) (b n) < a (n + 1) := fun n ↦ hnext_fst (max (p n).1 (p n).2)
  have hlt_b : ∀ n : ℕ, max (a n) (b n) < b (n + 1) := fun n ↦ hnext_snd (max (p n).1 (p n).2)
  have ha_mono : Monotone a :=
    (strictMono_nat_of_lt_succ fun n ↦ (le_max_left (a n) (b n)).trans_lt (hlt_a n)).monotone
  have hb_mono : Monotone b :=
    (strictMono_nat_of_lt_succ fun n ↦ (le_max_right (a n) (b n)).trans_lt (hlt_b n)).monotone
  let γ_ord : Ordinal.{0} := ⨆ n : ℕ, (a n : Ordinal.{0})
  let δ_ord : Ordinal.{0} := ⨆ n : ℕ, (b n : Ordinal.{0})
  have hγδ : γ_ord = δ_ord := by
    refine le_antisymm (ciSup_le fun n ↦ ?_) (ciSup_le fun n ↦ ?_)
    · have hab : (a n : Ordinal.{0}) ≤ (b (n + 1) : Ordinal.{0}) :=
        Subtype.coe_le_coe.mpr ((le_max_left (a n) (b n)).trans_lt (hlt_b n)).le
      exact hab.trans (le_ciSup (f := fun k : ℕ ↦ (b k : Ordinal.{0}))
        Ordinal.bddAbove_of_small (n + 1))
    · have hba : (b n : Ordinal.{0}) ≤ (a (n + 1) : Ordinal.{0}) :=
        Subtype.coe_le_coe.mpr ((le_max_right (a n) (b n)).trans_lt (hlt_a n)).le
      exact hba.trans (le_ciSup (f := fun k : ℕ ↦ (a k : Ordinal.{0}))
        Ordinal.bddAbove_of_small (n + 1))
  have hγ_lt : γ_ord < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.ord_aleph]
    refine Ordinal.iSup_lt_omega_one fun n ↦ ?_
    rw [← Cardinal.ord_aleph]; exact (a n).2
  let γ : FirstUncountableOrdinal := ⟨γ_ord, hγ_lt⟩
  have ha_lub : IsLUB (range a) γ := by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact le_ciSup (f := fun k : ℕ ↦ (a k : Ordinal.{0})) Ordinal.bddAbove_of_small n
    · change γ_ord ≤ (x : Ordinal.{0})
      exact ciSup_le fun n ↦ Subtype.coe_le_coe.mpr (hx (mem_range_self n))
  have hb_lub : IsLUB (range b) γ := by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩; change (b n : Ordinal.{0}) ≤ γ_ord; rw [hγδ]
      exact le_ciSup (f := fun k : ℕ ↦ (b k : Ordinal.{0})) Ordinal.bddAbove_of_small n
    · change γ_ord ≤ (x : Ordinal.{0}); rw [hγδ]
      exact ciSup_le fun n ↦ Subtype.coe_le_coe.mpr (hx (mem_range_self n))
  have hprod_tend : Tendsto (fun n ↦ (a n, b n)) atTop (𝓝 (γ, γ)) :=
    (tendsto_atTop_isLUB ha_mono ha_lub).prodMk_nhds (tendsto_atTop_isLUB hb_mono hb_lub)
  exact hirr γ (hcl.mem_of_tendsto hprod_tend (Filter.Eventually.of_forall hp_mem))

/-- Every closed orthogonality relation $R$ on `FirstUncountableOrdinal` misses an open upper tail
square $(\alpha, \omega_1) \times (\alpha, \omega_1)$. -/
theorem IsClosedOrthogonality.exists_disjoint_Ioi_prod_firstUncountableOrdinal
    {R : Set (FirstUncountableOrdinal × FirstUncountableOrdinal)}
    (hR : IsClosedOrthogonality R) :
    ∃ α : FirstUncountableOrdinal, Disjoint (Set.Ioi α ×ˢ Set.Ioi α) R :=
  exists_disjoint_Ioi_prod_of_isClosed_of_irrefl_firstUncountableOrdinal hR.isClosed hR.irrefl

/-- Every closed initial segment $[0, \alpha] = \mathrm{Set.Iic}\ \alpha$ in
`FirstUncountableOrdinal` is clopen. -/
theorem isClopen_Iic_firstUncountableOrdinal (α : FirstUncountableOrdinal) :
    IsClopen (Set.Iic α) := by
  refine ⟨isClosed_Iic, ?_⟩
  let β : FirstUncountableOrdinal := ⟨Order.succ α.1, succ_lt_aleph_one_ord α⟩
  have heq : Set.Iic α = Set.Iio β := Set.ext fun γ ↦ (Order.lt_succ_iff (a := γ.1) (b := α.1)).symm
  exact heq ▸ isOpen_Iio

/-- Every closed initial segment $[0, \alpha] = \mathrm{Set.Iic}\ \alpha$ in
`FirstUncountableOrdinal` is compact. -/
theorem isCompact_Iic_firstUncountableOrdinal (α : FirstUncountableOrdinal) :
    IsCompact (Set.Iic α) := by
  rw [Subtype.isCompact_iff]
  have himg : ((↑) : FirstUncountableOrdinal → Ordinal.{0}) '' Set.Iic α =
      Set.Icc (0 : Ordinal.{0}) α.1 := by
    ext x; simp only [mem_image, mem_Iic, mem_Icc]
    exact ⟨fun ⟨γ, hγα, hγx⟩ ↦ ⟨zero_le, hγx ▸ hγα⟩,
      fun ⟨_, hxα⟩ ↦ ⟨⟨x, lt_of_le_of_lt hxα α.2⟩, hxα, rfl⟩⟩
  exact himg ▸ isCompact_Icc

/-- If a binary relation $R$ on `FirstUncountableOrdinal` misses $(\alpha, \omega_1)^2$, then its
clique supremum exceeds the clique supremum of its restriction to $[0, \alpha]$ by at most $1$. -/
theorem cliqueSupremum_le_restrict_Iic_add_one_of_disjoint_Ioi_prod_firstUncountableOrdinal
    {R : Set (FirstUncountableOrdinal × FirstUncountableOrdinal)}
    {α : FirstUncountableOrdinal} (hdisj : Disjoint (Set.Ioi α ×ˢ Set.Ioi α) R) :
    cliqueSupremum R ≤
      cliqueSupremum
        (Prod.map (Subtype.val : ↥(Set.Iic α) → FirstUncountableOrdinal) Subtype.val ⁻¹' R) +
        1 := by
  let R₀ : Set (↥(Set.Iic α) × ↥(Set.Iic α)) :=
    Prod.map (Subtype.val : ↥(Set.Iic α) → FirstUncountableOrdinal) Subtype.val ⁻¹' R
  refine cliqueSupremum_le_iff.mpr fun A hA ↦ ?_
  let A₀ : Set ↥(Set.Iic α) := Subtype.val ⁻¹' A
  have hA₀ : IsRelClique R₀ A₀ :=
    isRelClique_iff.mpr fun _ hx _ hy hne ↦
      isRelClique_iff.mp hA hx hy fun heq ↦ hne (Subtype.ext heq)
  have himg : (Subtype.val : ↥(Set.Iic α) → FirstUncountableOrdinal) '' A₀ = A ∩ Set.Iic α :=
    Set.ext fun x ↦ ⟨fun ⟨y, hyA, hyx⟩ ↦ ⟨hyx ▸ hyA, hyx ▸ y.2⟩,
      fun ⟨hxA, hxα⟩ ↦ ⟨⟨x, hxα⟩, hxA, rfl⟩⟩
  have hsub : (A ∩ Set.Ioi α).Subsingleton :=
    subsingleton_inter_of_isRelClique_of_disjoint hA hdisj
  have htail_le : (A ∩ Set.Ioi α).encard ≤ 1 := by
    rcases (A ∩ Set.Ioi α).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
    · simp [hemp]
    · rw [eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ hsub hy hx⟩, Set.encard_singleton]
  have hsplit : A = (A ∩ Set.Iic α) ∪ (A ∩ Set.Ioi α) := by
    rw [← inter_union_distrib_left, Iic_union_Ioi, inter_univ]
  calc A.encard = ((A ∩ Set.Iic α) ∪ (A ∩ Set.Ioi α)).encard := congrArg Set.encard hsplit
    _ ≤ (A ∩ Set.Iic α).encard + (A ∩ Set.Ioi α).encard := encard_union_le _ _
    _ ≤ A₀.encard + 1 := add_le_add (himg ▸ encard_image_le _ _) htail_le
    _ ≤ cliqueSupremum R₀ + 1 :=
      add_le_add (encard_le_cliqueSupremum_of_isRelClique hA₀) le_rfl

/-- The space of countable ordinals `FirstUncountableOrdinal` ($\omega_1$) has finite open
chromatic number (`FiniteOpenChromaticSpace`). -/
theorem finiteOpenChromaticSpace_firstUncountableOrdinal :
    FiniteOpenChromaticSpace FirstUncountableOrdinal := by
  refine finiteOpenChromaticSpace_iff.mpr fun R hR ↦ ?_
  obtain ⟨α, hα_disj⟩ := hR.exists_disjoint_Ioi_prod_firstUncountableOrdinal
  have hIic_open : IsOpen (Set.Iic α) := (isClopen_Iic_firstUncountableOrdinal α).2
  have : CompactSpace ↥(Set.Iic α) :=
    isCompact_iff_compactSpace.mp (isCompact_Iic_firstUncountableOrdinal α)
  let R₀ : Set (↥(Set.Iic α) × ↥(Set.Iic α)) := Prod.map Subtype.val Subtype.val ⁻¹' R
  have hR₀ : IsClosedOrthogonality R₀ := hR.preimage_prodMap continuous_subtype_val
  have hlt₀ : openChromaticNumber R₀ < ⊤ := hR₀.openChromaticNumber_lt_top_of_compactSpace
  rw [openChromaticNumber_def] at hlt₀
  have hex : ∃ 𝒞₀ : Set (Set ↥(Set.Iic α)),
      (𝒞₀ ⊆ orthogonalityCov R₀ ∧ ⋃₀ 𝒞₀ = univ) ∧ 𝒞₀.encard < ⊤ := by
    by_contra! hge
    exact hlt₀.not_ge (le_sInf fun b hb ↦ by rcases hb with ⟨𝒞₀, h𝒞₀, rfl⟩; exact hge 𝒞₀ h𝒞₀)
  obtain ⟨𝒞₀, ⟨h𝒞₀_sub, h𝒞₀_cov⟩, h𝒞₀_lt⟩ := hex
  let 𝒞 : Set (Set FirstUncountableOrdinal) :=
    insert (Set.Ioi α) (image (Subtype.val : ↥(Set.Iic α) → FirstUncountableOrdinal) '' 𝒞₀)
  have h𝒞_sub : 𝒞 ⊆ orthogonalityCov R := by
    rintro W (rfl | ⟨U, hU, rfl⟩)
    · exact mem_orthogonalityCov_iff.mpr ⟨isOpen_Ioi, hα_disj⟩
    · obtain ⟨hUo, hUdisj⟩ := mem_orthogonalityCov_iff.mp (h𝒞₀_sub hU)
      refine mem_orthogonalityCov_iff.mpr
        ⟨hIic_open.isOpenMap_subtype_val U hUo, disjoint_left.mpr ?_⟩
      rintro ⟨_, _⟩ ⟨⟨u, huU, rfl⟩, ⟨v, hvU, rfl⟩⟩ huvR
      have huvR₀ : (u, v) ∈ R₀ := huvR
      exact disjoint_left.mp hUdisj ⟨huU, hvU⟩ huvR₀
  have h𝒞_cov : ⋃₀ 𝒞 = univ := eq_univ_iff_forall.mpr fun γ ↦ by
    rcases le_or_gt γ α with hγα | hαγ
    · obtain ⟨U, hU, hγU⟩ := mem_sUnion.mp (h𝒞₀_cov ▸ mem_univ (⟨γ, hγα⟩ : ↥(Set.Iic α)))
      exact mem_sUnion.mpr ⟨Subtype.val '' U, Or.inr ⟨U, hU, rfl⟩, ⟨γ, hγα⟩, hγU, rfl⟩
    · exact mem_sUnion.mpr ⟨Set.Ioi α, Or.inl rfl, hαγ⟩
  have h𝒞_fin : 𝒞.Finite := ((encard_lt_top_iff.mp h𝒞₀_lt).image _).insert (Set.Ioi α)
  calc openChromaticNumber R ≤ 𝒞.encard := by
        rw [openChromaticNumber_def]; exact sInf_le ⟨𝒞, ⟨h𝒞_sub, h𝒞_cov⟩, rfl⟩
    _ < ⊤ := encard_lt_top_iff.mpr h𝒞_fin

/-- There exists a Hausdorff topological space in `Type` with finite open chromatic number that is
not compact, obtained by transporting `FirstUncountableOrdinal` along `equivShrink`. -/
theorem exists_t2Space_finiteOpenChromaticSpace_not_compactSpace :
    ∃ (X : Type) (tX : TopologicalSpace X),
      @T2Space X tX ∧ @FiniteOpenChromaticSpace X tX ∧ ¬ @CompactSpace X tX := by
  let eqv : FirstUncountableOrdinal ≃ Shrink.{0} FirstUncountableOrdinal :=
    equivShrink FirstUncountableOrdinal
  let tX : TopologicalSpace (Shrink.{0} FirstUncountableOrdinal) :=
    TopologicalSpace.induced eqv.symm inferInstance
  let _ : TopologicalSpace (Shrink.{0} FirstUncountableOrdinal) := tX
  let eh : Shrink.{0} FirstUncountableOrdinal ≃ₜ FirstUncountableOrdinal :=
    eqv.symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : T2Space FirstUncountableOrdinal := t2Space_firstUncountableOrdinal
  have hfoc : FiniteOpenChromaticSpace (Shrink.{0} FirstUncountableOrdinal) :=
    (finiteOpenChromaticSpace_congr eh.symm).mp finiteOpenChromaticSpace_firstUncountableOrdinal
  have hnc : ¬ CompactSpace (Shrink.{0} FirstUncountableOrdinal) := fun hc ↦
    not_compactSpace_firstUncountableOrdinal <|
      isCompact_univ_iff.mp (image_univ_of_surjective eh.surjective ▸
        (@isCompact_univ _ tX hc).image eh.continuous)
  exact ⟨Shrink.{0} FirstUncountableOrdinal, tX, eh.isEmbedding.t2Space, hfoc, hnc⟩

/-- There exists a Hausdorff topological space in `Type` with bounded cliques that is not compact,
witnessed via `FirstUncountableOrdinal`. -/
theorem exists_t2Space_boundedCliqueSpace_not_compactSpace :
    ∃ (X : Type) (tX : TopologicalSpace X),
      @T2Space X tX ∧ @BoundedCliqueSpace X tX ∧ ¬ @CompactSpace X tX := by
  obtain ⟨X, tX, hT2, hfoc, hnc⟩ := exists_t2Space_finiteOpenChromaticSpace_not_compactSpace
  let _ := tX; exact ⟨X, tX, hT2, inferInstance, hnc⟩

/-! ### 5. Sharpness of tail-freeness: cofinal closed orthogonality on $\omega_1$ -/

/-- The cofinal binary relation $(\{0\} \times (0, \omega_1)) \cup ((0, \omega_1) \times \{0\})$ on
`FirstUncountableOrdinal`. -/
def cofinalOrthogonalityFirstUncountableOrdinal :
    Set (FirstUncountableOrdinal × FirstUncountableOrdinal) :=
  ({zeroFirstUncountableOrdinal} ×ˢ Set.Ioi zeroFirstUncountableOrdinal) ∪
    (Set.Ioi zeroFirstUncountableOrdinal ×ˢ {zeroFirstUncountableOrdinal})
lemma cofinalOrthogonalityFirstUncountableOrdinal_def :
    cofinalOrthogonalityFirstUncountableOrdinal =
      ({zeroFirstUncountableOrdinal} ×ˢ Set.Ioi zeroFirstUncountableOrdinal) ∪
        (Set.Ioi zeroFirstUncountableOrdinal ×ˢ {zeroFirstUncountableOrdinal}) := by rfl
@[simp, grind =] theorem mem_cofinalOrthogonalityFirstUncountableOrdinal_iff
    {p : FirstUncountableOrdinal × FirstUncountableOrdinal} :
    p ∈ cofinalOrthogonalityFirstUncountableOrdinal ↔
      (p.1 = zeroFirstUncountableOrdinal ∧ zeroFirstUncountableOrdinal < p.2) ∨
        (zeroFirstUncountableOrdinal < p.1 ∧ p.2 = zeroFirstUncountableOrdinal) := by
  simp [cofinalOrthogonalityFirstUncountableOrdinal_def]

/-- `cofinalOrthogonalityFirstUncountableOrdinal` is a closed orthogonality relation on
`FirstUncountableOrdinal`. -/
theorem isClosedOrthogonality_cofinalOrthogonalityFirstUncountableOrdinal :
    IsClosedOrthogonality cofinalOrthogonalityFirstUncountableOrdinal := by
  have hclopen_zero : IsClopen ({zeroFirstUncountableOrdinal} : Set FirstUncountableOrdinal) := by
    rw [← Iic_zeroFirstUncountableOrdinal]
    exact isClopen_Iic_firstUncountableOrdinal zeroFirstUncountableOrdinal
  have hclosed_Ioi : IsClosed (Set.Ioi zeroFirstUncountableOrdinal) := by
    rw [← Set.compl_Iic]
    exact (isClopen_Iic_firstUncountableOrdinal zeroFirstUncountableOrdinal).2.isClosed_compl
  refine isClosedOrthogonality_iff.mpr ⟨?_, isOrthogonalityRel_iff.mpr ⟨?_, ?_⟩⟩
  · rw [cofinalOrthogonalityFirstUncountableOrdinal_def]
    exact (hclopen_zero.1.prod hclosed_Ioi).union (hclosed_Ioi.prod hclopen_zero.1)
  · intro x hx
    rcases mem_cofinalOrthogonalityFirstUncountableOrdinal_iff.mp hx with
      ⟨rfl, hlt⟩ | ⟨hlt, rfl⟩ <;> exact lt_irrefl zeroFirstUncountableOrdinal hlt
  · intro x y hxy
    rcases mem_cofinalOrthogonalityFirstUncountableOrdinal_iff.mp hxy with h1 | h2
    · exact mem_cofinalOrthogonalityFirstUncountableOrdinal_iff.mpr (Or.inr ⟨h1.2, h1.1⟩)
    · exact mem_cofinalOrthogonalityFirstUncountableOrdinal_iff.mpr (Or.inl ⟨h2.2, h2.1⟩)

/-- `cofinalOrthogonalityFirstUncountableOrdinal` is not order-bounded: for every
$\alpha < \omega_1$, there exists $\beta > \alpha$ related to $0$. -/
theorem forall_exists_gt_mem_cofinalOrthogonalityFirstUncountableOrdinal
    (α : FirstUncountableOrdinal) :
    ∃ β > α, (zeroFirstUncountableOrdinal, β) ∈ cofinalOrthogonalityFirstUncountableOrdinal := by
  let β : FirstUncountableOrdinal := ⟨Order.succ α.1, succ_lt_aleph_one_ord α⟩
  have hαβ : α < β := Order.lt_succ α.1
  exact ⟨β, hαβ, mem_cofinalOrthogonalityFirstUncountableOrdinal_iff.mpr
    (Or.inl ⟨rfl, (zeroFirstUncountableOrdinal_le α).trans_lt hαβ⟩)⟩

private lemma two_le_cliqueSupremum_cofinalOrthogonalityFirstUncountableOrdinal :
    (2 : ℕ∞) ≤ cliqueSupremum cofinalOrthogonalityFirstUncountableOrdinal := by
  obtain ⟨β, hzero_lt, hmem⟩ :=
    forall_exists_gt_mem_cofinalOrthogonalityFirstUncountableOrdinal zeroFirstUncountableOrdinal
  let A : Set FirstUncountableOrdinal := {zeroFirstUncountableOrdinal, β}
  have hA : IsRelClique cofinalOrthogonalityFirstUncountableOrdinal A := by
    rw [isRelClique_iff]; intro x hx y hy hne
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact False.elim (hne rfl)
    · exact hmem
    · exact isClosedOrthogonality_cofinalOrthogonalityFirstUncountableOrdinal.symm hmem
    · exact False.elim (hne rfl)
  calc (2 : ℕ∞) = A.encard := (Set.encard_pair hzero_lt.ne).symm
    _ ≤ cliqueSupremum cofinalOrthogonalityFirstUncountableOrdinal :=
      encard_le_cliqueSupremum_of_isRelClique hA

private lemma openChromaticNumber_cofinalOrthogonalityFirstUncountableOrdinal_le_two :
    openChromaticNumber cofinalOrthogonalityFirstUncountableOrdinal ≤ 2 := by
  let U₀ : Set FirstUncountableOrdinal := {zeroFirstUncountableOrdinal}
  let U₁ : Set FirstUncountableOrdinal := Set.Ioi zeroFirstUncountableOrdinal
  have hopen_zero : IsOpen U₀ := by
    change IsOpen ({zeroFirstUncountableOrdinal} : Set FirstUncountableOrdinal)
    rw [← Iic_zeroFirstUncountableOrdinal]
    exact (isClopen_Iic_firstUncountableOrdinal zeroFirstUncountableOrdinal).2
  let 𝒞 : Set (Set FirstUncountableOrdinal) := insert U₀ {U₁}
  have h𝒞_sub : 𝒞 ⊆ orthogonalityCov cofinalOrthogonalityFirstUncountableOrdinal := by
    intro U hU
    rcases mem_insert_iff.mp hU with rfl | hU₁
    · refine mem_orthogonalityCov_iff.mpr ⟨hopen_zero, disjoint_left.mpr ?_⟩
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hR
      have hx0 : x = zeroFirstUncountableOrdinal := hx
      have hy0 : y = zeroFirstUncountableOrdinal := hy
      subst hx0 hy0
      exact isClosedOrthogonality_cofinalOrthogonalityFirstUncountableOrdinal.irrefl
        zeroFirstUncountableOrdinal hR
    · rw [mem_singleton_iff.mp hU₁]
      refine mem_orthogonalityCov_iff.mpr ⟨isOpen_Ioi, disjoint_left.mpr ?_⟩
      rintro ⟨x, y⟩ ⟨hx, hy⟩ hR
      have hx_lt : zeroFirstUncountableOrdinal < x := hx
      have hy_lt : zeroFirstUncountableOrdinal < y := hy
      rcases mem_cofinalOrthogonalityFirstUncountableOrdinal_iff.mp hR with
        ⟨hx0, -⟩ | ⟨-, hy0⟩
      · exact lt_irrefl zeroFirstUncountableOrdinal ((hx0 : x = _) ▸ hx_lt)
      · exact lt_irrefl zeroFirstUncountableOrdinal ((hy0 : y = _) ▸ hy_lt)
  have h𝒞_cov : ⋃₀ 𝒞 = univ := eq_univ_iff_forall.mpr fun γ ↦ by
    rcases eq_zeroFirstUncountableOrdinal_or_pos γ with rfl | hlt
    · exact mem_sUnion.mpr ⟨U₀, mem_insert U₀ {U₁}, rfl⟩
    · exact mem_sUnion.mpr ⟨U₁, mem_insert_of_mem U₀ rfl, hlt⟩
  have hle_sInf : openChromaticNumber cofinalOrthogonalityFirstUncountableOrdinal ≤ 𝒞.encard := by
    rw [openChromaticNumber_def]; exact sInf_le ⟨𝒞, ⟨h𝒞_sub, h𝒞_cov⟩, rfl⟩
  have hle_two : 𝒞.encard ≤ 2 := by
    let S₁ : Set (Set FirstUncountableOrdinal) := {U₁}
    have hins : (insert U₀ S₁).encard ≤ S₁.encard + 1 := Set.encard_insert_le S₁ U₀
    have hsing : S₁.encard = 1 := Set.encard_singleton U₁
    exact hins.trans_eq ((congrArg (· + 1) hsing).trans one_add_one_eq_two)
  exact hle_sInf.trans hle_two

/-- The clique supremum of `cofinalOrthogonalityFirstUncountableOrdinal` equals $2$. -/
theorem cliqueSupremum_cofinalOrthogonalityFirstUncountableOrdinal :
    cliqueSupremum cofinalOrthogonalityFirstUncountableOrdinal = 2 :=
  le_antisymm ((cliqueSupremum_le_openChromaticNumber _).trans
    openChromaticNumber_cofinalOrthogonalityFirstUncountableOrdinal_le_two)
    two_le_cliqueSupremum_cofinalOrthogonalityFirstUncountableOrdinal

/-- The open chromatic number of `cofinalOrthogonalityFirstUncountableOrdinal` equals $2$. -/
theorem openChromaticNumber_cofinalOrthogonalityFirstUncountableOrdinal :
    openChromaticNumber cofinalOrthogonalityFirstUncountableOrdinal = 2 :=
  le_antisymm openChromaticNumber_cofinalOrthogonalityFirstUncountableOrdinal_le_two
    (two_le_cliqueSupremum_cofinalOrthogonalityFirstUncountableOrdinal.trans
      (cliqueSupremum_le_openChromaticNumber _))

end FirstUncountableOrdinal

end Papers.arxiv_2608_13320

end
