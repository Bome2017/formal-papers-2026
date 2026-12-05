module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Banáš, "Comeager hereditary
   families of compact sets are big", arXiv:2608.13523, https://arxiv.org/abs/2608.13523.
   Original paper copyright (c) 2026 Peter Banáš, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2608_13523.Preliminaries

import PaperLib.Topology.Hyperspace.CompactLimits
import PaperLib.Topology.Hyperspace.Polish
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Irrational

/-!
# Comeager Hereditary Families of Compact Sets Are Big

This module formalizes the Matheron–Zelený $\sigma$-ideal characterization of big families and the
main theorem from Peter Banáš, *"Comeager hereditary families of compact sets are big"*
(`arXiv:2608.13523`), under standard Lean axioms.

For a Polish space $X$ and its Vietoris compact hyperspace $\mathcal{K}(X)$
(`TopologicalSpace.Compacts X`), we first prove unconditionally that the upward closure of every
closed family in $\mathcal{K}(X)$ is closed, that the upward closure preserves the family
$\mathcal{H}$ (`stratumNowhereDenseCloseds`), and hence that a family
$\mathcal{A} \subseteq \mathcal{K}(X)$ is big (`IsBig`) if and only if its complement belongs to the
$\sigma$-ideal $\mathcal{H}^{\mathrm{ext}}$ (`stratumSigmaIdeal`). Using closedness and the Baire
property of upper cones $\uparrow K = \{L \in \mathcal{K}(X) : K \subseteq L\}$ (`upperCone`), we
then prove that every comeager hereditary family $\mathcal{I} \subseteq \mathcal{K}(X)$ has
complement in $\mathcal{H}^{\mathrm{ext}}$ and therefore contains a dense hereditary $G_\delta$
subset of $\mathcal{K}(X)$. Finally, we provide concrete non-vacuity and hypothesis-sharpness
witnesses on the uncountable Polish space $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2608_13523.upwardClosure`,
  `Papers.arxiv_2608_13523.isClosed_upwardClosure`,
  `Papers.arxiv_2608_13523.upwardClosure_mem_stratumNowhereDenseCloseds`:
  upward closure of families in $\mathcal{K}(X)$ and preservation of closedness and membership in
  $\mathcal{H}$ over Polish spaces.
- `Papers.arxiv_2608_13523.isBig_iff_compl_mem_stratumSigmaIdeal`,
  `Papers.arxiv_2608_13523.isBig_iff_univ_diff_mem_stratumSigmaIdeal`:
  the Matheron–Zelený ideal criterion $\mathcal{A}\text{ is big} \iff \mathcal{K}(X) \setminus
  \mathcal{A} \in \mathcal{H}^{\mathrm{ext}}$.
- `Papers.arxiv_2608_13523.upperCone`,
  `Papers.arxiv_2608_13523.compl_upperCone_eq_biUnion`,
  `Papers.arxiv_2608_13523.isClosed_upperCone`,
  `Papers.arxiv_2608_13523.polishSpace_upperCone`,
  `Papers.arxiv_2608_13523.baireSpace_upperCone`:
  upper cones $\uparrow K$ in $\mathcal{K}(X)$, their open-complement representation, closedness,
  Polishness, and Baire property.
- `Papers.arxiv_2608_13523.closure_hereditaryClosure_diff_seq_mem_stratumNowhereDenseCloseds`,
  `Papers.arxiv_2608_13523.subset_iUnion_hereditaryClosure_diff_of_isUpperSet_subset_iUnion`,
  `Papers.arxiv_2608_13523.compl_mem_stratumSigmaIdeal_of_mem_residual_of_isHereditary`:
  membership of the pieces $\overline{C_{r, s}}$ in $\mathcal{H}$, covering of upward-closed meager
  families by $\bigcup_{r, s} C_{r, s}$ via the Baire category theorem on $\uparrow K$, and
  membership $\mathcal{K}(X) \setminus \mathcal{I} \in \mathcal{H}^{\mathrm{ext}}$ for comeager
  hereditary $\mathcal{I}$.
- `Papers.arxiv_2608_13523.exists_dense_isHereditary_isGδ_subset`,
  `Papers.arxiv_2608_13523.isBig_of_mem_residual_of_isHereditary`,
  `Papers.arxiv_2608_13523.exists_dense_isLowerSet_isGδ_subset`,
  `Papers.arxiv_2608_13523.IsHereditary.isBig_iff_mem_residual`:
  main theorem establishing that every comeager hereditary family in $\mathcal{K}(X)$ contains a
  dense hereditary $G_\delta$ subset, together with the equivalence between bigness and
  comeagerness for hereditary families.
- `Papers.arxiv_2608_13523.realComeagerHereditaryNonGδWitness`,
  `Papers.arxiv_2608_13523.real_comeager_hereditary_not_isGδ_isBig_witness`,
  `Papers.arxiv_2608_13523.real_compl_range_singleton_mem_residual_and_not_isBig`,
  `Papers.arxiv_2608_13523.real_finiteStratum_one_isHereditary_and_not_isBig`:
  intended-domain non-vacuity and sharpness witnesses on $\mathbb{R}$.

## Source correspondence

- Source file: `comeager_hereditary_families_are_big.tex`
  - Section 1, Theorem 1.2 (`\label{thm:MZcriterion}`, lines 107–114):
    `upwardClosure`, `isClosed_upwardClosure`, `upwardClosure_mem_stratumNowhereDenseCloseds`,
    `isBig_iff_compl_mem_stratumSigmaIdeal`, `isBig_iff_univ_diff_mem_stratumSigmaIdeal`.
  - Section 3, Proof of Theorem 1.1 (`\label{eq:Hpieces}`, lines 276–345):
    `upperCone`, `compl_upperCone_eq_biUnion`, `isClosed_upperCone`, `polishSpace_upperCone`,
    `baireSpace_upperCone`, `closure_hereditaryClosure_diff_seq_mem_stratumNowhereDenseCloseds`,
    `subset_iUnion_hereditaryClosure_diff_of_isUpperSet_subset_iUnion`,
    `compl_mem_stratumSigmaIdeal_of_mem_residual_of_isHereditary`.
  - Section 1, Theorem 1.1 (`\label{thm:main}`, lines 77–81):
    `exists_dense_isHereditary_isGδ_subset`, `isBig_of_mem_residual_of_isHereditary`,
    `exists_dense_isLowerSet_isGδ_subset`, `IsHereditary.isBig_iff_mem_residual`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_2608_13523

/-! ### Part 1: Matheron–Zelený Ideal Criterion -/

section MatheronZelenyCriterion

variable {X : Type*} [TopologicalSpace X]

/-- The upward closure $\{L \in \mathcal{K}(X) : \exists K \in F,\; K \subseteq L\}$ of a family
$F \subseteq \mathcal{K}(X)$ under subset inclusion. -/
def upwardClosure (F : Set (Compacts X)) : Set (Compacts X) :=
  {L : Compacts X | ∃ K ∈ F, (K : Set X) ⊆ (L : Set X)}

/-- Definitional unfolding of `upwardClosure`. -/
lemma upwardClosure_def (F : Set (Compacts X)) :
    upwardClosure F = {L : Compacts X | ∃ K ∈ F, (K : Set X) ⊆ (L : Set X)} := by
  rfl

/-- Membership characterization for `upwardClosure`. -/
@[simp, grind =]
lemma mem_upwardClosure_iff {F : Set (Compacts X)} {L : Compacts X} :
    L ∈ upwardClosure F ↔ ∃ K ∈ F, (K : Set X) ⊆ (L : Set X) := by
  rfl

/-- `upwardClosure F` coincides with the order-theoretic `upperClosure F` in `Compacts X`. -/
theorem upwardClosure_eq_coe_upperClosure (F : Set (Compacts X)) :
    upwardClosure F = (upperClosure F : Set (Compacts X)) := by
  rfl

/-- Every family $F \subseteq \mathcal{K}(X)$ is contained in its upward closure. -/
theorem subset_upwardClosure (F : Set (Compacts X)) : F ⊆ upwardClosure F :=
  fun K hK ↦ mem_upwardClosure_iff.mpr ⟨K, hK, Set.Subset.rfl⟩

/-- The upward closure of any family $F \subseteq \mathcal{K}(X)$ is upward closed (`IsUpperSet`).
-/
theorem isUpperSet_upwardClosure (F : Set (Compacts X)) : IsUpperSet (upwardClosure F) := by
  intro L M hLM hL
  obtain ⟨K, hKF, hKL⟩ := mem_upwardClosure_iff.mp hL
  exact mem_upwardClosure_iff.mpr ⟨K, hKF, hKL.trans hLM⟩

/-- Monotonicity of `upwardClosure` with respect to subset inclusion. -/
theorem upwardClosure_mono {F₁ F₂ : Set (Compacts X)} (h : F₁ ⊆ F₂) :
    upwardClosure F₁ ⊆ upwardClosure F₂ := by
  intro L hL
  obtain ⟨K, hK, hKL⟩ := mem_upwardClosure_iff.mp hL
  exact mem_upwardClosure_iff.mpr ⟨K, h hK, hKL⟩

/-- The complement of `upwardClosure F` is a hereditary family in $\mathcal{K}(X)$. -/
theorem isHereditary_compl_upwardClosure (F : Set (Compacts X)) :
    IsHereditary (upwardClosure F)ᶜ := by
  rw [isHereditary_iff]
  rintro K L hKL hL hK
  obtain ⟨M, hMF, hMK⟩ := mem_upwardClosure_iff.mp hK
  exact hL (mem_upwardClosure_iff.mpr ⟨M, hMF, hMK.trans hKL⟩)

/-- Over a Polish space $X$, if $F \subseteq \mathcal{K}(X)$ is closed in the Vietoris topology,
then its upward closure is closed in $\mathcal{K}(X)$. -/
theorem isClosed_upwardClosure [PolishSpace X] {F : Set (Compacts X)} (hF : IsClosed F) :
    IsClosed (upwardClosure F) := by
  refine IsSeqClosed.isClosed fun Lseq L hLseq hL_lim ↦ ?_
  choose Kseq hKseqF hKseq_sub using fun j ↦ mem_upwardClosure_iff.mp (hLseq j)
  have htail_compact : IsCompact (L.tailUnion Lseq 0) :=
    Compacts.isCompact_tailUnion hL_lim 0
  have h𝒦_seq : IsSeqCompact {K : Compacts X | (K : Set X) ⊆ L.tailUnion Lseq 0} :=
    (Compacts.isCompact_subsets_of_isCompact htail_compact).isSeqCompact
  have hKseq_mem : ∀ j, Kseq j ∈ {K : Compacts X | (K : Set X) ⊆ L.tailUnion Lseq 0} :=
    fun j ↦ (hKseq_sub j).trans (Compacts.subset_tailUnion_of_le L Lseq (Nat.zero_le j))
  obtain ⟨K, -, φ, hφ, hK_lim⟩ := h𝒦_seq hKseq_mem
  have hKF : K ∈ F :=
    hF.mem_of_tendsto hK_lim (Eventually.of_forall fun j ↦ hKseqF (φ j))
  have hKL : (K : Set X) ⊆ (L : Set X) := by
    calc
      (K : Set X) ⊆ seqSetLiminf (fun j ↦ (Kseq (φ j) : Set X)) :=
        Compacts.subset_seqSetLiminf_of_tendsto hK_lim
      _ ⊆ seqSetLiminf (fun j ↦ (Lseq (φ j) : Set X)) :=
        seqSetLiminf_mono (Eventually.of_forall fun j ↦ hKseq_sub (φ j))
      _ ⊆ seqSetLimsup (fun j ↦ (Lseq (φ j) : Set X)) :=
        seqSetLiminf_subset_seqSetLimsup _
      _ ⊆ (L : Set X) :=
        Compacts.seqSetLimsup_subset_of_tendsto (hL_lim.comp hφ.tendsto_atTop)
  exact ⟨K, hKF, hKL⟩

private def finsetPointSup {k : ℕ} (S : Finset (Fin k)) (z : Fin k → X) : Compacts X :=
  S.sup fun i ↦ ({z i} : Compacts X)

private lemma coe_finsetPointSup {k : ℕ} (S : Finset (Fin k)) (z : Fin k → X) :
    (finsetPointSup S z : Set X) = z '' (S : Set (Fin k)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [finsetPointSup]
  | insert a s ha ih =>
    simp only [finsetPointSup, Finset.sup_insert, Compacts.coe_sup, Compacts.coe_singleton,
      Finset.coe_insert, Set.image_insert_eq]
    rw [Set.singleton_union]
    exact congrArg (insert (z a)) ih

private lemma continuous_finsetPointSup {k : ℕ} (S : Finset (Fin k)) :
    Continuous (finsetPointSup (X := X) S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : finsetPointSup (X := X) (∅ : Finset (Fin k)) = fun _ ↦ (⊥ : Compacts X) := by
      ext1 z
      simp [finsetPointSup]
    rw [heq]
    exact continuous_const
  | insert a s ha ih =>
    have heq : finsetPointSup (X := X) (insert a s) =
        fun z : Fin k → X ↦ ({z a} : Compacts X) ⊔ finsetPointSup s z := by
      ext1 z
      simp [finsetPointSup]
    rw [heq]
    exact (Compacts.continuous_singleton.comp (continuous_apply a)).sup ih

private lemma finsetPointSup_mem_finiteStratum {k : ℕ} (S : Finset (Fin k)) (z : Fin k → X) :
    finsetPointSup S z ∈ Compacts.finiteStratum X S.card := by
  rw [Compacts.mem_finiteStratum_iff, coe_finsetPointSup]
  refine ⟨S.finite_toSet.image z, ?_⟩
  calc
    (z '' (S : Set (Fin k))).ncard ≤ (S : Set (Fin k)).ncard := Set.ncard_image_le S.finite_toSet
    _ = S.card := Set.ncard_coe_finset S

private lemma exists_interior_nonempty_of_isOpen_subset_biUnion_isClosed
    {Y α : Type*} [TopologicalSpace Y] {T : Finset α} {C : α → Set Y} {W : Set Y}
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hC : ∀ a ∈ T, IsClosed (C a))
    (hcov : W ⊆ ⋃ a ∈ T, C a) :
    ∃ a ∈ T, (interior (C a)).Nonempty := by
  classical
  induction T using Finset.cons_induction generalizing W with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.subset_empty_iff] at hcov
    exact absurd hcov hW_ne.ne_empty
  | cons a s ha ih =>
    by_cases hWa : W ⊆ C a
    · exact ⟨a, Finset.mem_cons_self a s, hW_ne.mono (interior_maximal hWa hW_open)⟩
    · have hW'_open : IsOpen (W \ C a) := hW_open.sdiff (hC a (Finset.mem_cons_self a s))
      have hW'_ne : (W \ C a).Nonempty := by
        obtain ⟨y, hyW, hyCa⟩ := Set.not_subset.mp hWa
        exact ⟨y, hyW, hyCa⟩
      have hW'_cov : W \ C a ⊆ ⋃ b ∈ s, C b := by
        intro y ⟨hyW, hyCa⟩
        obtain ⟨b, hb_mem, hyCb⟩ := Set.mem_iUnion₂.mp (hcov hyW)
        rcases Finset.mem_cons.mp hb_mem with rfl | hbs
        · exact absurd hyCb hyCa
        · exact Set.mem_biUnion hbs hyCb
      obtain ⟨b, hbs, hb_int⟩ :=
        ih hW'_open hW'_ne (fun b hb ↦ hC b (Finset.mem_cons_of_mem hb)) hW'_cov
      exact ⟨b, Finset.mem_cons_of_mem hbs, hb_int⟩

private lemma interior_preimage_finiteStratum_nonempty_of_mem_interior_finsetPointSup
    {k : ℕ} {F : Set (Compacts X)} {U : Fin k → Set X}
    (hU_open : ∀ i, IsOpen (U i)) (hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    {S : Finset (Fin k)} {y₀ : ∀ i : Fin k, U i}
    (hy₀_int :
      y₀ ∈ interior {y : ∀ i : Fin k, U i | finsetPointSup S (fun i ↦ (y i).1) ∈ F}) :
    (interior (((↑) : Compacts.finiteStratum X S.card → Compacts X) ⁻¹' F)).Nonempty := by
  classical
  let valVec : (∀ i : Fin k, U i) → Fin k → X := fun y i ↦ (y i).1
  let C : Set (∀ i : Fin k, U i) := {y | finsetPointSup S (valVec y) ∈ F}
  obtain ⟨J, Wsub, hWsub_open_mem, hWsub_pi⟩ :=
    isOpen_pi_iff.mp (isOpen_interior : IsOpen (interior C)) y₀ hy₀_int
  let W' : ∀ i : Fin k, Set (U i) := fun i ↦ if i ∈ J then Wsub i else Set.univ
  have hW'_open : ∀ i, IsOpen (W' i) := fun i ↦ by
    dsimp only [W']
    split_ifs with hi
    · exact (hWsub_open_mem i hi).1
    · exact isOpen_univ
  have hy₀W' : ∀ i, y₀ i ∈ W' i := fun i ↦ by
    dsimp only [W']
    split_ifs with hi
    · exact (hWsub_open_mem i hi).2
    · exact Set.mem_univ _
  let V : Fin k → Set X := fun i ↦ Subtype.val '' W' i
  have hV_open : ∀ i, IsOpen (V i) := fun i ↦
    (hU_open i).isOpenEmbedding_subtypeVal.isOpenMap (W' i) (hW'_open i)
  have hy₀V : ∀ i, (y₀ i).1 ∈ V i := fun i ↦ ⟨y₀ i, hy₀W' i, rfl⟩
  have hV_sub_U : ∀ i, V i ⊆ U i := by
    rintro i _ ⟨u, -, rfl⟩
    exact u.2
  have hV_disj : Pairwise fun i j ↦ Disjoint (V i) (V j) := fun i j hij ↦
    (hU_disj hij).mono (hV_sub_U i) (hV_sub_U j)
  have hV_to_F : ∀ z : Fin k → X, (∀ i ∈ S, z i ∈ V i) → finsetPointSup S z ∈ F := by
    intro z hzV
    let z' : Fin k → X := fun i ↦ if i ∈ S then z i else (y₀ i).1
    have hz'V : ∀ i, ∃ w : U i, w ∈ W' i ∧ w.1 = z' i := by
      intro i
      dsimp only [z']
      split_ifs with hi
      · exact hzV i hi
      · exact hy₀V i
    choose w hwW' hw_eq using hz'V
    have hw_J : w ∈ (J : Set (Fin k)).pi Wsub := by
      intro i hiJ
      have hiJ' : i ∈ J := hiJ
      have hw_i : w i ∈ W' i := hwW' i
      simpa [W', hiJ'] using hw_i
    have hw_C : w ∈ C := interior_subset (hWsub_pi hw_J)
    have hsup_eq : finsetPointSup S (valVec w) = finsetPointSup S z := by
      refine Finset.sup_congr rfl fun i hiS ↦ ?_
      change ({(w i).1} : Compacts X) = {z i}
      rw [hw_eq i]
      simp [z', hiS]
    exact hsup_eq ▸ hw_C
  let 𝒱 : Set (Compacts X) :=
    {K : Compacts X | (K : Set X) ⊆ ⋃ i ∈ S, V i} ∩
      ⋂ i ∈ S, {K : Compacts X | ((K : Set X) ∩ V i).Nonempty}
  have h𝒱_open : IsOpen 𝒱 :=
    (Compacts.isOpen_subsets_of_isOpen (isOpen_biUnion fun i _ ↦ hV_open i)).inter
      (S.finite_toSet.isOpen_biInter fun i _ ↦ Compacts.isOpen_inter_nonempty_of_isOpen (hV_open i))
  let K₀ : Compacts X := finsetPointSup S (valVec y₀)
  have hK₀_Pm : K₀ ∈ Compacts.finiteStratum X S.card :=
    finsetPointSup_mem_finiteStratum S (valVec y₀)
  have hK₀_𝒱 : K₀ ∈ 𝒱 := by
    refine ⟨?_, Set.mem_iInter₂.mpr fun i hiS ↦ ?_⟩
    · change (finsetPointSup S (valVec y₀) : Set X) ⊆ ⋃ i ∈ S, V i
      rw [coe_finsetPointSup]
      rintro _ ⟨i, hiS, rfl⟩
      exact Set.mem_biUnion hiS (hy₀V i)
    · change ((finsetPointSup S (valVec y₀) : Set X) ∩ V i).Nonempty
      rw [coe_finsetPointSup]
      exact ⟨(y₀ i).1, ⟨i, hiS, rfl⟩, hy₀V i⟩
  have h𝒱Pm_sub_F :
      (((↑) : Compacts.finiteStratum X S.card → Compacts X) ⁻¹' 𝒱) ⊆
        (((↑) : Compacts.finiteStratum X S.card → Compacts X) ⁻¹' F) := by
    intro q ⟨hq_sub, hq_hit⟩
    let K : Compacts X := q.1
    have hK_hit : ∀ i : Fin k, ∃ z : X, i ∈ S → z ∈ (K : Set X) ∧ z ∈ V i := by
      intro i
      by_cases hiS : i ∈ S
      · obtain ⟨z, hzK, hzV⟩ := Set.mem_iInter₂.mp hq_hit i hiS
        exact ⟨z, fun _ ↦ ⟨hzK, hzV⟩⟩
      · exact ⟨(y₀ i).1, fun h ↦ absurd h hiS⟩
    choose z hz using hK_hit
    have hz_inj : Set.InjOn z (S : Set (Fin k)) := by
      intro i hiS j hjS hij
      by_contra hne
      exact Set.disjoint_left.mp (hV_disj hne) (hz i hiS).2 (hij ▸ (hz j hjS).2)
    have himg_sub : z '' (S : Set (Fin k)) ⊆ (K : Set X) := by
      rintro _ ⟨i, hiS, rfl⟩
      exact (hz i hiS).1
    have hK_encard : (K : Set X).encard ≤ (z '' (S : Set (Fin k))).encard := by
      have hS_encard : (S : Set (Fin k)).encard = (S.card : ℕ∞) := by
        rw [← S.finite_toSet.cast_ncard_eq, Set.ncard_coe_finset]
      rw [hz_inj.encard_image, hS_encard]
      exact mem_finiteStratum_iff_encard_le.mp q.2
    have hK_eq : finsetPointSup S z = K := by
      apply Compacts.ext
      rw [coe_finsetPointSup]
      exact (S.finite_toSet.image z).eq_of_subset_of_encard_le himg_sub hK_encard
    change K ∈ F
    rw [← hK_eq]
    exact hV_to_F z fun i hiS ↦ (hz i hiS).2
  exact ⟨⟨K₀, hK₀_Pm⟩,
    interior_maximal h𝒱Pm_sub_F (h𝒱_open.preimage continuous_subtype_val) hK₀_𝒱⟩

/-- Over a Polish space $X$, the upward closure preserves membership in the family $\mathcal{H}$
(`stratumNowhereDenseCloseds`): if $F \in \mathcal{H}$, then $\mathrm{upwardClosure}(F) \in
\mathcal{H}$. -/
theorem upwardClosure_mem_stratumNowhereDenseCloseds [PolishSpace X] {F : Set (Compacts X)}
    (hF : F ∈ stratumNowhereDenseCloseds X) :
    upwardClosure F ∈ stratumNowhereDenseCloseds X := by
  classical
  have hF_closed : IsClosed F := (mem_stratumNowhereDenseCloseds_iff.mp hF).1
  have hF_nd : ∀ m : ℕ, 1 ≤ m →
      interior (((↑) : Compacts.finiteStratum X m → Compacts X) ⁻¹' F) = ∅ :=
    (mem_stratumNowhereDenseCloseds_iff_interior_preimage_eq_empty.mp hF).2
  have hbot_notMem : (⊥ : Compacts X) ∉ F := notMem_bot_of_mem_stratumNowhereDenseCloseds hF
  rw [mem_stratumNowhereDenseCloseds_iff_interior_preimage_eq_empty]
  refine ⟨isClosed_upwardClosure hF_closed,
    fun n hn ↦ Set.eq_empty_iff_forall_notMem.mpr fun p₀ hp₀ ↦ ?_⟩
  let Pn : Set (Compacts X) := Compacts.finiteStratum X n
  obtain ⟨𝒪, h𝒪_open, h𝒪_eq⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior (((↑) : Pn → Compacts X) ⁻¹' upwardClosure F)))
  let L : Compacts X := p₀.1
  have hL_Pn : L ∈ Pn := p₀.2
  have hL_𝒪 : L ∈ 𝒪 := by
    have hp₀_pre : p₀ ∈ ((↑) : Pn → Compacts X) ⁻¹' 𝒪 := by rwa [h𝒪_eq]
    exact hp₀_pre
  have h𝒪Pn_sub : ∀ M : Compacts X, M ∈ 𝒪 → M ∈ Pn → M ∈ upwardClosure F := by
    intro M hM𝒪 hMPn
    have hM_pre : (⟨M, hMPn⟩ : Pn) ∈ ((↑) : Pn → Compacts X) ⁻¹' 𝒪 := hM𝒪
    rw [h𝒪_eq] at hM_pre
    exact interior_subset (s := ((↑) : Pn → Compacts X) ⁻¹' upwardClosure F) hM_pre
  obtain ⟨hL_fin, hL_ncard⟩ := Compacts.mem_finiteStratum_iff.mp hL_Pn
  obtain ⟨k, x, hx_inj, hx_range⟩ := hL_fin.fin_param
  have hk_card : (L : Set X).ncard = k := by
    rw [← hx_range, Set.ncard_range_of_injective hx_inj, Nat.card_fin]
  have hk_le_n : k ≤ n := hk_card ▸ hL_ncard
  have hx_sup_eq_L : finsetPointSup Finset.univ x = L := by
    apply Compacts.ext
    rw [coe_finsetPointSup, Finset.coe_univ, Set.image_univ, hx_range]
  have hx_mem_pre : x ∈ finsetPointSup (X := X) Finset.univ ⁻¹' 𝒪 := by
    change finsetPointSup Finset.univ x ∈ 𝒪
    rwa [hx_sup_eq_L]
  obtain ⟨I, G, hG_open_mem, hG_pi_sub⟩ :=
    isOpen_pi_iff.mp (h𝒪_open.preimage (continuous_finsetPointSup Finset.univ)) x hx_mem_pre
  obtain ⟨U₀, hU₀, hU₀_disj⟩ := (Set.finite_range x).t2_separation
  let U : Fin k → Set X := fun i ↦ (if i ∈ I then G i else Set.univ) ∩ U₀ (x i)
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ by
    refine IsOpen.inter ?_ (hU₀ (x i)).2
    split_ifs with hi
    · exact (hG_open_mem i hi).1
    · exact isOpen_univ
  have hxU : ∀ i, x i ∈ U i := fun i ↦ by
    refine ⟨?_, (hU₀ (x i)).1⟩
    split_ifs with hi
    · exact (hG_open_mem i hi).2
    · exact Set.mem_univ _
  have hU_disj : Pairwise fun i j ↦ Disjoint (U i) (U j) := by
    intro i j hij
    have hdisj₀ : Disjoint (U₀ (x i)) (U₀ (x j)) :=
      hU₀_disj (Set.mem_range_self i) (Set.mem_range_self j) (hx_inj.ne hij)
    exact hdisj₀.mono Set.inter_subset_right Set.inter_subset_right
  let P := ∀ i : Fin k, U i
  let valVec : P → Fin k → X := fun y i ↦ (y i).1
  have hvalVec_cont : Continuous valVec :=
    continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)
  let C : Finset (Fin k) → Set P := fun S ↦ {y : P | finsetPointSup S (valVec y) ∈ F}
  have hC_closed : ∀ S, IsClosed (C S) := fun S ↦
    hF_closed.preimage ((continuous_finsetPointSup S).comp hvalVec_cont)
  let T : Finset (Finset (Fin k)) := Finset.univ.filter Finset.Nonempty
  have hP_ne : (Set.univ : Set P).Nonempty := ⟨fun i ↦ ⟨x i, hxU i⟩, Set.mem_univ _⟩
  have hP_cov : (Set.univ : Set P) ⊆ ⋃ S ∈ T, C S := by
    intro y _
    have hy_pi : valVec y ∈ (I : Set (Fin k)).pi G := by
      intro i hi
      have hiI : i ∈ I := hi
      have hyU : (y i).1 ∈ (if i ∈ I then G i else Set.univ) := (y i).2.1
      simpa [valVec, hiI] using hyU
    have hy_𝒪 : finsetPointSup Finset.univ (valVec y) ∈ 𝒪 := hG_pi_sub hy_pi
    have hy_Pn : finsetPointSup Finset.univ (valVec y) ∈ Pn := by
      refine finiteStratum_mono ?_ (finsetPointSup_mem_finiteStratum Finset.univ (valVec y))
      simpa using hk_le_n
    obtain ⟨K, hKF, hK_sub⟩ := mem_upwardClosure_iff.mp (h𝒪Pn_sub _ hy_𝒪 hy_Pn)
    rw [coe_finsetPointSup, Finset.coe_univ, Set.image_univ] at hK_sub
    let S : Finset (Fin k) := Finset.univ.filter fun i ↦ valVec y i ∈ (K : Set X)
    have hS_eq_K : finsetPointSup S (valVec y) = K := by
      apply Compacts.ext
      rw [coe_finsetPointSup]
      ext z
      simp only [Set.mem_image, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun hzK ↦ ?_⟩
      · rintro ⟨i, hiK, rfl⟩
        exact hiK
      · obtain ⟨i, rfl⟩ := hK_sub hzK
        exact ⟨i, hzK, rfl⟩
    have hS_ne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hS_empty
      have hbot_eq : finsetPointSup S (valVec y) = ⊥ := by simp [finsetPointSup, hS_empty]
      exact hbot_notMem (hbot_eq ▸ hS_eq_K ▸ hKF)
    have hy_CS : y ∈ C S := by
      change finsetPointSup S (valVec y) ∈ F
      rwa [hS_eq_K]
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS_ne⟩) hy_CS
  obtain ⟨S, hST, y₀, hy₀_int⟩ :=
    exists_interior_nonempty_of_isOpen_subset_biUnion_isClosed
      isOpen_univ hP_ne (fun S _ ↦ hC_closed S) hP_cov
  have hS_ne : S.Nonempty := (Finset.mem_filter.mp hST).2
  have hint_ne :
      (interior (((↑) : Compacts.finiteStratum X S.card → Compacts X) ⁻¹' F)).Nonempty :=
    interior_preimage_finiteStratum_nonempty_of_mem_interior_finsetPointSup
      hU_open hU_disj hy₀_int
  exact hint_ne.ne_empty (hF_nd S.card (Finset.one_le_card.mpr hS_ne))

/-- **Matheron–Zelený ideal criterion**: over a Polish space $X$, a family
$\mathcal{A} \subseteq \mathcal{K}(X)$ is big (`IsBig`) if and only if its complement belongs to
the $\sigma$-ideal $\mathcal{H}^{\mathrm{ext}}$ (`stratumSigmaIdeal X`). -/
theorem isBig_iff_compl_mem_stratumSigmaIdeal [PolishSpace X] {𝒜 : Set (Compacts X)} :
    IsBig 𝒜 ↔ 𝒜ᶜ ∈ stratumSigmaIdeal X := by
  constructor
  · intro h𝒜
    obtain ⟨𝒢, h𝒢𝒜, h𝒢_dense, h𝒢_her, h𝒢_Gδ⟩ := isBig_iff.mp h𝒜
    obtain ⟨O, hO_open, h𝒢_eq⟩ := isGδ_iff_eq_iInter_nat.mp h𝒢_Gδ
    let E : ℕ → Set (Compacts X) := fun m ↦ (O m)ᶜ
    rw [mem_stratumSigmaIdeal_iff]
    refine ⟨E, fun m ↦ ?_, ?_⟩
    · rw [mem_stratumNowhereDenseCloseds_iff]
      refine ⟨(hO_open m).isClosed_compl, fun n hn ↦ ?_⟩
      let Pn : Set (Compacts X) := Compacts.finiteStratum X n
      have hcompl_eq :
          (((↑) : Pn → Compacts X) ⁻¹' E m)ᶜ = ((↑) : Pn → Compacts X) ⁻¹' O m := by
        ext p
        simp [E]
      refine (isClosed_isNowhereDense_iff_compl.mpr ⟨?_, ?_⟩).2
      · rw [hcompl_eq]
        exact (hO_open m).preimage continuous_subtype_val
      · rw [hcompl_eq]
        have h𝒢_sub_Om : 𝒢 ⊆ O m := h𝒢_eq ▸ Set.iInter_subset O m
        have h𝒢_dense_Pn : Dense (((↑) : Pn → Compacts X) ⁻¹' 𝒢) := by
          rw [Subtype.dense_iff, Subtype.image_preimage_coe, Set.inter_comm,
            ← finiteStratum_inter_closure_eq h𝒢_her hn, h𝒢_dense.closure_eq, Set.inter_univ]
        exact h𝒢_dense_Pn.mono (Set.preimage_mono h𝒢_sub_Om)
    · calc
        𝒜ᶜ ⊆ 𝒢ᶜ := Set.compl_subset_compl.mpr h𝒢𝒜
        _ = (⋂ m, O m)ᶜ := by rw [h𝒢_eq]
        _ = ⋃ m, E m := Set.compl_iInter O
  · intro h𝒜c
    obtain ⟨F, hF_mem, h𝒜c_sub⟩ := mem_stratumSigmaIdeal_iff.mp h𝒜c
    let F' : ℕ → Set (Compacts X) := fun m ↦ upwardClosure (F m)
    have hF'_mem : ∀ m, F' m ∈ stratumNowhereDenseCloseds X :=
      fun m ↦ upwardClosure_mem_stratumNowhereDenseCloseds (hF_mem m)
    have hF'_closed : ∀ m, IsClosed (F' m) :=
      fun m ↦ (mem_stratumNowhereDenseCloseds_iff.mp (hF'_mem m)).1
    let 𝒢 : Set (Compacts X) := ⋂ m, (F' m)ᶜ
    rw [isBig_iff]
    refine ⟨𝒢, ?_, ?_, ?_, ?_⟩
    · have hcov : 𝒜ᶜ ⊆ ⋃ m, F' m :=
        h𝒜c_sub.trans (Set.iUnion_mono fun m ↦ subset_upwardClosure (F m))
      calc
        𝒢 = (⋃ m, F' m)ᶜ := (Set.compl_iUnion F').symm
        _ ⊆ (𝒜ᶜ)ᶜ := Set.compl_subset_compl.mpr hcov
        _ = 𝒜 := compl_compl 𝒜
    · have hPn_sub : ∀ n : ℕ, 1 ≤ n → Compacts.finiteStratum X n ⊆ closure 𝒢 := by
        intro n hn
        let Pn : Set (Compacts X) := Compacts.finiteStratum X n
        have : PolishSpace Pn := (isClosed_finiteStratum_of_polishSpace n).polishSpace
        have hopen_Pn : ∀ m, IsOpen (((↑) : Pn → Compacts X) ⁻¹' (F' m)ᶜ) :=
          fun m ↦ (hF'_closed m).isOpen_compl.preimage continuous_subtype_val
        have hdense_Pn : ∀ m, Dense (((↑) : Pn → Compacts X) ⁻¹' (F' m)ᶜ) := by
          intro m
          have hcl_Pn : IsClosed (((↑) : Pn → Compacts X) ⁻¹' F' m) :=
            (hF'_closed m).preimage continuous_subtype_val
          have hnd_Pn : IsNowhereDense (((↑) : Pn → Compacts X) ⁻¹' F' m) :=
            (mem_stratumNowhereDenseCloseds_iff.mp (hF'_mem m)).2 n hn
          exact (isClosed_isNowhereDense_iff_compl.mp ⟨hcl_Pn, hnd_Pn⟩).2
        have hd_inter : Dense (((↑) : Pn → Compacts X) ⁻¹' 𝒢) := by
          change Dense (((↑) : Pn → Compacts X) ⁻¹' ⋂ m, (F' m)ᶜ)
          rw [Set.preimage_iInter]
          exact dense_iInter_of_isOpen hopen_Pn hdense_Pn
        rw [Subtype.dense_iff, Subtype.image_preimage_coe] at hd_inter
        exact hd_inter.trans (closure_mono Set.inter_subset_right)
      have hbiUnion_sub :
          (⋃ (n : ℕ) (_ : 1 ≤ n), Compacts.finiteStratum X n) ⊆ closure 𝒢 :=
        Set.iUnion₂_subset hPn_sub
      exact dense_closure.mp ((dense_biUnion_finiteStratum (X := X)).mono hbiUnion_sub)
    · exact isHereditary_iInter fun m ↦ isHereditary_compl_upwardClosure (F m)
    · exact IsGδ.iInter_of_isOpen fun m ↦ (hF'_closed m).isOpen_compl

/-- Set-difference form of the Matheron–Zelený ideal criterion: over a Polish space $X$,
$\mathcal{A} \subseteq \mathcal{K}(X)$ is big if and only if
$\mathcal{K}(X) \setminus \mathcal{A} \in \mathcal{H}^{\mathrm{ext}}$. -/
theorem isBig_iff_univ_diff_mem_stratumSigmaIdeal [PolishSpace X] {𝒜 : Set (Compacts X)} :
    IsBig 𝒜 ↔ Set.univ \ 𝒜 ∈ stratumSigmaIdeal X := by
  rw [← compl_eq_univ_sdiff, isBig_iff_compl_mem_stratumSigmaIdeal]

end MatheronZelenyCriterion

/-! ### Part 2: Upper Cones and Proof of the Main Theorem -/

section UpperConesAndMainTheorem

variable {X : Type*} [TopologicalSpace X]

/-- The upper cone $\uparrow K = \{L \in \mathcal{K}(X) : K \subseteq L\}$ of a compact set
$K \in \mathcal{K}(X)$ in the Vietoris hyperspace. -/
def upperCone (K : Compacts X) : Set (Compacts X) :=
  {L : Compacts X | (K : Set X) ⊆ (L : Set X)}

/-- Definitional unfolding of `upperCone`. -/
lemma upperCone_def (K : Compacts X) :
    upperCone K = {L : Compacts X | (K : Set X) ⊆ (L : Set X)} := by
  rfl

/-- Membership characterization for `upperCone`. -/
@[simp, grind =]
lemma mem_upperCone_iff {K L : Compacts X} :
    L ∈ upperCone K ↔ (K : Set X) ⊆ (L : Set X) := by
  rfl

/-- `upperCone K` coincides with the principal upper ray `Set.Ici K` in `Compacts X`. -/
theorem upperCone_eq_Ici (K : Compacts X) : upperCone K = Set.Ici K := by
  rfl

/-- Every compact set $K \in \mathcal{K}(X)$ belongs to its own upper cone $\uparrow K$. -/
theorem self_mem_upperCone (K : Compacts X) : K ∈ upperCone K := by
  rw [mem_upperCone_iff]

/-- The upper cone $\uparrow K$ is always nonempty. -/
theorem upperCone_nonempty (K : Compacts X) : (upperCone K).Nonempty :=
  ⟨K, self_mem_upperCone K⟩

/-- The upper cone $\uparrow K$ is upward closed (`IsUpperSet`). -/
theorem isUpperSet_upperCone (K : Compacts X) : IsUpperSet (upperCone K) := by
  intro L M hLM hKL
  rw [mem_upperCone_iff] at hKL ⊢
  exact hKL.trans hLM

/-- Open-complement decomposition of $\uparrow K$:
$\mathcal{K}(X) \setminus \uparrow K = \bigcup_{x \in K} \{L \in \mathcal{K}(X) : L \subseteq X
\setminus \{x\}\}$. -/
theorem compl_upperCone_eq_biUnion (K : Compacts X) :
    (upperCone K)ᶜ = ⋃ x ∈ (K : Set X), {L : Compacts X | (L : Set X) ⊆ ({x} : Set X)ᶜ} := by
  ext L
  rw [Set.mem_compl_iff, mem_upperCone_iff, Set.not_subset]
  simp [Set.subset_compl_singleton_iff]

/-- Over any $T_1$ space $X$ (in particular over any Polish space $X$), every upper cone
$\uparrow K$ is closed in $\mathcal{K}(X)$. -/
theorem isClosed_upperCone [T1Space X] (K : Compacts X) : IsClosed (upperCone K) := by
  rw [← isOpen_compl_iff, compl_upperCone_eq_biUnion]
  exact isOpen_biUnion fun x _ ↦ Compacts.isOpen_subsets_of_isOpen isClosed_singleton.isOpen_compl

/-- Over a Polish space $X$, every upper cone $\uparrow K \subseteq \mathcal{K}(X)$ is a Polish
space in the subspace topology. -/
theorem polishSpace_upperCone [PolishSpace X] (K : Compacts X) : PolishSpace (upperCone K) :=
  (isClosed_upperCone K).polishSpace

/-- Over a Polish space $X$, every upper cone $\uparrow K \subseteq \mathcal{K}(X)$ is a Baire
space in the subspace topology. -/
theorem baireSpace_upperCone [PolishSpace X] (K : Compacts X) : BaireSpace (upperCone K) := by
  have : PolishSpace (upperCone K) := polishSpace_upperCone K
  infer_instance

/-- Over a Polish space $X$, for any sequence $(O_s)_{s \in \mathbb{N}}$ of open sets in
$\mathcal{K}(X)$ and any sequence $(F_r)_{r \in \mathbb{N}}$ of closed nowhere dense sets in
$\mathcal{K}(X)$, the closure of $C_{r, s} = \downarrow O_s \setminus \downarrow(O_s \setminus F_r)$
belongs to $\mathcal{H}$ for all $r, s \in \mathbb{N}$. -/
theorem closure_hereditaryClosure_diff_seq_mem_stratumNowhereDenseCloseds [PolishSpace X]
    {O F : ℕ → Set (Compacts X)} (hO : ∀ s, IsOpen (O s))
    (hF : ∀ r, IsClosed (F r) ∧ IsNowhereDense (F r)) (r s : ℕ) :
    closure (hereditaryClosure (O s) \ hereditaryClosure (O s \ F r)) ∈
      stratumNowhereDenseCloseds X :=
  closure_hereditaryClosure_diff_mem_stratumNowhereDenseCloseds (hO s) (hF r).1 (hF r).2

/-- Over a Polish space $X$, if $(O_s)_{s \in \mathbb{N}}$ forms a countable topological basis for
$\mathcal{K}(X)$, $(F_r)_{r \in \mathbb{N}}$ are closed nowhere dense sets in $\mathcal{K}(X)$, and
$B \subseteq \mathcal{K}(X)$ is upward closed with $B \subseteq \bigcup_{r \in \mathbb{N}} F_r$,
then $B \subseteq \bigcup_{r, s \in \mathbb{N}} (\downarrow O_s \setminus
\downarrow(O_s \setminus F_r))$. -/
theorem subset_iUnion_hereditaryClosure_diff_of_isUpperSet_subset_iUnion [PolishSpace X]
    {O F : ℕ → Set (Compacts X)} {B : Set (Compacts X)}
    (hO_basis : IsTopologicalBasis (Set.range O))
    (hF : ∀ r, IsClosed (F r) ∧ IsNowhereDense (F r))
    (hB_upper : IsUpperSet B) (hB_cov : B ⊆ ⋃ r, F r) :
    B ⊆ ⋃ (r : ℕ) (s : ℕ), (hereditaryClosure (O s) \ hereditaryClosure (O s \ F r)) := by
  intro K hKB
  have : BaireSpace (upperCone K) := baireSpace_upperCone K
  have : Nonempty (upperCone K) := (upperCone_nonempty K).to_subtype
  have hcone_B : upperCone K ⊆ B := fun _ hKL ↦ hB_upper (mem_upperCone_iff.mp hKL) hKB
  have hcone_sub : upperCone K ⊆ ⋃ r, F r := hcone_B.trans hB_cov
  let f : ℕ → Set (upperCone K) := fun r ↦ ((↑) : upperCone K → Compacts X) ⁻¹' F r
  have hf_closed : ∀ r, IsClosed (f r) :=
    fun r ↦ (hF r).1.preimage continuous_subtype_val
  have hf_univ : (⋃ r, f r) = Set.univ := by
    ext p
    simp only [f, Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact Set.mem_iUnion.mp (hcone_sub p.2)
  obtain ⟨r, p₀, hp₀⟩ := nonempty_interior_of_iUnion_of_closed hf_closed hf_univ
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior (f r)))
  have hp₀W : p₀.1 ∈ W := by
    have hp₀_pre : p₀ ∈ ((↑) : upperCone K → Compacts X) ⁻¹' W := by rwa [hW_eq]
    exact hp₀_pre
  obtain ⟨_, ⟨s, rfl⟩, hp₀Os, hOs_sub_W⟩ := hO_basis.exists_subset_of_mem_open hp₀W hW_open
  refine Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨s, ?_, ?_⟩⟩
  · exact mem_hereditaryClosure_iff.mpr ⟨p₀.1, hp₀Os, mem_upperCone_iff.mp p₀.2⟩
  · intro hK_in
    obtain ⟨L, ⟨hLOs, hL_notFr⟩, hKL⟩ := mem_hereditaryClosure_iff.mp hK_in
    have hLW : (⟨L, mem_upperCone_iff.mpr hKL⟩ : upperCone K) ∈
        ((↑) : upperCone K → Compacts X) ⁻¹' W :=
      hOs_sub_W hLOs
    rw [hW_eq] at hLW
    exact hL_notFr (interior_subset (s := f r) hLW)

/-- Over a Polish space $X$, if $\mathcal{I} \subseteq \mathcal{K}(X)$ is comeager (`residual`) and
hereditary, then its complement $\mathcal{K}(X) \setminus \mathcal{I}$ belongs to the
$\sigma$-ideal $\mathcal{H}^{\mathrm{ext}}$ (`stratumSigmaIdeal X`). -/
theorem compl_mem_stratumSigmaIdeal_of_mem_residual_of_isHereditary [PolishSpace X]
    {ℐ : Set (Compacts X)} (hℐ_res : ℐ ∈ residual (Compacts X)) (hℐ_her : IsHereditary ℐ) :
    ℐᶜ ∈ stratumSigmaIdeal X := by
  obtain ⟨S, hS_open, hS_dense, hS_count, hS_sub⟩ := mem_residual_iff.mp hℐ_res
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp only [Set.sInter_empty, Set.univ_subset_iff] at hS_sub
    rw [hS_sub, Set.compl_univ]
    exact empty_mem_stratumSigmaIdeal X
  · obtain ⟨G, rfl⟩ := hS_count.exists_eq_range hS_ne
    let F : ℕ → Set (Compacts X) := fun r ↦ (G r)ᶜ
    have hF : ∀ r, IsClosed (F r) ∧ IsNowhereDense (F r) := fun r ↦
      isClosed_compl_and_isNowhereDense_compl.mpr
        ⟨hS_open (G r) (Set.mem_range_self r), hS_dense (G r) (Set.mem_range_self r)⟩
    have hB_cov : ℐᶜ ⊆ ⋃ r, F r := by
      calc
        ℐᶜ ⊆ (⋂₀ Set.range G)ᶜ := Set.compl_subset_compl.mpr hS_sub
        _ = (⋂ r, G r)ᶜ := by rw [Set.sInter_range]
        _ = ⋃ r, F r := Set.compl_iInter G
    obtain ⟨O, hO_basis⟩ := TopologicalSpace.exists_seq_basis (Compacts X)
    have hO_open : ∀ s, IsOpen (O s) := fun s ↦ hO_basis.isOpen (Set.mem_range_self s)
    have hcov_C :
        ℐᶜ ⊆ ⋃ (r : ℕ) (s : ℕ), (hereditaryClosure (O s) \ hereditaryClosure (O s \ F r)) :=
      subset_iUnion_hereditaryClosure_diff_of_isUpperSet_subset_iUnion
        hO_basis hF hℐ_her.compl_isUpperSet hB_cov
    have hcov_cl :
        ℐᶜ ⊆ ⋃ (r : ℕ) (s : ℕ),
          closure (hereditaryClosure (O s) \ hereditaryClosure (O s \ F r)) :=
      hcov_C.trans (Set.iUnion_mono fun r ↦ Set.iUnion_mono fun s ↦ subset_closure)
    refine mem_stratumSigmaIdeal_of_subset hcov_cl ?_
    refine iUnion_mem_stratumSigmaIdeal fun r ↦ iUnion_mem_stratumSigmaIdeal fun s ↦ ?_
    exact mem_stratumSigmaIdeal_of_mem_stratumNowhereDenseCloseds
      (closure_hereditaryClosure_diff_seq_mem_stratumNowhereDenseCloseds hO_open hF r s)

/-- Over a Polish space $X$, every comeager hereditary family $\mathcal{I} \subseteq \mathcal{K}(X)$
is big (`IsBig`). -/
theorem isBig_of_mem_residual_of_isHereditary [PolishSpace X] {ℐ : Set (Compacts X)}
    (hℐ_res : ℐ ∈ residual (Compacts X)) (hℐ_her : IsHereditary ℐ) :
    IsBig ℐ :=
  isBig_iff_compl_mem_stratumSigmaIdeal.mpr
    (compl_mem_stratumSigmaIdeal_of_mem_residual_of_isHereditary hℐ_res hℐ_her)

/-- **Main theorem**: over a Polish space $X$, every comeager hereditary family
$\mathcal{I} \subseteq \mathcal{K}(X)$ contains a dense hereditary $G_\delta$ subset of
$\mathcal{K}(X)$. -/
theorem exists_dense_isHereditary_isGδ_subset [PolishSpace X] {ℐ : Set (Compacts X)}
    (hℐ_res : ℐ ∈ residual (Compacts X)) (hℐ_her : IsHereditary ℐ) :
    ∃ 𝒢 ⊆ ℐ, Dense 𝒢 ∧ IsHereditary 𝒢 ∧ IsGδ 𝒢 :=
  isBig_iff.mp (isBig_of_mem_residual_of_isHereditary hℐ_res hℐ_her)

/-- Pure Mathlib-primitive formulation of the main theorem: over a Polish space $X$, every comeager
downward-closed (`IsLowerSet`) family $\mathcal{I} \subseteq \mathcal{K}(X)$ contains a dense
downward-closed $G_\delta$ subset of $\mathcal{K}(X)$. -/
theorem exists_dense_isLowerSet_isGδ_subset [PolishSpace X] {ℐ : Set (Compacts X)}
    (hℐ_res : ℐ ∈ residual (Compacts X)) (hℐ_her : IsLowerSet ℐ) :
    ∃ 𝒢 ⊆ ℐ, Dense 𝒢 ∧ IsLowerSet 𝒢 ∧ IsGδ 𝒢 := by
  obtain ⟨𝒢, hsub, hd, hher, hGδ⟩ :=
    exists_dense_isHereditary_isGδ_subset hℐ_res (isHereditary_iff_isLowerSet.mpr hℐ_her)
  exact ⟨𝒢, hsub, hd, isHereditary_iff_isLowerSet.mp hher, hGδ⟩

/-- For any hereditary family $\mathcal{I} \subseteq \mathcal{K}(X)$ over a Polish space $X$,
$\mathcal{I}$ is big if and only if $\mathcal{I}$ is comeager in $\mathcal{K}(X)$. -/
theorem IsHereditary.isBig_iff_mem_residual [PolishSpace X] {ℐ : Set (Compacts X)}
    (hℐ : IsHereditary ℐ) :
    IsBig ℐ ↔ ℐ ∈ residual (Compacts X) :=
  ⟨IsBig.mem_residual, fun hres ↦ isBig_of_mem_residual_of_isHereditary hres hℐ⟩

end UpperConesAndMainTheorem

/-! ### Part 3: Intended-Domain Non-Vacuity and Sharpness Witnesses on $\mathbb{R}$ -/

section RealWitnesses

private lemma not_countable_real : ¬ Countable ℝ := by
  intro hcount
  have hsingle_nd : ∀ x : ℝ, IsMeagre ({x} : Set ℝ) := by
    intro x
    refine (isClosed_singleton.isNowhereDense_iff.mpr ?_).isMeagre
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    have hyx : y = x := Set.mem_singleton_iff.mp (hball (Metric.mem_ball_self hε))
    have hshift : x + ε / 2 ∈ ({x} : Set ℝ) := by
      apply hball
      rw [Metric.mem_ball, hyx, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    linarith [Set.mem_singleton_iff.mp hshift]
  have huniv_meagre : IsMeagre (Set.univ : Set ℝ) := by
    have heq : (⋃ x : ℝ, ({x} : Set ℝ)) = Set.univ := by
      ext x
      simp
    rw [← heq]
    exact isMeagre_iUnion hsingle_nd
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty huniv_meagre

private lemma dense_range_ratCast_real : Dense (Set.range ((↑) : ℚ → ℝ)) := by
  refine Real.isTopologicalBasis_Ioo_rat.dense_iff.mpr ?_
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, forall_exists_index, and_imp]
  rintro _ a b hab rfl -
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn ((Rat.cast_lt (K := ℝ)).mpr hab)
  exact ⟨(q : ℝ), ⟨haq, hqb⟩, ⟨q, rfl⟩⟩

/-- Concrete comeager hereditary family $\mathcal{I}_1 \subseteq \mathcal{K}(\mathbb{R})$ on the
uncountable Polish space $\mathbb{R}$ that is not already a $G_\delta$ set: compact sets avoiding
$0$, together with compact subsets of $\{0\} \cup \mathbb{Q}$ of cardinality at most $2$. -/
def realComeagerHereditaryNonGδWitness : Set (Compacts ℝ) :=
  {K : Compacts ℝ | (0 : ℝ) ∉ (K : Set ℝ)} ∪
    {K ∈ Compacts.finiteStratum ℝ 2 | (K : Set ℝ) ⊆ insert (0 : ℝ) (Set.range ((↑) : ℚ → ℝ))}

/-- Definitional unfolding of `realComeagerHereditaryNonGδWitness`. -/
lemma realComeagerHereditaryNonGδWitness_def :
    realComeagerHereditaryNonGδWitness =
      ({K : Compacts ℝ | (0 : ℝ) ∉ (K : Set ℝ)} ∪
        {K ∈ Compacts.finiteStratum ℝ 2 |
          (K : Set ℝ) ⊆ insert (0 : ℝ) (Set.range ((↑) : ℚ → ℝ))}) := by
  rfl

/-- Membership characterization for `realComeagerHereditaryNonGδWitness`. -/
@[simp, grind =]
lemma mem_realComeagerHereditaryNonGδWitness_iff {K : Compacts ℝ} :
    K ∈ realComeagerHereditaryNonGδWitness ↔
      (0 : ℝ) ∉ (K : Set ℝ) ∨
        (K ∈ Compacts.finiteStratum ℝ 2 ∧
          (K : Set ℝ) ⊆ insert (0 : ℝ) (Set.range ((↑) : ℚ → ℝ))) := by
  rfl

/-- Intended-domain non-vacuity witness on the uncountable Polish space $\mathbb{R}$: the concrete
family $\mathcal{I}_1 \subseteq \mathcal{K}(\mathbb{R})$ is comeager and hereditary, contains
$\{0, 1\}$, omits $\{0, \sqrt{2}\}$, is *not* already a $G_\delta$ subset of
$\mathcal{K}(\mathbb{R})$, and yet is big (`IsBig`) by the main theorem. -/
theorem real_comeager_hereditary_not_isGδ_isBig_witness :
    let ℐ₁ : Set (Compacts ℝ) :=
      {K : Compacts ℝ | (0 : ℝ) ∉ (K : Set ℝ)} ∪
        {K ∈ Compacts.finiteStratum ℝ 2 |
          (K : Set ℝ) ⊆ insert 0 (Set.range ((↑) : ℚ → ℝ))}
    PolishSpace ℝ ∧ ¬ Countable ℝ ∧
      ℐ₁ = realComeagerHereditaryNonGδWitness ∧
      ℐ₁ ∈ residual (Compacts ℝ) ∧ IsHereditary ℐ₁ ∧
      (({0} ⊔ {1} : Compacts ℝ) ∈ ℐ₁) ∧
      (({0} ⊔ {Real.sqrt 2} : Compacts ℝ) ∉ ℐ₁) ∧
      ¬ IsGδ ℐ₁ ∧ IsBig ℐ₁ := by
  intro ℐ₁
  have h0 := real_avoiding_zero_isBig_and_compl_mem_stratumNowhereDenseCloseds
  have h𝒜₀_res : {K : Compacts ℝ | (0 : ℝ) ∉ (K : Set ℝ)} ∈ residual (Compacts ℝ) :=
    h0.2.2.2.1.mem_residual
  have hℐ₁_res : ℐ₁ ∈ residual (Compacts ℝ) :=
    Filter.mem_of_superset h𝒜₀_res Set.subset_union_left
  have hℬ_her :
      IsHereditary
        {K ∈ Compacts.finiteStratum ℝ 2 |
          (K : Set ℝ) ⊆ insert (0 : ℝ) (Set.range ((↑) : ℚ → ℝ))} := by
    rw [isHereditary_iff]
    intro K L hKL ⟨hL2, hLsub⟩
    exact ⟨mem_finiteStratum_of_subset hKL hL2, hKL.trans hLsub⟩
  have hℐ₁_her : IsHereditary ℐ₁ := h0.2.2.1.union hℬ_her
  have hpair_stratum : ∀ x : ℝ, (({0} ⊔ {x} : Compacts ℝ)) ∈ Compacts.finiteStratum ℝ 2 := by
    intro x
    rw [Compacts.mem_finiteStratum_iff, Compacts.coe_sup, Compacts.coe_singleton,
      Compacts.coe_singleton, Set.singleton_union]
    exact ⟨(Set.finite_singleton x).insert 0,
      (Set.ncard_insert_le 0 {x}).trans (by simp [Set.ncard_singleton])⟩
  have hmem_01 : (({0} ⊔ {1} : Compacts ℝ)) ∈ ℐ₁ := by
    refine Or.inr ⟨hpair_stratum 1, ?_⟩
    rw [Compacts.coe_sup, Compacts.coe_singleton, Compacts.coe_singleton]
    rintro y (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨1, Rat.cast_one⟩
  have hnotMem_sqrt2 : (({0} ⊔ {Real.sqrt 2} : Compacts ℝ)) ∉ ℐ₁ := by
    rintro (hnot0 | ⟨-, hsub⟩)
    · exact hnot0 (by simp)
    · have hmem : Real.sqrt 2 ∈ insert (0 : ℝ) (Set.range ((↑) : ℚ → ℝ)) :=
        hsub (by simp)
      rcases hmem with hzero | hrat
      · exact irrational_sqrt_two.ne_zero hzero
      · exact irrational_sqrt_two hrat
  have hnot_Gδ : ¬ IsGδ ℐ₁ := by
    intro hGδ
    let f : ℝ → Compacts ℝ := fun x ↦ ({0} : Compacts ℝ) ⊔ {x}
    have hf_cont : Continuous f := continuous_const.sup Compacts.continuous_singleton
    have hpre : f ⁻¹' ℐ₁ = Set.range ((↑) : ℚ → ℝ) := by
      ext x
      simp only [f, ℐ₁, Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, Compacts.coe_sup,
        Compacts.coe_singleton]
      constructor
      · rintro (hnot0 | ⟨-, hsub⟩)
        · exact False.elim (hnot0 (Or.inl rfl))
        · rcases hsub (Or.inr rfl) with rfl | hrat
          · exact ⟨0, Rat.cast_zero⟩
          · exact hrat
      · rintro ⟨q, rfl⟩
        refine Or.inr ⟨hpair_stratum q, ?_⟩
        rintro y (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨q, rfl⟩
    have hrat_Gδ : IsGδ (Set.range ((↑) : ℚ → ℝ)) := by
      rw [← hpre]
      exact hGδ.preimage hf_cont
    have hd_inter : Dense (Set.range ((↑) : ℚ → ℝ) ∩ {x : ℝ | Irrational x}) :=
      dense_range_ratCast_real.inter_of_Gδ hrat_Gδ IsGδ.setOfPred_irrational dense_irrational
    obtain ⟨x, hx_rat, hx_irr⟩ := hd_inter.nonempty
    exact hx_irr hx_rat
  exact ⟨inferInstance, not_countable_real, rfl, hℐ₁_res, hℐ₁_her, hmem_01, hnotMem_sqrt2,
    hnot_Gδ, isBig_of_mem_residual_of_isHereditary hℐ₁_res hℐ₁_her⟩

/-- Sharpness of `IsHereditary`: on $\mathbb{R}$, the complement of the singleton locus
$(\mathrm{range}(\{\cdot\}))^{\mathrm{c}} \subseteq \mathcal{K}(\mathbb{R})$ is open, dense, and
comeager in $\mathcal{K}(\mathbb{R})$, yet contains no dense hereditary subfamily and hence is not
big. -/
theorem real_compl_range_singleton_mem_residual_and_not_isBig :
    let 𝒮 : Set (Compacts ℝ) := (Set.range ({·} : ℝ → Compacts ℝ))ᶜ
    IsOpen 𝒮 ∧ Dense 𝒮 ∧ 𝒮 ∈ residual (Compacts ℝ) ∧
      ¬ (∃ 𝒢 ⊆ 𝒮, Dense 𝒢 ∧ IsHereditary 𝒢) ∧ ¬ IsBig 𝒮 := by
  intro 𝒮
  have h𝒮_open : IsOpen 𝒮 :=
    Compacts.isClosedEmbedding_singleton.isClosed_range.isOpen_compl
  have h𝒮_dense : Dense 𝒮 := by
    rw [dense_iff_inter_open]
    intro W hW ⟨K, hKW⟩
    by_cases hK : K ∈ 𝒮
    · exact ⟨K, hKW, hK⟩
    · simp only [𝒮, Set.mem_compl_iff, not_not, Set.mem_range] at hK
      obtain ⟨x, rfl⟩ := hK
      let g : ℝ → Compacts ℝ := fun y ↦ ({x} : Compacts ℝ) ⊔ {y}
      have hg_cont : Continuous g := continuous_const.sup Compacts.continuous_singleton
      have hgx : g x ∈ W := by
        have hgx_eq : g x = {x} := by ext z; simp [g]
        rwa [hgx_eq]
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hW.preimage hg_cont).mem_nhds hgx)
      have hmem_W : g (x + ε / 2) ∈ W := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      refine ⟨g (x + ε / 2), hmem_W, ?_⟩
      rintro ⟨z, hz⟩
      have hcoe : ({z} : Set ℝ) = {(x : ℝ)} ∪ {x + ε / 2} := by
        simpa [g] using congrArg (SetLike.coe : Compacts ℝ → Set ℝ) hz
      have hxz : x = z := by
        have hx_mem : x ∈ ({z} : Set ℝ) := hcoe.symm ▸ Or.inl rfl
        simpa using hx_mem
      have hyz : x + ε / 2 = z := by
        have hy_mem : x + ε / 2 ∈ ({z} : Set ℝ) := hcoe.symm ▸ Or.inr rfl
        simpa using hy_mem
      linarith
  have h𝒮_res : 𝒮 ∈ residual (Compacts ℝ) := residual_of_dense_open h𝒮_open h𝒮_dense
  have hno_her : ¬ (∃ 𝒢 ⊆ 𝒮, Dense 𝒢 ∧ IsHereditary 𝒢) := by
    rintro ⟨𝒢, h𝒢𝒮, h𝒢_dense, h𝒢_her⟩
    let U : Set (Compacts ℝ) := {L : Compacts ℝ | ((L : Set ℝ) ∩ Set.univ).Nonempty}
    have hU_open : IsOpen U := Compacts.isOpen_inter_nonempty_of_isOpen isOpen_univ
    have hU_ne : U.Nonempty := ⟨{(0 : ℝ)}, 0, Set.mem_singleton 0, Set.mem_univ 0⟩
    obtain ⟨L, hLU, hL𝒢⟩ := h𝒢_dense.inter_open_nonempty U hU_open hU_ne
    obtain ⟨x, hxL, -⟩ := hLU
    have hx_sub : (({x} : Compacts ℝ) : Set ℝ) ⊆ (L : Set ℝ) := by
      simpa using Set.singleton_subset_iff.mpr hxL
    have hx𝒢 : ({x} : Compacts ℝ) ∈ 𝒢 := h𝒢_her.mem_of_subset hx_sub hL𝒢
    exact h𝒢𝒮 hx𝒢 ⟨x, rfl⟩
  have hnot_big : ¬ IsBig 𝒮 := by
    intro hbig
    obtain ⟨𝒢, hsub, hd, hher, -⟩ := isBig_iff.mp hbig
    exact hno_her ⟨𝒢, hsub, hd, hher⟩
  exact ⟨h𝒮_open, h𝒮_dense, h𝒮_res, hno_her, hnot_big⟩

/-- Sharpness of `ℐ ∈ residual (Compacts X)`: on $\mathbb{R}$, the stratum $P(1)$
(`Compacts.finiteStratum ℝ 1`) is hereditary and closed in $\mathcal{K}(\mathbb{R})$, yet is
neither comeager nor big. -/
theorem real_finiteStratum_one_isHereditary_and_not_isBig :
    IsHereditary (Compacts.finiteStratum ℝ 1) ∧
      IsClosed (Compacts.finiteStratum ℝ 1) ∧
      Compacts.finiteStratum ℝ 1 ∉ residual (Compacts ℝ) ∧
      ¬ IsBig (Compacts.finiteStratum ℝ 1) := by
  have hher : IsHereditary (Compacts.finiteStratum ℝ 1) := isHereditary_finiteStratum 1
  have hcl : IsClosed (Compacts.finiteStratum ℝ 1) := isClosed_finiteStratum_of_polishSpace 1
  have hnot_big : ¬ IsBig (Compacts.finiteStratum ℝ 1) := by
    intro hbig
    have huniv : Compacts.finiteStratum ℝ 1 = Set.univ := by
      rw [← hcl.closure_eq]
      exact hbig.dense.closure_eq
    have hpair_mem : (({0} ⊔ {1} : Compacts ℝ)) ∈ Compacts.finiteStratum ℝ 1 := by
      rw [huniv]
      exact Set.mem_univ _
    obtain ⟨-, hle⟩ := Compacts.mem_finiteStratum_iff.mp hpair_mem
    have hpair_coe : ((({0} ⊔ {1} : Compacts ℝ) : Set ℝ)) = {0, 1} := by
      ext x
      simp [or_comm]
    rw [hpair_coe, Set.ncard_pair (zero_ne_one : (0 : ℝ) ≠ 1)] at hle
    omega
  have hnot_res : Compacts.finiteStratum ℝ 1 ∉ residual (Compacts ℝ) := by
    rw [← hher.isBig_iff_mem_residual]
    exact hnot_big
  exact ⟨hher, hcl, hnot_res, hnot_big⟩

end RealWitnesses

end Papers.arxiv_2608_13523
