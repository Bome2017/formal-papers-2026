module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David P. Blecher, Ikhan Choi, "A solution
   to Haagerup's problem: Normality of weights is commutatively determined", arXiv:2610.35774,
   https://arxiv.org/abs/2610.35774. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35774.Defs

import PaperLib.Analysis.VonNeumannAlgebra.Weights
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Zorn
import Papers.arxiv_2610_35774.CommutativeWStar

/-!
# Operator-Valued Commutative Detection for Weights

Formalization of Section 3 of Blecher and Choi (*A solution to Haagerup's problem: Normality of
weights is commutatively determined*, `arXiv:2610.35774`):

* `Papers.«arxiv-2610.35774».section3_lemma_isLUB_directedSet`,
  `Papers.«arxiv-2610.35774».section3_lemma_isLUB_directedNet`,
  `Papers.«arxiv-2610.35774».section3_lemma_eq_iff`, and
  `Papers.«arxiv-2610.35774».section3_lemma_le_iff`: supremum characterization, equality, and
  order in Haagerup's extended positive cone `ExtendedPositive N` via evaluation on
  `NormalPositiveFunctional N` (`cnw.tex:576-586`).
* `Papers.«arxiv-2610.35774».exists_isMaximalAbelianSubalgebra_of_isAbelian`: Zorn extension of any
  abelian von Neumann subalgebra `A₀ ≤ M` to a MASA of `M`.
* `Papers.«arxiv-2610.35774».thm_operator_valued_commutative_determination`,
  `Papers.«arxiv-2610.35774».thm_operator_valued_tfae_with_masa`, and
  `Papers.«arxiv-2610.35774».thm_operator_valued_normal_of_masa`: four-way and five-way
  equivalences (including MASA detection) for extended-positive-valued weights
  (`cnw.tex:609-636`).
* `Papers.«arxiv-2610.35774».cor_operator_valued_commutative_determination`: commutative and MASA
  detection for Haagerup operator-valued weights (`cnw.tex:641-646`).
* `Papers.«arxiv-2610.35774».nonAbelian_operatorValued_witness`: non-vacuity witness on
  `M = ⊤` and `N = ⊥` over `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

* `cnw.tex` (`arXiv:2610.35774`):
  * Section 3 Lemma (lines 576–586): `section3_lemma_isLUB_directedSet`,
    `section3_lemma_isLUB_directedNet`, `section3_lemma_eq_iff`, `section3_lemma_le_iff`.
  * Section 3 Theorem (`thm:operator-valued-commutative-determination`, lines 609–636):
    `thm_operator_valued_commutative_determination`, `thm_operator_valued_tfae_with_masa`,
    `thm_operator_valued_normal_of_masa`.
  * Section 3 Corollary (lines 641–646): `cor_operator_valued_commutative_determination`.
-/

public section

open Filter Set Topology VonNeumannAlgebra
open scoped ComplexOrder ComplexStarModule CStarAlgebra ENNReal InnerProduct InnerProductSpace
  NNReal Pointwise

namespace Papers.arxiv_2610_35774

/-! ### Section 3 Lemma: Suprema, Equality, and Order in `ExtendedPositive N` -/

section ExtendedPositiveLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Section 3 Lemma (`cnw.tex:576-586`), set form**: every nonempty upward-directed subset
`S ⊆ ExtendedPositive N` admits a supremum `hSup` characterized pointwise by
`hSup ω = ⨆ h : ↥S, h.1 ω` for all `ω : NormalPositiveFunctional N`. -/
theorem section3_lemma_isLUB_directedSet {N : VonNeumannAlgebra H} {S : Set (ExtendedPositive N)}
    (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S) :
    ∃ hSup : ExtendedPositive N,
      IsLUB S hSup ∧ ∀ ω : NormalPositiveFunctional N, hSup ω = ⨆ h : ↥S, h.1 ω :=
  ⟨ExtendedPositive.directedSetSup hne hdir, ExtendedPositive.isLUB_directedSetSup hne hdir,
    fun ω ↦ ExtendedPositive.directedSetSup_apply hne hdir ω⟩

/-- **Section 3 Lemma (`cnw.tex:576-586`), net form**: every increasing net
`h : ι → ExtendedPositive N` indexed by a nonempty directed preorder admits a supremum `hSup`
characterized pointwise by `hSup ω = ⨆ i, h i ω` for all `ω : NormalPositiveFunctional N`. -/
theorem section3_lemma_isLUB_directedNet {N : VonNeumannAlgebra H} {ι : Type*} [Nonempty ι]
    [Preorder ι] [IsDirected ι (· ≤ ·)] (h : ι → ExtendedPositive N) (hmono : Monotone h) :
    ∃ hSup : ExtendedPositive N,
      IsLUB (Set.range h) hSup ∧ ∀ ω : NormalPositiveFunctional N, hSup ω = ⨆ i : ι, h i ω :=
  ⟨ExtendedPositive.directedSup h hmono, ExtendedPositive.isLUB_directedSup h hmono,
    fun ω ↦ ExtendedPositive.directedSup_apply h hmono ω⟩

/-- **Section 3 Lemma (`cnw.tex:584-586`), equality**: equality in `ExtendedPositive N` is
determined by evaluation at all `ω : NormalPositiveFunctional N`. -/
theorem section3_lemma_eq_iff {N : VonNeumannAlgebra H} {h₁ h₂ : ExtendedPositive N} :
    h₁ = h₂ ↔ ∀ ω : NormalPositiveFunctional N, h₁ ω = h₂ ω :=
  ⟨fun h _ ↦ h ▸ rfl, ExtendedPositive.ext⟩

/-- **Section 3 Lemma (`cnw.tex:584-586`), order**: the partial order on `ExtendedPositive N` is
determined pointwise by evaluation at all `ω : NormalPositiveFunctional N`. -/
theorem section3_lemma_le_iff {N : VonNeumannAlgebra H} {h₁ h₂ : ExtendedPositive N} :
    h₁ ≤ h₂ ↔ ∀ ω : NormalPositiveFunctional N, h₁ ω ≤ h₂ ω :=
  ExtendedPositive.le_iff

end ExtendedPositiveLemma

/-! ### MASA Extension and Lifting of Directed Suprema Across Subalgebras -/

section SubalgebraHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every abelian von Neumann subalgebra `A₀ ≤ M` extends to a maximal abelian von Neumann
subalgebra (MASA) `D` of `M`. -/
theorem exists_isMaximalAbelianSubalgebra_of_isAbelian {M A₀ : VonNeumannAlgebra H}
    (hA₀M : A₀ ≤ M) (hA₀ : A₀.IsAbelian) :
    ∃ D : VonNeumannAlgebra H, A₀ ≤ D ∧ IsMaximalAbelianSubalgebra M D := by
  let 𝒮 : Set (Set (H →L[ℂ] H)) :=
    {S | (A₀ : Set (H →L[ℂ] H)) ⊆ S ∧ S ⊆ (M : Set (H →L[ℂ] H)) ∧
      (∀ x ∈ S, star x ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, x * y = y * x)}
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒮, ∀ S ∈ c, S ⊆ ub := fun c hc htot ↦ by
    by_cases hne : c.Nonempty
    · obtain ⟨S₀, hS₀⟩ := hne
      refine ⟨⋃₀ c, ⟨(hc hS₀).1.trans (Set.subset_sUnion_of_mem hS₀),
        Set.sUnion_subset fun S hS ↦ (hc hS).2.1,
        fun x ⟨S, hS, hx⟩ ↦ Set.mem_sUnion.mpr ⟨S, hS, (hc hS).2.2.1 x hx⟩,
        fun x ⟨S₁, hS₁, hx⟩ y ⟨S₂, hS₂, hy⟩ ↦ (htot.total hS₁ hS₂).elim
          (fun h ↦ (hc hS₂).2.2.2 x (h hx) y hy) (fun h ↦ (hc hS₁).2.2.2 x hx y (h hy))⟩,
        fun S hS ↦ Set.subset_sUnion_of_mem hS⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨(A₀ : Set (H →L[ℂ] H)), ⟨Set.Subset.rfl, hA₀M, fun x hx ↦ star_mem hx,
        fun x hx y hy ↦ hA₀.comm hx hy⟩, fun _ h ↦ h.elim⟩
  obtain ⟨S, hS_mem, hS_max⟩ := zorn_subset 𝒮 hchain
  let D : VonNeumannAlgebra H := VonNeumannAlgebra.adjoin S
  have hA₀D : A₀ ≤ D := fun x hx ↦ VonNeumannAlgebra.subset_adjoin S (hS_mem.1 hx)
  have hDM : D ≤ M := VonNeumannAlgebra.adjoin_le_iff.mpr hS_mem.2.1
  have hS_star : star S ⊆ S := fun x hx ↦ by
    simpa using hS_mem.2.2.1 (star x) hx
  have hD_ab : D.IsAbelian := by
    rw [isAbelian_iff, VonNeumannAlgebra.adjoin_le_iff]
    intro x hx
    rw [VonNeumannAlgebra.coe_commutant_adjoin, Set.union_eq_left.mpr hS_star]
    intro y hy
    exact (hS_mem.2.2.2 x hx y hy).symm
  have hD_sub_S : (D : Set (H →L[ℂ] H)) ⊆ S := by
    have hD_in : (D : Set (H →L[ℂ] H)) ∈ 𝒮 :=
      ⟨hA₀D, hDM, fun x hx ↦ star_mem hx, fun x hx y hy ↦ hD_ab.comm hx hy⟩
    exact hS_max hD_in (VonNeumannAlgebra.subset_adjoin S)
  refine ⟨D, hA₀D, hDM, le_antisymm ?_ (le_inf hDM hD_ab)⟩
  intro x hx
  have hsa_mem : ∀ h : H →L[ℂ] H, h ∈ relCommutant M D → IsSelfAdjoint h → h ∈ D := by
    intro h hh hhsa
    have hhM : h ∈ M := (mem_relCommutant_iff.mp hh).1
    have hhC : h ∈ D.commutant := (mem_relCommutant_iff.mp hh).2
    have hins : insert h S ∈ 𝒮 := by
      refine ⟨hS_mem.1.trans (Set.subset_insert h S),
        Set.insert_subset hhM hS_mem.2.1, ?_, ?_⟩
      · rintro y (hy | hy)
        · subst hy; rw [hhsa.star_eq]; exact Set.mem_insert y S
        · exact Set.mem_insert_of_mem h (hS_mem.2.2.1 y hy)
      · rintro y (rfl | hy) z (rfl | hz)
        · rfl
        · exact (mem_commutant_iff.mp hhC z (VonNeumannAlgebra.subset_adjoin S hz)).symm
        · exact mem_commutant_iff.mp hhC y (VonNeumannAlgebra.subset_adjoin S hy)
        · exact hS_mem.2.2.2 y hy z hz
    have hhS : h ∈ S := hS_max hins (Set.subset_insert h S) (Set.mem_insert h S)
    exact VonNeumannAlgebra.subset_adjoin S hhS
  let half : ℂ := (2 : ℂ)⁻¹
  have hhalf_conj : starRingEnd ℂ half = half := by dsimp [half]; rw [map_inv₀, map_ofNat]
  let x₁ : H →L[ℂ] H := half • (x + star x)
  let x₂ : H →L[ℂ] H := (-(half * Complex.I)) • (x - star x)
  have hx₁_mem : x₁ ∈ relCommutant M D :=
    SMulMemClass.smul_mem _ (add_mem hx (star_mem hx))
  have hx₂_mem : x₂ ∈ relCommutant M D :=
    SMulMemClass.smul_mem _ (sub_mem hx (star_mem hx))
  have hx₁_sa : IsSelfAdjoint x₁ := by
    rw [IsSelfAdjoint, star_smul, RCLike.star_def, hhalf_conj, star_add, star_star, add_comm]
  have hx₂_sa : IsSelfAdjoint x₂ := by
    dsimp [x₂]
    rw [IsSelfAdjoint, star_smul, RCLike.star_def, map_neg, map_mul, hhalf_conj,
      Complex.conj_I, star_sub, star_star, mul_neg, neg_neg, ← neg_smul_neg, neg_sub]
  have hx_eq : x = x₁ + Complex.I • x₂ := by
    have hc : Complex.I * (-(half * Complex.I)) = half := by
      rw [mul_neg, ← mul_assoc, mul_comm Complex.I half, mul_assoc, Complex.I_mul_I, mul_neg_one,
        neg_neg]
    have hh : half + half = 1 := by norm_num [half]
    calc x = (half + half) • x := by rw [hh, one_smul]
      _ = half • x + half • star x + (half • x - half • star x) := by rw [add_smul]; abel
      _ = x₁ + Complex.I • x₂ := by dsimp [x₁, x₂]; rw [smul_smul, hc, smul_add, smul_sub]
  rw [hx_eq]
  exact add_mem (hsa_mem x₁ hx₁_mem hx₁_sa)
    (SMulMemClass.smul_mem Complex.I (hsa_mem x₂ hx₂_mem hx₂_sa))

private lemma isLUB_inclusion_of_isLUB {C D : VonNeumannAlgebra H} (hCD : C ≤ D)
    {S : Set C} {x : C} (hne : S.Nonempty) (hpos : ∀ s ∈ S, 0 ≤ s)
    (hdir : DirectedOn (· ≤ ·) S) (hlub : IsLUB S x) :
    IsLUB (VonNeumannAlgebra.inclusion hCD '' S) (VonNeumannAlgebra.inclusion hCD x) := by
  let S' : Set D := VonNeumannAlgebra.inclusion hCD '' S
  have hS'_ne : S'.Nonempty := hne.image _
  have hS'_pos : ∀ t ∈ S', 0 ≤ t := by
    rintro _ ⟨s, hs, rfl⟩
    exact Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr (hpos s hs))
  have hS'_dir : DirectedOn (· ≤ ·) S' := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    obtain ⟨s₃, hs₃, hs₁₃, hs₂₃⟩ := hdir s₁ hs₁ s₂ hs₂
    exact ⟨VonNeumannAlgebra.inclusion hCD s₃, ⟨s₃, hs₃, rfl⟩,
      Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hs₁₃),
      Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hs₂₃)⟩
  have hS'_bdd : BddAbove S' := ⟨VonNeumannAlgebra.inclusion hCD x, by
    rintro _ ⟨s, hs, rfl⟩
    exact Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr (hlub.1 hs))⟩
  obtain ⟨y, hy_lub, _⟩ :=
    VonNeumannAlgebra.exists_isLUB_of_directedOn_of_bddAbove_nonneg hS'_ne hS'_pos hS'_dir hS'_bdd
  have hsa_S : ∀ s ∈ S, IsSelfAdjoint s := fun s hs ↦
    Subtype.ext (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr (hpos s hs))).isSelfAdjoint.star_eq
  have hsa_S' : ∀ t ∈ S', IsSelfAdjoint t := fun t ht ↦
    Subtype.ext (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (Subtype.coe_le_coe.mpr (hS'_pos t ht))).isSelfAdjoint.star_eq
  have : Nonempty ↥S := hne.coe_sort
  have : IsDirected ↥S (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨c, hc, ha, hb⟩ := hdir a.1 a.2 b.1 b.2
    exact ⟨⟨c, hc⟩, ha, hb⟩⟩
  have : Nonempty ↥S' := hS'_ne.coe_sort
  have : IsDirected ↥S' (· ≤ ·) := ⟨fun a b ↦ by
    obtain ⟨c, hc, ha, hb⟩ := hS'_dir a.1 a.2 b.1 b.2
    exact ⟨⟨c, hc⟩, ha, hb⟩⟩
  have htend_C := ((isEmbedding_ultraweak_inclusion hCD).continuous.tendsto _).comp
    (VonNeumannAlgebra.tendsto_ultraweak_of_isLUB_directedOn hne hsa_S hdir hlub)
  let f : ↥S → ↥S' := fun s ↦ ⟨VonNeumannAlgebra.inclusion hCD s.1, s.1, s.2, rfl⟩
  have hf : Tendsto f atTop atTop := by
    rw [tendsto_atTop_atTop]
    rintro ⟨_, s₀, hs₀, rfl⟩
    refine ⟨⟨s₀, hs₀⟩, fun s hs ↦ ?_⟩
    exact Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hs)
  have htend_D := (VonNeumannAlgebra.tendsto_ultraweak_of_isLUB_directedOn hS'_ne hsa_S' hS'_dir
    hy_lub).comp hf
  have huw_eq : Ultraweak.ofElem (VonNeumannAlgebra.inclusion hCD x) = Ultraweak.ofElem y :=
    tendsto_nhds_unique htend_C htend_D
  have hy_eq : y = VonNeumannAlgebra.inclusion hCD x :=
    (Subtype.ext (congrArg (fun z : Ultraweak D ↦ (z.toElem : H →L[ℂ] H)) huw_eq)).symm
  exact hy_eq ▸ hy_lub

end SubalgebraHelpers

/-! ### Operator-Valued Commutative Determination (Section 3 Main Theorem and Corollary) -/

section MainTheorems

/-- **Operator-valued commutative determination with MASA equivalence (`cnw.tex:609-636`)**:
for an extended-positive-valued weight `T : M → ExtendedPositive N`, the following five
conditions are equivalent:
1. `T` is normal (`PreservesDirectedSupremaExt M N T`);
2. `T` is normal on every unital commutative von Neumann subalgebra of `M`;
3. `T` is normal on every maximal abelian von Neumann subalgebra (MASA) of `M`;
4. every scalarization `scalarizeWeight T ω` (`ω : NormalPositiveFunctional N`) is normal;
5. every scalarization `scalarizeWeight T ω` (`ω : NormalPositiveFunctional N`) is $\sigma$-weakly
   lower semicontinuous. -/
theorem thm_operator_valued_tfae_with_masa
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (M : VonNeumannAlgebra H₁) (N : VonNeumannAlgebra H₂)
    {T : M → ExtendedPositive N} (hT : IsExtendedPositiveWeight M N T) :
    [ PreservesDirectedSupremaExt M N T,
      PreservesCommutativeDirectedSupremaExt M N T,
      PreservesMASADirectedSupremaExt M N T,
      ∀ ω : NormalPositiveFunctional N, M.PreservesDirectedSuprema (scalarizeWeight T ω),
      ∀ ω : NormalPositiveFunctional N,
        M.IsSigmaWeaklyLowerSemicontinuous (scalarizeWeight T ω) ].TFAE := by
  tfae_have 1 → 2 := by
    intro hnorm C hCM _ S x hne hpos hdir hlub
    have hposM : ∀ t ∈ VonNeumannAlgebra.inclusion hCM '' S, 0 ≤ t := by
      rintro _ ⟨s, hs, rfl⟩
      exact Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr (hpos s hs))
    have hdirM : DirectedOn (· ≤ ·) (VonNeumannAlgebra.inclusion hCM '' S) := by
      rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
      obtain ⟨s₃, hs₃, hs₁₃, hs₂₃⟩ := hdir s₁ hs₁ s₂ hs₂
      exact ⟨VonNeumannAlgebra.inclusion hCM s₃, ⟨s₃, hs₃, rfl⟩,
        Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hs₁₃),
        Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hs₂₃)⟩
    have hlubM := isLUB_inclusion_of_isLUB hCM hne hpos hdir hlub
    have hres := hnorm (VonNeumannAlgebra.inclusion hCM '' S) (VonNeumannAlgebra.inclusion hCM x)
      (hne.image _) hposM hdirM hlubM
    simpa only [Set.image_image] using hres
  tfae_have 2 → 3 := PreservesCommutativeDirectedSupremaExt.preservesMASADirectedSupremaExt
  tfae_have 3 → 4 := by
    intro hmasa ω
    refine cor_haagerup_second_problem M (hT.isWeight_scalarize ω) ?_
    intro C hCM hC S x hne hpos hdir hlub
    obtain ⟨D, hCD, hDM⟩ := exists_isMaximalAbelianSubalgebra_of_isAbelian hCM hC
    have hlubD := isLUB_inclusion_of_isLUB hCD hne hpos hdir hlub
    have hposD : ∀ d ∈ VonNeumannAlgebra.inclusion hCD '' S, 0 ≤ d := by
      rintro _ ⟨s, hs, rfl⟩
      exact Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr (hpos s hs))
    have hdirD : DirectedOn (· ≤ ·) (VonNeumannAlgebra.inclusion hCD '' S) := by
      rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
      obtain ⟨s₃, hs₃, hs₁₃, hs₂₃⟩ := hdir s₁ hs₁ s₂ hs₂
      exact ⟨VonNeumannAlgebra.inclusion hCD s₃, ⟨s₃, hs₃, rfl⟩,
        Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hs₁₃),
        Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hs₂₃)⟩
    have hpresD := hmasa D hDM (VonNeumannAlgebra.inclusion hCD '' S)
      (VonNeumannAlgebra.inclusion hCD x) (hne.image _) hposD hdirD hlubD
    let U : Set (ExtendedPositive N) :=
      (fun d : D ↦ T (VonNeumannAlgebra.inclusion hDM.le d)) ''
        (VonNeumannAlgebra.inclusion hCD '' S)
    have hU_ne : U.Nonempty := (hne.image _).image _
    have hU_dir : DirectedOn (· ≤ ·) U := by
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      obtain ⟨d₃, hd₃, hd₁₃, hd₂₃⟩ := hdirD d₁ hd₁ d₂ hd₂
      have hd₁_pos : 0 ≤ VonNeumannAlgebra.inclusion hDM.le d₁ :=
        Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr (hposD d₁ hd₁))
      have hd₂_pos : 0 ≤ VonNeumannAlgebra.inclusion hDM.le d₂ :=
        Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr (hposD d₂ hd₂))
      refine ⟨T (VonNeumannAlgebra.inclusion hDM.le d₃), ⟨d₃, hd₃, rfl⟩, ?_, ?_⟩
      · exact hT.mono hd₁_pos (Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hd₁₃))
      · exact hT.mono hd₂_pos (Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hd₂₃))
    obtain ⟨hSup, hSup_lub, hSup_eval⟩ := section3_lemma_isLUB_directedSet hU_ne hU_dir
    have hTx_eq : T (VonNeumannAlgebra.inclusion hDM.le (VonNeumannAlgebra.inclusion hCD x)) =
        hSup := hpresD.unique hSup_lub
    have hinc_eq (c : C) :
        VonNeumannAlgebra.inclusion hDM.le (VonNeumannAlgebra.inclusion hCD c) =
          VonNeumannAlgebra.inclusion hCM c := Subtype.ext rfl
    dsimp only
    rw [scalarizeWeight_apply, ← hinc_eq x, hTx_eq, hSup_eval ω]
    refine le_antisymm ?_ ?_
    · refine iSup_le ?_
      rintro ⟨_, d, ⟨s, hs, rfl⟩, rfl⟩
      have hle := le_iSup (fun r : ↥S ↦ scalarizeWeight T ω (VonNeumannAlgebra.inclusion hCM r.1))
        ⟨s, hs⟩
      simpa only [scalarizeWeight_apply, hinc_eq s] using hle
    · refine iSup_le ?_
      rintro ⟨s, hs⟩
      have hle : T (VonNeumannAlgebra.inclusion hDM.le (VonNeumannAlgebra.inclusion hCD s)) ω ≤
          ⨆ h : ↥U, h.1 ω :=
        le_iSup (fun h : ↥U ↦ h.1 ω)
          ⟨T (VonNeumannAlgebra.inclusion hDM.le (VonNeumannAlgebra.inclusion hCD s)),
            ⟨VonNeumannAlgebra.inclusion hCD s, ⟨s, hs, rfl⟩, rfl⟩⟩
      simpa only [scalarizeWeight_apply, hinc_eq s] using hle
  tfae_have 4 → 1 := by
    intro h4 S x hne hpos hdir hlub
    have hU_ne : (T '' S).Nonempty := hne.image T
    have hU_dir : DirectedOn (· ≤ ·) (T '' S) := by
      rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
      obtain ⟨s₃, hs₃, hs₁₃, hs₂₃⟩ := hdir s₁ hs₁ s₂ hs₂
      exact ⟨T s₃, ⟨s₃, hs₃, rfl⟩, hT.mono (hpos s₁ hs₁) hs₁₃, hT.mono (hpos s₂ hs₂) hs₂₃⟩
    obtain ⟨hSup, hSup_lub, hSup_eval⟩ := section3_lemma_isLUB_directedSet hU_ne hU_dir
    have hTx_eq : T x = hSup := by
      ext ω
      have hω := h4 ω S x hne hpos hdir hlub
      simp only [scalarizeWeight_apply] at hω
      rw [hω, hSup_eval ω]
      refine le_antisymm ?_ ?_
      · refine iSup_le ?_
        rintro ⟨s, hs⟩
        exact le_iSup (fun h : ↥(T '' S) ↦ h.1 ω) ⟨T s, s, hs, rfl⟩
      · refine iSup_le ?_
        rintro ⟨_, s, hs, rfl⟩
        exact le_iSup (fun r : ↥S ↦ T r.1 ω) ⟨s, hs⟩
    exact hTx_eq ▸ hSup_lub
  tfae_have 4 ↔ 5 :=
    forall_congr' fun ω ↦ (theorem_wstar_tfae M (hT.isWeight_scalarize ω)).out 3 4
  tfae_finish

/-- **Theorem (`cnw.tex:609-636`, `thm:operator-valued-commutative-determination`)**:
for an extended-positive-valued weight `T : M → ExtendedPositive N`, the following are equivalent:
1. `T` is normal (`PreservesDirectedSupremaExt M N T`);
2. `T` is normal on every unital commutative von Neumann subalgebra of `M`;
3. `ω ∘ T` is a normal scalar weight for every `ω ∈ (N_*)_+`;
4. `ω ∘ T` is $\sigma$-weakly lower semicontinuous for every `ω ∈ (N_*)_+`. -/
theorem thm_operator_valued_commutative_determination
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (M : VonNeumannAlgebra H₁) (N : VonNeumannAlgebra H₂)
    {T : M → ExtendedPositive N} (hT : IsExtendedPositiveWeight M N T) :
    [ PreservesDirectedSupremaExt M N T,
      PreservesCommutativeDirectedSupremaExt M N T,
      ∀ ω : NormalPositiveFunctional N, M.PreservesDirectedSuprema (scalarizeWeight T ω),
      ∀ ω : NormalPositiveFunctional N,
        M.IsSigmaWeaklyLowerSemicontinuous (scalarizeWeight T ω) ].TFAE := by
  have h5 := thm_operator_valued_tfae_with_masa M N hT
  tfae_have 1 ↔ 2 := h5.out 1 2
  tfae_have 2 ↔ 3 := h5.out 2 4
  tfae_have 3 ↔ 4 := h5.out 4 5
  tfae_finish

/-- An extended-positive-valued weight `T : M → ExtendedPositive N` is normal on `M` whenever it is
normal on every maximal abelian von Neumann subalgebra (MASA) of `M` (`cnw.tex:633-634`). -/
theorem thm_operator_valued_normal_of_masa
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (M : VonNeumannAlgebra H₁) (N : VonNeumannAlgebra H₂)
    {T : M → ExtendedPositive N} (hT : IsExtendedPositiveWeight M N T)
    (hmasa : PreservesMASADirectedSupremaExt M N T) :
    PreservesDirectedSupremaExt M N T :=
  ((thm_operator_valued_tfae_with_masa M N hT).out 3 1).mp hmasa

/-- **Section 3 Corollary (`cnw.tex:641-646`)**: for a unital inclusion `N ≤ M` and an
operator-valued weight `T : M → ExtendedPositive N` in Haagerup's sense, `T` is normal on `M` if
and only if `T` is normal on every commutative von Neumann subalgebra of `M`. -/
theorem cor_operator_valued_commutative_determination
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} (hNM : N ≤ M) {T : M → ExtendedPositive N}
    (hT : IsOperatorValuedWeight hNM T) :
    PreservesDirectedSupremaExt M N T ↔ PreservesCommutativeDirectedSupremaExt M N T :=
  (thm_operator_valued_commutative_determination M N hT.isExtendedPositiveWeight).out 1 2

/-- Companion MASA formulation of Section 3 Corollary (`cnw.tex:633-646`): an operator-valued
weight `T : M → ExtendedPositive N` is normal on `M` if and only if it is normal on every maximal
abelian von Neumann subalgebra (MASA) of `M`. -/
theorem cor_operator_valued_normal_iff_masa
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} (hNM : N ≤ M) {T : M → ExtendedPositive N}
    (hT : IsOperatorValuedWeight hNM T) :
    PreservesDirectedSupremaExt M N T ↔ PreservesMASADirectedSupremaExt M N T :=
  (thm_operator_valued_tfae_with_masa M N hT.isExtendedPositiveWeight).out 1 3

end MainTheorems

/-! ### Non-Vacuity Witness -/

section NonVacuity

private lemma inner_re_nonneg_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} (ξ : H) {x : M}
    (hx : 0 ≤ x) : 0 ≤ (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (Subtype.coe_le_coe.mpr hx)).re_inner_nonneg_right ξ

/-- Non-vacuity witness on `M := ⊤` and `N := ⊥` over `EuclideanSpace ℂ (Fin 2)`: the scalar
unit-multiple operator-valued weight `T x := ⟪e₀, x e₀⟫.re • ofNonneg 1 zero_le_one` satisfies
`IsOperatorValuedWeight (bot_le : N ≤ M) T`, `¬ M.IsAbelian`, `T 1 ≠ 0`, and all equivalent
normality and lower-semicontinuity conditions of `thm_operator_valued_tfae_with_masa` and
`cor_operator_valued_commutative_determination`. -/
theorem nonAbelian_operatorValued_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let M : VonNeumannAlgebra H := ⊤
    let N : VonNeumannAlgebra H := ⊥
    let e₀ : H := EuclideanSpace.single 0 (1 : ℂ)
    let T : M → ExtendedPositive N := fun x ↦
      Real.toNNReal (⟪e₀, (x : H →L[ℂ] H) e₀⟫_ℂ).re • ExtendedPositive.ofNonneg (1 : N) zero_le_one
    ¬ M.IsAbelian ∧ IsOperatorValuedWeight (bot_le : N ≤ M) T ∧
      PreservesDirectedSupremaExt M N T ∧ PreservesCommutativeDirectedSupremaExt M N T ∧
      PreservesMASADirectedSupremaExt M N T ∧ T 1 ≠ 0 := by
  intro H M N e₀ T
  have hM : ¬ M.IsAbelian := VonNeumannAlgebra.not_isAbelian_top_fin_two
  have hExt : IsExtendedPositiveWeight M N T := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp [T]
      simp
    · intro x y hx hy
      dsimp [T]
      have hrx := inner_re_nonneg_of_nonneg e₀ hx
      have hry := inner_re_nonneg_of_nonneg e₀ hy
      have hadd : (⟪e₀, ((x : H →L[ℂ] H) + (y : H →L[ℂ] H)) e₀⟫_ℂ).re =
          (⟪e₀, (x : H →L[ℂ] H) e₀⟫_ℂ).re + (⟪e₀, (y : H →L[ℂ] H) e₀⟫_ℂ).re := by
        simp
      rw [hadd, Real.toNNReal_add hrx hry, add_smul]
    · intro r x hx
      have hsmul : (⟪e₀, ((((r : ℂ) • x : M) : H →L[ℂ] H)) e₀⟫_ℂ).re =
          (r : ℝ) * (⟪e₀, (x : H →L[ℂ] H) e₀⟫_ℂ).re := by simp
      change (⟪e₀, ((((r : ℂ) • x : M) : H →L[ℂ] H)) e₀⟫_ℂ).re.toNNReal •
          ExtendedPositive.ofNonneg (1 : N) zero_le_one =
        r • ((⟪e₀, (x : H →L[ℂ] H) e₀⟫_ℂ).re.toNNReal •
          ExtendedPositive.ofNonneg (1 : N) zero_le_one)
      rw [hsmul, Real.toNNReal_mul r.coe_nonneg, Real.toNNReal_coe, mul_smul]
  have hOp : IsOperatorValuedWeight (bot_le : N ≤ M) T := by
    refine ⟨hExt, fun b {x} hx ↦ ?_⟩
    obtain ⟨c, hc⟩ := VonNeumannAlgebra.mem_bot.mp b.2
    let r : ℝ≥0 := ⟨Complex.normSq c, Complex.normSq_nonneg c⟩
    have hcoeff : (star (VonNeumannAlgebra.inclusion (bot_le : N ≤ M) b) * x *
        VonNeumannAlgebra.inclusion (bot_le : N ≤ M) b) = (r : ℂ) • x := by
      apply Subtype.ext
      have hbc : (b : H →L[ℂ] H) = c • (1 : H →L[ℂ] H) := hc.symm
      change star (b : H →L[ℂ] H) * (x : H →L[ℂ] H) * (b : H →L[ℂ] H) =
        (r : ℂ) • (x : H →L[ℂ] H)
      rw [hbc, star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      congr 1
      rw [RCLike.star_def, Complex.mul_conj]
      rfl
    rw [hcoeff, hExt.map_smul r hx]
    ext ω
    rw [ExtendedPositive.conj_apply, ExtendedPositive.smul_apply]
    have hω_conj : ω.conj b = r • ω := by
      ext y
      rw [NormalPositiveFunctional.conj_apply, NormalPositiveFunctional.smul_apply]
      have hby : star b * y * b = (r : ℂ) • y := by
        apply Subtype.ext
        have hbc : (b : H →L[ℂ] H) = c • (1 : H →L[ℂ] H) := hc.symm
        change star (b : H →L[ℂ] H) * (y : H →L[ℂ] H) * (b : H →L[ℂ] H) =
          (r : ℂ) • (y : H →L[ℂ] H)
        rw [hbc, star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
        congr 1
        rw [RCLike.star_def, Complex.mul_conj]
        rfl
      rw [hby, ω.apply_smul]
    rw [hω_conj, ExtendedPositive.apply_smul]
  have hScal :
      ∀ ω : NormalPositiveFunctional N, M.PreservesDirectedSuprema (scalarizeWeight T ω) := by
    intro ω S x hne hpos hdir hlub
    have heq_on {y : M} (hy : 0 ≤ y) :
        scalarizeWeight T ω y =
          ENNReal.ofReal (ω 1).re * VonNeumannAlgebra.vectorWeight M e₀ y := by
      rw [scalarizeWeight_apply]
      dsimp [T]
      rw [ExtendedPositive.ofNonneg_apply, VonNeumannAlgebra.vectorWeight_apply_of_nonneg hy,
        mul_comm]
      rfl
    obtain ⟨s₀, hs₀⟩ := id hne
    have hx0 : 0 ≤ x := (hpos s₀ hs₀).trans (hlub.1 hs₀)
    have hvec := VonNeumannAlgebra.preservesDirectedSuprema_vectorWeight M e₀ S x hne hpos hdir hlub
    rw [heq_on hx0, hvec, ENNReal.mul_iSup]
    exact iSup_congr fun s ↦ (heq_on (hpos s.1 s.2)).symm
  have h5 := thm_operator_valued_tfae_with_masa M N hExt
  have hnorm : PreservesDirectedSupremaExt M N T := (h5.out 4 1).mp hScal
  have hcomm : PreservesCommutativeDirectedSupremaExt M N T := (h5.out 1 2).mp hnorm
  have hmasa : PreservesMASADirectedSupremaExt M N T := (h5.out 1 3).mp hnorm
  have hne0 : T 1 ≠ 0 := by
    intro h0
    let ω := NormalPositiveFunctional.vectorFunctional N e₀
    have hval := congrArg (fun h : ExtendedPositive N ↦ h ω) h0
    dsimp [T] at hval
    have h1 : (⟪e₀, (1 : H →L[ℂ] H) e₀⟫_ℂ).re = 1 := by
      dsimp [e₀]
      rw [one_apply_eq_self, EuclideanSpace.inner_single_left]
      simp
    have hω1 : (ω 1).re = 1 := by
      simpa [ω, NormalPositiveFunctional.vectorFunctional_apply] using h1
    rw [ExtendedPositive.ofNonneg_apply, h1, hω1] at hval
    simp at hval
  exact ⟨hM, hOp, hnorm, hcomm, hmasa, hne0⟩

end NonVacuity

end Papers.arxiv_2610_35774
