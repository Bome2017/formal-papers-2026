module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhouxiang Huang,
"Countable Compactness and Free Abelian Topological Groups", arXiv:2610.12131 (v1),
https://arxiv.org/abs/2610.12131. Original paper copyright (c) 2026 Zhouxiang Huang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Topology.Compactification.StoneCechChar
public import PaperLib.Topology.Compactification.Wallman
public import Mathlib.Topology.Compactness.CountablyCompact

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Stone--Čech Remainder $\omega^*$, Closed Ultrafilters, Baire Partitions, and $p$-Limits

This module formalizes the topological and ultrafilter preliminaries in Section 3 of Zhouxiang
Huang, *Countable Compactness and Free Abelian Topological Groups* (`arXiv:2610.12131v1`,
`countably_compact.tex`, lines 180--405):

1. **Free ultrafilters on $\mathbb{N}$, the remainder $\omega^* = \beta\mathbb{N} \setminus
   \mathbb{N}$, and clopen traces $D^*$**: free ultrafilters (`TopologicalSpace.IsFreeUltrafilter`),
   the Stone--Čech remainder `TopologicalSpace.omegaStar` with compactness, Hausdorff separation,
   Baire property, and nonemptiness, the canonical homeomorphisms
   `TopologicalSpace.stoneCechNatEquivUltrafilter : StoneCech ℕ ≃ₜ Ultrafilter ℕ` and
   `TopologicalSpace.omegaStarHomeomorphFreeUltrafilter :
   ↥omegaStar ≃ₜ {p : Ultrafilter ℕ // IsFreeUltrafilter p}`, and the clopen remainder traces
   `TopologicalSpace.omegaStarTrace` ($D^* = \overline{D}^{\beta\omega} \cap \omega^*$).
2. **Closed-ultrafilter closure and extension formulas**: characterization of membership in
   $\overline{A}^{\beta X}$ under $wX \simeq_{\mathrm{t}} \beta X$ for closed subsets $A$ of a
   normal space (`TopologicalSpace.wallmanHomeomorphStoneCech_mem_closure_iff`), and the singleton
   intersection formula $\{\overline{s}(p)\} = \bigcap_{A \in p} \overline{s(A)}^{\beta Y}$ for
   continuous maps $s : X \to Y$
   (`TopologicalSpace.singleton_stoneCechExtend_wallmanHomeomorphStoneCech_eq_biInter`).
3. **Density of $\Gamma(s, X)$ for countably compact targets**: for a countably compact subspace
   $X$ of a compact Hausdorff space $K$ and a sequence $s : \mathbb{N} \to K$ taking values in $X$,
   $\Gamma(s, X) = \{p \in \omega^* \mid \overline{s}(p) \in X\}$
   (`TopologicalSpace.gammaOmegaStar`) is dense in $\omega^*$
   (`TopologicalSpace.dense_gammaOmegaStar`).
4. **Finite closed partition lemma on nonempty Baire spaces**: for any finite family $\{E_j\}_{j
   \in J}$ of closed subsets of a nonempty Baire space $X$, at least one boolean atom
   $P_I = (\bigcap_{i \in I} E_i) \cap (\bigcap_{j \in J \setminus I} (X \setminus E_j))$
   (`TopologicalSpace.bairePartitionPiece`) contains a nonempty open subset of $X$
   (`TopologicalSpace.exists_isOpen_nonempty_subset_bairePartitionPiece`).
5. **$p$-limits in $\beta X$ and on $\omega^*$**: the $p$-limit relation
   `TopologicalSpace.IsUltrafilterLimStoneCech`, existence and uniqueness in $\beta X$
   (`TopologicalSpace.existsUnique_isUltrafilterLimStoneCech`), continuity and Stone--Čech
   restriction identity for `TopologicalSpace.omegaStarLim : (ℕ → C) → ↥omegaStar → C` into compact
   Hausdorff spaces (`TopologicalSpace.omegaStarLim_eq_stoneCechExtend`,
   `TopologicalSpace.continuous_omegaStarLim`, `TopologicalSpace.isClosed_omegaStarLim_eq`),
   accumulation points of injective sequences along free ultrafilters, and $\mathbb{Z}$-linear
   combination preservation in Hausdorff topological abelian groups
   (`TopologicalSpace.coe_omegaStarLim_eq_sum_zsmul`).

## Main declarations

- `TopologicalSpace.IsFreeUltrafilter`, `TopologicalSpace.omegaStar`,
  `TopologicalSpace.stoneCechNatEquivUltrafilter`,
  `TopologicalSpace.omegaStarHomeomorphFreeUltrafilter`, `TopologicalSpace.omegaStarTrace`:
  free ultrafilters on $\mathbb{N}$, the remainder $\omega^*$, ultrafilter homeomorphisms, and
  clopen remainder traces $D^*$.
- `TopologicalSpace.wallmanHomeomorphStoneCech_mem_closure_coe_iff`,
  `TopologicalSpace.wallmanHomeomorphStoneCech_mem_closure_iff`,
  `TopologicalSpace.singleton_stoneCechExtend_wallmanHomeomorphStoneCech_eq_biInter`,
  `TopologicalSpace.singleton_stoneCechExtend_wallmanHomeomorphStoneCech_eq_biInter_compact`:
  Wallman--Stone--Čech closure membership and singleton intersection formulas.
- `TopologicalSpace.gammaOmegaStar`, `TopologicalSpace.dense_gammaOmegaStar`,
  `TopologicalSpace.dense_gammaOmegaStar_coe`: density of $\Gamma(s, X)$ in $\omega^*$ for
  countably compact subspaces $X \subseteq K$.
- `TopologicalSpace.bairePartitionPiece`,
  `TopologicalSpace.exists_isOpen_nonempty_subset_bairePartitionPiece`,
  `TopologicalSpace.exists_isOpen_nonempty_subset_bairePartitionPiece_fin`: nonempty open subsets
  inside boolean partition pieces of finite closed families in nonempty Baire spaces.
- `TopologicalSpace.IsUltrafilterLimStoneCech`,
  `TopologicalSpace.existsUnique_isUltrafilterLimStoneCech`,
  `TopologicalSpace.existsUnique_isUltrafilterLimStoneCech_free`,
  `TopologicalSpace.omegaStarLim`, `TopologicalSpace.omegaStarLim_eq_stoneCechExtend`,
  `TopologicalSpace.continuous_omegaStarLim`, `TopologicalSpace.isClosed_omegaStarLim_eq`,
  `TopologicalSpace.IsFreeUltrafilter.accPt_of_injective_of_tendsto`,
  `TopologicalSpace.coe_omegaStarLim_eq_sum_zsmul`: $p$-limits in $\beta X$ and compact Hausdorff
  spaces, equalizer closedness, accumulation points, and $\mathbb{Z}$-linear compatibility.

## Source correspondence

- `countably_compact.tex` (`arXiv:2610.12131v1`, Section 3):
  - Preliminaries on $\omega^*$, $D^*$, and $\beta\omega$ (lines 180--210):
    `IsFreeUltrafilter`, `omegaStar`, `instCompactSpaceOmegaStar`, `t2Space_omegaStar`,
    `instBaireSpaceOmegaStar`, `instNonemptyOmegaStar`, `stoneCechNatEquivUltrafilter`,
    `omegaStarHomeomorphFreeUltrafilter`, `mem_closure_image_stoneCechUnit_nat_iff`,
    `isClopen_closure_image_stoneCechUnit_nat`,
    `isTopologicalBasis_range_closure_image_stoneCechUnit_nat`, `omegaStarTrace`,
    `exists_infinite_omegaStarTrace_subset_of_isOpen`,
    `isTopologicalBasis_omegaStarTrace_infinite`.
  -  (lines 212--226): `wallmanHomeomorphStoneCech_mem_closure_coe_iff`,
    `wallmanHomeomorphStoneCech_mem_closure_iff`.
  -  (lines 228--254):
    `singleton_stoneCechExtend_wallmanHomeomorphStoneCech_eq_biInter`,
    `singleton_stoneCechExtend_wallmanHomeomorphStoneCech_eq_biInter_compact`.
  -  (lines 256--289): `gammaOmegaStar`, `dense_gammaOmegaStar`,
    `dense_gammaOmegaStar_coe`, `exists_mem_omegaStarLim_mem_of_isCountablyCompact`,
    `exists_mem_coe_omegaStarLim_mem_of_isCountablyCompact`.
  -  (lines 290--323): `bairePartitionPiece`, `bairePartitionPiece_empty`,
    `bairePartitionPiece_univ`, `iUnion_bairePartitionPiece`,
    `exists_isOpen_nonempty_subset_bairePartitionPiece`,
    `exists_isOpen_nonempty_subset_bairePartitionPiece_fin`.
  - Definition of $p$-limit and  (lines 324--371, 562--564):
    `IsUltrafilterLimStoneCech`, `existsUnique_isUltrafilterLimStoneCech`,
    `existsUnique_isUltrafilterLimStoneCech_free`, `existsUnique_tendsto_ultrafilter_of_compact_t2`,
    `IsFreeUltrafilter.accPt_range_of_injective_of_tendsto`,
    `IsFreeUltrafilter.accPt_of_injective_of_tendsto`.
  -  (lines 372--405, 461--471): `omegaStarLim`,
    `omegaStarLim_eq_stoneCechExtend`, `omegaStarLim_eq_restrict_stoneCechExtend`,
    `continuous_omegaStarLim`, `isClosed_omegaStarLim_eq`, `tendsto_omegaStarLim`,
    `accPt_omegaStarLim_of_injective`, `accPt_coe_omegaStarLim_of_injective`,
    `coe_omegaStarLim_eq_finset_sum_zsmul`, `coe_omegaStarLim_eq_sum_zsmul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace TopologicalSpace

open Filter Function Set Topology

universe u v

/-! ### 1. Free ultrafilters on $\mathbb{N}$, the remainder $\omega^*$, and traces $D^*$ -/

section OmegaStar

/-- An ultrafilter `p` on `ℕ` is *free* (non-principal) if its underlying filter refines the
cofinite filter `Filter.cofinite`. -/
def IsFreeUltrafilter (p : Ultrafilter ℕ) : Prop :=
  (p : Filter ℕ) ≤ Filter.cofinite

/-- Definitional unfolding of `IsFreeUltrafilter`. -/
theorem isFreeUltrafilter_def (p : Ultrafilter ℕ) :
    IsFreeUltrafilter p = ((p : Filter ℕ) ≤ Filter.cofinite) := rfl

/-- Characterization of `IsFreeUltrafilter` via refinement of `Filter.cofinite`. -/
theorem isFreeUltrafilter_iff_le_cofinite {p : Ultrafilter ℕ} :
    IsFreeUltrafilter p ↔ (p : Filter ℕ) ≤ Filter.cofinite := Iff.rfl

/-- An ultrafilter on `ℕ` is free if and only if it is not a principal ultrafilter `pure n`. -/
@[simp, grind =]
theorem isFreeUltrafilter_iff_notMem_range_pure {p : Ultrafilter ℕ} :
    IsFreeUltrafilter p ↔ p ∉ Set.range (pure : ℕ → Ultrafilter ℕ) := by
  constructor
  · rintro hp ⟨n, rfl⟩
    have hmem : ({n}ᶜ : Set ℕ) ∈ (pure n : Ultrafilter ℕ) :=
      hp (Set.finite_singleton n).compl_mem_cofinite
    exact Ultrafilter.mem_pure.mp hmem rfl
  · intro hnot
    exact (Ultrafilter.le_cofinite_or_eq_pure p).resolve_right fun ⟨n, hn⟩ ↦ hnot ⟨n, hn.symm⟩

/-- No principal ultrafilter `pure n` on `ℕ` is free. -/
theorem not_isFreeUltrafilter_pure (n : ℕ) : ¬ IsFreeUltrafilter (pure n) := by
  simp

/-- `Filter.hyperfilter ℕ` is a free ultrafilter on `ℕ`. -/
theorem isFreeUltrafilter_hyperfilter : IsFreeUltrafilter (Filter.hyperfilter ℕ) :=
  Filter.hyperfilter_le_cofinite

/-- Every finite subset of `ℕ` has its complement in any free ultrafilter on `ℕ`. -/
theorem IsFreeUltrafilter.compl_mem_of_finite {p : Ultrafilter ℕ} (hp : IsFreeUltrafilter p)
    {F : Set ℕ} (hF : F.Finite) : Fᶜ ∈ p :=
  hp hF.compl_mem_cofinite

/-- Every member of a free ultrafilter on `ℕ` is infinite. -/
theorem IsFreeUltrafilter.infinite_of_mem {p : Ultrafilter ℕ} (hp : IsFreeUltrafilter p)
    {A : Set ℕ} (hA : A ∈ p) : A.Infinite := fun hfin ↦
  p.compl_notMem hA (hp.compl_mem_of_finite hfin)

/-- Every free ultrafilter on `ℕ` refines `Filter.atTop`. -/
theorem IsFreeUltrafilter.le_atTop {p : Ultrafilter ℕ} (hp : IsFreeUltrafilter p) :
    (p : Filter ℕ) ≤ Filter.atTop :=
  hp.trans_eq Nat.cofinite_eq_atTop

/-- The Stone--Čech remainder $\omega^* = \beta\mathbb{N} \setminus \mathbb{N}$ of the countable
discrete space $\mathbb{N}$. -/
def omegaStar : Set (StoneCech ℕ) :=
  (Set.range (stoneCechUnit : ℕ → StoneCech ℕ))ᶜ

/-- Definitional unfolding of `omegaStar`. -/
theorem omegaStar_def : omegaStar = (Set.range (stoneCechUnit : ℕ → StoneCech ℕ))ᶜ := rfl

@[simp, grind =]
theorem mem_omegaStar_iff {x : StoneCech ℕ} :
    x ∈ omegaStar ↔ x ∉ Set.range (stoneCechUnit : ℕ → StoneCech ℕ) := Iff.rfl

/-- No embedded natural number belongs to `omegaStar`. -/
theorem stoneCechUnit_notMem_omegaStar (n : ℕ) : stoneCechUnit n ∉ omegaStar := by
  simp

/-- Because discrete `ℕ` is locally compact, its Stone--Čech remainder `omegaStar` is closed in
`StoneCech ℕ`. -/
theorem isClosed_omegaStar : IsClosed omegaStar :=
  (isHausdorffCompactification_stoneCechUnit (X := ℕ)).locallyCompactSpace_iff_isClosed_remainder.mp
    inferInstance

/-- The Stone--Čech remainder `omegaStar` is a compact subset of `StoneCech ℕ`. -/
theorem isCompact_omegaStar : IsCompact omegaStar :=
  isClosed_omegaStar.isCompact

/-- Compactness of the subspace `↥omegaStar`. -/
instance instCompactSpaceOmegaStar : CompactSpace ↥omegaStar :=
  isCompact_iff_compactSpace.mp isCompact_omegaStar

/-- Hausdorff separation of the subspace `↥omegaStar`. -/
theorem t2Space_omegaStar : T2Space ↥omegaStar := inferInstance

/-- As a compact Hausdorff space, `↥omegaStar` is a Baire space. -/
instance instBaireSpaceOmegaStar : BaireSpace ↥omegaStar :=
  BaireSpace.of_t2Space_locallyCompactSpace

/-- Canonical homeomorphism `StoneCech ℕ ≃ₜ Ultrafilter ℕ` identifying $\beta\omega$ with the space
of ultrafilters on $\mathbb{N}$. -/
noncomputable def stoneCechNatEquivUltrafilter : StoneCech ℕ ≃ₜ Ultrafilter ℕ :=
  (compactificationEquivStoneCechOfDiscrete (I := ℕ)).symm.toHomeomorph

/-- Definitional unfolding of `stoneCechNatEquivUltrafilter`. -/
theorem stoneCechNatEquivUltrafilter_def :
    stoneCechNatEquivUltrafilter =
      (compactificationEquivStoneCechOfDiscrete (I := ℕ)).symm.toHomeomorph := rfl

/-- `stoneCechNatEquivUltrafilter` sends each embedded natural number `stoneCechUnit n` to the
principal ultrafilter `pure n`. -/
@[simp, grind =]
theorem stoneCechNatEquivUltrafilter_stoneCechUnit (n : ℕ) :
    stoneCechNatEquivUltrafilter (stoneCechUnit n) = pure n :=
  (compactificationEquivStoneCechOfDiscrete (I := ℕ)).symm_apply_iota n

/-- `stoneCechNatEquivUltrafilter.symm` sends each principal ultrafilter `pure n` to
`stoneCechUnit n`. -/
@[simp, grind =]
theorem stoneCechNatEquivUltrafilter_symm_pure (n : ℕ) :
    stoneCechNatEquivUltrafilter.symm (pure n) = stoneCechUnit n :=
  (compactificationEquivStoneCechOfDiscrete (I := ℕ)).apply_iota n

/-- `stoneCechNatEquivUltrafilter` coincides with the Stone--Čech extension of
`pure : ℕ → Ultrafilter ℕ`. -/
theorem stoneCechNatEquivUltrafilter_eq_stoneCechExtend :
    (stoneCechNatEquivUltrafilter : StoneCech ℕ → Ultrafilter ℕ) =
      stoneCechExtend (continuous_of_discreteTopology (f := (pure : ℕ → Ultrafilter ℕ))) := by
  refine stoneCech_hom_ext stoneCechNatEquivUltrafilter.continuous
    (continuous_stoneCechExtend _) ?_
  ext n
  simp

/-- `stoneCechNatEquivUltrafilter.symm` coincides with
`Ultrafilter.extend (stoneCechUnit : ℕ → StoneCech ℕ)`. -/
theorem stoneCechNatEquivUltrafilter_symm_eq_ultrafilterExtend :
    (stoneCechNatEquivUltrafilter.symm : Ultrafilter ℕ → StoneCech ℕ) =
      Ultrafilter.extend (stoneCechUnit : ℕ → StoneCech ℕ) := by
  refine Continuous.ext_on denseRange_pure stoneCechNatEquivUltrafilter.symm.continuous
    (continuous_ultrafilter_extend _) ?_
  rintro _ ⟨n, rfl⟩
  simp

/-- Under the identification $\beta\omega \simeq_{\mathrm{t}} \mathrm{Ultrafilter}\ \mathbb{N}$, the
closure $\overline{D}^{\beta\omega}$ of $D \subseteq \mathbb{N}$ consists precisely of those points
whose corresponding ultrafilter contains $D$. -/
@[simp, grind =]
theorem mem_closure_image_stoneCechUnit_nat_iff {D : Set ℕ} {z : StoneCech ℕ} :
    z ∈ closure (stoneCechUnit '' D) ↔ D ∈ stoneCechNatEquivUltrafilter z := by
  have hpre := stoneCechExtend_pure_preimage_basic_eq_closure (X := ℕ) (D := ℕ) continuous_id D
  have hcont : Continuous ((pure : ℕ → Ultrafilter ℕ) ∘ (id : ℕ → ℕ)) :=
    (continuous_of_discreteTopology (f := (pure : ℕ → Ultrafilter ℕ))).comp continuous_id
  have hext : stoneCechExtend hcont =
      (stoneCechNatEquivUltrafilter : StoneCech ℕ → Ultrafilter ℕ) := by
    rw [stoneCechNatEquivUltrafilter_eq_stoneCechExtend]
  rw [hext, Set.preimage_id] at hpre
  exact Set.ext_iff.mp hpre.symm z

/-- For every subset $D \subseteq \mathbb{N}$, $\overline{D}^{\beta\omega}$ is clopen in
`StoneCech ℕ`. -/
theorem isClopen_closure_image_stoneCechUnit_nat (D : Set ℕ) :
    IsClopen (closure (stoneCechUnit '' D)) := by
  have hEq : closure (stoneCechUnit '' D) =
      stoneCechNatEquivUltrafilter ⁻¹' {u : Ultrafilter ℕ | D ∈ u} := by
    ext z
    simp
  rw [hEq]
  exact ⟨(ultrafilter_isClosed_basic D).preimage stoneCechNatEquivUltrafilter.continuous,
    (ultrafilter_isOpen_basic D).preimage stoneCechNatEquivUltrafilter.continuous⟩

/-- The clopen closures $\{\overline{D}^{\beta\omega} \mid D \subseteq \mathbb{N}\}$ form a
topological basis for `StoneCech ℕ`. -/
theorem isTopologicalBasis_range_closure_image_stoneCechUnit_nat :
    IsTopologicalBasis (Set.range fun D : Set ℕ ↦ closure (stoneCechUnit '' D)) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨D, rfl⟩
    exact (isClopen_closure_image_stoneCechUnit_nat D).2
  · intro z U hzU hUo
    have hmem : stoneCechNatEquivUltrafilter.symm ⁻¹' U ∈ 𝓝 (stoneCechNatEquivUltrafilter z) :=
      (hUo.preimage stoneCechNatEquivUltrafilter.symm.continuous).mem_nhds (by simpa using hzU)
    rcases (IsTopologicalBasis.mem_nhds_iff ultrafilterBasis_is_basis).mp hmem with
      ⟨_, ⟨D, rfl⟩, hDz, hDU⟩
    refine ⟨closure (stoneCechUnit '' D), ⟨D, rfl⟩, ?_, fun w hw ↦ ?_⟩
    · rwa [mem_closure_image_stoneCechUnit_nat_iff]
    · have hwD : D ∈ stoneCechNatEquivUltrafilter w :=
        mem_closure_image_stoneCechUnit_nat_iff.mp hw
      simpa using hDU hwD

/-- A point `z : StoneCech ℕ` maps to a free ultrafilter under `stoneCechNatEquivUltrafilter` if and
only if `z ∈ omegaStar`. -/
@[grind =]
theorem isFreeUltrafilter_stoneCechNatEquivUltrafilter_iff {z : StoneCech ℕ} :
    IsFreeUltrafilter (stoneCechNatEquivUltrafilter z) ↔ z ∈ omegaStar := by
  rw [isFreeUltrafilter_iff_notMem_range_pure, mem_omegaStar_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, stoneCechNatEquivUltrafilter.injective
      ((stoneCechNatEquivUltrafilter_stoneCechUnit n).trans hn)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, (stoneCechNatEquivUltrafilter_stoneCechUnit n).symm⟩

/-- An ultrafilter `p : Ultrafilter ℕ` maps into `omegaStar` under
`stoneCechNatEquivUltrafilter.symm` if and only if `p` is free. -/
@[grind =]
theorem stoneCechNatEquivUltrafilter_symm_mem_omegaStar_iff {p : Ultrafilter ℕ} :
    stoneCechNatEquivUltrafilter.symm p ∈ omegaStar ↔ IsFreeUltrafilter p := by
  rw [← isFreeUltrafilter_stoneCechNatEquivUltrafilter_iff,
    stoneCechNatEquivUltrafilter.apply_symm_apply]

/-- Canonical homeomorphism `↥omegaStar ≃ₜ {p : Ultrafilter ℕ // IsFreeUltrafilter p}` identifying
the Stone--Čech remainder $\omega^*$ with the subspace of free ultrafilters on $\mathbb{N}$. -/
noncomputable def omegaStarHomeomorphFreeUltrafilter :
    ↥omegaStar ≃ₜ {p : Ultrafilter ℕ // IsFreeUltrafilter p} where
  toFun z := ⟨stoneCechNatEquivUltrafilter z.1,
    isFreeUltrafilter_stoneCechNatEquivUltrafilter_iff.mpr z.2⟩
  invFun p := ⟨stoneCechNatEquivUltrafilter.symm p.1,
    stoneCechNatEquivUltrafilter_symm_mem_omegaStar_iff.mpr p.2⟩
  left_inv z := Subtype.ext (stoneCechNatEquivUltrafilter.symm_apply_apply z.1)
  right_inv p := Subtype.ext (stoneCechNatEquivUltrafilter.apply_symm_apply p.1)
  continuous_toFun :=
    (stoneCechNatEquivUltrafilter.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (stoneCechNatEquivUltrafilter.symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem coe_omegaStarHomeomorphFreeUltrafilter_apply (p : ↥omegaStar) :
    ((omegaStarHomeomorphFreeUltrafilter p) : Ultrafilter ℕ) =
      stoneCechNatEquivUltrafilter p.1 := rfl

@[simp, grind =]
theorem coe_omegaStarHomeomorphFreeUltrafilter_symm_apply
    (p : {p : Ultrafilter ℕ // IsFreeUltrafilter p}) :
    ((omegaStarHomeomorphFreeUltrafilter.symm p) : StoneCech ℕ) =
      stoneCechNatEquivUltrafilter.symm p.1 := rfl

/-- The Stone--Čech remainder `↥omegaStar` is nonempty (witnessed via `Filter.hyperfilter ℕ`). -/
instance instNonemptyOmegaStar : Nonempty ↥omegaStar :=
  ⟨omegaStarHomeomorphFreeUltrafilter.symm ⟨Filter.hyperfilter ℕ, isFreeUltrafilter_hyperfilter⟩⟩

/-- The remainder trace $D^* = \overline{D}^{\beta\omega} \cap \omega^*$ of a subset
$D \subseteq \mathbb{N}$ inside `StoneCech ℕ`. -/
def omegaStarTrace (D : Set ℕ) : Set (StoneCech ℕ) :=
  closure (stoneCechUnit '' D) ∩ omegaStar

/-- Definitional unfolding of `omegaStarTrace`. -/
theorem omegaStarTrace_def (D : Set ℕ) :
    omegaStarTrace D = closure (stoneCechUnit '' D) ∩ omegaStar := rfl

@[simp, grind =]
theorem mem_omegaStarTrace_iff {D : Set ℕ} {z : StoneCech ℕ} :
    z ∈ omegaStarTrace D ↔ z ∈ closure (stoneCechUnit '' D) ∧ z ∈ omegaStar := Iff.rfl

/-- Ultrafilter membership characterization of `omegaStarTrace D`. -/
theorem mem_omegaStarTrace_iff_ultrafilter {D : Set ℕ} {z : StoneCech ℕ} :
    z ∈ omegaStarTrace D ↔ D ∈ stoneCechNatEquivUltrafilter z ∧ z ∈ omegaStar := by
  rw [mem_omegaStarTrace_iff, mem_closure_image_stoneCechUnit_nat_iff]

/-- A remainder point `p : ↥omegaStar` has `p.1 ∈ omegaStarTrace D` if and only if `D` belongs to
its associated free ultrafilter. -/
theorem coe_mem_omegaStarTrace_iff {D : Set ℕ} {p : ↥omegaStar} :
    p.1 ∈ omegaStarTrace D ↔ D ∈ (omegaStarHomeomorphFreeUltrafilter p).1 := by
  simp [p.2]

/-- In the subspace `↥omegaStar`, the trace `{p : ↥omegaStar | p.1 ∈ omegaStarTrace D}` is clopen
for every $D \subseteq \mathbb{N}$. -/
theorem isClopen_preimage_omegaStarTrace (D : Set ℕ) :
    IsClopen ((Subtype.val : ↥omegaStar → StoneCech ℕ) ⁻¹' omegaStarTrace D) := by
  have hEq : (Subtype.val : ↥omegaStar → StoneCech ℕ) ⁻¹' omegaStarTrace D =
      (Subtype.val : ↥omegaStar → StoneCech ℕ) ⁻¹' closure (stoneCechUnit '' D) := by
    ext p
    simp [p.2]
  rw [hEq]
  exact (isClopen_closure_image_stoneCechUnit_nat D).preimage continuous_subtype_val

/-- Neighborhood basis property of $D^*$ on $\omega^*$: for every open subset $U \subseteq \omega^*$
and every $p \in U$, there exists an infinite subset $D \subseteq \mathbb{N}$ such that
$p \in D^* \subseteq U$. -/
theorem exists_infinite_omegaStarTrace_subset_of_isOpen {U : Set ↥omegaStar} (hU : IsOpen U)
    {p : ↥omegaStar} (hp : p ∈ U) :
    ∃ D : Set ℕ, D.Infinite ∧ p.1 ∈ omegaStarTrace D ∧
      ((Subtype.val : ↥omegaStar → StoneCech ℕ) ⁻¹' omegaStarTrace D) ⊆ U := by
  let e := omegaStarHomeomorphFreeUltrafilter
  have hmem : e.symm ⁻¹' U ∈ 𝓝 (e p) :=
    (hU.preimage e.symm.continuous).mem_nhds (by simpa [e] using hp)
  rw [nhds_induced, Filter.mem_comap] at hmem
  rcases hmem with ⟨M, hMp, hMU⟩
  rcases (TopologicalSpace.IsTopologicalBasis.mem_nhds_iff ultrafilterBasis_is_basis).mp hMp with
    ⟨_, ⟨D, rfl⟩, hDp, hDM⟩
  refine ⟨D, (e p).2.infinite_of_mem hDp, ?_, fun q hq ↦ ?_⟩
  · rwa [coe_mem_omegaStarTrace_iff]
  · have hDq : D ∈ (e q).1 := (coe_mem_omegaStarTrace_iff (D := D) (p := q)).mp hq
    have hqU : e.symm (e q) ∈ U := hMU (hDM hDq)
    simpa [e] using hqU

/-- The clopen remainder traces $\{D^* \mid D \subseteq \mathbb{N}\ \text{infinite}\}$ form a
topological basis for `↥omegaStar`. -/
theorem isTopologicalBasis_omegaStarTrace_infinite :
    IsTopologicalBasis {V : Set ↥omegaStar | ∃ D : Set ℕ, D.Infinite ∧
      V = (Subtype.val : ↥omegaStar → StoneCech ℕ) ⁻¹' omegaStarTrace D} := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨D, -, rfl⟩
    exact (isClopen_preimage_omegaStarTrace D).2
  · intro p U hpU hUo
    obtain ⟨D, hD_inf, hpD, hDU⟩ := exists_infinite_omegaStarTrace_subset_of_isOpen hUo hpU
    exact ⟨_, ⟨D, hD_inf, rfl⟩, hpD, hDU⟩

end OmegaStar

/-! ### 2. Closed ultrafilters and continuous extensions on normal spaces -/

section WallmanStoneCechLemmas

variable {X : Type u} [TopologicalSpace X] [R0Space X] [NormalSpace X]

/-- Under the canonical homeomorphism `wallmanHomeomorphStoneCech : WallmanSpace X ≃ₜ StoneCech X`
for a normal $R_0$ space $X$, a closed ultrafilter `p : WallmanSpace X` maps into
$\overline{A}^{\beta X}$ for `A : Closeds X` if and only if `A ∈ p`. -/
@[simp, grind =]
theorem wallmanHomeomorphStoneCech_mem_closure_coe_iff (p : WallmanSpace X) (A : Closeds X) :
    wallmanHomeomorphStoneCech p ∈ closure (stoneCechUnit '' (A : Set X)) ↔ A ∈ p := by
  let e := (wallmanHomeomorphStoneCech (X := X))
  have himg : (stoneCechUnit : X → StoneCech X) '' (A : Set X) =
      e '' (wallmanUnit '' (A : Set X)) := by
    rw [← Set.image_comp, wallmanHomeomorphStoneCech_comp_wallmanUnit]
  rw [himg, ← e.image_closure, closure_image_wallmanUnit_coe]
  exact (e.injective.mem_set_image).trans WallmanSpace.mem_basicClosed_iff

/-- Unbundled form of `wallmanHomeomorphStoneCech_mem_closure_coe_iff` for any closed subset
$A \subseteq X$ of a normal $R_0$ space $X$: under `wallmanHomeomorphStoneCech`, `p` lies in
$\overline{A}^{\beta X}$ if and only if $\langle A, hA \rangle \in p$. -/
theorem wallmanHomeomorphStoneCech_mem_closure_iff (p : WallmanSpace X) {A : Set X}
    (hA : IsClosed A) :
    wallmanHomeomorphStoneCech p ∈ closure (stoneCechUnit '' A) ↔
      (⟨A, hA⟩ : Closeds X) ∈ p :=
  wallmanHomeomorphStoneCech_mem_closure_coe_iff p ⟨A, hA⟩

/-- Compatibility between `stoneCechExtend` and `wallmanExtend` along
`wallmanHomeomorphStoneCech`: for any continuous map $f : X \to K$ into a compact Hausdorff space
$K$, `(stoneCechExtend hf) ∘ wallmanHomeomorphStoneCech = wallmanExtend hf`. -/
theorem stoneCechExtend_wallmanHomeomorphStoneCech_apply {K : Type v} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {f : X → K} (hf : Continuous f) (p : WallmanSpace X) :
    stoneCechExtend hf (wallmanHomeomorphStoneCech p) = wallmanExtend hf p := by
  have hEq : stoneCechExtend hf ∘ (wallmanHomeomorphStoneCech : WallmanSpace X → StoneCech X) =
      wallmanExtend hf := by
    refine wallman_hom_ext ((continuous_stoneCechExtend hf).comp
      wallmanHomeomorphStoneCech.continuous) (continuous_wallmanExtend hf) ?_
    ext x
    simp
  exact congrFun hEq p

/-- Compact-Hausdorff target singleton intersection formula: for a normal $R_0$ space $X$, a
compact Hausdorff space $K$, a continuous map $s : X \to K$, and a closed ultrafilter
`p : WallmanSpace X`, the singleton $\{\overline{s}(p)\}$ equals
$\bigcap_{A \in p} \overline{s(A)}^K$. -/
theorem singleton_stoneCechExtend_wallmanHomeomorphStoneCech_eq_biInter_compact {K : Type v}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] {s : X → K} (hs : Continuous s)
    (p : WallmanSpace X) :
    ({stoneCechExtend hs (wallmanHomeomorphStoneCech p)} : Set K) =
      ⋂ A ∈ {F : Closeds X | F ∈ p}, closure (s '' (A : Set X)) := by
  rw [stoneCechExtend_wallmanHomeomorphStoneCech_apply hs p]
  ext k
  simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [eq_comm, wallmanExtend_eq_iff hs]

/-- Stone--Čech extension singleton intersection formula: for a normal $R_0$ space $X$, a
topological space $Y$, a continuous map $s : X \to Y$, and a closed ultrafilter
`p : WallmanSpace X`, the singleton $\{\overline{s}(p)\} \subseteq \beta Y$ of
$\overline{s} = \beta s : \beta X \to \beta Y$ equals
$\bigcap_{A \in p} \overline{s(A)}^{\beta Y}$. -/
theorem singleton_stoneCechExtend_wallmanHomeomorphStoneCech_eq_biInter {Y : Type v}
    [TopologicalSpace Y] {s : X → Y} (hs : Continuous s) (p : WallmanSpace X) :
    ({stoneCechExtend (continuous_stoneCechUnit.comp hs)
        (wallmanHomeomorphStoneCech p)} : Set (StoneCech Y)) =
      ⋂ A ∈ {F : Closeds X | F ∈ p}, closure (stoneCechUnit '' (s '' (A : Set X))) := by
  simpa only [Set.image_comp] using
    singleton_stoneCechExtend_wallmanHomeomorphStoneCech_eq_biInter_compact
      (continuous_stoneCechUnit.comp hs) p

end WallmanStoneCechLemmas

/-! ### 3. Density of $\Gamma(s, X)$ in $\omega^*$ for countably compact targets -/

section GammaOmegaStar

variable {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- For a sequence $s : \mathbb{N} \to K$ in a compact Hausdorff space $K$ and a subset
$X \subseteq K$, $\Gamma(s, X) = \{p \in \omega^* \mid \overline{s}(p) \in X\}$ is the set of
remainder points sent into $X$ by the Stone--Čech extension $\overline{s} : \beta\mathbb{N} \to K$.
-/
def gammaOmegaStar (s : ℕ → K) (X : Set K) : Set ↥omegaStar :=
  {p : ↥omegaStar | stoneCechExtend (continuous_of_discreteTopology (f := s)) p.1 ∈ X}

/-- Definitional unfolding of `gammaOmegaStar`. -/
theorem gammaOmegaStar_def (s : ℕ → K) (X : Set K) :
    gammaOmegaStar s X =
      {p : ↥omegaStar | stoneCechExtend (continuous_of_discreteTopology (f := s)) p.1 ∈ X} := rfl

@[simp, grind =]
theorem mem_gammaOmegaStar_iff {s : ℕ → K} {X : Set K} {p : ↥omegaStar} :
    p ∈ gammaOmegaStar s X ↔
      stoneCechExtend (continuous_of_discreteTopology (f := s)) p.1 ∈ X := Iff.rfl

/-- If $X$ is a countably compact subset of a compact Hausdorff space $K$ and $s : \mathbb{N} \to K$
satisfies $\forall n,\ s(n) \in X$, then $\Gamma(s, X)$ is dense in $\omega^*$. -/
theorem dense_gammaOmegaStar {X : Set K} (hX : IsCountablyCompact X) {s : ℕ → K}
    (hs : ∀ n, s n ∈ X) : Dense (gammaOmegaStar s X) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨p₀, hp₀⟩
  obtain ⟨D, hD_inf, -, hDU⟩ := exists_infinite_omegaStarTrace_subset_of_isOpen hU hp₀
  let l : Filter ℕ := Filter.atTop ⊓ 𝓟 D
  have hl_neBot : l.NeBot := by
    change (Filter.atTop ⊓ 𝓟 D).NeBot
    rw [← Nat.cofinite_eq_atTop]
    exact Filter.cofinite_inf_principal_neBot_iff.mpr hD_inf
  have hmap_neBot : (l.map s).NeBot := Filter.map_neBot
  have hmap_le : l.map s ≤ 𝓟 X :=
    (Filter.map_mono inf_le_right).trans
      (Filter.map_principal.trans_le (Filter.principal_mono.mpr
        (Set.image_subset_iff.mpr fun n _ ↦ hs n)))
  obtain ⟨x, hxX, hx_cl⟩ := hX hmap_le
  have hcomap_neBot : ((𝓝 x).comap s ⊓ l).NeBot := by
    rw [Filter.inf_neBot_iff]
    intro A hA B hB
    rcases Filter.mem_comap.mp hA with ⟨V, hVx, hVA⟩
    have hsB : s '' B ∈ l.map s :=
      Filter.mem_map.mpr (Filter.mem_of_superset hB (Set.subset_preimage_image s B))
    obtain ⟨_, hyV, n, hnB, rfl⟩ := Filter.inf_neBot_iff.mp hx_cl hVx hsB
    exact ⟨n, hVA hyV, hnB⟩
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le ((𝓝 x).comap s ⊓ l)
  have hu_tendsto : (u.map s : Filter K) ≤ 𝓝 x :=
    Filter.map_le_iff_le_comap.mpr (hu.trans inf_le_left)
  have hu_free : IsFreeUltrafilter u := by
    rw [isFreeUltrafilter_iff_le_cofinite, Nat.cofinite_eq_atTop]
    exact hu.trans (inf_le_right.trans inf_le_left)
  have hu_D : D ∈ u := Filter.le_principal_iff.mp (hu.trans (inf_le_right.trans inf_le_right))
  let p : ↥omegaStar := omegaStarHomeomorphFreeUltrafilter.symm ⟨u, hu_free⟩
  have hpU : p ∈ U := by
    apply hDU
    change p.1 ∈ omegaStarTrace D
    rw [coe_mem_omegaStarTrace_iff, omegaStarHomeomorphFreeUltrafilter.apply_symm_apply]
    exact hu_D
  have hs_eq : stoneCechExtend (continuous_of_discreteTopology (f := s)) p.1 = x := by
    have hlim : ultrafilterPointLim s u = x := ultrafilterPointLim_eq_iff.mpr hu_tendsto
    rw [ultrafilterPointLim_eq_stoneCechExtend,
      ← stoneCechNatEquivUltrafilter_symm_eq_ultrafilterExtend] at hlim
    exact hlim
  exact ⟨p, hpU, mem_gammaOmegaStar_iff.mpr (hs_eq ▸ hxX)⟩

/-- Subtype-valued map formulation of `dense_gammaOmegaStar`: for any countably compact subset
$X \subseteq K$ of a compact Hausdorff space $K$ and any map $s : \mathbb{N} \to \↥X$,
`gammaOmegaStar (Subtype.val ∘ s) X` is dense in $\omega^*$. -/
theorem dense_gammaOmegaStar_coe {X : Set K} (hX : IsCountablyCompact X) (s : ℕ → ↥X) :
    Dense (gammaOmegaStar (Subtype.val ∘ s) X) :=
  dense_gammaOmegaStar hX fun n ↦ (s n).2

end GammaOmegaStar

/-! ### 4. Boolean partition pieces of finite closed families in nonempty Baire spaces -/

section BairePartition

/-- For an indexed family $E : J \to \mathrm{Set}\ X$ and an index subset $I \subseteq J$, the
boolean partition piece $P_I = (\bigcap_{i \in I} E_i) \cap (\bigcap_{j \in I^{\mathrm{c}}}
(X \setminus E_j))$ consists of the points belonging to $E_j$ precisely for $j \in I$. -/
def bairePartitionPiece {J X : Type*} (E : J → Set X) (I : Set J) : Set X :=
  (⋂ i ∈ I, E i) ∩ (⋂ j ∈ Iᶜ, (E j)ᶜ)

/-- Definitional unfolding of `bairePartitionPiece`. -/
theorem bairePartitionPiece_def {J X : Type*} (E : J → Set X) (I : Set J) :
    bairePartitionPiece E I = (⋂ i ∈ I, E i) ∩ (⋂ j ∈ Iᶜ, (E j)ᶜ) := rfl

@[simp, grind =]
theorem mem_bairePartitionPiece_iff {J X : Type*} {E : J → Set X} {I : Set J} {x : X} :
    x ∈ bairePartitionPiece E I ↔ ∀ j : J, x ∈ E j ↔ j ∈ I := by
  simp only [bairePartitionPiece_def, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  exact ⟨fun ⟨h₁, h₂⟩ j ↦ ⟨fun hxj ↦ by_contra fun hjI ↦ h₂ j hjI hxj, fun hjI ↦ h₁ j hjI⟩,
    fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun j hj hxj ↦ hj ((h j).mp hxj)⟩⟩

/-- Empty-index boolean partition piece $P_\varnothing = \bigcap_{j \in J} (X \setminus E_j)$. -/
@[simp]
theorem bairePartitionPiece_empty {J X : Type*} (E : J → Set X) :
    bairePartitionPiece E ∅ = ⋂ j, (E j)ᶜ := by
  ext x
  simp

/-- Complement-of-union form $P_\varnothing = X \setminus \bigcup_{j \in J} E_j$. -/
theorem bairePartitionPiece_empty_eq_compl_iUnion {J X : Type*} (E : J → Set X) :
    bairePartitionPiece E ∅ = (⋃ j, E j)ᶜ := by
  rw [bairePartitionPiece_empty, Set.compl_iUnion]

/-- Full-index boolean partition piece $P_J = \bigcap_{j \in J} E_j$. -/
@[simp]
theorem bairePartitionPiece_univ {J X : Type*} (E : J → Set X) :
    bairePartitionPiece E Set.univ = ⋂ j, E j := by
  ext x
  simp

/-- The boolean partition pieces `{bairePartitionPiece E I | I : Set J}` cover `X`. -/
theorem iUnion_bairePartitionPiece {J X : Type*} (E : J → Set X) :
    (⋃ I : Set J, bairePartitionPiece E I) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨{j : J | x ∈ E j}, mem_bairePartitionPiece_iff.mpr fun _ ↦ Iff.rfl⟩

private lemma dense_compl_closure_of_inter_closed_open_empty_interior {X : Type*}
    [TopologicalSpace X] {F V : Set X} (hF : IsClosed F) (hV : IsOpen V)
    (hempty : ∀ U : Set X, IsOpen U → U.Nonempty → ¬ U ⊆ F ∩ V) :
    Dense (closure (F ∩ V))ᶜ := by
  rw [dense_iff_inter_open]
  intro W hW ⟨w, hwW⟩
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hWsub : W ⊆ closure (F ∩ V) := fun y hyW ↦ by
    by_contra hycl
    exact Set.eq_empty_iff_forall_notMem.mp hdisj y ⟨hyW, hycl⟩
  have hWF : W ⊆ F := hWsub.trans (hF.closure_subset_iff.mpr Set.inter_subset_left)
  obtain ⟨z, hzW, _, hzV⟩ := mem_closure_iff.mp (hWsub hwW) W hW hwW
  exact hempty (W ∩ V) (hW.inter hV) ⟨z, hzW, hzV⟩ fun y ⟨hyW, hyV⟩ ↦ ⟨hWF hyW, hyV⟩

/-- In any nonempty Baire space $X$, for every finite family $E : J \to \mathrm{Set}\ X$ of closed
subsets of $X$, there exist $I \subseteq J$ and a nonempty open subset $U \subseteq X$ contained in
`bairePartitionPiece E I`. -/
theorem exists_isOpen_nonempty_subset_bairePartitionPiece {X : Type*} [TopologicalSpace X]
    [BaireSpace X] [Nonempty X] {J : Type*} [Finite J] {E : J → Set X}
    (hE : ∀ j, IsClosed (E j)) :
    ∃ (I : Set J) (U : Set X), IsOpen U ∧ U.Nonempty ∧ U ⊆ bairePartitionPiece E I := by
  by_contra! hno
  have hopen : ∀ I : Set J, IsOpen (closure (bairePartitionPiece E I))ᶜ :=
    fun _ ↦ isClosed_closure.isOpen_compl
  have hdense : ∀ I : Set J, Dense (closure (bairePartitionPiece E I))ᶜ := fun I ↦
    dense_compl_closure_of_inter_closed_open_empty_interior
      (isClosed_biInter fun i _ ↦ hE i)
      ((Set.toFinite Iᶜ).isOpen_biInter fun j _ ↦ (hE j).isOpen_compl)
      (hno I)
  have hInter_dense : Dense (⋂ I : Set J, (closure (bairePartitionPiece E I))ᶜ) :=
    dense_iInter_of_isOpen hopen hdense
  obtain ⟨x, hx⟩ := hInter_dense.nonempty
  have hx_cov : x ∈ ⋃ I : Set J, bairePartitionPiece E I := by
    rw [iUnion_bairePartitionPiece]
    exact Set.mem_univ x
  rcases Set.mem_iUnion.mp hx_cov with ⟨I₀, hxI₀⟩
  exact Set.mem_iInter.mp hx I₀ (subset_closure hxI₀)

/-- `Fin m`-indexed specialization of `exists_isOpen_nonempty_subset_bairePartitionPiece`. -/
theorem exists_isOpen_nonempty_subset_bairePartitionPiece_fin {X : Type*} [TopologicalSpace X]
    [BaireSpace X] [Nonempty X] {m : ℕ} {E : Fin m → Set X} (hE : ∀ j, IsClosed (E j)) :
    ∃ (I : Set (Fin m)) (U : Set X), IsOpen U ∧ U.Nonempty ∧ U ⊆ bairePartitionPiece E I :=
  exists_isOpen_nonempty_subset_bairePartitionPiece hE

end BairePartition

/-! ### 5. $p$-limits in $\beta X$ and accumulation points along free ultrafilters -/

section UltrafilterLimStoneCech

section StoneCechLimit

variable {X : Type u} [TopologicalSpace X]

/-- A point $z \in \beta X$ is a *$p$-limit* of a sequence $b : \mathbb{N} \to X$ in `StoneCech X`
along an ultrafilter `p : Ultrafilter ℕ` if `{n : ℕ | stoneCechUnit (b n) ∈ U} ∈ p` for every
neighborhood $U \in \mathcal{N}(z)$ in `StoneCech X`. -/
def IsUltrafilterLimStoneCech (b : ℕ → X) (p : Ultrafilter ℕ) (z : StoneCech X) : Prop :=
  ∀ U ∈ 𝓝 z, {n : ℕ | stoneCechUnit (b n) ∈ U} ∈ p

/-- Definitional unfolding of `IsUltrafilterLimStoneCech`. -/
theorem isUltrafilterLimStoneCech_def (b : ℕ → X) (p : Ultrafilter ℕ) (z : StoneCech X) :
    IsUltrafilterLimStoneCech b p z =
      (∀ U ∈ 𝓝 z, {n : ℕ | stoneCechUnit (b n) ∈ U} ∈ p) := rfl

/-- `IsUltrafilterLimStoneCech b p z` holds if and only if `stoneCechUnit ∘ b` tends to `𝓝 z` along
`p`. -/
theorem isUltrafilterLimStoneCech_iff_tendsto {b : ℕ → X} {p : Ultrafilter ℕ} {z : StoneCech X} :
    IsUltrafilterLimStoneCech b p z ↔ Tendsto (stoneCechUnit ∘ b) p (𝓝 z) := Iff.rfl

/-- `IsUltrafilterLimStoneCech b p z` holds if and only if `z` equals
`ultrafilterPointLim (stoneCechUnit ∘ b) p`. -/
@[simp, grind =]
theorem isUltrafilterLimStoneCech_iff_eq_ultrafilterPointLim {b : ℕ → X} {p : Ultrafilter ℕ}
    {z : StoneCech X} :
    IsUltrafilterLimStoneCech b p z ↔ z = ultrafilterPointLim (stoneCechUnit ∘ b) p := by
  rw [isUltrafilterLimStoneCech_iff_tendsto, eq_comm, ultrafilterPointLim_eq_iff,
    Ultrafilter.coe_map]
  rfl

/-- Every sequence $b : \mathbb{N} \to X$ in a topological space $X$ has a unique $p$-limit in
`StoneCech X` along any ultrafilter `p : Ultrafilter ℕ`. -/
theorem existsUnique_isUltrafilterLimStoneCech (b : ℕ → X) (p : Ultrafilter ℕ) :
    ∃! z : StoneCech X, IsUltrafilterLimStoneCech b p z :=
  ⟨ultrafilterPointLim (stoneCechUnit ∘ b) p,
    isUltrafilterLimStoneCech_iff_eq_ultrafilterPointLim.mpr rfl,
    fun _ hz ↦ isUltrafilterLimStoneCech_iff_eq_ultrafilterPointLim.mp hz⟩

/-- Specialization of `existsUnique_isUltrafilterLimStoneCech` to free ultrafilters
`p : {p : Ultrafilter ℕ // IsFreeUltrafilter p}` on $\mathbb{N}$. -/
theorem existsUnique_isUltrafilterLimStoneCech_free (b : ℕ → X)
    (p : {p : Ultrafilter ℕ // IsFreeUltrafilter p}) :
    ∃! z : StoneCech X, IsUltrafilterLimStoneCech b p.1 z :=
  existsUnique_isUltrafilterLimStoneCech b p.1

/-- Every sequence $y : \mathbb{N} \to C$ in a compact Hausdorff space $C$ converges to a unique
point in $C$ along any ultrafilter `p : Ultrafilter ℕ`. -/
theorem existsUnique_tendsto_ultrafilter_of_compact_t2 {C : Type u} [TopologicalSpace C]
    [CompactSpace C] [T2Space C] (y : ℕ → C) (p : Ultrafilter ℕ) :
    ∃! c : C, Tendsto y p (𝓝 c) :=
  ⟨ultrafilterPointLim y p, ultrafilterPointLim_eq_iff.mp rfl,
    fun _ hc ↦ (ultrafilterPointLim_eq_iff.mpr hc).symm⟩

end StoneCechLimit

section AccPt

variable {Y : Type u} [TopologicalSpace Y]

/-- If an injective sequence $b : \mathbb{N} \to Y$ converges along a free ultrafilter `p` on `ℕ`
to $y \in Y$, then $y$ is an accumulation point of `Set.range b`. -/
theorem IsFreeUltrafilter.accPt_range_of_injective_of_tendsto {p : Ultrafilter ℕ}
    (hp : IsFreeUltrafilter p) {b : ℕ → Y} (hb : Function.Injective b) {y : Y}
    (hlim : Tendsto b p (𝓝 y)) : AccPt y (𝓟 (Set.range b)) := by
  rw [accPt_iff_nhds]
  intro U hU
  have hfin : (b ⁻¹' {y}).Finite :=
    Set.Subsingleton.finite fun i hi j hj ↦ hb (hi.trans hj.symm)
  have hmem : b ⁻¹' U ∩ (b ⁻¹' {y})ᶜ ∈ p :=
    Filter.inter_mem (hlim hU) (hp.compl_mem_of_finite hfin)
  obtain ⟨n, hnU, hny⟩ := Filter.nonempty_of_mem hmem
  exact ⟨b n, ⟨hnU, Set.mem_range_self n⟩, hny⟩

/-- If an injective sequence $b : \mathbb{N} \to Y$ with `Set.range b ⊆ D` converges along a free
ultrafilter `p` on `ℕ` to $y \in Y$, then $y$ is an accumulation point of $D$. -/
theorem IsFreeUltrafilter.accPt_of_injective_of_tendsto {p : Ultrafilter ℕ}
    (hp : IsFreeUltrafilter p) {b : ℕ → Y} (hb : Function.Injective b) {D : Set Y}
    (hD : Set.range b ⊆ D) {y : Y} (hlim : Tendsto b p (𝓝 y)) : AccPt y (𝓟 D) :=
  (hp.accPt_range_of_injective_of_tendsto hb hlim).mono (Filter.principal_mono.mpr hD)

end AccPt

end UltrafilterLimStoneCech

/-! ### 6. Continuity, equalizers, and $\mathbb{Z}$-linearity of $\omega^*$-limits -/

section OmegaStarLim

section CompactTarget

variable {C : Type u} [TopologicalSpace C]

/-- For a sequence $y : \mathbb{N} \to C$ and a remainder point $p \in \omega^*$,
`omegaStarLim y p` is the ultrafilter point limit $p\text{-}\lim_{n \in \omega} y_n$ along the free
ultrafilter associated to $p$. -/
noncomputable def omegaStarLim (y : ℕ → C) (p : ↥omegaStar) : C :=
  ultrafilterPointLim y (omegaStarHomeomorphFreeUltrafilter p).1

/-- Definitional unfolding of `omegaStarLim`. -/
theorem omegaStarLim_def (y : ℕ → C) (p : ↥omegaStar) :
    omegaStarLim y p = ultrafilterPointLim y (omegaStarHomeomorphFreeUltrafilter p).1 := rfl

section CompactHausdorff

variable [CompactSpace C] [T2Space C]

/-- For any sequence $y : \mathbb{N} \to C$ in a compact Hausdorff space $C$ and any $p \in
\omega^*$, `omegaStarLim y p` coincides with the Stone--Čech extension $\overline{y} : \beta\omega
\to C$ evaluated at $p$. -/
theorem omegaStarLim_eq_stoneCechExtend (y : ℕ → C) (p : ↥omegaStar) :
    omegaStarLim y p = stoneCechExtend (continuous_of_discreteTopology (f := y)) p.1 := by
  rw [omegaStarLim_def, coe_omegaStarHomeomorphFreeUltrafilter_apply,
    ultrafilterPointLim_eq_stoneCechExtend,
    ← stoneCechNatEquivUltrafilter_symm_eq_ultrafilterExtend,
    stoneCechNatEquivUltrafilter.symm_apply_apply]

/-- Function-level form $y(\cdot) = \overline{y}|_{\omega^*}$ of
`omegaStarLim_eq_stoneCechExtend`. -/
theorem omegaStarLim_eq_restrict_stoneCechExtend (y : ℕ → C) :
    omegaStarLim y = stoneCechExtend (continuous_of_discreteTopology (f := y)) ∘ Subtype.val :=
  funext (omegaStarLim_eq_stoneCechExtend y)

/-- Continuity of the $\omega^*$-limit map `omegaStarLim y : ↥omegaStar → C` into any compact
Hausdorff space $C$. -/
@[continuity, fun_prop]
theorem continuous_omegaStarLim (y : ℕ → C) : Continuous (omegaStarLim y) := by
  rw [omegaStarLim_eq_restrict_stoneCechExtend]
  exact (continuous_stoneCechExtend _).comp continuous_subtype_val

/-- For any two sequences $u, v : \mathbb{N} \to C$ in a compact Hausdorff space $C$, the equalizer
$\{p \in \omega^* \mid p\text{-}\lim_n u_n = p\text{-}\lim_n v_n\}$ is closed in $\omega^*$. -/
theorem isClosed_omegaStarLim_eq {u v : ℕ → C} :
    IsClosed {p : ↥omegaStar | omegaStarLim u p = omegaStarLim v p} :=
  isClosed_eq (continuous_omegaStarLim u) (continuous_omegaStarLim v)

/-- Convergence of $y : \mathbb{N} \to C$ to `omegaStarLim y p` along the free ultrafilter
associated to $p \in \omega^*$. -/
theorem tendsto_omegaStarLim (y : ℕ → C) (p : ↥omegaStar) :
    Tendsto y (omegaStarHomeomorphFreeUltrafilter p).1 (𝓝 (omegaStarLim y p)) :=
  ultrafilterPointLim_eq_iff.mp (omegaStarLim_def y p).symm

@[simp]
theorem omegaStarLim_const (c : C) (p : ↥omegaStar) : omegaStarLim (fun _ ↦ c) p = c :=
  tendsto_nhds_unique (tendsto_omegaStarLim (fun _ ↦ c) p) tendsto_const_nhds

/-- Ready-to-use density consequence for `omegaStarLim`: if $X \subseteq C$ is countably compact,
$s : \mathbb{N} \to C$ takes values in $X$, and $U \subseteq \omega^*$ is nonempty and open, then
there exists $p \in U$ such that `omegaStarLim s p ∈ X`. -/
theorem exists_mem_omegaStarLim_mem_of_isCountablyCompact {X : Set C} (hX : IsCountablyCompact X)
    {s : ℕ → C} (hs : ∀ n, s n ∈ X) {U : Set ↥omegaStar} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ p ∈ U, omegaStarLim s p ∈ X := by
  obtain ⟨p, hpU, hpX⟩ := (dense_gammaOmegaStar hX hs).inter_open_nonempty U hUo hUne
  rw [mem_gammaOmegaStar_iff, ← omegaStarLim_eq_stoneCechExtend] at hpX
  exact ⟨p, hpU, hpX⟩

/-- Every $\omega^*$-limit of an injective sequence $b : \mathbb{N} \to C$ in a compact Hausdorff
space $C$ is an accumulation point of `Set.range b`. -/
theorem accPt_omegaStarLim_range_of_injective {b : ℕ → C} (hb : Function.Injective b)
    (p : ↥omegaStar) : AccPt (omegaStarLim b p) (𝓟 (Set.range b)) :=
  (omegaStarHomeomorphFreeUltrafilter p).2.accPt_range_of_injective_of_tendsto hb
    (tendsto_omegaStarLim b p)

/-- Every $\omega^*$-limit of an injective sequence $b : \mathbb{N} \to C$ with `Set.range b ⊆ D`
in a compact Hausdorff space $C$ is an accumulation point of $D$. -/
theorem accPt_omegaStarLim_of_injective {b : ℕ → C} (hb : Function.Injective b) {D : Set C}
    (hD : Set.range b ⊆ D) (p : ↥omegaStar) : AccPt (omegaStarLim b p) (𝓟 D) :=
  (omegaStarHomeomorphFreeUltrafilter p).2.accPt_of_injective_of_tendsto hb hD
    (tendsto_omegaStarLim b p)

end CompactHausdorff

end CompactTarget

section AmbientCompactSubset

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y]

/-- Ambient-space formulation of `exists_mem_omegaStarLim_mem_of_isCountablyCompact` for a
countably compact subset $X$ contained in a compact subset $K$ of a Hausdorff space $Y$: if
$s : \mathbb{N} \to \↥K$ satisfies $(s_n : Y) \in X$ for all $n$ and $U \subseteq \omega^*$ is
nonempty and open, there exists $p \in U$ with $(s(p) : Y) \in X$. -/
theorem exists_mem_coe_omegaStarLim_mem_of_isCountablyCompact {K X : Set Y} (hK : IsCompact K)
    (hXK : X ⊆ K) (hX : IsCountablyCompact X) {s : ℕ → ↥K} (hs : ∀ n, (s n : Y) ∈ X)
    {U : Set ↥omegaStar} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ p ∈ U, (↑(omegaStarLim s p) : Y) ∈ X := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let X' : Set ↥K := (Subtype.val : ↥K → Y) ⁻¹' X
  have hX'_img : (Subtype.val : ↥K → Y) '' X' = X :=
    Set.image_preimage_eq_of_subset (by rwa [Subtype.range_coe])
  have hX' : IsCountablyCompact X' := Subtype.isCountablyCompact_iff.mpr (hX'_img.symm ▸ hX)
  exact exists_mem_omegaStarLim_mem_of_isCountablyCompact hX' hs hUo hUne

/-- Ambient-space accumulation-point property for an injective sequence $b : \mathbb{N} \to \↥C$ in
a compact subset $C$ of a Hausdorff space $Y$: if $(b_n : Y) \in D$ for all $n$, then
$(b(p) : Y)$ is an accumulation point of $D$ for every $p \in \omega^*$. -/
theorem accPt_coe_omegaStarLim_of_injective {C D : Set Y} (hC : IsCompact C) {b : ℕ → ↥C}
    (hb : Function.Injective b) (hD : ∀ n, (b n : Y) ∈ D) (p : ↥omegaStar) :
    AccPt (↑(omegaStarLim b p) : Y) (𝓟 D) := by
  have : CompactSpace ↥C := isCompact_iff_compactSpace.mp hC
  have hb' : Function.Injective (fun n ↦ (b n : Y)) := Subtype.val_injective.comp hb
  have hlim : Tendsto (fun n ↦ (b n : Y)) (omegaStarHomeomorphFreeUltrafilter p).1
      (𝓝 (↑(omegaStarLim b p) : Y)) :=
    (continuous_subtype_val.tendsto (omegaStarLim b p)).comp (tendsto_omegaStarLim b p)
  exact (omegaStarHomeomorphFreeUltrafilter p).2.accPt_of_injective_of_tendsto hb'
    (Set.range_subset_iff.mpr hD) hlim

end AmbientCompactSubset

section TopologicalAddGroup

variable {G : Type u} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]

/-- Algebraic limit compatibility across finite `Finset`-indexed $\mathbb{Z}$-linear combinations
in a Hausdorff topological abelian group $G$: if $C, K \subseteq G$ are compact and
$b_n = \sum_{i \in s} q_i x_{i, n}$ holds in $G$ for all $n \in \mathbb{N}$, then
$b(p) = \sum_{i \in s} q_i x_i(p)$ holds in $G$ for every $p \in \omega^*$. -/
theorem coe_omegaStarLim_eq_finset_sum_zsmul {C K : Set G} (hC : IsCompact C) (hK : IsCompact K)
    {ι : Type*} (s : Finset ι) {b : ℕ → ↥C} {q : ι → ℤ} {x : ι → ℕ → ↥K}
    (hb : ∀ n : ℕ, (b n : G) = ∑ i ∈ s, q i • (x i n : G)) (p : ↥omegaStar) :
    (↑(omegaStarLim b p) : G) = ∑ i ∈ s, q i • (↑(omegaStarLim (x i) p) : G) := by
  have : CompactSpace ↥C := isCompact_iff_compactSpace.mp hC
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let u : Ultrafilter ℕ := (omegaStarHomeomorphFreeUltrafilter p).1
  have hlim_b : Tendsto (fun n ↦ (b n : G)) u (𝓝 (↑(omegaStarLim b p) : G)) :=
    (continuous_subtype_val.tendsto (omegaStarLim b p)).comp (tendsto_omegaStarLim b p)
  have hlim_sum : Tendsto (fun n ↦ ∑ i ∈ s, q i • (x i n : G)) u
      (𝓝 (∑ i ∈ s, q i • (↑(omegaStarLim (x i) p) : G))) := by
    refine tendsto_finsetSum s fun i _ ↦ ?_
    have hxi : Tendsto (fun n ↦ (x i n : G)) u (𝓝 (↑(omegaStarLim (x i) p) : G)) :=
      (continuous_subtype_val.tendsto (omegaStarLim (x i) p)).comp (tendsto_omegaStarLim (x i) p)
    exact ((continuous_zsmul (q i)).tendsto (↑(omegaStarLim (x i) p) : G)).comp hxi
  rw [show (fun n ↦ (b n : G)) = fun n ↦ ∑ i ∈ s, q i • (x i n : G) from funext hb] at hlim_b
  exact tendsto_nhds_unique hlim_b hlim_sum

/-- `Fin r`-indexed specialization of `coe_omegaStarLim_eq_finset_sum_zsmul`: in a Hausdorff
topological abelian group $G$ with compact subsets $C, K \subseteq G$, if
$(b_n : G) = \sum_{i = 1}^r q_i (x_{i, n} : G)$ for all $n \in \mathbb{N}$, then
$(b(p) : G) = \sum_{i = 1}^r q_i (x_i(p) : G)$ for every $p \in \omega^*$. -/
theorem coe_omegaStarLim_eq_sum_zsmul {C K : Set G} (hC : IsCompact C) (hK : IsCompact K)
    {r : ℕ} {b : ℕ → ↥C} {q : Fin r → ℤ} {x : Fin r → ℕ → ↥K}
    (hb : ∀ n : ℕ, (b n : G) = ∑ i, q i • (x i n : G)) (p : ↥omegaStar) :
    (↑(omegaStarLim b p) : G) = ∑ i, q i • (↑(omegaStarLim (x i) p) : G) :=
  coe_omegaStarLim_eq_finset_sum_zsmul hC hK Finset.univ hb p

end TopologicalAddGroup

end OmegaStarLim

end TopologicalSpace
