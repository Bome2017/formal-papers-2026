module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoxi Chen, Qingguo Li, Longchun Wang,
   "$PF$-well-filtered spaces", arXiv:2610.21578v1, https://arxiv.org/abs/2610.21578v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.DomainTopology.PFWellFiltered

/-!
# PF-Well-Filtered Spaces, PF-Sober Spaces, and Rudin Spaces

This module formalizes the preliminary specialization-cut definitions and Section 3 results
(Lemma 3.3 through Remark 3.9) of Ruoxi Chen, Qingguo Li, and Longchun Wang,
"$PF$-well-filtered spaces" (`arXiv:2610.21578v1`), resolving the open problem of Li, Yuan, and
Zhao on the coincidence of $PF$-well-filteredness and $PF$-sobriety for locally compact spaces,
establishing Dedekind--MacNeille cut characterizations of $PF$-well-filtered and $PF$-sober $T_0$
spaces, and extending the coincidence to all Rudin spaces.

## Main declarations

- `Papers.arxiv_2610_21578.specializationUpperBounds`,
  `Papers.arxiv_2610_21578.specializationLowerBounds`,
  `Papers.arxiv_2610_21578.dedekindCutClosure`,
  `Papers.arxiv_2610_21578.IsSpecializationCut`: upper bounds $F^u$, lower bounds $F^l$,
  Dedekind--MacNeille cut closure $F^{ul} = (F^u)^l$, and cut predicate $F^{ul} = F$ with respect
  to the specialization preorder.
- `Papers.arxiv_2610_21578.rudinClosedSets`,
  `Papers.arxiv_2610_21578.irreducibleClosedSets`: the families $RD(X)$ of Rudin closed subsets
  and $Irr_C(X)$ of irreducible closed subsets of a topological space $X$.
- `Papers.arxiv_2610_21578.exists_smythPowerSpace_between_of_isCompact_subset_isOpen`:
  compact-saturated interpolation $C \subseteq \mathrm{int}(L) \subseteq L \subseteq U$ in
  locally compact spaces (Lemma 3.3).
- `Papers.arxiv_2610_21578.isPFWellFilteredSpace_iff_isPFSoberSpace_of_locallyCompactSpace`:
  equivalence of $PF$-well-filteredness and $PF$-sobriety on locally compact spaces (Theorem 3.4).
- `Papers.arxiv_2610_21578.topological_rudin_lemma`: Heckmann--Keimel's topological Rudin lemma
  for irreducible subsets of the Smyth power space $Q(X)$ (Lemma 3.5).
- `Papers.arxiv_2610_21578.isPFWellFilteredSpace_iff_forall_rudinClosed_cut`: characterization of
  $PF$-well-filtered $T_0$ spaces via $C = C^{ul}$ for all $C \in RD(X)$ (Proposition 3.6).
- `Papers.arxiv_2610_21578.isPFSoberSpace_iff_forall_irreducibleClosed_cut`: characterization of
  $PF$-sober $T_0$ spaces via $C = C^{ul}$ for all $C \in Irr_C(X)$ (Proposition 3.7).
- `Papers.arxiv_2610_21578.isPFWellFilteredSpace_iff_isPFSoberSpace_of_isRudinSpace`:
  equivalence of $PF$-well-filteredness and $PF$-sobriety on Rudin spaces (Theorem 3.8).
- `Papers.arxiv_2610_21578.isRudinSpace_of_locallyCompactSpace`: every locally compact $T_0$
  space is a Rudin space (Remark 3.9).

## Source correspondence

Cites `PF-well-filtered_spaces.tex` (`arXiv:2610.21578v1`):

- Section 2, lines 152--156 ($F^u$, $F^l$, $F^{ul}$, cuts, $Irr_C(X)$, and $RD(X)$):
  `Papers.arxiv_2610_21578.specializationUpperBounds`,
  `Papers.arxiv_2610_21578.specializationLowerBounds`,
  `Papers.arxiv_2610_21578.dedekindCutClosure`,
  `Papers.arxiv_2610_21578.IsSpecializationCut`,
  `Papers.arxiv_2610_21578.rudinClosedSets`,
  `Papers.arxiv_2610_21578.irreducibleClosedSets`.
- Section 3, Lemma 3.3 (lines 208--214):
  `Papers.arxiv_2610_21578.exists_smythPowerSpace_between_of_isCompact_subset_isOpen`.
- Section 3, Theorem 3.4 (lines 216--234):
  `Papers.arxiv_2610_21578.isPFWellFilteredSpace_iff_isPFSoberSpace_of_locallyCompactSpace`.
- Section 3, Lemma 3.5 (lines 239--242):
  `Papers.arxiv_2610_21578.topological_rudin_lemma`.
- Section 3, Proposition 3.6 (lines 244--260):
  `Papers.arxiv_2610_21578.isPFWellFilteredSpace_iff_forall_rudinClosed_cut`.
- Section 3, Proposition 3.7 (lines 264--266):
  `Papers.arxiv_2610_21578.isPFSoberSpace_iff_forall_irreducibleClosed_cut`.
- Section 3, Theorem 3.8 (lines 268--274):
  `Papers.arxiv_2610_21578.isPFWellFilteredSpace_iff_isPFSoberSpace_of_isRudinSpace`.
- Section 3, Remark 3.9 (lines 276--278):
  `Papers.arxiv_2610_21578.isRudinSpace_of_locallyCompactSpace`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology TopologicalSpace

namespace Papers.arxiv_2610_21578

/-! ### Preliminaries: specialization bounds, Dedekind cuts, $RD(X)$, and $Irr_C(X)$ -/

section Preliminaries

variable {X : Type*} [TopologicalSpace X]

/-- The set $F^u$ of upper bounds of a subset $F \subseteq X$ with respect to the
specialization preorder on $X$. -/
@[expose] def specializationUpperBounds (F : Set X) : Set X :=
  Specialization.ofEquiv '' upperBounds (Specialization.ofEquiv ⁻¹' F)

/-- Definitional unfolding of `specializationUpperBounds`. -/
theorem specializationUpperBounds_def (F : Set X) :
    specializationUpperBounds F =
      Specialization.ofEquiv '' upperBounds (Specialization.ofEquiv ⁻¹' F) :=
  rfl

/-- Membership characterization for `specializationUpperBounds`. -/
@[simp, grind =]
theorem mem_specializationUpperBounds_iff {F : Set X} {x : X} :
    x ∈ specializationUpperBounds F ↔ ∀ y ∈ F, x ⤳ y := by
  rw [specializationUpperBounds_def]
  constructor
  · rintro ⟨z, hz, rfl⟩ y hy
    have hle : Specialization.toEquiv y ≤ z := hz hy
    rw [← Specialization.toEquiv_ofEquiv z] at hle
    exact Specialization.toEquiv_le_toEquiv.mp hle
  · intro h
    refine ⟨Specialization.toEquiv x, fun z hz ↦ ?_, Specialization.ofEquiv_toEquiv x⟩
    have hle : Specialization.toEquiv (Specialization.ofEquiv z) ≤ Specialization.toEquiv x :=
      Specialization.toEquiv_le_toEquiv.mpr (h _ hz)
    rwa [Specialization.toEquiv_ofEquiv] at hle

/-- The set $F^l$ of lower bounds of a subset $F \subseteq X$ with respect to the
specialization preorder on $X$. -/
@[expose] def specializationLowerBounds (F : Set X) : Set X :=
  Specialization.ofEquiv '' lowerBounds (Specialization.ofEquiv ⁻¹' F)

/-- Definitional unfolding of `specializationLowerBounds`. -/
theorem specializationLowerBounds_def (F : Set X) :
    specializationLowerBounds F =
      Specialization.ofEquiv '' lowerBounds (Specialization.ofEquiv ⁻¹' F) :=
  rfl

/-- Membership characterization for `specializationLowerBounds`. -/
@[simp, grind =]
theorem mem_specializationLowerBounds_iff {F : Set X} {x : X} :
    x ∈ specializationLowerBounds F ↔ ∀ y ∈ F, y ⤳ x := by
  rw [specializationLowerBounds_def]
  constructor
  · rintro ⟨z, hz, rfl⟩ y hy
    have hle : z ≤ Specialization.toEquiv y := hz hy
    rw [← Specialization.toEquiv_ofEquiv z] at hle
    exact Specialization.toEquiv_le_toEquiv.mp hle
  · intro h
    refine ⟨Specialization.toEquiv x, fun z hz ↦ ?_, Specialization.ofEquiv_toEquiv x⟩
    have hle : Specialization.toEquiv x ≤ Specialization.toEquiv (Specialization.ofEquiv z) :=
      Specialization.toEquiv_le_toEquiv.mpr (h _ hz)
    rwa [Specialization.toEquiv_ofEquiv] at hle

/-- The Dedekind--MacNeille cut closure $F^{ul} = (F^u)^l$ of a subset $F \subseteq X$ with
respect to the specialization preorder on $X$. -/
@[expose] def dedekindCutClosure (F : Set X) : Set X :=
  specializationLowerBounds (specializationUpperBounds F)

/-- Definitional unfolding of `dedekindCutClosure`. -/
theorem dedekindCutClosure_def (F : Set X) :
    dedekindCutClosure F = specializationLowerBounds (specializationUpperBounds F) :=
  rfl

/-- Representation of `dedekindCutClosure F` as the image of `lowerBounds (upperBounds _)`
under `Specialization.ofEquiv`. -/
theorem dedekindCutClosure_eq_image (F : Set X) :
    dedekindCutClosure F =
      Specialization.ofEquiv '' lowerBounds (upperBounds (Specialization.ofEquiv ⁻¹' F)) := by
  rw [dedekindCutClosure_def, specializationLowerBounds_def, specializationUpperBounds_def,
    Specialization.ofEquiv.preimage_image]

/-- A subset $F \subseteq X$ is a specialization cut if $F^{ul} = F$. -/
@[expose] def IsSpecializationCut (F : Set X) : Prop :=
  dedekindCutClosure F = F

/-- Definitional unfolding of `IsSpecializationCut`. -/
theorem isSpecializationCut_def (F : Set X) :
    IsSpecializationCut F = (dedekindCutClosure F = F) :=
  rfl

/-- Characterization of `IsSpecializationCut` in terms of `lowerBounds` and `upperBounds` in
`Specialization X`. -/
@[simp, grind =]
theorem isSpecializationCut_iff (F : Set X) :
    IsSpecializationCut F ↔
      lowerBounds (upperBounds (Specialization.ofEquiv ⁻¹' F)) =
        Specialization.ofEquiv ⁻¹' F := by
  rw [isSpecializationCut_def, dedekindCutClosure_eq_image]
  constructor
  · intro h
    conv_rhs => rw [← h]
    rw [Specialization.ofEquiv.preimage_image]
  · intro h
    rw [h, Specialization.ofEquiv.image_preimage]

end Preliminaries

section ClosedFamilies

/-- The collection $RD(X)$ of closed subsets of $X$ having the Rudin property (`IsKFSet`). -/
@[expose] def rudinClosedSets (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {C | IsClosed C ∧ IsKFSet C}

/-- Definitional unfolding of `rudinClosedSets`. -/
theorem rudinClosedSets_def (X : Type*) [TopologicalSpace X] :
    rudinClosedSets X = {C | IsClosed C ∧ IsKFSet C} :=
  rfl

/-- Membership characterization for `rudinClosedSets`. -/
@[simp, grind =]
theorem mem_rudinClosedSets_iff {X : Type*} [TopologicalSpace X] {C : Set X} :
    C ∈ rudinClosedSets X ↔ IsClosed C ∧ IsKFSet C :=
  Iff.rfl

/-- The collection $Irr_C(X)$ of irreducible closed subsets of $X$. -/
@[expose] def irreducibleClosedSets (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {C | IsClosed C ∧ IsIrreducible C}

/-- Definitional unfolding of `irreducibleClosedSets`. -/
theorem irreducibleClosedSets_def (X : Type*) [TopologicalSpace X] :
    irreducibleClosedSets X = {C | IsClosed C ∧ IsIrreducible C} :=
  rfl

/-- Membership characterization for `irreducibleClosedSets`. -/
@[simp, grind =]
theorem mem_irreducibleClosedSets_iff {X : Type*} [TopologicalSpace X] {C : Set X} :
    C ∈ irreducibleClosedSets X ↔ IsClosed C ∧ IsIrreducible C :=
  Iff.rfl

end ClosedFamilies

/-! ### Section 3: $PF$-well-filtered spaces, $PF$-sober spaces, and Rudin spaces -/

section MainResults

/-- In a locally compact space $X$, every nonempty compact subset $C$ contained in an open set
$U$ admits an element $L \in Q(X)$ (`TopologicalSpace.SmythPowerSpace X`) satisfying
$C \subseteq \mathrm{int}_X(L) \subseteq L \subseteq U$. -/
theorem exists_smythPowerSpace_between_of_isCompact_subset_isOpen {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] {C U : Set X} (hCne : C.Nonempty) (hC : IsCompact C) (hU : IsOpen U)
    (hCU : C ⊆ U) :
    ∃ L : SmythPowerSpace X, C ⊆ interior L.carrier ∧ L.carrier ⊆ U :=
  TopologicalSpace.exists_smythPowerSpace_between_of_isCompact_subset_isOpen hCne hC hU hCU

/-- A locally compact topological space is $PF$-well-filtered if and only if it is
$PF$-sober. -/
theorem isPFWellFilteredSpace_iff_isPFSoberSpace_of_locallyCompactSpace {X : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] :
    IsPFWellFilteredSpace X ↔ IsPFSoberSpace X :=
  TopologicalSpace.isPFWellFilteredSpace_iff_isPFSoberSpace_of_locallyCompactSpace

/-- **Topological Rudin Lemma**: for any topological space $X$, an irreducible subset
$\mathcal{A} \subseteq Q(X)$ of the Smyth power space, and a closed set $F \subseteq X$ meeting
the carrier of every member of $\mathcal{A}$, there exists a minimal closed hitting subset
$C \subseteq F$ that is closed and irreducible. -/
theorem topological_rudin_lemma {X : Type*} [TopologicalSpace X] {𝒜 : Set (SmythPowerSpace X)}
    (h𝒜 : IsIrreducible 𝒜) {F : Set X} (hFcl : IsClosed F)
    (hFhit : ∀ K ∈ 𝒜, (F ∩ K.carrier).Nonempty) :
    ∃ C ∈ minimalHitCloseds ((fun K : SmythPowerSpace X ↦ K.carrier) '' 𝒜),
      C ⊆ F ∧ IsClosed C ∧ IsIrreducible C :=
  TopologicalSpace.exists_minimal_isIrreducible_hitCloseds_of_isIrreducible_smyth h𝒜 hFcl hFhit

/-- A topological space $X$ (in particular, any $T_0$ space) is $PF$-well-filtered if and only if
every Rudin closed set $C \in RD(X)$ satisfies $C = C^{ul}$. -/
theorem isPFWellFilteredSpace_iff_forall_rudinClosed_cut {X : Type*} [TopologicalSpace X] :
    IsPFWellFilteredSpace X ↔ ∀ C ∈ rudinClosedSets X, IsSpecializationCut C := by
  rw [TopologicalSpace.isPFWellFilteredSpace_iff_forall_rudin_cut]
  simp only [mem_rudinClosedSets_iff, isSpecializationCut_iff, and_imp]

/-- A topological space $X$ (in particular, any $T_0$ space) is $PF$-sober if and only if every
irreducible closed set $C \in Irr_C(X)$ satisfies $C = C^{ul}$. -/
theorem isPFSoberSpace_iff_forall_irreducibleClosed_cut {X : Type*} [TopologicalSpace X] :
    IsPFSoberSpace X ↔ ∀ C ∈ irreducibleClosedSets X, IsSpecializationCut C := by
  rw [TopologicalSpace.isPFSoberSpace_iff_forall_isIrreducible_cut]
  simp only [mem_irreducibleClosedSets_iff, isSpecializationCut_iff, and_imp]

/-- A Rudin topological space (in particular, any Rudin $T_0$ space) is $PF$-well-filtered if and
only if it is $PF$-sober. -/
theorem isPFWellFilteredSpace_iff_isPFSoberSpace_of_isRudinSpace {X : Type*} [TopologicalSpace X]
    (hR : IsRudinSpace X) :
    IsPFWellFilteredSpace X ↔ IsPFSoberSpace X := by
  rw [isPFWellFilteredSpace_iff_forall_rudinClosed_cut,
    isPFSoberSpace_iff_forall_irreducibleClosed_cut]
  exact ⟨fun h C hC ↦ h C ⟨hC.1, hR hC.2 hC.1⟩,
    fun h C hC ↦ h C ⟨hC.1, hC.2.isIrreducible⟩⟩

/-- Every locally compact topological space (in particular, every locally compact $T_0$ space) is a
Rudin space. -/
theorem isRudinSpace_of_locallyCompactSpace {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] :
    IsRudinSpace X :=
  TopologicalSpace.IsRudinSpace.of_locallyCompactSpace

end MainResults

end Papers.arxiv_2610_21578
