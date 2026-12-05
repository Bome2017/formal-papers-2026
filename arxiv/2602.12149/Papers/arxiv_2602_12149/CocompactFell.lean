module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ateş, F. Mynard, S. Sağıroğlu, "On
   some convergence approach structures on hyperspaces", arXiv:2602.12149,
   https://arxiv.org/abs/2602.12149. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12149.ClassicalHyperspace
public import PaperLib.Topology.ApproachSpace.Adherence

/-!
# Measure of Compactness, Upper-Fell Structure, and Upper-Fell Frame

This module formalizes the upper-Fell theory from Section 4 (`Cocompact and Fell`, lines
1326–1398 and 1545–1591) of Ateş, Mynard, and Sağıroğlu, *On some convergence approach
structures on hyperspaces* (`arXiv:2602.12149v1`) under standard Lean axioms:

1. `measureOfCompactness` and `measureOfCompactness_eq_iSup_adherence`: the quantitative measure
   of compactness $m(H) = \bigvee_{\mathcal{U} \in \beta H} \bigwedge_{x \in H}
   \lambda\mathcal{U}(x)$ and its filter-grill adherence representation.
2. `lambdaUF`, `lambdaUFSpace`, `lambdaUFReflectionSpace`: the upper-Fell convergence approach
   structure $\lambda_{uF}\mathfrak{F}(A) = \bigvee_{H \in (\mathrm{rdc}\,\mathfrak{F})^\#,\,
   H \subseteq A^c} 1 \oslash m(H)$ on $\mathcal{C}_{c(\lambda)}$ and $\mathcal{C}_{r(\lambda)}$.
3. `isNonArchimedean_lambdaUFSpace`, `isApproach_lambdaUFSpace`, `isPreApproach_lambdaUFSpace`,
   `isCentered_lambdaUFSpace`, and `lambdaUF_le_upperKuratowski` (Theorem `thm:lambdauFpreAP`):
   $\lambda_{uF}$ is a non-Archimedean approach space with $\lambda_{uK} \ge \lambda_{uF}$.
4. `restrictedLowerRegularInf`, `restrictedLowerRegularSup`, `upperFellFrame`, `lambdaUFFrame`,
   `lambdaUFFrameSpace`, `isApproach_lambdaUFFrameSpace`, and `lambdaUFFrame_le_lambdaUF`:
   restricted lifts $\mu_B^\wedge, \mu_B^\vee$, the upper-Fell lower regular function frame
   $\mathcal{L}_{uF}$, and the comparison $\lambda_{uF} \ge \lambda_{\mathcal{L}_{uF}}$.
-/

public section

namespace Papers.arxiv_2602_12149

open Filter Set PreconvergenceApproachSpace
open scoped ENNReal Topology

section MeasureOfCompactness

variable {X : Type*} [PreconvergenceApproachSpace X]

/-- Quantitative measure of compactness
$m(H) = \bigvee_{\mathcal{U} \in \beta H} \bigwedge_{x \in H} \lambda\mathcal{U}(x)$
of a subset $H \subseteq X$ in a preconvergence approach space $(X, \lambda)$. -/
@[expose] noncomputable def measureOfCompactness (H : Set X) : ℝ≥0∞ :=
  ⨆ (U : Ultrafilter X) (_ : H ∈ U), ⨅ x ∈ H, approach (U : Filter X) x

/-- Definitional unfolding of `measureOfCompactness`. -/
lemma measureOfCompactness_def (H : Set X) :
    measureOfCompactness H =
      ⨆ (U : Ultrafilter X) (_ : H ∈ U), ⨅ x ∈ H, approach (U : Filter X) x :=
  rfl

/-- Measure of compactness of the empty set is `0`. -/
@[simp]
lemma measureOfCompactness_empty : measureOfCompactness (∅ : Set X) = 0 := by
  rw [measureOfCompactness_def]
  refine le_antisymm (iSup₂_le fun U hU ↦ ?_) bot_le
  exact False.elim (Ultrafilter.empty_notMem hU)

private lemma approach_ultrafilter_eq_adherence (U : Ultrafilter X) (x : X) :
    approach (U : Filter X) x = adherence (U : Filter X).sets x := by
  rw [adherence_filter_eq_iInf_ultrafilter]
  refine le_antisymm (le_iInf₂ fun V hVU ↦ ?_) (iInf₂_le U (le_rfl : (U : Filter X) ≤ U))
  have hEq : V = U := Ultrafilter.ext fun S ↦
    ⟨fun hS ↦ by_contra fun hnot ↦ Filter.empty_notMem (V : Filter X)
      (by simpa using Filter.inter_mem (hVU (Ultrafilter.compl_mem_iff_notMem.mpr hnot)) hS),
      fun hS ↦ hVU hS⟩
  subst hEq
  exact le_rfl

/-- Equivalence of `measureOfCompactness` with the filter-grill adherence formula
$m(H) = \bigvee_{H \in \mathcal{F}^\#} \bigwedge_{x \in H} \mathrm{adh}_\lambda \mathcal{F}(x)$. -/
theorem measureOfCompactness_eq_iSup_adherence (H : Set X) :
    measureOfCompactness H =
      ⨆ (F : Filter X) (_ : H ∈ F.grill), ⨅ x ∈ H, adherence F.sets x := by
  rw [measureOfCompactness_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun U hHU ↦ ?_
    have hGrill : H ∈ (U : Filter X).grill :=
      Filter.mem_grill_iff.mpr fun S hS ↦ Filter.nonempty_of_mem (Filter.inter_mem hS hHU)
    refine le_iSup₂_of_le (U : Filter X) hGrill ?_
    exact le_iInf₂ fun x hx ↦ (iInf₂_le x hx).trans (approach_ultrafilter_eq_adherence U x).le
  · refine iSup₂_le fun F hHF ↦ ?_
    have hne : (F ⊓ 𝓟 H).NeBot := Filter.mem_grill_iff_inf_principal_neBot.mp hHF
    rcases Ultrafilter.exists_le (F ⊓ 𝓟 H) with ⟨U, hU⟩
    have hUF : (U : Filter X) ≤ F := hU.trans inf_le_left
    have hHU : H ∈ U := Filter.le_principal_iff.mp (hU.trans inf_le_right)
    refine le_iSup₂_of_le U hHU ?_
    refine le_iInf₂ fun x hx ↦ (iInf₂_le x hx).trans ?_
    rw [adherence_def]
    exact iInf₂_le (U : Filter X) fun S hS T hT ↦
      Filter.nonempty_of_mem (Filter.inter_mem hS (hUF hT))

end MeasureOfCompactness

section UpperFellApproach

variable {X : Type*} [PreconvergenceApproachSpace X]

/-- Upper-Fell convergence approach distance
$\lambda_{uF}\mathfrak{F}(A) = \bigvee_{H \in (\mathrm{rdc}\,\mathfrak{F})^\#,\,
H \subseteq A^c} 1 \oslash m(H)$
on `ClosedSubsets L` (for $L = c(\lambda)$ or $L = r(\lambda)$). -/
@[expose] noncomputable def lambdaUF {L : Filter X → Set X}
    (FF : Filter (ClosedSubsets L)) (A : ClosedSubsets L) : ℝ≥0∞ :=
  ⨆ (H : Set X) (_ : H ∈ Set.grill (closedReduction FF)) (_ : H ⊆ (A : Set X)ᶜ),
    (measureOfCompactness H)⁻¹

/-- Definitional unfolding of `lambdaUF`. -/
lemma lambdaUF_def {L : Filter X → Set X}
    (FF : Filter (ClosedSubsets L)) (A : ClosedSubsets L) :
    lambdaUF FF A =
      ⨆ (H : Set X) (_ : H ∈ Set.grill (closedReduction FF)) (_ : H ⊆ (A : Set X)ᶜ),
        (measureOfCompactness H)⁻¹ :=
  rfl

omit [PreconvergenceApproachSpace X] in
private lemma closedReduction_mono {L : Filter X → Set X} {FF GG : Filter (ClosedSubsets L)}
    (hFG : FF ≤ GG) :
    closedReduction GG ⊆ closedReduction FF := by
  intro U hU
  rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
  exact mem_closedReduction_iff.mpr ⟨s, hFG hs, rfl⟩

/-- Monotonicity of `lambdaUF` with respect to filter refinement (`FF ≤ GG`). -/
lemma lambdaUF_mono {L : Filter X → Set X} {FF GG : Filter (ClosedSubsets L)}
    (hFG : FF ≤ GG) (A : ClosedSubsets L) :
    lambdaUF FF A ≤ lambdaUF GG A := by
  rw [lambdaUF_def, lambdaUF_def]
  refine iSup₂_le fun H hH ↦ iSup_le fun hHA ↦ ?_
  have hH' : H ∈ Set.grill (closedReduction GG) :=
    Set.grill_antitone (closedReduction_mono hFG) hH
  exact le_iSup₂_of_le H hH' (le_iSup_of_le hHA le_rfl)

/-- Antitonicity of `lambdaUF` with respect to limit set inclusion: if $A \subseteq B$, then
$\lambda_{uF}\mathfrak{F}(B) \le \lambda_{uF}\mathfrak{F}(A)$. -/
lemma lambdaUF_antitone {L : Filter X → Set X} (FF : Filter (ClosedSubsets L))
    {A B : ClosedSubsets L} (hAB : A ≤ B) :
    lambdaUF FF B ≤ lambdaUF FF A := by
  rw [lambdaUF_def, lambdaUF_def]
  refine iSup₂_le fun H hH ↦ iSup_le fun hHB ↦ ?_
  exact le_iSup₂_of_le H hH (le_iSup_of_le (hHB.trans (Set.compl_subset_compl.mpr hAB)) le_rfl)

variable (X) in
/-- Upper-Fell preconvergence approach structure $\lambda_{uF}$ on
$\mathcal{C}_{c(\lambda)} = \mathrm{ClosedSubsets}(\mathrm{coreflection}\, X)$. -/
@[expose, instance_reducible]
noncomputable def lambdaUFSpace :
    PreconvergenceApproachSpace (ClosedSubsets (coreflection X)) where
  approach := lambdaUF
  monotone_approach _ _ hFG A := lambdaUF_mono hFG A

/-- Evaluation of `approach` on `lambdaUFSpace X`. -/
@[simp]
lemma lambdaUFSpace_approach (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    @approach _ (lambdaUFSpace X) FF A = lambdaUF FF A :=
  rfl

/-- Canonical inclusion $\mathcal{C}_{r(\lambda)} \hookrightarrow \mathcal{C}_{c(\lambda)}$
from $r(\lambda)$-closed subsets into $c(\lambda)$-closed subsets. -/
@[expose] def reflectionClosedToCoreflectionClosed (A : ClosedSubsets (reflection X)) :
    ClosedSubsets (coreflection X) :=
  ⟨(A : Set X), fun _ hF _ hx ↦
    A.2 hF (isFiner_coreflection_reflection X _ hx)⟩

/-- Coercion of `reflectionClosedToCoreflectionClosed` preserves the underlying subset. -/
@[simp]
lemma coe_reflectionClosedToCoreflectionClosed (A : ClosedSubsets (reflection X)) :
    (reflectionClosedToCoreflectionClosed A : Set X) = (A : Set X) :=
  rfl

variable (X) in
/-- Restriction of the upper-Fell convergence approach structure $\lambda_{uF}$ to
$\mathcal{C}_{r(\lambda)} = \mathrm{ClosedSubsets}(\mathrm{reflection}\, X)$. -/
@[expose, instance_reducible]
noncomputable def lambdaUFReflectionSpace :
    PreconvergenceApproachSpace (ClosedSubsets (reflection X)) where
  approach := lambdaUF
  monotone_approach _ _ hFG A := lambdaUF_mono hFG A

/-- Evaluation of `approach` on `lambdaUFReflectionSpace X`. -/
@[simp]
lemma lambdaUFReflectionSpace_approach (FF : Filter (ClosedSubsets (reflection X)))
    (A : ClosedSubsets (reflection X)) :
    @approach _ (lambdaUFReflectionSpace X) FF A = lambdaUF FF A :=
  rfl

variable (X) in
/-- `lambdaUFReflectionSpace X` coincides with the initial structure induced from
`lambdaUFSpace X` along `reflectionClosedToCoreflectionClosed`. -/
theorem lambdaUFReflectionSpace_eq_induced :
    lambdaUFReflectionSpace X =
      @PreconvergenceApproachSpace.induced Unit (ClosedSubsets (reflection X))
        (fun _ ↦ ClosedSubsets (coreflection X)) (fun _ ↦ lambdaUFSpace X)
        (fun _ ↦ reflectionClosedToCoreflectionClosed) := by
  ext FF A
  rw [lambdaUFReflectionSpace_approach, PreconvergenceApproachSpace.induced_approach,
    ciSup_const, lambdaUFSpace_approach, lambdaUF_def, lambdaUF_def]
  have hGrill : Set.grill (closedReduction (Filter.map reflectionClosedToCoreflectionClosed FF)) =
      Set.grill (closedReduction FF) := by
    ext H
    simp only [Set.mem_grill_iff, mem_closedReduction_iff, Filter.mem_map]
    refine ⟨fun h U ⟨s, hs, hU⟩ ↦ ?_, fun h U ⟨s, hs, hU⟩ ↦ ?_⟩
    · subst hU
      have hImg : (((↑) : ClosedSubsets (coreflection X) → Set X) ''
          (reflectionClosedToCoreflectionClosed '' s)) =
          (((↑) : ClosedSubsets (reflection X) → Set X) '' s) := by
        ext S
        simp
      have hs' : reflectionClosedToCoreflectionClosed ⁻¹'
          (reflectionClosedToCoreflectionClosed '' s) ∈ FF :=
        Filter.mem_of_superset hs (Set.subset_preimage_image _ _)
      have hex := h (⋃₀ (((↑) : ClosedSubsets (coreflection X) → Set X) ''
        (reflectionClosedToCoreflectionClosed '' s))) ⟨_, hs', rfl⟩
      rwa [hImg] at hex
    · subst hU
      rcases h (⋃₀ (((↑) : ClosedSubsets (reflection X) → Set X) ''
          (reflectionClosedToCoreflectionClosed ⁻¹' s))) ⟨_, hs, rfl⟩ with ⟨x, hxH, hxU⟩
      rcases Set.mem_sUnion.mp hxU with ⟨_, ⟨C, hCs, rfl⟩, hxC⟩
      exact ⟨x, hxH, Set.mem_sUnion.mpr
        ⟨(reflectionClosedToCoreflectionClosed C : Set X),
          ⟨reflectionClosedToCoreflectionClosed C, hCs, rfl⟩, hxC⟩⟩
  simp only [hGrill, coe_reflectionClosedToCoreflectionClosed]

omit [PreconvergenceApproachSpace X] in
private lemma grill_closedReduction_sSup {L : Filter X → Set X}
    (DD : Set (Filter (ClosedSubsets L))) :
    Set.grill (closedReduction (sSup DD)) = ⋃ FF ∈ DD, Set.grill (closedReduction FF) := by
  ext H
  simp only [Set.mem_iUnion]
  refine ⟨fun hH ↦ ?_, fun ⟨FF, hFF, hH⟩ ↦
    Set.grill_antitone (closedReduction_mono (le_sSup hFF)) hH⟩
  by_contra hall
  push Not at hall
  have hex : ∀ FF : Filter (ClosedSubsets L), FF ∈ DD →
      ∃ s ∈ FF, Disjoint H (⋃₀ (((↑) : ClosedSubsets L → Set X) '' s)) := by
    intro FF hFF
    have hnot := hall FF hFF
    rw [Set.mem_grill_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨U, hU, hemp⟩
    rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
    exact ⟨s, hs, Set.disjoint_iff_inter_eq_empty.mpr hemp⟩
  choose s hs hdisj using hex
  let S : Set (ClosedSubsets L) := ⋃ FF : DD, s FF.1 FF.2
  have hS : S ∈ sSup DD := by
    rw [Filter.mem_sSup]
    intro FF hFF
    exact Filter.mem_of_superset (hs FF hFF) (Set.subset_iUnion (fun G : DD ↦ s G.1 G.2) ⟨FF, hFF⟩)
  rcases hH (⋃₀ (((↑) : ClosedSubsets L → Set X) '' S))
    (mem_closedReduction_iff.mpr ⟨S, hS, rfl⟩) with ⟨x, hxH, hxU⟩
  rcases Set.mem_sUnion.mp hxU with ⟨_, ⟨C, hCS, rfl⟩, hxC⟩
  rcases Set.mem_iUnion.mp hCS with ⟨⟨FF, hFF⟩, hCs⟩
  exact Set.disjoint_left.mp (hdisj FF hFF) hxH
    (Set.mem_sUnion.mpr ⟨(C : Set X), ⟨C, hCs, rfl⟩, hxC⟩)

omit [PreconvergenceApproachSpace X] in
private lemma mem_grill_bind_closedReduction {L : Filter X → Set X}
    {FF : Filter (ClosedSubsets L)} {GG : ClosedSubsets L → Filter (ClosedSubsets L)}
    {H : Set X} (hH : H ∈ Set.grill (closedReduction (FF.bind GG))) :
    {C : ClosedSubsets L | H ∈ Set.grill (closedReduction (GG C))} ∈ FF.grill := by
  rw [Filter.mem_grill_iff_compl_notMem]
  intro hcompl
  have hex : ∀ C : ClosedSubsets L,
      C ∈ ({D : ClosedSubsets L | H ∈ Set.grill (closedReduction (GG D))})ᶜ →
      ∃ s ∈ GG C, Disjoint H (⋃₀ (((↑) : ClosedSubsets L → Set X) '' s)) := by
    intro C hC
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_grill_iff] at hC
    push Not at hC
    rcases hC with ⟨U, hU, hemp⟩
    rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
    exact ⟨s, hs, Set.disjoint_iff_inter_eq_empty.mpr hemp⟩
  let ℋc := ({D : ClosedSubsets L | H ∈ Set.grill (closedReduction (GG D))})ᶜ
  choose s hs hdisj using hex
  let S : Set (ClosedSubsets L) := ⋃ C : ℋc, s C.1 C.2
  have hS : S ∈ FF.bind GG := by
    refine Filter.mem_bind.mpr ⟨ℋc, hcompl, fun C hC ↦ ?_⟩
    exact Filter.mem_of_superset (hs C hC) (Set.subset_iUnion (fun D : ℋc ↦ s D.1 D.2) ⟨C, hC⟩)
  rcases hH (⋃₀ (((↑) : ClosedSubsets L → Set X) '' S))
    (mem_closedReduction_iff.mpr ⟨S, hS, rfl⟩) with ⟨x, hxH, hxU⟩
  rcases Set.mem_sUnion.mp hxU with ⟨_, ⟨D, hDS, rfl⟩, hxD⟩
  rcases Set.mem_iUnion.mp hDS with ⟨⟨C, hC⟩, hDs⟩
  exact Set.disjoint_left.mp (hdisj C hC) hxH
    (Set.mem_sUnion.mpr ⟨(D : Set X), ⟨D, hDs, rfl⟩, hxD⟩)

private lemma isNonArchimedean_lambdaUFOf (L : Filter X → Set X) :
    let inst : PreconvergenceApproachSpace (ClosedSubsets L) :=
      { approach := lambdaUF, monotone_approach := fun _ _ hFG A ↦ lambdaUF_mono hFG A }
    @IsNonArchimedean (ClosedSubsets L) inst := by
  let inst : PreconvergenceApproachSpace (ClosedSubsets L) :=
    { approach := lambdaUF, monotone_approach := fun _ _ hFG A ↦ lambdaUF_mono hFG A }
  have hCent : @IsCentered (ClosedSubsets L) inst := by
    refine ⟨fun A ↦ ?_⟩
    change lambdaUF (pure A) A = 0
    rw [lambdaUF_def]
    refine le_antisymm (iSup₂_le fun H hH ↦ iSup_le fun hHA ↦ ?_) bot_le
    have hA : (A : Set X) ∈ closedReduction (pure A) :=
      mem_closedReduction_iff.mpr ⟨{A}, Filter.mem_pure.mpr rfl, by simp⟩
    rcases hH (A : Set X) hA with ⟨x, hxH, hxA⟩
    exact False.elim (hHA hxH hxA)
  have hPre : @IsPreApproach (ClosedSubsets L) inst := by
    refine @IsPreApproach.mk (ClosedSubsets L) inst hCent fun DD A ↦ ?_
    change lambdaUF (sSup DD) A = ⨆ FF ∈ DD, lambdaUF FF A
    rw [lambdaUF_def, grill_closedReduction_sSup]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun H hH ↦ iSup_le fun hHA ↦ ?_
      rcases Set.mem_iUnion₂.mp hH with ⟨FF, hFF, hHFF⟩
      exact le_iSup₂_of_le FF hFF (le_iSup₂_of_le H hHFF (le_iSup_of_le hHA le_rfl))
    · refine iSup₂_le fun FF hFF ↦ iSup₂_le fun H hHFF ↦ iSup_le fun hHA ↦ ?_
      exact le_iSup₂_of_le H (Set.mem_iUnion₂.mpr ⟨FF, hFF, hHFF⟩) (le_iSup_of_le hHA le_rfl)
  refine @IsNonArchimedean.mk (ClosedSubsets L) inst hPre fun FF GG A₀ ↦ ?_
  change lambdaUF (FF.bind GG) A₀ ≤ lambdaUF FF A₀ ⊔ ⨆ C : ClosedSubsets L, lambdaUF (GG C) C
  rw [lambdaUF_def]
  refine iSup₂_le fun H hH ↦ iSup_le fun hHA₀ ↦ ?_
  let ℋ : Set (ClosedSubsets L) := {C : ClosedSubsets L | H ∈ Set.grill (closedReduction (GG C))}
  have hℋ : ℋ ∈ FF.grill := mem_grill_bind_closedReduction hH
  by_cases hex : ∃ C ∈ ℋ, Disjoint H (C : Set X)
  · rcases hex with ⟨C, hCℋ, hdisj⟩
    have hle : (measureOfCompactness H)⁻¹ ≤ lambdaUF (GG C) C :=
      le_iSup₂_of_le H hCℋ (le_iSup_of_le hdisj.subset_compl_right le_rfl)
    exact le_sup_of_le_right (hle.trans (le_iSup (fun D : ClosedSubsets L ↦ lambdaUF (GG D) D) C))
  · push Not at hex
    have hHFF : H ∈ Set.grill (closedReduction FF) := by
      intro U hU
      rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
      rcases hℋ s hs with ⟨C, hCs, hCℋ⟩
      have hne : (H ∩ (C : Set X)).Nonempty :=
        Set.not_disjoint_iff_nonempty_inter.mp (hex C hCℋ)
      rcases hne with ⟨x, hxH, hxC⟩
      exact ⟨x, hxH, Set.mem_sUnion.mpr ⟨(C : Set X), ⟨C, hCs, rfl⟩, hxC⟩⟩
    exact le_sup_of_le_left (le_iSup₂_of_le H hHFF (le_iSup_of_le hHA₀ le_rfl))

variable (X) in
/-- Theorem `thm:lambdauFpreAP` (Part 1): for any preconvergence approach space $(X, \lambda)$,
`lambdaUFSpace X` is a non-Archimedean approach space on $\mathcal{C}_{c(\lambda)}$. -/
theorem isNonArchimedean_lambdaUFSpace :
    @IsNonArchimedean (ClosedSubsets (coreflection X)) (lambdaUFSpace X) :=
  isNonArchimedean_lambdaUFOf (coreflection X)

variable (X) in
/-- Corollary of Theorem `thm:lambdauFpreAP`: `lambdaUFSpace X` is an approach space. -/
theorem isApproach_lambdaUFSpace :
    @IsApproach (ClosedSubsets (coreflection X)) (lambdaUFSpace X) := by
  let _ := lambdaUFSpace X
  have _ : IsNonArchimedean (ClosedSubsets (coreflection X)) := isNonArchimedean_lambdaUFSpace X
  infer_instance

variable (X) in
/-- Corollary of Theorem `thm:lambdauFpreAP`: `lambdaUFSpace X` is a pre-approach space. -/
theorem isPreApproach_lambdaUFSpace :
    @IsPreApproach (ClosedSubsets (coreflection X)) (lambdaUFSpace X) :=
  (isApproach_lambdaUFSpace X).toIsPreApproach

variable (X) in
/-- Corollary of Theorem `thm:lambdauFpreAP`: `lambdaUFSpace X` is a convergence approach space. -/
theorem isCentered_lambdaUFSpace :
    @IsCentered (ClosedSubsets (coreflection X)) (lambdaUFSpace X) :=
  (isPreApproach_lambdaUFSpace X).toIsCentered

variable (X) in
/-- Restriction of Theorem `thm:lambdauFpreAP`: `lambdaUFReflectionSpace X` is also a
non-Archimedean approach space on $\mathcal{C}_{r(\lambda)}$. -/
theorem isNonArchimedean_lambdaUFReflectionSpace :
    @IsNonArchimedean (ClosedSubsets (reflection X)) (lambdaUFReflectionSpace X) :=
  isNonArchimedean_lambdaUFOf (reflection X)

private lemma inv_iInf_le_iSup_inv {ι : Type*} (S : Set ι) (f : ι → ℝ≥0∞) :
    (⨅ x ∈ S, f x)⁻¹ ≤ ⨆ x ∈ S, (f x)⁻¹ := by
  by_cases hS : S.Nonempty
  · rw [ENNReal.inv_le_iff_inv_le]
    refine le_iInf₂ fun x hx ↦ ?_
    rw [ENNReal.inv_le_iff_inv_le]
    exact le_iSup₂_of_le x hx le_rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp

/-- Theorem `thm:lambdauFpreAP` (Part 2): the upper-Kuratowski convergence approach structure is
finer than the upper-Fell convergence approach structure ($\lambda_{uK} \ge \lambda_{uF}$). -/
theorem lambdaUF_le_upperKuratowski {L : Filter X → Set X}
    (FF : Filter (ClosedSubsets L)) (A : ClosedSubsets L) :
    lambdaUF FF A ≤
      ⨆ x ∈ (A : Set X)ᶜ, (adherence (closedReduction FF) x)⁻¹ := by
  rw [lambdaUF_def]
  refine iSup₂_le fun H hH ↦ iSup_le fun hHA ↦ ?_
  have hBasis := isBasis_closedReduction FF
  have hGen : Filter.generate (closedReduction FF) = hBasis.filter := by
    rw [hBasis.filter_eq_generate]
    congr 1
    ext U
    simp
  have hHFilter : H ∈ (Filter.generate (closedReduction FF)).grill := by
    rw [Filter.mem_grill_iff]
    intro S hS
    rw [hGen, hBasis.mem_filter_iff] at hS
    rcases hS with ⟨U, hU, hUS⟩
    exact Set.inter_comm H S ▸ (hH U hU).mono (Set.inter_subset_inter_right H hUS)
  have hAdhEq : ∀ x : X,
      adherence (closedReduction FF) x = adherence (Filter.generate (closedReduction FF)).sets x :=
    fun x ↦ by
      rw [adherence_def, adherence_def]
      refine le_antisymm (le_iInf₂ fun G hG ↦ iInf₂_le G ?_) (le_iInf₂ fun G hG ↦ iInf₂_le G ?_)
      · intro S hS U hU
        exact hG hS U (Filter.mem_generate_of_mem hU)
      · rw [Set.meshes_filter_iff] at hG ⊢
        intro U hU
        have hU' : U ∈ hBasis.filter := hGen ▸ hU
        rw [hBasis.mem_filter_iff] at hU'
        rcases hU' with ⟨V, hV, hVU⟩
        exact Filter.grill_mono_set hVU (hG hV)
  have hm : (⨅ x ∈ H, adherence (closedReduction FF) x) ≤ measureOfCompactness H := by
    rw [measureOfCompactness_eq_iSup_adherence]
    refine le_iSup₂_of_le (Filter.generate (closedReduction FF)) hHFilter ?_
    exact le_iInf₂ fun x hx ↦ (iInf₂_le x hx).trans (hAdhEq x).le
  calc
    (measureOfCompactness H)⁻¹ ≤ (⨅ x ∈ H, adherence (closedReduction FF) x)⁻¹ :=
      ENNReal.inv_le_inv' hm
    _ ≤ ⨆ x ∈ H, (adherence (closedReduction FF) x)⁻¹ :=
      inv_iInf_le_iSup_inv H (fun x ↦ adherence (closedReduction FF) x)
    _ ≤ ⨆ x ∈ (A : Set X)ᶜ, (adherence (closedReduction FF) x)⁻¹ :=
      iSup₂_le fun x hx ↦ le_iSup₂_of_le x (hHA hx) le_rfl

end UpperFellApproach

section FrameReductionHelpers

/-- Pushforward of `ennrealApproach` along `f : Y → ℝ≥0∞` in terms of filter-infima. -/
lemma ennrealApproach_map_eq_sub_iSup_iInf {Y : Type*} (f : Y → ℝ≥0∞)
    (FF : Filter Y) (A : Y) :
    approach (Filter.map f FF) (f A) = f A - ⨆ s ∈ FF, ⨅ C ∈ s, f C := by
  change ennrealApproach (Filter.map f FF) (f A) = f A - ⨆ s ∈ FF, ⨅ C ∈ s, f C
  rw [ennrealApproach_eq_sub_iInf]
  congr 1
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun β hβ ↦ ?_
    let B : Set ℝ≥0∞ := {y : ℝ≥0∞ | y < β}
    have hB : B ∈ (Filter.map f FF).grill := by
      rw [Filter.mem_grill_iff]
      intro T hT
      have hs : f ⁻¹' T ∈ FF := Filter.mem_map.mp hT
      have hlt : (⨅ C ∈ f ⁻¹' T, f C) < β :=
        lt_of_le_of_lt (le_iSup₂_of_le (f ⁻¹' T) hs le_rfl) hβ
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      refine not_le_of_gt hlt (le_iInf₂ fun C hC ↦ ?_)
      by_contra hltC
      push Not at hltC
      have hmem : f C ∈ T ∩ B := ⟨hC, hltC⟩
      rw [hemp] at hmem
      exact hmem
    exact (iInf₂_le B hB).trans (sSup_le fun _ hy ↦ le_of_lt hy)
  · refine iSup₂_le fun s hs ↦ le_iInf₂ fun B hB ↦ ?_
    rcases hB (f '' s) (Filter.image_mem_map hs) with ⟨_, ⟨C, hCs, rfl⟩, hyB⟩
    exact (iInf₂_le C hCs).trans (le_sSup hyB)

/-- Truncated downward shift `x ↦ μ x - c` preserves `IsContraction` into `ℝ≥0∞`. -/
lemma isContraction_tsub_const {X : Type*} [PreconvergenceApproachSpace X]
    {μ : X → ℝ≥0∞} (hμ : IsContraction μ) (c : ℝ≥0∞) :
    IsContraction (fun x ↦ μ x - c) := by
  intro F x
  rw [ennreal_approach_eq]
  refine iSup₂_le fun B hB ↦ ?_
  let A : Set X := (fun y ↦ μ y - c) ⁻¹' B
  have hAF : A ∈ F.grill := by
    rw [Filter.mem_grill_iff]
    intro S hS
    rcases hB ((fun y ↦ μ y - c) '' S) (Filter.image_mem_map hS) with ⟨_, ⟨z, hzS, rfl⟩, hyB⟩
    exact ⟨z, hzS, hyB⟩
  have hμAF : μ '' A ∈ (Filter.map μ F).grill := by
    rw [Filter.mem_grill_iff]
    intro T hT
    rcases hAF (μ ⁻¹' T) (Filter.mem_map.mp hT) with ⟨z, hzT, hzA⟩
    exact ⟨μ z, hzT, z, hzA, rfl⟩
  have hsSup : sSup (μ '' A) ≤ sSup B + c :=
    sSup_le fun y ⟨z, hzA, hEq⟩ ↦ hEq ▸ tsub_le_iff_right.mp (le_sSup hzA)
  calc
    (μ x - c) - sSup B = μ x - (sSup B + c) := by rw [tsub_tsub, add_comm]
    _ ≤ μ x - sSup (μ '' A) := tsub_le_tsub_left hsSup (μ x)
    _ ≤ approach (Filter.map μ F) (μ x) := by
      rw [ennreal_approach_eq]
      exact le_iSup₂_of_le (μ '' A) hμAF le_rfl
    _ ≤ approach F x := hμ F x

/-- Nonempty set-indexed infimum commutes with downward translation in `ℝ≥0∞`. -/
lemma iInf_tsub_const_of_nonempty {X : Type*} {S : Set X} (hS : S.Nonempty) (f : X → ℝ≥0∞)
    (γ : ℝ≥0∞) :
    (⨅ x ∈ S, (f x - γ)) = (⨅ x ∈ S, f x) - γ := by
  refine le_antisymm ?_ ?_
  · by_cases h0 : (⨅ x ∈ S, f x - γ) = 0
    · rw [h0]
      exact bot_le
    · by_cases hγ : γ = ⊤
      · exfalso
        apply h0
        rcases hS with ⟨x, hx⟩
        exact le_antisymm ((iInf₂_le x hx).trans (by simp [hγ])) bot_le
      · have hSum : (⨅ y ∈ S, f y - γ) + γ ≤ ⨅ x ∈ S, f x := by
          refine le_iInf₂ fun x hx ↦ ?_
          have h1 : (⨅ y ∈ S, f y - γ) ≤ f x - γ := iInf₂_le x hx
          have hne : f x - γ ≠ 0 := fun h ↦ h0 (le_antisymm (h1.trans h.le) bot_le)
          have hlt : γ < f x := tsub_pos_iff_lt.mp (pos_iff_ne_zero.mpr hne)
          calc
            (⨅ y ∈ S, f y - γ) + γ ≤ (f x - γ) + γ := add_le_add_left h1 γ
            _ = f x := tsub_add_cancel_of_le hlt.le
        calc
          (⨅ y ∈ S, f y - γ) = ((⨅ y ∈ S, f y - γ) + γ) - γ :=
            (ENNReal.add_sub_cancel_right hγ).symm
          _ ≤ (⨅ x ∈ S, f x) - γ := tsub_le_tsub_right hSum γ
  · refine le_iInf₂ fun x hx ↦ tsub_le_tsub_right (iInf₂_le x hx) γ

private lemma exists_mem_grill_of_finset_iInf_eq_zero {Y : Type*} {FF : Filter Y}
    {ℋ : Set Y} (hℋ : ℋ ∈ FF.grill) {ι : Type*} (K : Finset ι) (f : ι → Y → ℝ≥0∞)
    (hzero : ∀ C ∈ ℋ, (⨅ k ∈ K, f k C) = 0) :
    ∃ k ∈ K, {C ∈ ℋ | f k C = 0} ∈ FF.grill := by
  classical
  induction K using Finset.induction_on generalizing ℋ with
  | empty =>
    rcases hℋ Set.univ Filter.univ_mem with ⟨C, _, hC⟩
    have h0 := hzero C hC
    simp at h0
  | insert a s _ ih =>
    have hSub : ℋ ⊆ {C ∈ ℋ | f a C = 0} ∪ {C ∈ ℋ | (⨅ k ∈ s, f k C) = 0} := by
      intro C hC
      have h0 := hzero C hC
      have hSplit : (⨅ k ∈ insert a s, f k C) = f a C ⊓ ⨅ k ∈ s, f k C := by
        refine le_antisymm ?_ ?_
        · exact le_inf (iInf₂_le a (Finset.mem_insert_self a s))
            (le_iInf₂ fun k hk ↦ iInf₂_le k (Finset.mem_insert_of_mem hk))
        · refine le_iInf₂ fun k hk ↦ ?_
          rcases Finset.mem_insert.mp hk with rfl | hks
          · exact inf_le_left
          · exact inf_le_right.trans (iInf₂_le k hks)
      rw [hSplit] at h0
      rcases le_total (f a C) (⨅ k ∈ s, f k C) with hle | hle
      · rw [min_eq_left hle] at h0
        exact Or.inl ⟨hC, h0⟩
      · rw [min_eq_right hle] at h0
        exact Or.inr ⟨hC, h0⟩
    rcases Filter.union_mem_grill_iff.mp (Filter.grill_mono_set hSub hℋ) with haG | hsG
    · exact ⟨a, Finset.mem_insert_self a s, haG⟩
    · rcases ih hsG (fun _ hC ↦ hC.2) with ⟨k, hks, hkG⟩
      refine ⟨k, Finset.mem_insert_of_mem hks, ?_⟩
      have hSub' : {C ∈ {C ∈ ℋ | (⨅ k ∈ s, f k C) = 0} | f k C = 0} ⊆ {C ∈ ℋ | f k C = 0} :=
        fun _ hC ↦ ⟨hC.1.1, hC.2⟩
      exact Filter.grill_mono_set hSub' hkG

/-- Frame-adherence functional induced by a family `ℛ` generated under arbitrary suprema and
finite infima by a shift-closed generator family `gen`. -/
lemma frameApproach_eq_iSup_iInf_generators {Y : Type*} {ι : Type*}
    (gen : ι → Y → ℝ≥0∞)
    (hShift : ∀ (i : ι) (γ : ℝ≥0∞), γ < ⊤ → ∃ j : ι, gen j = fun C ↦ gen i C - γ)
    (ℛ : Set (Y → ℝ≥0∞))
    (hGenMem : ∀ i : ι, gen i ∈ ℛ)
    (hUpper : ∀ g ∈ ℛ, ∃ S : Set (Finset ι), g = fun C ↦ ⨆ K ∈ S, ⨅ i ∈ K, gen i C)
    (FF : Filter Y) (A : Y) :
    (⨆ (ℋ ∈ FF.grill), ⨆ (g ∈ ℛ) (_ : ∀ C ∈ ℋ, g C = 0), g A) =
      ⨆ i : ι, (gen i A - ⨆ s ∈ FF, ⨅ C ∈ s, gen i C) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun ℋ hℋ ↦ iSup₂_le fun g hg ↦ iSup_le fun hzero ↦ ?_
    rcases hUpper g hg with ⟨S, rfl⟩
    refine iSup₂_le fun K hKS ↦ ?_
    have hKzero : ∀ C ∈ ℋ, (⨅ i ∈ K, gen i C) = 0 := fun C hC ↦
      le_antisymm ((le_iSup₂_of_le K hKS le_rfl).trans (hzero C hC).le) bot_le
    rcases exists_mem_grill_of_finset_iInf_eq_zero hℋ K gen hKzero with ⟨i, hiK, hℋ'⟩
    have hInfZero : (⨆ s ∈ FF, ⨅ C ∈ s, gen i C) = 0 := by
      refine le_antisymm (iSup₂_le fun s hs ↦ ?_) bot_le
      rcases hℋ' s hs with ⟨C, hCs, _, hCi⟩
      exact (iInf₂_le C hCs).trans hCi.le
    calc
      (⨅ j ∈ K, gen j A) ≤ gen i A := iInf₂_le i hiK
      _ = gen i A - ⨆ s ∈ FF, ⨅ C ∈ s, gen i C := by rw [hInfZero, tsub_zero]
      _ ≤ ⨆ j : ι, (gen j A - ⨆ s ∈ FF, ⨅ C ∈ s, gen j C) :=
        le_iSup (fun j : ι ↦ gen j A - ⨆ s ∈ FF, ⨅ C ∈ s, gen j C) i
  · refine iSup_le fun i ↦ ?_
    set c : ℝ≥0∞ := ⨆ s ∈ FF, ⨅ C ∈ s, gen i C
    by_cases hle : gen i A ≤ c
    · rw [tsub_eq_zero_of_le hle]
      exact bot_le
    · push Not at hle
      refine le_of_forall_lt_imp_le_of_dense fun β hβ ↦ ?_
      have hβ' : c < gen i A - β := by
        refine lt_tsub_iff_right.mpr ?_
        rw [add_comm]
        exact lt_tsub_iff_right.mp hβ
      obtain ⟨γ, hcγ, hγβ⟩ := exists_between hβ'
      have hγTop : γ < ⊤ := lt_of_lt_of_le hγβ le_top
      rcases hShift i γ hγTop with ⟨j, hj⟩
      let ℋ : Set Y := {C : Y | gen i C ≤ γ}
      have hℋ : ℋ ∈ FF.grill := by
        rw [Filter.mem_grill_iff]
        intro s hs
        have hlt : (⨅ C ∈ s, gen i C) < γ := lt_of_le_of_lt (le_iSup₂_of_le s hs le_rfl) hcγ
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        refine not_le_of_gt hlt (le_iInf₂ fun C hCs ↦ ?_)
        by_contra hC
        push Not at hC
        have hmem : C ∈ s ∩ ℋ := ⟨hCs, le_of_lt hC⟩
        rw [hemp] at hmem
        exact hmem
      have hZero : ∀ C ∈ ℋ, gen j C = 0 := fun C hC ↦ by
        rw [hj]
        exact tsub_eq_zero_of_le hC
      have hβle : β ≤ gen j A := by
        rw [hj]
        have h1 : β + γ ≤ gen i A := by
          rw [add_comm]
          exact le_of_lt (lt_tsub_iff_right.mp hγβ)
        calc
          β = (β + γ) - γ := (ENNReal.add_sub_cancel_right hγTop.ne).symm
          _ ≤ gen i A - γ := tsub_le_tsub_right h1 γ
      exact hβle.trans
        (le_iSup₂_of_le
          (f := fun ℋ (_ : ℋ ∈ FF.grill) ↦ ⨆ g ∈ ℛ, ⨆ (_ : ∀ C ∈ ℋ, g C = 0), g A)
          ℋ hℋ
          (le_iSup₂_of_le (f := fun g (_ : g ∈ ℛ) ↦ ⨆ (_ : ∀ C ∈ ℋ, g C = 0), g A)
            (gen j) (hGenMem j)
            (le_iSup_of_le (f := fun _ : ∀ C ∈ ℋ, gen j C = 0 ↦ gen j A) hZero le_rfl)))

end FrameReductionHelpers

section UpperFellFrameSection

variable {X : Type*} [PreconvergenceApproachSpace X]

/-- Restricted lower-regular infimum lift $\mu_B^\wedge(A) = \bigwedge_{x \in A \cap B} \mu(x)$. -/
@[expose] noncomputable def restrictedLowerRegularInf {L : Filter X → Set X}
    (μ : X → ℝ≥0∞) (B : Set X) (A : ClosedSubsets L) : ℝ≥0∞ :=
  ⨅ x ∈ (A : Set X) ∩ B, μ x

omit [PreconvergenceApproachSpace X] in
/-- Definitional unfolding of `restrictedLowerRegularInf`. -/
lemma restrictedLowerRegularInf_def {L : Filter X → Set X}
    (μ : X → ℝ≥0∞) (B : Set X) (A : ClosedSubsets L) :
    restrictedLowerRegularInf μ B A = ⨅ x ∈ (A : Set X) ∩ B, μ x :=
  rfl

/-- Restricted lower-regular supremum lift $\mu_B^\vee(A) = \bigvee_{x \in A \cap B} \mu(x)$. -/
@[expose] noncomputable def restrictedLowerRegularSup {L : Filter X → Set X}
    (μ : X → ℝ≥0∞) (B : Set X) (A : ClosedSubsets L) : ℝ≥0∞ :=
  ⨆ x ∈ (A : Set X) ∩ B, μ x

omit [PreconvergenceApproachSpace X] in
/-- Definitional unfolding of `restrictedLowerRegularSup`. -/
lemma restrictedLowerRegularSup_def {L : Filter X → Set X}
    (μ : X → ℝ≥0∞) (B : Set X) (A : ClosedSubsets L) :
    restrictedLowerRegularSup μ B A = ⨆ x ∈ (A : Set X) ∩ B, μ x :=
  rfl

variable (X) in
/-- Pairs $(\mu, B)$ of a contraction $\mu : X \to [0, \infty]$ and a $c(\lambda)$-closed
subset $B$ with compactness measure $m(B) = 0$. -/
abbrev CompactPair :=
  {p : Contraction X ℝ≥0∞ × ClosedSubsets (coreflection X) //
    measureOfCompactness (p.2 : Set X) = 0}

variable (X) in
/-- Lower regular function frame $\mathcal{L}_{uF}$ generated by
$\{\mu_B^\wedge : \mu \in \mathcal{L},\ B \in \mathcal{C}_{c(\lambda)},\ m(B) = 0\}$. -/
@[expose] def upperFellFrame : Set (ClosedSubsets (coreflection X) → ℝ≥0∞) :=
  {g | ∃ S : Set (Finset (CompactPair X)),
    g = fun A ↦ ⨆ K ∈ S, ⨅ p ∈ K, restrictedLowerRegularInf p.1.1 (p.1.2 : Set X) A}

/-- Definitional unfolding of `upperFellFrame`. -/
lemma upperFellFrame_def :
    upperFellFrame X =
      {g | ∃ S : Set (Finset (CompactPair X)),
        g = fun A ↦ ⨆ K ∈ S, ⨅ p ∈ K, restrictedLowerRegularInf p.1.1 (p.1.2 : Set X) A} :=
  rfl

/-- Upper-Fell frame approach distance $\lambda_{\mathcal{L}_{uF}}$ induced by
$\mathcal{L}_{uF}$ on $\mathcal{C}_{c(\lambda)}$. -/
@[expose] noncomputable def lambdaUFFrame
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) : ℝ≥0∞ :=
  ⨆ (ℋ ∈ FF.grill), ⨆ (g ∈ upperFellFrame X) (_ : ∀ C ∈ ℋ, g C = 0), g A

/-- Definitional unfolding of `lambdaUFFrame`. -/
lemma lambdaUFFrame_def
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaUFFrame FF A =
      ⨆ (ℋ ∈ FF.grill), ⨆ (g ∈ upperFellFrame X) (_ : ∀ C ∈ ℋ, g C = 0), g A :=
  rfl

omit [PreconvergenceApproachSpace X] in
private lemma restrictedLowerRegularInf_tsub_const {L : Filter X → Set X}
    (μ : X → ℝ≥0∞) (B : Set X) {γ : ℝ≥0∞} (hγ : γ < ⊤) (A : ClosedSubsets L) :
    restrictedLowerRegularInf (fun x ↦ μ x - γ) B A = restrictedLowerRegularInf μ B A - γ := by
  rw [restrictedLowerRegularInf_def, restrictedLowerRegularInf_def]
  by_cases hAB : ((A : Set X) ∩ B).Nonempty
  · exact iInf_tsub_const_of_nonempty hAB μ γ
  · rw [Set.not_nonempty_iff_eq_empty] at hAB
    simp [hAB, ENNReal.top_sub hγ.ne]

private lemma restrictedLowerRegularInf_mem_upperFellFrame (p : CompactPair X) :
    restrictedLowerRegularInf (L := coreflection X) p.1.1 (p.1.2 : Set X) ∈
      upperFellFrame X := by
  refine ⟨({({p} : Finset (CompactPair X))} : Set (Finset (CompactPair X))), funext fun C ↦ ?_⟩
  refine le_antisymm ?_ ?_
  · exact le_iSup₂_of_le (α := ℝ≥0∞) ({p} : Finset (CompactPair X)) (Set.mem_singleton _)
      (le_iInf₂ fun q hq ↦ by rw [Finset.mem_singleton.mp hq])
  · refine iSup₂_le (α := ℝ≥0∞) fun K hK ↦ ?_
    rw [Set.mem_singleton_iff.mp hK]
    exact iInf₂_le (α := ℝ≥0∞) p (Finset.mem_singleton_self p)

/-- Explicit contraction-supremum formula for `lambdaUFFrame`:
$\lambda_{\mathcal{L}_{uF}}\mathfrak{F}(A) = \bigvee_{\mu \in \mathcal{L},\ m(B) = 0}
\left(\mu_B^\wedge(A) \ominus \bigvee_{\mathcal{F} \in \mathfrak{F}}
\bigwedge_{C \in \mathcal{F}} \mu_B^\wedge(C)\right)$. -/
theorem lambdaUFFrame_eq_iSup
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaUFFrame FF A =
      ⨆ (μ : Contraction X ℝ≥0∞) (B : ClosedSubsets (coreflection X))
        (_ : measureOfCompactness (B : Set X) = 0),
        (restrictedLowerRegularInf μ (B : Set X) A -
          ⨆ s ∈ FF, ⨅ C ∈ s, restrictedLowerRegularInf μ (B : Set X) C) := by
  rw [lambdaUFFrame_def]
  have hGen := frameApproach_eq_iSup_iInf_generators
    (fun p : CompactPair X ↦ restrictedLowerRegularInf (L := coreflection X) p.1.1 (p.1.2 : Set X))
    (fun p γ hγ ↦ ⟨⟨(⟨fun x ↦ p.1.1 x - γ, isContraction_tsub_const p.1.1.isContraction γ⟩,
        p.1.2), p.2⟩,
      funext fun C ↦ restrictedLowerRegularInf_tsub_const p.1.1 (p.1.2 : Set X) hγ C⟩)
    (upperFellFrame X)
    restrictedLowerRegularInf_mem_upperFellFrame
    (fun _ ⟨S, hS⟩ ↦ ⟨S, hS⟩) FF A
  rw [hGen]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p ↦ ?_
    exact le_iSup₂_of_le p.1.1 p.1.2 (le_iSup_of_le p.2 le_rfl)
  · refine iSup₂_le fun μ B ↦ iSup_le fun hB ↦ ?_
    exact le_iSup (fun p : CompactPair X ↦
      restrictedLowerRegularInf p.1.1 (p.1.2 : Set X) A -
        ⨆ s ∈ FF, ⨅ C ∈ s, restrictedLowerRegularInf p.1.1 (p.1.2 : Set X) C) ⟨(μ, B), hB⟩

variable (X) in
/-- Upper-Fell frame approach structure $\lambda_{\mathcal{L}_{uF}}$ on
$\mathcal{C}_{c(\lambda)}$. -/
@[expose, instance_reducible]
noncomputable def lambdaUFFrameSpace :
    PreconvergenceApproachSpace (ClosedSubsets (coreflection X)) where
  approach := lambdaUFFrame
  monotone_approach _ _ hFG A := by
    rw [lambdaUFFrame_def, lambdaUFFrame_def]
    exact iSup₂_le fun ℋ hℋ ↦
      le_iSup₂_of_le ℋ (Filter.grill_mono_filter hFG hℋ) le_rfl

/-- Evaluation of `approach` on `lambdaUFFrameSpace X`. -/
@[simp]
lemma lambdaUFFrameSpace_approach (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    @approach _ (lambdaUFFrameSpace X) FF A = lambdaUFFrame FF A :=
  rfl

variable (X) in
/-- `lambdaUFFrameSpace X` is an approach space on $\mathcal{C}_{c(\lambda)}$. -/
theorem isApproach_lambdaUFFrameSpace :
    @IsApproach (ClosedSubsets (coreflection X)) (lambdaUFFrameSpace X) := by
  have hEq : lambdaUFFrameSpace X =
      @PreconvergenceApproachSpace.induced (CompactPair X)
        (ClosedSubsets (coreflection X)) (fun _ ↦ ℝ≥0∞) (fun _ ↦ inferInstance)
        (fun p A ↦ restrictedLowerRegularInf p.1.1 (p.1.2 : Set X) A) := by
    ext FF A
    rw [lambdaUFFrameSpace_approach, lambdaUFFrame_eq_iSup,
      PreconvergenceApproachSpace.induced_approach]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun μ B ↦ iSup_le fun hB ↦ ?_
      have h1 := le_iSup (fun p : CompactPair X ↦
        approach (Filter.map (restrictedLowerRegularInf p.1.1 (p.1.2 : Set X)) FF)
          (restrictedLowerRegularInf p.1.1 (p.1.2 : Set X) A)) ⟨(μ, B), hB⟩
      rwa [ennrealApproach_map_eq_sub_iSup_iInf] at h1
    · refine iSup_le fun p ↦ ?_
      rw [ennrealApproach_map_eq_sub_iSup_iInf]
      exact le_iSup₂_of_le p.1.1 p.1.2 (le_iSup_of_le p.2 le_rfl)
  rw [hEq]
  exact @PreconvergenceApproachSpace.isApproach_induced (CompactPair X)
    (ClosedSubsets (coreflection X)) (fun _ ↦ ℝ≥0∞) (fun _ ↦ inferInstance)
    (fun _ ↦ instIsApproachENNReal)
    (fun p A ↦ restrictedLowerRegularInf p.1.1 (p.1.2 : Set X) A)

private lemma isClosed_coreflection_sublevel_of_isContraction
    {μ : X → ℝ≥0∞} (hμ : IsContraction μ) (γ : ℝ≥0∞) :
    FilterConvergence.IsClosed (coreflection X) {x : X | μ x ≤ γ} := by
  intro G hG x hx
  have hContr : approach (Filter.map μ G) (μ x) ≤ 0 := by
    rw [← hx]
    exact hμ G x
  have hMem : μ '' {y : X | μ y ≤ γ} ∈ (Filter.map μ G).grill := by
    rw [Filter.mem_grill_iff]
    intro T hT
    rcases hG (μ ⁻¹' T) (Filter.mem_map.mp hT) with ⟨y, hyT, hyγ⟩
    exact ⟨μ y, hyT, y, hyγ, rfl⟩
  have hsSup : sSup (μ '' {y : X | μ y ≤ γ}) ≤ γ :=
    sSup_le fun _ ⟨_, hyγ, hEq⟩ ↦ hEq ▸ hyγ
  have hSub : μ x - γ ≤ 0 := by
    refine le_trans (tsub_le_tsub_left hsSup (μ x)) (le_trans ?_ hContr)
    rw [ennreal_approach_eq]
    exact le_iSup₂_of_le (μ '' {y : X | μ y ≤ γ}) hMem le_rfl
  exact tsub_eq_zero_iff_le.mp (le_antisymm hSub bot_le)

/-- Theorem (lines 1559–1591): in a preconvergence approach space $(X, \lambda)$ where
$c(\lambda)$-closed subsets of sets of compactness measure zero have compactness measure zero,
$\lambda_{uF}$ is finer than $\lambda_{\mathcal{L}_{uF}}$
($\lambda_{\mathcal{L}_{uF}} \le \lambda_{uF}$). -/
theorem lambdaUFFrame_le_lambdaUF
    (hClosedHered : ∀ {K B : Set X}, FilterConvergence.IsClosed (coreflection X) K →
      K ⊆ B → measureOfCompactness B = 0 → measureOfCompactness K = 0)
    (FF : Filter (ClosedSubsets (coreflection X)))
    (A : ClosedSubsets (coreflection X)) :
    lambdaUFFrame FF A ≤ lambdaUF FF A := by
  rw [lambdaUFFrame_eq_iSup]
  refine iSup₂_le fun μ B ↦ iSup_le fun hB0 ↦ ?_
  by_contra hlt
  push Not at hlt
  set α : ℝ≥0∞ := lambdaUF FF A
  set β : ℝ≥0∞ := ⨆ s ∈ FF, ⨅ C ∈ s, restrictedLowerRegularInf μ (B : Set X) C
  have hαTop : α < ⊤ := lt_of_lt_of_le hlt le_top
  have hβlt : β < restrictedLowerRegularInf μ (B : Set X) A - α := by
    refine lt_tsub_iff_right.mpr ?_
    rw [add_comm]
    exact lt_tsub_iff_right.mp hlt
  obtain ⟨γ, hβγ, hγα⟩ := exists_between hβlt
  have hex : ∀ s : {s : Set (ClosedSubsets (coreflection X)) // s ∈ FF},
      ∃ x ∈ (B : Set X), (∃ C ∈ s.1, x ∈ (C : Set X)) ∧ μ x < γ := by
    rintro ⟨s, hs⟩
    have hslt : (⨅ C ∈ s, restrictedLowerRegularInf μ (B : Set X) C) < γ :=
      lt_of_le_of_lt (le_iSup₂_of_le s hs le_rfl) hβγ
    have hexC : ∃ C ∈ s, restrictedLowerRegularInf μ (B : Set X) C < γ := by
      by_contra hall
      push Not at hall
      exact not_le_of_gt hslt (le_iInf₂ hall)
    rcases hexC with ⟨C, hCs, hClt⟩
    rw [restrictedLowerRegularInf_def] at hClt
    have hexX : ∃ x ∈ (C : Set X) ∩ (B : Set X), μ x < γ := by
      by_contra hall
      push Not at hall
      exact not_le_of_gt hClt (le_iInf₂ hall)
    rcases hexX with ⟨x, ⟨hxC, hxB⟩, hxγ⟩
    exact ⟨x, hxB, ⟨C, hCs, hxC⟩, hxγ⟩
  choose x hxB hxMem hxγ using hex
  let H : Set X := Set.range x
  have hHB : H ⊆ (B : Set X) := by
    rintro _ ⟨s, rfl⟩
    exact hxB s
  have hHGrill : H ∈ Set.grill (closedReduction FF) := by
    intro U hU
    rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
    rcases hxMem ⟨s, hs⟩ with ⟨C, hCs, hxC⟩
    exact ⟨x ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩,
      Set.mem_sUnion.mpr ⟨(C : Set X), ⟨C, hCs, rfl⟩, hxC⟩⟩
  let K : Set X := ⋂₀ {C : Set X | FilterConvergence.IsClosed (coreflection X) C ∧ H ⊆ C}
  have hKClosed : FilterConvergence.IsClosed (coreflection X) K :=
    FilterConvergence.isClosed_sInter fun _ hC ↦ hC.1
  have hHK : H ⊆ K := Set.subset_sInter fun _ hC ↦ hC.2
  have hKB : K ⊆ (B : Set X) := Set.sInter_subset_of_mem ⟨B.2, hHB⟩
  have hK0 : measureOfCompactness K = 0 := hClosedHered hKClosed hKB hB0
  have hKGrill : K ∈ Set.grill (closedReduction FF) := Set.grill_mono_set hHK hHGrill
  have hNotSub : ¬ (K ⊆ (A : Set X)ᶜ) := by
    intro hSub
    have hTopLe : (⊤ : ℝ≥0∞) ≤ α := by
      rw [← ENNReal.inv_zero, ← hK0]
      exact le_iSup₂_of_le K hKGrill (le_iSup_of_le hSub le_rfl)
    exact not_lt_of_ge hTopLe hαTop
  rw [Set.not_subset] at hNotSub
  rcases hNotSub with ⟨z, hzK, hzAc⟩
  rw [Set.mem_compl_iff, Classical.not_not] at hzAc
  have hzAB : z ∈ (A : Set X) ∩ (B : Set X) := ⟨hzAc, hKB hzK⟩
  have hKSub : K ⊆ {y : X | μ y ≤ γ} := by
    refine Set.sInter_subset_of_mem
      ⟨isClosed_coreflection_sublevel_of_isContraction μ.isContraction γ, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact le_of_lt (hxγ s)
  have hμz : μ z ≤ γ := hKSub hzK
  have hνA : restrictedLowerRegularInf μ (B : Set X) A ≤ γ :=
    (iInf₂_le z hzAB).trans hμz
  have hγlt : γ < restrictedLowerRegularInf μ (B : Set X) A :=
    lt_of_le_of_lt le_self_add (lt_tsub_iff_right.mp hγα)
  exact not_lt_of_ge hνA hγlt

omit [PreconvergenceApproachSpace X] in
/-- For any topological space $Y$ viewed as an approach space `ofTopologicalSpace Y`, every
$c(\lambda)$-closed subset of a set with compactness measure zero has compactness measure zero. -/
theorem closed_hereditary_measureOfCompactness_ofTopologicalSpace
    {Y : Type*} [TopologicalSpace Y] {K B : Set Y}
    (hK : @FilterConvergence.IsClosed Y (@coreflection Y (ofTopologicalSpace Y)) K)
    (hKB : K ⊆ B)
    (hB0 : @measureOfCompactness Y (ofTopologicalSpace Y) B = 0) :
    @measureOfCompactness Y (ofTopologicalSpace Y) K = 0 := by
  classical
  let _ := ofTopologicalSpace Y
  rw [measureOfCompactness_def] at hB0 ⊢
  refine le_antisymm (iSup₂_le fun U hKU ↦ ?_) bot_le
  have hBU : B ∈ U := Filter.mem_of_superset hKU hKB
  have hInfB : (⨅ x ∈ B, approach (U : Filter Y) x) = 0 :=
    le_antisymm ((le_iSup₂_of_le U hBU le_rfl).trans hB0.le) bot_le
  have hex : ∃ x ∈ B, (U : Filter Y) ≤ 𝓝 x := by
    by_contra hall
    push Not at hall
    have hTop : (⊤ : ℝ≥0∞) ≤ ⨅ x ∈ B, approach (U : Filter Y) x := by
      refine le_iInf₂ fun x hxB ↦ ?_
      change (⊤ : ℝ≥0∞) ≤ if (U : Filter Y) ≤ 𝓝 x then 0 else ⊤
      simp [hall x hxB]
    rw [hInfB] at hTop
    exact ENNReal.top_ne_zero (le_antisymm hTop bot_le)
  rcases hex with ⟨x, _, hUx⟩
  have hxK : x ∈ K := by
    refine hK (F := (U : Filter Y)) ?_ ?_
    · rw [Filter.mem_grill_iff]
      intro S hS
      exact Filter.nonempty_of_mem (Filter.inter_mem hS hKU)
    · change (if (U : Filter Y) ≤ 𝓝 x then (0 : ℝ≥0∞) else ⊤) = 0
      simp [hUx]
  refine (iInf₂_le x hxK).trans ?_
  change (if (U : Filter Y) ≤ 𝓝 x then (0 : ℝ≥0∞) else ⊤) ≤ 0
  simp [hUx]

end UpperFellFrameSection

section NonHereditaryCompactnessExample

private lemma exists_mem_ultrafilter_of_finset {α : Type*} (U : Ultrafilter α) (S : Finset α)
    (hS : (↑S : Set α) ∈ U) :
    ∃ y ∈ S, (U : Filter α) ≤ pure y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty] at hS
    exact False.elim (U.empty_notMem hS)
  | insert a S' _ ih =>
    rw [Finset.coe_insert, Set.insert_eq] at hS
    rcases Ultrafilter.union_mem_iff.mp hS with haU | hS'U
    · exact ⟨a, Finset.mem_insert_self a S', Filter.le_pure_iff.mpr haU⟩
    · rcases ih hS'U with ⟨y, hyS', hUy⟩
      exact ⟨y, Finset.mem_insert_of_mem hyS', hUy⟩

private noncomputable def nonHeredApproach (F : Filter ℕ) (x : ℕ) : ℝ≥0∞ := by
  classical
  exact if F ≤ pure x then 0
    else if x % 2 = 0 ∧ F ≤ pure x ⊔ Filter.cofinite then
      (1 : ℝ≥0∞) / (((x / 2 : ℕ) : ℝ≥0∞) + 1)
    else ⊤

@[instance_reducible]
private noncomputable def nonHeredSpace : PreconvergenceApproachSpace ℕ where
  approach := nonHeredApproach
  monotone_approach F G hFG x := by
    classical
    dsimp only [nonHeredApproach]
    by_cases hFp : F ≤ pure x
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hFp)]
      exact bot_le
    have hGp : ¬ G ≤ pure x := fun h ↦ hFp (hFG.trans h)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hFp h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hGp h)]
    by_cases hFk : x % 2 = 0 ∧ F ≤ pure x ⊔ Filter.cofinite
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hFk)]
      split_ifs
      · exact le_rfl
      · exact le_top
    · have hGk : ¬ (x % 2 = 0 ∧ G ≤ pure x ⊔ Filter.cofinite) :=
        fun h ↦ hFk ⟨h.1, hFG.trans h.2⟩
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hFk h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hGk h)]

private lemma isPreApproach_nonHeredSpace :
    @PreconvergenceApproachSpace.IsPreApproach ℕ nonHeredSpace := by
  classical
  let _ := nonHeredSpace
  have hCent : @PreconvergenceApproachSpace.IsCentered ℕ nonHeredSpace := ⟨fun x ↦ by
    change nonHeredApproach (pure x) x = 0
    dsimp only [nonHeredApproach]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h le_rfl)⟩
  refine @PreconvergenceApproachSpace.IsPreApproach.mk ℕ nonHeredSpace hCent fun D x ↦ ?_
  refine le_antisymm ?_ (iSup₂_le fun F hFD ↦ nonHeredSpace.monotone_approach (le_sSup hFD) x)
  change nonHeredApproach (sSup D) x ≤ ⨆ F ∈ D, nonHeredApproach F x
  by_cases hp : ∀ F ∈ D, F ≤ pure x
  · have hs : sSup D ≤ pure x := sSup_le hp
    have h0 : nonHeredApproach (sSup D) x = 0 := by
      dsimp only [nonHeredApproach]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)
    rw [h0]
    exact bot_le
  have hnot_sup : ¬ sSup D ≤ pure x := fun h ↦ hp fun F hF ↦ (le_sSup hF).trans h
  push Not at hp
  rcases hp with ⟨F₀, hF₀D, hF₀not⟩
  by_cases hk : x % 2 = 0 ∧ sSup D ≤ pure x ⊔ Filter.cofinite
  · have hF₀k : x % 2 = 0 ∧ F₀ ≤ pure x ⊔ Filter.cofinite := ⟨hk.1, (le_sSup hF₀D).trans hk.2⟩
    have hval1 : nonHeredApproach (sSup D) x = (1 : ℝ≥0∞) / (((x / 2 : ℕ) : ℝ≥0∞) + 1) := by
      dsimp only [nonHeredApproach]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot_sup h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hk)]
    have hval2 : nonHeredApproach F₀ x = (1 : ℝ≥0∞) / (((x / 2 : ℕ) : ℝ≥0∞) + 1) := by
      dsimp only [nonHeredApproach]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hF₀not h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hF₀k)]
    rw [hval1, ← hval2]
    exact le_iSup₂_of_le F₀ hF₀D le_rfl
  · by_cases hxeven : x % 2 = 0
    · have hnot_all : ¬ ∀ F ∈ D, F ≤ pure x ⊔ Filter.cofinite :=
        fun hall ↦ hk ⟨hxeven, sSup_le hall⟩
      push Not at hnot_all
      rcases hnot_all with ⟨F₁, hF₁D, hF₁not⟩
      have hF₁notp : ¬ F₁ ≤ pure x := fun h ↦ hF₁not (h.trans le_sup_left)
      have hF₁notk : ¬ (x % 2 = 0 ∧ F₁ ≤ pure x ⊔ Filter.cofinite) := fun h ↦ hF₁not h.2
      have htop : nonHeredApproach F₁ x = ⊤ := by
        dsimp only [nonHeredApproach]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hF₁notp h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hF₁notk h)]
      exact le_top.trans (htop ▸ le_iSup₂_of_le F₁ hF₁D le_rfl)
    · have hF₀notk : ¬ (x % 2 = 0 ∧ F₀ ≤ pure x ⊔ Filter.cofinite) := fun h ↦ hxeven h.1
      have htop : nonHeredApproach F₀ x = ⊤ := by
        dsimp only [nonHeredApproach]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hF₀not h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hF₀notk h)]
      exact le_top.trans (htop ▸ le_iSup₂_of_le F₀ hF₀D le_rfl)

/-- Counterexample to closed-hereditariness of compactness measure zero in Theorem (lines
1559–1591, specifically line 1583 of `CapHyperforsubmissionArXiV.tex`): there exists a pre-approach
space (hence convergence approach space) on $\mathbb{N}$ with $B = \mathbb{N} \in
\mathcal{C}_{c(\lambda)}$ satisfying $m(B) = 0$ and a $c(\lambda)$-closed subset $K \subseteq B$
with $m(K) = \infty \neq 0$. -/
theorem not_closed_hereditary_measureOfCompactness_counterexample :
    ∃ (inst : PreconvergenceApproachSpace ℕ)
      (_ : @PreconvergenceApproachSpace.IsPreApproach ℕ inst)
      (K B : Set ℕ),
      FilterConvergence.IsClosed (@PreconvergenceApproachSpace.coreflection ℕ inst) B ∧
      FilterConvergence.IsClosed (@PreconvergenceApproachSpace.coreflection ℕ inst) K ∧
      K ⊆ B ∧
      @measureOfCompactness ℕ inst B = 0 ∧
      @measureOfCompactness ℕ inst K = ⊤ := by
  classical
  let _ := nonHeredSpace
  let K : Set ℕ := {n : ℕ | ∃ m : ℕ, n = 2 * m + 1}
  have hDiscrete : ∀ S : Set ℕ,
      FilterConvergence.IsClosed (@PreconvergenceApproachSpace.coreflection ℕ nonHeredSpace) S := by
    intro S G hG x hx
    rw [mem_coreflection_iff] at hx
    change nonHeredApproach G x = 0 at hx
    have hGp : G ≤ pure x := by
      by_contra hnot
      dsimp only [nonHeredApproach] at hx
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)] at hx
      split_ifs at hx
      · exact ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.add_ne_top.mpr
          ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩⟩ hx
      · exact ENNReal.top_ne_zero hx
    rcases hG {x} (hGp (Filter.mem_pure.mpr rfl)) with ⟨y, hyx, hyS⟩
    exact Set.mem_singleton_iff.mp hyx ▸ hyS
  have hmUniv : @measureOfCompactness ℕ nonHeredSpace Set.univ = 0 := by
    rw [measureOfCompactness_def]
    refine le_antisymm (iSup₂_le fun U _ ↦ ?_) bot_le
    by_cases hp : ∃ x : ℕ, (U : Filter ℕ) ≤ pure x
    · rcases hp with ⟨x, hUx⟩
      refine (iInf₂_le x trivial).trans ?_
      change nonHeredApproach (U : Filter ℕ) x ≤ 0
      dsimp only [nonHeredApproach]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hUx)]
    · push Not at hp
      have hcof : (U : Filter ℕ) ≤ Filter.cofinite := by
        intro S hS
        rw [Filter.mem_cofinite] at hS
        by_contra hnot
        have hSc : Sᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnot
        rcases exists_mem_ultrafilter_of_finset U hS.toFinset
          (by rwa [Set.Finite.coe_toFinset]) with ⟨y, _, hUy⟩
        exact hp y hUy
      refine le_of_forall_gt fun c hc ↦ ?_
      by_cases hcTop : c = ⊤
      · subst hcTop
        have hk0 : (0 : ℕ) % 2 = 0 ∧ (U : Filter ℕ) ≤ pure 0 ⊔ Filter.cofinite :=
          ⟨rfl, hcof.trans le_sup_right⟩
        have hval : nonHeredApproach (U : Filter ℕ) 0 = 1 := by
          dsimp only [nonHeredApproach]
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hp 0 h),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hk0)]
          simp
        refine lt_of_le_of_lt (iInf₂_le (0 : ℕ) trivial) ?_
        change nonHeredApproach (U : Filter ℕ) 0 < ⊤
        rw [hval]
        exact ENNReal.one_lt_top
      · obtain ⟨k, hk⟩ := exists_nat_gt c⁻¹.toReal
        have hinv_lt : c⁻¹ < (k : ℝ≥0∞) + 1 := by
          by_cases hk0 : k = 0
          · subst hk0
            have htr0 : c⁻¹.toReal = 0 := le_antisymm (by simpa using hk.le) ENNReal.toReal_nonneg
            have h0 : c⁻¹ = 0 := by
              rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hc.ne'), htr0,
                ENNReal.ofReal_zero]
            simp [h0]
          · have hlt : ENNReal.ofReal c⁻¹.toReal < ENNReal.ofReal (k : ℝ) :=
              (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))).mpr hk
            rw [ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hc.ne'),
              ENNReal.ofReal_natCast] at hlt
            exact hlt.trans_le le_self_add
        have hmul : (1 : ℝ≥0∞) < c * ((k : ℝ≥0∞) + 1) := by
          rw [mul_comm]
          calc
            (1 : ℝ≥0∞) = c⁻¹ * c := (ENNReal.inv_mul_cancel hc.ne' hcTop).symm
            _ < ((k : ℝ≥0∞) + 1) * c := (ENNReal.mul_lt_mul_left hc.ne' hcTop) hinv_lt
        have hterm : (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1) < c :=
          (ENNReal.div_lt_iff (Or.inl (by simp))
            (Or.inl (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩))).mpr
            hmul
        have hkk : (2 * k) % 2 = 0 ∧ (U : Filter ℕ) ≤ pure (2 * k) ⊔ Filter.cofinite :=
          ⟨by omega, hcof.trans le_sup_right⟩
        have hdiv : (2 * k) / 2 = k := by omega
        have hval : nonHeredApproach (U : Filter ℕ) (2 * k) =
            (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1) := by
          dsimp only [nonHeredApproach]
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hp (2 * k) h),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hkk), hdiv]
        refine lt_of_le_of_lt (iInf₂_le (2 * k) trivial) ?_
        change nonHeredApproach (U : Filter ℕ) (2 * k) < c
        rwa [hval]
  have hmK : @measureOfCompactness ℕ nonHeredSpace K = ⊤ := by
    have hKinf : K.Infinite := by
      have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun a b h ↦ by dsimp at h; omega
      have hrange : Set.range (fun m : ℕ ↦ 2 * m + 1) = K := by
        ext n
        simp only [K, Set.mem_range, Set.mem_ofPred_eq]
        exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩
      exact hrange ▸ Set.infinite_range_of_injective hinj
    have hne : (Filter.cofinite ⊓ 𝓟 K).NeBot := by
      rw [Filter.inf_principal_neBot_iff]
      intro S hS
      rw [Filter.mem_cofinite] at hS
      rcases (hKinf.sdiff hS).nonempty with ⟨x, hxK, hxSc⟩
      exact ⟨x, not_not.mp hxSc, hxK⟩
    rcases Ultrafilter.exists_le (Filter.cofinite ⊓ 𝓟 K) with ⟨U, hU⟩
    have hUK : K ∈ U := Filter.le_principal_iff.mp (hU.trans inf_le_right)
    have hUcof : (U : Filter ℕ) ≤ Filter.cofinite := hU.trans inf_le_left
    rw [measureOfCompactness_def]
    refine le_antisymm le_top (le_iSup₂_of_le U hUK (le_iInf₂ fun x hx ↦ ?_))
    rcases hx with ⟨m, rfl⟩
    have hnotp : ¬ (U : Filter ℕ) ≤ pure (2 * m + 1) := by
      intro hle
      have hinter : ({2 * m + 1}ᶜ ∩ {2 * m + 1} : Set ℕ) ∈ (U : Filter ℕ) :=
        Filter.inter_mem (hUcof (Filter.mem_cofinite.mpr (by simp)))
          (hle (Filter.mem_pure.mpr rfl))
      rw [Set.compl_inter_self] at hinter
      exact Filter.empty_notMem (U : Filter ℕ) hinter
    have hnotk : ¬ ((2 * m + 1) % 2 = 0 ∧
        (U : Filter ℕ) ≤ pure (2 * m + 1) ⊔ Filter.cofinite) := by
      rintro ⟨hk, _⟩; omega
    change ⊤ ≤ nonHeredApproach (U : Filter ℕ) (2 * m + 1)
    dsimp only [nonHeredApproach]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnotp h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hnotk h)]
  exact ⟨nonHeredSpace, isPreApproach_nonHeredSpace, K, Set.univ,
    hDiscrete Set.univ, hDiscrete K, Set.subset_univ K, hmUniv, hmK⟩

end NonHereditaryCompactnessExample

end Papers.arxiv_2602_12149
