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
# Kuratowski Convergence in Preconvergence Approach Spaces

This module formalizes Section 3 (`Kuratowski Convergence In Cap Spaces`) of Ateş, Mynard, and
Sağıroğlu, *On some convergence approach structures on hyperspaces* (`arXiv:2602.12149v1`), under
standard Lean axioms:

1. `toClosedCoreflection`: canonical embedding of $r(\lambda)$-closed subsets into
   $c(\lambda)$-closed subsets.
2. `lambdaUK`, `lambdaLK`, `lambdaK`, `lambdaUKSpace`, `lambdaLKSpace`, `lambdaKSpace`,
   `lambdaUKReflectionSpace`, `lambdaKReflectionSpace`: quantitative upper Kuratowski, lower
   Kuratowski, and Kuratowski convergence approach structures on $\mathcal{C}_{c(\lambda)}$ and
   their restrictions to $\mathcal{C}_{r(\lambda)}$, together with $\varepsilon$-limit towers
   (`upperKuratowskiEpsLimit`, `lowerKuratowskiEpsLimit`, `kuratowskiEpsLimit`) and ultrafilter
   formulas (`lambdaLK_ultrafilter`, `lambdaK_ultrafilter`).
3. `lambdaUK_anti_limit`, `lambdaLK_mono_limit`, `lambdaUK_sInf`, `lambdaUK_iInter`: limit-point
   monotonicity and arbitrary-intersection laws for $\lambda_{uK}$ and $\lambda_{lK}$.
4. `isCentered_lambdaLKSpace`, `isCentered_lambdaUKReflectionSpace`,
   `isCentered_lambdaKReflectionSpace`: centeredness of $\lambda_{lK}$ on $\mathcal{C}_{c(\lambda)}$
   and of $\lambda_{uK}, \lambda_K$ on $\mathcal{C}_{r(\lambda)}$.
5. `mem_lowerKuratowskiEpsLimit_iff_subset`, `mem_upperKuratowskiEpsLimit_iff_subset`: tower
   characterizations of $\varepsilon$-upper and $\varepsilon$-lower Kuratowski convergence.
6. `isApproach_lambdaLKSpace`: preservation of approach spaces by $\lambda_{lK}$.
7. `coreflection_lambdaLK_eq`, `coreflection_lambdaUK_eq`, `reflection_lambdaLK_subset`,
   `reflection_lambdaLK_eq`, `reflection_lambdaUK_subset`, `reflection_lambdaUK_eq`,
   `coreflection_lambdaK_ofTopologicalSpace`, and `lambdaUK_iSup_le`: $\mathbf{Conv}$-coreflections,
   $\mathbf{Conv}$-reflections, and the filter-join intersection bound for $\lambda_{uK}$.
-/

namespace Papers.arxiv_2602_12149

@[expose] public section

open Filter Set PreconvergenceApproachSpace
open scoped ENNReal Topology

section ClosedEmbedding

variable {X : Type*} [PreconvergenceApproachSpace X]

/-- Canonical embedding $\mathcal{C}_{r(\lambda)} \hookrightarrow \mathcal{C}_{c(\lambda)}$ sending
each $r(\lambda)$-closed subset to the same set viewed as $c(\lambda)$-closed. -/
def toClosedCoreflection
    (A : ClosedSubsets (PreconvergenceApproachSpace.reflection X)) :
    ClosedSubsets (PreconvergenceApproachSpace.coreflection X) :=
  ⟨(A : Set X), PreconvergenceApproachSpace.isClosed_coreflection_of_isClosed_reflection A.2⟩

/-- Definitional unfolding of `toClosedCoreflection`. -/
lemma toClosedCoreflection_def
    (A : ClosedSubsets (PreconvergenceApproachSpace.reflection X)) :
    toClosedCoreflection A =
      ⟨(A : Set X), PreconvergenceApproachSpace.isClosed_coreflection_of_isClosed_reflection A.2⟩ :=
  rfl

/-- Underlying set of `toClosedCoreflection A` coincides with `(A : Set X)`. -/
@[simp, grind =]
lemma coe_toClosedCoreflection
    (A : ClosedSubsets (PreconvergenceApproachSpace.reflection X)) :
    ((toClosedCoreflection A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :
      Set X) = (A : Set X) :=
  rfl

/-- `toClosedCoreflection` is injective. -/
lemma toClosedCoreflection_injective :
    Function.Injective (toClosedCoreflection (X := X)) :=
  fun _ _ h ↦ ClosedSubsets.ext (congrArg ((↑) : ClosedSubsets _ → Set X) h)

end ClosedEmbedding

section KuratowskiDefinitions

variable {X : Type*} [PreconvergenceApproachSpace X]

/-- Upper Kuratowski convergence distance
$\lambda_{uK}(\mathfrak{F})(A) = \bigvee_{x \notin A} (\alpha_\lambda(\mathrm{rdc}\,\mathfrak{F})
(x))^{-1}$ on $\mathcal{C}_{c(\lambda)}$. -/
noncomputable def lambdaUK
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) : ℝ≥0∞ :=
  ⨆ x ∈ (A : Set X)ᶜ, (PreconvergenceApproachSpace.adherence (closedReduction FF) x)⁻¹

/-- Definitional unfolding of `lambdaUK`. -/
lemma lambdaUK_def
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :
    lambdaUK FF A =
      ⨆ x ∈ (A : Set X)ᶜ, (PreconvergenceApproachSpace.adherence (closedReduction FF) x)⁻¹ :=
  rfl

/-- Infimum-inversion identity
$\lambda_{uK}(\mathfrak{F})(A) = (\bigwedge_{x \notin A} \alpha_\lambda(\mathrm{rdc}\,\mathfrak{F})
(x))^{-1}$ (`eq:lambdauK`). -/
theorem lambdaUK_eq_iInf_inv
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :
    lambdaUK FF A =
      (⨅ x ∈ (A : Set X)ᶜ, PreconvergenceApproachSpace.adherence (closedReduction FF) x)⁻¹ := by
  rw [lambdaUK_def]
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun x hx ↦
      ENNReal.inv_le_inv' (biInf_le (fun y ↦ adherence (closedReduction FF) y) hx)
  · exact ENNReal.inv_le_iff_inv_le.mpr
      (le_iInf₂ fun x hx ↦ ENNReal.inv_le_iff_inv_le.mp (le_iSup₂_of_le x hx le_rfl))

/-- Lower Kuratowski convergence distance
$\lambda_{lK}(\mathfrak{F})(A) = \bigvee_{x \in A} \alpha_\lambda(\mathrm{rdc}(\mathfrak{F}^\#))
(x)$ on $\mathcal{C}_{c(\lambda)}$. -/
noncomputable def lambdaLK
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) : ℝ≥0∞ :=
  ⨆ x ∈ (A : Set X), PreconvergenceApproachSpace.adherence (closedReduction_grill FF) x

/-- Definitional unfolding of `lambdaLK`. -/
lemma lambdaLK_def
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :
    lambdaLK FF A =
      ⨆ x ∈ (A : Set X), PreconvergenceApproachSpace.adherence (closedReduction_grill FF) x :=
  rfl

/-- Quantitative Kuratowski convergence distance
$\lambda_K(\mathfrak{F})(A) = \lambda_{uK}(\mathfrak{F})(A) \vee \lambda_{lK}(\mathfrak{F})(A)$
on $\mathcal{C}_{c(\lambda)}$. -/
noncomputable def lambdaK
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) : ℝ≥0∞ :=
  lambdaUK FF A ⊔ lambdaLK FF A

/-- Definitional unfolding of `lambdaK`. -/
lemma lambdaK_def
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :
    lambdaK FF A = lambdaUK FF A ⊔ lambdaLK FF A :=
  rfl

omit [PreconvergenceApproachSpace X] in
/-- Antitonicity of `closedReduction` in the filter argument. -/
lemma closedReduction_anti {L : Filter X → Set X} {FF GG : Filter (ClosedSubsets L)}
    (hFG : FF ≤ GG) : closedReduction GG ⊆ closedReduction FF := by
  intro U hU
  rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
  exact mem_closedReduction_iff.mpr ⟨s, hFG hs, rfl⟩

omit [PreconvergenceApproachSpace X] in
/-- Monotonicity of `closedReduction_grill` in the filter argument. -/
lemma closedReduction_grill_mono {L : Filter X → Set X} {FF GG : Filter (ClosedSubsets L)}
    (hFG : FF ≤ GG) : closedReduction_grill FF ⊆ closedReduction_grill GG := by
  intro U hU
  rcases mem_closedReduction_grill_iff.mp hU with ⟨H, hH, rfl⟩
  exact mem_closedReduction_grill_iff.mpr ⟨H, Filter.grill_mono_filter hFG hH, rfl⟩

/-- Upper Kuratowski preconvergence approach structure $\lambda_{uK}$ on
$\mathcal{C}_{c(\lambda)}$. -/
@[instance_reducible]
noncomputable def lambdaUKSpace :
    PreconvergenceApproachSpace (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) where
  approach := lambdaUK
  monotone_approach _ _ hFG _ :=
    iSup₂_le fun x hx ↦ le_iSup₂_of_le x hx
      (ENNReal.inv_le_inv' (adherence_mono_family (closedReduction_anti hFG) x))

/-- Evaluation of `approach` for `lambdaUKSpace`. -/
@[simp]
lemma lambdaUKSpace_approach
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :
    @approach _ lambdaUKSpace FF A = lambdaUK FF A :=
  rfl

/-- Lower Kuratowski preconvergence approach structure $\lambda_{lK}$ on
$\mathcal{C}_{c(\lambda)}$. -/
@[instance_reducible]
noncomputable def lambdaLKSpace :
    PreconvergenceApproachSpace (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) where
  approach := lambdaLK
  monotone_approach _ _ hFG _ :=
    iSup₂_le fun x hx ↦ le_iSup₂_of_le x hx
      (adherence_mono_family (closedReduction_grill_mono hFG) x)

/-- Evaluation of `approach` for `lambdaLKSpace`. -/
@[simp]
lemma lambdaLKSpace_approach
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :
    @approach _ lambdaLKSpace FF A = lambdaLK FF A :=
  rfl

/-- Kuratowski preconvergence approach structure $\lambda_K = \lambda_{uK} \vee \lambda_{lK}$ on
$\mathcal{C}_{c(\lambda)}$. -/
@[instance_reducible]
noncomputable def lambdaKSpace :
    PreconvergenceApproachSpace (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) where
  approach := lambdaK
  monotone_approach _ _ hFG A :=
    sup_le_sup (lambdaUKSpace.monotone_approach hFG A) (lambdaLKSpace.monotone_approach hFG A)

/-- Evaluation of `approach` for `lambdaKSpace`. -/
@[simp]
lemma lambdaKSpace_approach
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :
    @approach _ lambdaKSpace FF A = lambdaK FF A :=
  rfl

/-- Restriction of $\lambda_{uK}$ to $\mathcal{C}_{r(\lambda)}$ via `toClosedCoreflection`. -/
@[instance_reducible]
noncomputable def lambdaUKReflectionSpace :
    PreconvergenceApproachSpace (ClosedSubsets (PreconvergenceApproachSpace.reflection X)) where
  approach FF A := lambdaUK (Filter.map toClosedCoreflection FF) (toClosedCoreflection A)
  monotone_approach _ _ hFG A :=
    lambdaUKSpace.monotone_approach (Filter.map_mono hFG) (toClosedCoreflection A)

/-- Evaluation of `approach` for `lambdaUKReflectionSpace`. -/
@[simp]
lemma lambdaUKReflectionSpace_approach
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.reflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.reflection X)) :
    @approach _ lambdaUKReflectionSpace FF A =
      lambdaUK (Filter.map toClosedCoreflection FF) (toClosedCoreflection A) :=
  rfl

/-- Restriction of $\lambda_K$ to $\mathcal{C}_{r(\lambda)}$ via `toClosedCoreflection`. -/
@[instance_reducible]
noncomputable def lambdaKReflectionSpace :
    PreconvergenceApproachSpace (ClosedSubsets (PreconvergenceApproachSpace.reflection X)) where
  approach FF A := lambdaK (Filter.map toClosedCoreflection FF) (toClosedCoreflection A)
  monotone_approach _ _ hFG A :=
    lambdaKSpace.monotone_approach (Filter.map_mono hFG) (toClosedCoreflection A)

/-- Evaluation of `approach` for `lambdaKReflectionSpace`. -/
@[simp]
lemma lambdaKReflectionSpace_approach
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.reflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.reflection X)) :
    @approach _ lambdaKReflectionSpace FF A =
      lambdaK (Filter.map toClosedCoreflection FF) (toClosedCoreflection A) :=
  rfl

/-- Quantitative $\varepsilon$-upper Kuratowski limit operator $\lim_{uK_\varepsilon}$ on
$\mathcal{C}_{c(\lambda)}$. -/
noncomputable def upperKuratowskiEpsLimit (ε : ℝ≥0∞)
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))) :
    Set (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :=
  @PreconvergenceApproachSpace.tower _ lambdaUKSpace ε FF

/-- Definitional unfolding of `upperKuratowskiEpsLimit`. -/
lemma upperKuratowskiEpsLimit_def (ε : ℝ≥0∞)
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))) :
    upperKuratowskiEpsLimit ε FF =
      {A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X) | lambdaUK FF A ≤ ε} :=
  rfl

/-- Membership characterization for `upperKuratowskiEpsLimit`. -/
@[simp, grind =]
lemma mem_upperKuratowskiEpsLimit_iff {ε : ℝ≥0∞}
    {FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))}
    {A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)} :
    A ∈ upperKuratowskiEpsLimit ε FF ↔ lambdaUK FF A ≤ ε :=
  Iff.rfl

/-- Quantitative $\varepsilon$-lower Kuratowski limit operator $\lim_{lK_\varepsilon}$ on
$\mathcal{C}_{c(\lambda)}$. -/
noncomputable def lowerKuratowskiEpsLimit (ε : ℝ≥0∞)
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))) :
    Set (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :=
  @PreconvergenceApproachSpace.tower _ lambdaLKSpace ε FF

/-- Definitional unfolding of `lowerKuratowskiEpsLimit`. -/
lemma lowerKuratowskiEpsLimit_def (ε : ℝ≥0∞)
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))) :
    lowerKuratowskiEpsLimit ε FF =
      {A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X) | lambdaLK FF A ≤ ε} :=
  rfl

/-- Membership characterization for `lowerKuratowskiEpsLimit`. -/
@[simp, grind =]
lemma mem_lowerKuratowskiEpsLimit_iff {ε : ℝ≥0∞}
    {FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))}
    {A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)} :
    A ∈ lowerKuratowskiEpsLimit ε FF ↔ lambdaLK FF A ≤ ε :=
  Iff.rfl

/-- Quantitative $\varepsilon$-Kuratowski limit operator $\lim_{K_\varepsilon}$ on
$\mathcal{C}_{c(\lambda)}$. -/
noncomputable def kuratowskiEpsLimit (ε : ℝ≥0∞)
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))) :
    Set (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :=
  @PreconvergenceApproachSpace.tower _ lambdaKSpace ε FF

/-- Definitional unfolding of `kuratowskiEpsLimit`. -/
lemma kuratowskiEpsLimit_def (ε : ℝ≥0∞)
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))) :
    kuratowskiEpsLimit ε FF =
      {A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X) | lambdaK FF A ≤ ε} :=
  rfl

/-- Membership characterization for `kuratowskiEpsLimit`. -/
@[simp, grind =]
lemma mem_kuratowskiEpsLimit_iff {ε : ℝ≥0∞}
    {FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))}
    {A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)} :
    A ∈ kuratowskiEpsLimit ε FF ↔ lambdaK FF A ≤ ε :=
  Iff.rfl

omit [PreconvergenceApproachSpace X] in
private lemma closedReduction_grill_ultrafilter {L : Filter X → Set X}
    (UU : Ultrafilter (ClosedSubsets L)) :
    closedReduction_grill (UU : Filter (ClosedSubsets L)) =
      closedReduction (UU : Filter (ClosedSubsets L)) := by
  have hgrill : (UU : Filter (ClosedSubsets L)).grill = (UU : Filter (ClosedSubsets L)).sets := by
    ext H
    rw [Filter.mem_grill_iff_compl_notMem, Filter.mem_sets]
    exact Ultrafilter.compl_notMem_iff
  simp only [closedReduction_grill_def, closedReduction_def, hgrill]

/-- Ultrafilter simplification for `lambdaLK`: for an ultrafilter $\mathfrak{U}$ on
$\mathcal{C}_{c(\lambda)}$, $\lambda_{lK}(\mathfrak{U})(A) =
\bigvee_{x \in A} \alpha_\lambda(\mathrm{rdc}\,\mathfrak{U})(x)$. -/
theorem lambdaLK_ultrafilter
    (UU : Ultrafilter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :
    lambdaLK (UU : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))) A =
      ⨆ x ∈ (A : Set X),
        PreconvergenceApproachSpace.adherence
          (closedReduction
            (UU : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))))
          x := by
  rw [lambdaLK_def, closedReduction_grill_ultrafilter]

/-- Ultrafilter simplification for `lambdaK`: for an ultrafilter $\mathfrak{U}$ on
$\mathcal{C}_{c(\lambda)}$, $\lambda_K(\mathfrak{U})(A)$ coincides with
$\lambda_{uK}(\mathfrak{U})(A) \vee \bigvee_{x \in A}
\alpha_\lambda(\mathrm{rdc}\,\mathfrak{U})(x)$. -/
theorem lambdaK_ultrafilter
    (UU : Ultrafilter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :
    lambdaK (UU : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))) A =
      (⨆ x ∈ (A : Set X)ᶜ,
        (PreconvergenceApproachSpace.adherence
          (closedReduction
            (UU : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))))
          x)⁻¹) ⊔
      (⨆ x ∈ (A : Set X),
        PreconvergenceApproachSpace.adherence
          (closedReduction
            (UU : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))))
          x) := by
  rw [lambdaK_def, lambdaUK_def, lambdaLK_ultrafilter]

end KuratowskiDefinitions

section MonotonicityAndCenteredness

variable {X : Type*} [PreconvergenceApproachSpace X]

/-- First part of Lemma `lem:uKantitoneonlimitpoints`: $\lambda_{uK}(\mathfrak{F})$ is antitone
in the limit point: if $A \subseteq B$, then $\lambda_{uK}(\mathfrak{F})(B) \le
\lambda_{uK}(\mathfrak{F})(A)$. -/
lemma lambdaUK_anti_limit
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    {A B : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)}
    (hAB : (A : Set X) ⊆ (B : Set X)) :
    lambdaUK FF B ≤ lambdaUK FF A :=
  iSup₂_le fun x hx ↦ le_iSup₂_of_le x (Set.compl_subset_compl.mpr hAB hx) le_rfl

/-- Second part of Lemma `lem:uKantitoneonlimitpoints`: $\lambda_{lK}(\mathfrak{F})$ is monotone
in the limit point: if $A \subseteq B$, then $\lambda_{lK}(\mathfrak{F})(A) \le
\lambda_{lK}(\mathfrak{F})(B)$. -/
lemma lambdaLK_mono_limit
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    {A B : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)}
    (hAB : (A : Set X) ⊆ (B : Set X)) :
    lambdaLK FF A ≤ lambdaLK FF B :=
  iSup₂_le fun x hx ↦ le_iSup₂_of_le x (hAB hx) le_rfl

/-- Equation (`eq:lambdauKofintersection`) for a family $\mathcal{A} \subseteq
\mathcal{C}_{c(\lambda)}$: $\lambda_{uK}(\mathfrak{F})(\bigcap \mathcal{A}) =
\bigvee_{A \in \mathcal{A}} \lambda_{uK}(\mathfrak{F})(A)$. -/
theorem lambdaUK_sInf
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (𝒜 : Set (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))) :
    lambdaUK FF
      (⟨⋂ A ∈ 𝒜, (A : Set X),
          Set.sInter_image _ _ ▸
            FilterConvergence.isClosed_sInter fun _ ⟨A, _, hEq⟩ ↦
              hEq ▸ ClosedSubsets.isClosed A⟩ :
        ClosedSubsets _) =
      ⨆ A ∈ 𝒜, lambdaUK FF A := by
  change (⨆ x ∈ (⋂ A ∈ 𝒜, (A : Set X))ᶜ,
    (PreconvergenceApproachSpace.adherence (closedReduction FF) x)⁻¹) = _
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall] at hx
    rcases hx with ⟨A, hA𝒜, hxA⟩
    exact le_iSup₂_of_le A hA𝒜 (le_iSup₂_of_le x hxA le_rfl)
  · refine iSup₂_le fun A hA𝒜 ↦ iSup₂_le fun x hxA ↦ ?_
    refine le_iSup₂_of_le x ?_ le_rfl
    simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall]
    exact ⟨A, hA𝒜, hxA⟩

/-- Indexed form of (`eq:lambdauKofintersection`):
$\lambda_{uK}(\mathfrak{F})(\bigcap_{i} A_i) = \bigvee_{i} \lambda_{uK}(\mathfrak{F})(A_i)$. -/
theorem lambdaUK_iInter
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    {ι : Sort*} (A : ι → ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :
    lambdaUK FF
      (⟨⋂ i, (A i : Set X),
          Set.sInter_range _ ▸
            FilterConvergence.isClosed_sInter fun _ ⟨i, hEq⟩ ↦
              hEq ▸ ClosedSubsets.isClosed (A i)⟩ :
        ClosedSubsets _) =
      ⨆ i, lambdaUK FF (A i) := by
  change (⨆ x ∈ (⋂ i, (A i : Set X))ᶜ,
    (PreconvergenceApproachSpace.adherence (closedReduction FF) x)⁻¹) = _
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall] at hx
    rcases hx with ⟨i, hxi⟩
    exact le_iSup_of_le i (le_iSup₂_of_le x hxi le_rfl)
  · refine iSup_le fun i ↦ iSup₂_le fun x hxi ↦ ?_
    refine le_iSup₂_of_le x ?_ le_rfl
    simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall]
    exact ⟨i, hxi⟩

/-- Proposition (Section 3, part 1): $\lambda_{lK}$ is centered (hence a convergence approach
structure) on $\mathcal{C}_{c(\lambda)}$. -/
theorem isCentered_lambdaLKSpace [PreconvergenceApproachSpace.IsCentered X] :
    @PreconvergenceApproachSpace.IsCentered
      (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) lambdaLKSpace := by
  let _ := lambdaLKSpace (X := X)
  refine ⟨fun A ↦ ?_⟩
  simp only [lambdaLKSpace_approach, lambdaLK_def, ENNReal.iSup_eq_zero]
  intro x hxA
  refine le_antisymm ?_ bot_le
  have hmesh : Set.Meshes (pure x : Filter X).sets (closedReduction_grill (pure A)) := by
    intro S hS U hU
    rcases mem_closedReduction_grill_iff.mp hU with ⟨H, hH, rfl⟩
    rcases hH {A} (Filter.mem_pure.mpr rfl) with ⟨B, hBA, hBH⟩
    rw [Set.mem_singleton_iff.mp hBA] at hBH
    exact ⟨x, Filter.mem_pure.mp hS, Set.mem_sUnion.mpr ⟨(A : Set X), ⟨A, hBH, rfl⟩, hxA⟩⟩
  rw [adherence_def]
  exact (iInf₂_le (pure x) hmesh).trans (approach_pure x).le

/-- Proposition (Section 3, part 2): the restriction of $\lambda_{uK}$ to
$\mathcal{C}_{r(\lambda)}$ is centered. -/
theorem isCentered_lambdaUKReflectionSpace :
    @PreconvergenceApproachSpace.IsCentered
      (ClosedSubsets (PreconvergenceApproachSpace.reflection X)) lambdaUKReflectionSpace := by
  let _ := lambdaUKReflectionSpace (X := X)
  refine ⟨fun A ↦ ?_⟩
  simp only [lambdaUKReflectionSpace_approach, lambdaUK_def, ENNReal.iSup_eq_zero,
    ENNReal.inv_eq_zero, coe_toClosedCoreflection]
  intro x hxA
  rw [adherence_def]
  refine le_antisymm le_top (le_iInf₂ fun G hG ↦ ?_)
  have hmem : (A : Set X) ∈ closedReduction (Filter.map toClosedCoreflection (pure A)) := by
    refine mem_closedReduction_iff.mpr ⟨{toClosedCoreflection A}, Filter.mem_pure.mpr rfl, ?_⟩
    simp
  have hAG : (A : Set X) ∈ G.grill := by
    intro S hS
    exact hG hS (A : Set X) hmem
  by_contra hlt
  exact hxA (A.2 hAG (not_le.mp hlt))

/-- Proposition (Section 3, part 3): the restriction of $\lambda_K$ to $\mathcal{C}_{r(\lambda)}$
is centered. -/
theorem isCentered_lambdaKReflectionSpace [PreconvergenceApproachSpace.IsCentered X] :
    @PreconvergenceApproachSpace.IsCentered
      (ClosedSubsets (PreconvergenceApproachSpace.reflection X)) lambdaKReflectionSpace := by
  let _ := lambdaKReflectionSpace (X := X)
  refine ⟨fun A ↦ ?_⟩
  simp only [lambdaKReflectionSpace_approach, lambdaK_def]
  have hu : lambdaUK (Filter.map toClosedCoreflection (pure A)) (toClosedCoreflection A) = 0 :=
    @approach_pure _ lambdaUKReflectionSpace isCentered_lambdaUKReflectionSpace A
  have hl : lambdaLK (Filter.map toClosedCoreflection (pure A)) (toClosedCoreflection A) = 0 := by
    rw [Filter.map_pure]
    exact @approach_pure _ lambdaLKSpace isCentered_lambdaLKSpace (toClosedCoreflection A)
  rw [hu, hl, sup_idem]

end MonotonicityAndCenteredness

section TowersAndLowerKuratowskiApproach

variable {X : Type*} [PreconvergenceApproachSpace X]

/-- Proposition `prop:Ktowers` (Part 1):
$A \in \lim_{lK_\varepsilon} \mathfrak{F} \iff A \subseteq \{\alpha_\lambda(\mathrm{rdc}(
\mathfrak{F}^\#)) \le \varepsilon\}$. -/
theorem mem_lowerKuratowskiEpsLimit_iff_subset (ε : ℝ≥0∞)
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :
    A ∈ lowerKuratowskiEpsLimit ε FF ↔
      (A : Set X) ⊆
        {x : X | PreconvergenceApproachSpace.adherence (closedReduction_grill FF) x ≤ ε} := by
  rw [mem_lowerKuratowskiEpsLimit_iff, lambdaLK_def]
  exact iSup₂_le_iff

/-- Proposition `prop:Ktowers` (Part 2):
$A \in \lim_{uK_\varepsilon} \mathfrak{F} \iff \{\alpha_\lambda(\mathrm{rdc}\,\mathfrak{F}) <
\varepsilon^{-1}\} \subseteq A$. -/
theorem mem_upperKuratowskiEpsLimit_iff_subset (ε : ℝ≥0∞)
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :
    A ∈ upperKuratowskiEpsLimit ε FF ↔
      {x : X | PreconvergenceApproachSpace.adherence (closedReduction FF) x < ε⁻¹} ⊆
        (A : Set X) := by
  rw [mem_upperKuratowskiEpsLimit_iff, lambdaUK_def, iSup₂_le_iff]
  refine ⟨fun h x hx ↦ by_contra fun hxA ↦ not_le_of_gt hx
      (ENNReal.inv_le_iff_inv_le.mp (h x hxA)),
    fun h x hxA ↦ ENNReal.inv_le_iff_inv_le.mpr
      (by_contra fun hnot ↦ hxA (h (lt_of_not_ge hnot)))⟩

private lemma isPreApproach_lambdaLKSpace [PreconvergenceApproachSpace.IsPreApproach X] :
    @PreconvergenceApproachSpace.IsPreApproach
      (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) lambdaLKSpace := by
  let _ := lambdaLKSpace (X := X)
  refine @PreconvergenceApproachSpace.IsPreApproach.mk _ lambdaLKSpace
    isCentered_lambdaLKSpace fun 𝔇 A ↦ ?_
  refine le_antisymm ?_ (iSup₂_le fun FF hFF ↦ lambdaLKSpace.monotone_approach (le_sSup hFF) A)
  simp only [lambdaLKSpace_approach, lambdaLK_def]
  refine iSup₂_le fun x hxA ↦ ?_
  set r : ℝ≥0∞ :=
    ⨆ FF ∈ 𝔇, ⨆ y ∈ (A : Set X), adherence (closedReduction_grill FF) y
  by_cases hr : r = ⊤
  · rw [hr]
    exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδpos : (0 : ℝ≥0∞) < δ := ENNReal.coe_pos.mpr hδ
    have hex : ∀ FF : Filter (ClosedSubsets (coreflection X)),
        ∃ G : Filter X,
          (FF ∈ 𝔇 → Set.Meshes G.sets (closedReduction_grill FF) ∧ approach G x ≤ r + δ) := by
      intro FF
      by_cases hFF : FF ∈ 𝔇
      · have hlt : adherence (closedReduction_grill FF) x < r + (δ : ℝ≥0∞) := by
          have hle : adherence (closedReduction_grill FF) x ≤ r := by
            dsimp only [r]
            exact le_iSup₂_of_le FF hFF (le_iSup₂_of_le x hxA le_rfl)
          exact lt_of_le_of_lt hle (ENNReal.lt_add_right hr hδpos.ne')
        have hexG : ∃ G : Filter X,
            Set.Meshes G.sets (closedReduction_grill FF) ∧ approach G x < r + (δ : ℝ≥0∞) := by
          by_contra hall
          push Not at hall
          rw [adherence_def] at hlt
          exact not_le_of_gt hlt (le_iInf₂ hall)
        rcases hexG with ⟨G, hmesh, hGlt⟩
        exact ⟨G, fun _ ↦ ⟨hmesh, hGlt.le⟩⟩
      · exact ⟨⊥, fun h ↦ False.elim (hFF h)⟩
    choose G hG using hex
    let G₀ : Filter X := ⨆ FF ∈ 𝔇, G FF
    have hmesh₀ : Set.Meshes G₀.sets (closedReduction_grill (sSup 𝔇)) := by
      intro B hB
      rw [mem_grill_closedReduction_grill_iff, Filter.mem_sSup]
      intro FF hFF
      have hB_FF : B ∈ G FF := (Filter.mem_iSup.mp ((Filter.mem_iSup.mp hB) FF)) hFF
      exact (mem_grill_closedReduction_grill_iff FF B).mp fun U hU ↦ (hG FF hFF).1 hB_FF U hU
    calc
      adherence (closedReduction_grill (sSup 𝔇)) x ≤ approach G₀ x := by
        rw [adherence_def]
        exact iInf₂_le G₀ hmesh₀
      _ = ⨆ FF ∈ 𝔇, approach (G FF) x := by
        dsimp only [G₀]
        rw [approach_iSup]
        exact iSup_congr fun FF ↦ approach_iSup _ x
      _ ≤ r + (δ : ℝ≥0∞) := iSup₂_le fun FF hFF ↦ (hG FF hFF).2

/-- Theorem (Section 3): if $(X, \lambda)$ is an approach space, then
$(\mathcal{C}_{c(\lambda)}, \lambda_{lK})$ is an approach space. -/
theorem isApproach_lambdaLKSpace [PreconvergenceApproachSpace.IsApproach X] :
    @PreconvergenceApproachSpace.IsApproach
      (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) lambdaLKSpace := by
  let _ := lambdaLKSpace (X := X)
  refine @PreconvergenceApproachSpace.IsApproach.mk _ lambdaLKSpace
    isPreApproach_lambdaLKSpace fun FF GG A ↦ ?_
  simp only [lambdaLKSpace_approach, lambdaLK_def]
  set γ : ℝ≥0∞ := ⨆ x ∈ (A : Set X), adherence (closedReduction_grill FF) x
  set ε : ℝ≥0∞ := ⨆ C : ClosedSubsets (coreflection X),
    ⨆ t ∈ (C : Set X), adherence (closedReduction_grill (GG C)) t
  by_cases hγ : γ = ⊤
  · rw [hγ, top_add]
    exact le_top
  by_cases hε : ε = ⊤
  · rw [hε, add_top]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  set δ₂ : ℝ≥0∞ := (δ : ℝ≥0∞) / 2
  have hδ₂ : 0 < δ₂ := ENNReal.div_pos (ENNReal.coe_pos.mpr hδ).ne' (by norm_num)
  have hH_pair : ∀ (C : ClosedSubsets (coreflection X)) (t : X),
      ∃ H : Filter X,
        (t ∈ (C : Set X) →
          Set.Meshes H.sets (closedReduction_grill (GG C)) ∧ approach H t ≤ ε + δ₂) := by
    intro C t
    by_cases htC : t ∈ (C : Set X)
    · have hlt : adherence (closedReduction_grill (GG C)) t < ε + δ₂ := by
        have hle : adherence (closedReduction_grill (GG C)) t ≤ ε :=
          (le_iSup₂_of_le t htC le_rfl).trans
            (le_iSup (fun D : ClosedSubsets (coreflection X) ↦
              ⨆ s ∈ (D : Set X), adherence (closedReduction_grill (GG D)) s) C)
        exact lt_of_le_of_lt hle (ENNReal.lt_add_right hε hδ₂.ne')
      have hexH : ∃ H : Filter X,
          Set.Meshes H.sets (closedReduction_grill (GG C)) ∧
            approach H t < ε + δ₂ := by
        by_contra hall
        push Not at hall
        rw [adherence_def] at hlt
        exact not_le_of_gt hlt (le_iInf₂ hall)
      rcases hexH with ⟨H, hmesh, hHlt⟩
      exact ⟨H, fun _ ↦ ⟨hmesh, hHlt.le⟩⟩
    · exact ⟨⊥, fun h ↦ False.elim (htC h)⟩
  choose H₀ hH₀ using hH_pair
  let H : X → Filter X :=
    fun t ↦ ⨆ (C : ClosedSubsets (coreflection X)) (_ : t ∈ (C : Set X)), H₀ C t
  have hH_le : ∀ t : X, approach (H t) t ≤ ε + δ₂ := by
    intro t
    dsimp only [H]
    rw [approach_iSup]
    refine iSup_le fun C ↦ ?_
    rw [approach_iSup]
    exact iSup_le fun htC ↦ (hH₀ C t htC).2
  refine iSup₂_le fun x₀ hx₀A ↦ ?_
  have hFlt : adherence (closedReduction_grill FF) x₀ < γ + δ₂ := by
    have hle : adherence (closedReduction_grill FF) x₀ ≤ γ := le_iSup₂_of_le x₀ hx₀A le_rfl
    exact lt_of_le_of_lt hle (ENNReal.lt_add_right hγ hδ₂.ne')
  have hexGF : ∃ GF : Filter X,
      Set.Meshes GF.sets (closedReduction_grill FF) ∧ approach GF x₀ < γ + δ₂ := by
    by_contra hall
    push Not at hall
    rw [adherence_def] at hFlt
    exact not_le_of_gt hFlt (le_iInf₂ hall)
  rcases hexGF with ⟨GF, hGF_mesh, hGF_lt⟩
  have hbind_mesh : Set.Meshes (GF.bind H).sets (closedReduction_grill (FF.bind GG)) := by
    intro U hU
    rcases Filter.mem_bind.mp hU with ⟨W, hWGF, hWH⟩
    rw [mem_grill_closedReduction_grill_iff, Filter.mem_bind]
    have hhitW : hitSet (L := coreflection X) W ∈ FF :=
      (mem_grill_closedReduction_grill_iff FF W).mp fun V hV ↦ hGF_mesh hWGF V hV
    refine ⟨hitSet (L := coreflection X) W, hhitW, fun C ⟨t, htC, htW⟩ ↦ ?_⟩
    have hU_Ht : U ∈ H t := hWH t htW
    have hU_H0 : U ∈ H₀ C t := (Filter.mem_iSup.mp ((Filter.mem_iSup.mp hU_Ht) C)) htC
    exact (mem_grill_closedReduction_grill_iff (GG C) U).mp fun V hV ↦ (hH₀ C t htC).1 hU_H0 V hV
  calc
    adherence (closedReduction_grill (FF.bind GG)) x₀ ≤ approach (GF.bind H) x₀ := by
      rw [adherence_def]
      exact iInf₂_le (GF.bind H) hbind_mesh
    _ ≤ approach GF x₀ + ⨆ t : X, approach (H t) t :=
      IsApproach.approach_bind_le GF H x₀
    _ ≤ (γ + δ₂) + (ε + δ₂) := add_le_add hGF_lt.le (iSup_le hH_le)
    _ = γ + ε + (δ₂ + δ₂) := by ac_rfl
    _ = γ + ε + (δ : ℝ≥0∞) := by rw [ENNReal.add_halves]

end TowersAndLowerKuratowskiApproach

section CoreflectionReflectionAndSup

variable {X : Type*} [PreconvergenceApproachSpace X]

/-- Proposition `prop:adhpreapcorefl` (family/filter form for $c(\lambda)$): in a pre-approach
space $(X, \lambda)$, $\alpha_\lambda(\mathcal{F})(x) = 0 \iff x \in \mathrm{adh}_{c(\lambda)}
(\mathcal{F})$ for every family $\mathcal{F} \subseteq \mathcal{P}(X)$ and $x \in X$. -/
theorem adherence_eq_zero_iff_mem_adherenceFamily_coreflection
    [PreconvergenceApproachSpace.IsPreApproach X] (ℱ : Set (Set X)) (x : X) :
    PreconvergenceApproachSpace.adherence ℱ x = 0 ↔
      x ∈ adherenceFamily (PreconvergenceApproachSpace.coreflection X) ℱ := by
  refine ⟨fun h0 ↦ ?_, fun ⟨G, hmesh, hxG⟩ ↦ ?_⟩
  · let D : Set (Filter X) := {G : Filter X | approach G x = 0}
    have hmeshD : Set.Meshes (sSup D).sets ℱ := by
      intro S hS U hU
      have hpa : principalAdherence U x = 0 := by
        refine le_antisymm ?_ bot_le
        rw [principalAdherence_def, ← h0, adherence_def, adherence_def]
        exact le_iInf₂ fun G hG ↦
          iInf₂_le G (fun T hT V hV ↦ hG hT V ((Set.mem_singleton_iff.mp hV : V = U) ▸ hU))
      have hxU : x ∈ FilterConvergence.adherence (coreflection X) U := by
        rw [adherence_coreflection_eq]
        exact hpa
      rcases hxU with ⟨G, hUG, hxG⟩
      exact Filter.grill_mono_filter (le_sSup (hxG : G ∈ D)) hUG S hS
    refine ⟨sSup D, hmeshD, ?_⟩
    rw [mem_coreflection_iff, approach_sSup]
    simp only [ENNReal.iSup_eq_zero]
    exact fun _ hG ↦ hG
  · rw [adherence_def]
    exact le_antisymm ((iInf₂_le G hmesh).trans hxG.le) bot_le

/-- Proposition `prop:adhpreapcorefl` (family/filter form for $r(\lambda)$): in any
preconvergence approach space $(X, \lambda)$, $\alpha_\lambda(\mathcal{F})(x) < \infty \iff x \in
\mathrm{adh}_{r(\lambda)}(\mathcal{F})$ for every family $\mathcal{F} \subseteq \mathcal{P}(X)$ and
$x \in X$. -/
theorem adherence_lt_top_iff_mem_adherenceFamily_reflection
    (ℱ : Set (Set X)) (x : X) :
    PreconvergenceApproachSpace.adherence ℱ x < ⊤ ↔
      x ∈ adherenceFamily (PreconvergenceApproachSpace.reflection X) ℱ := by
  refine ⟨fun hlt ↦ ?_, fun ⟨G, hmesh, hxG⟩ ↦ ?_⟩
  · by_contra hnot
    simp only [mem_adherenceFamily_iff, mem_reflection_iff, not_exists, not_and, not_lt,
      top_le_iff] at hnot
    have htop : adherence ℱ x = ⊤ := by
      rw [adherence_def]
      exact le_antisymm le_top (le_iInf₂ fun G hG ↦ (hnot G hG).ge)
    exact ne_of_lt hlt htop
  · rw [adherence_def]
    exact lt_of_le_of_lt (iInf₂_le G hmesh) hxG

private lemma closedReduction_map_toClosedCoreflection_of_mem
    {FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.reflection X))} {U : Set X}
    (hU : U ∈ closedReduction FF) :
    U ∈ closedReduction (Filter.map toClosedCoreflection FF) := by
  rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
  refine mem_closedReduction_iff.mpr ⟨toClosedCoreflection '' s, ?_, ?_⟩
  · rw [Filter.mem_map]
    exact Filter.mem_of_superset hs (Set.subset_preimage_image toClosedCoreflection s)
  · simp [Set.image_image]

private lemma exists_subset_closedReduction_of_mem_map_toClosedCoreflection
    {FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.reflection X))} {U : Set X}
    (hU : U ∈ closedReduction (Filter.map toClosedCoreflection FF)) :
    ∃ V ∈ closedReduction FF, V ⊆ U := by
  rcases mem_closedReduction_iff.mp hU with ⟨t, ht, rfl⟩
  refine ⟨⋃₀ (((↑) : ClosedSubsets (reflection X) → Set X) '' (toClosedCoreflection ⁻¹' t)),
    mem_closedReduction_iff.mpr ⟨toClosedCoreflection ⁻¹' t, Filter.mem_map.mp ht, rfl⟩, ?_⟩
  refine Set.sUnion_subset fun S hS ↦ ?_
  rcases hS with ⟨B, hBt, rfl⟩
  exact Set.subset_sUnion_of_mem ⟨toClosedCoreflection B, hBt, rfl⟩

private lemma meshes_closedReduction_map_toClosedCoreflection_iff
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.reflection X))) (G : Filter X) :
    Set.Meshes G.sets (closedReduction (Filter.map toClosedCoreflection FF)) ↔
      Set.Meshes G.sets (closedReduction FF) := by
  refine ⟨fun h S hS V hV ↦ h hS V (closedReduction_map_toClosedCoreflection_of_mem hV),
    fun h S hS U hU ↦ ?_⟩
  rcases exists_subset_closedReduction_of_mem_map_toClosedCoreflection hU with ⟨V, hV, hVU⟩
  exact (h hS V hV).mono (Set.inter_subset_inter_right S hVU)

private lemma adherence_closedReduction_map_toClosedCoreflection
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.reflection X))) (x : X) :
    PreconvergenceApproachSpace.adherence
      (closedReduction (Filter.map toClosedCoreflection FF)) x =
      PreconvergenceApproachSpace.adherence (closedReduction FF) x := by
  simp only [adherence_def, meshes_closedReduction_map_toClosedCoreflection_iff]

private lemma adherenceFamily_closedReduction_map_toClosedCoreflection
    (L : Filter X → Set X)
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.reflection X))) :
    adherenceFamily L (closedReduction (Filter.map toClosedCoreflection FF)) =
      adherenceFamily L (closedReduction FF) := by
  ext x
  simp only [mem_adherenceFamily_iff, meshes_closedReduction_map_toClosedCoreflection_iff]

/-- Theorem `thm:convreflcorefl` (Part 1): if $(X, \lambda)$ is a pre-approach space, the
$\mathbf{Conv}$-coreflection of $\lambda_{lK}$ on $\mathcal{C}_{c(\lambda)}$ coincides with the
lower-Kuratowski convergence associated with $c(\lambda)$. -/
theorem coreflection_lambdaLK_eq [PreconvergenceApproachSpace.IsPreApproach X] :
    @PreconvergenceApproachSpace.coreflection _ lambdaLKSpace =
      lowerKuratowskiLimit (PreconvergenceApproachSpace.coreflection X) := by
  ext FF A
  rw [mem_coreflection_iff, lambdaLKSpace_approach, lambdaLK_def, mem_lowerKuratowskiLimit_iff]
  simp only [ENNReal.iSup_eq_zero]
  exact forall₂_congr fun x _ ↦
    adherence_eq_zero_iff_mem_adherenceFamily_coreflection (X := X) _ x

/-- Theorem `thm:convreflcorefl` (Part 2 on $\mathcal{C}_{c(\lambda)}$): for any filter
$\mathfrak{F}$ on $\mathcal{C}_{c(\lambda)}$ and $A \in \mathcal{C}_{c(\lambda)}$,
$A \in \lim_{c(\lambda_{uK})}\mathfrak{F} \iff \mathrm{adh}_{r(\lambda)}(\mathrm{rdc}\,
\mathfrak{F}) \subseteq A$. -/
theorem mem_coreflection_lambdaUKSpace_iff
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) :
    A ∈ @PreconvergenceApproachSpace.coreflection _ lambdaUKSpace FF ↔
      adherenceFamily (PreconvergenceApproachSpace.reflection X) (closedReduction FF) ⊆
        (A : Set X) := by
  rw [mem_coreflection_iff, lambdaUKSpace_approach, lambdaUK_def]
  simp only [ENNReal.iSup_eq_zero, ENNReal.inv_eq_zero]
  refine ⟨fun h x hx ↦ by_contra fun hxA ↦ ?_, fun h x hxA ↦ ?_⟩
  · exact ne_of_lt ((adherence_lt_top_iff_mem_adherenceFamily_reflection _ x).mpr hx) (h x hxA)
  · by_contra hne
    exact hxA (h ((adherence_lt_top_iff_mem_adherenceFamily_reflection _ x).mp
      (lt_top_iff_ne_top.mpr hne)))

/-- Theorem `thm:convreflcorefl` (Part 2): the $\mathbf{Conv}$-coreflection of $\lambda_{uK}$ on
$\mathcal{C}_{r(\lambda)}$ coincides with the upper-Kuratowski convergence associated with
$r(\lambda)$. -/
theorem coreflection_lambdaUK_eq :
    @PreconvergenceApproachSpace.coreflection _ lambdaUKReflectionSpace =
      upperKuratowskiLimit (PreconvergenceApproachSpace.reflection X) := by
  ext FF A
  rw [mem_coreflection_iff, lambdaUKReflectionSpace_approach, lambdaUK_def, ENNReal.iSup_eq_zero,
    mem_upperKuratowskiLimit_iff, coe_toClosedCoreflection]
  simp only [ENNReal.iSup_eq_zero, ENNReal.inv_eq_zero,
    adherence_closedReduction_map_toClosedCoreflection]
  refine ⟨fun h x hx ↦ by_contra fun hxA ↦ ?_, fun h x hxA ↦ ?_⟩
  · have htop : adherence (closedReduction FF) x = ⊤ := h x hxA
    have hlt : adherence (closedReduction FF) x < ⊤ :=
      (adherence_lt_top_iff_mem_adherenceFamily_reflection _ x).mpr hx
    exact ne_of_lt hlt htop
  · by_contra hne
    exact hxA (h ((adherence_lt_top_iff_mem_adherenceFamily_reflection _ x).mp
      (lt_top_iff_ne_top.mpr hne)))

/-- Forward inclusion for the $\mathbf{Conv}$-reflection of $\lambda_{lK}$ on
$\mathcal{C}_{c(\lambda)}$: $\lambda_{lK}(\mathfrak{F})(A) < \infty \implies A \subseteq
\mathrm{adh}_{r(\lambda)}(\mathrm{rdc}(\mathfrak{F}^\#))$. -/
theorem reflection_lambdaLK_subset
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X))
    (hA : A ∈ @PreconvergenceApproachSpace.reflection _ lambdaLKSpace FF) :
    (A : Set X) ⊆
      adherenceFamily (PreconvergenceApproachSpace.reflection X) (closedReduction_grill FF) := by
  rw [mem_reflection_iff, lambdaLKSpace_approach, lambdaLK_def] at hA
  intro x hxA
  exact (adherence_lt_top_iff_mem_adherenceFamily_reflection _ x).mp
    (lt_of_le_of_lt (le_iSup₂_of_le x hxA le_rfl) hA)

/-- Theorem `thm:convreflcorefl` (Part 3, on finite limit sets): for finite $A \in
\mathcal{C}_{c(\lambda)}$, $A \in \lim_{r(\lambda_{lK})}\mathfrak{F} \iff A \subseteq
\mathrm{adh}_{r(\lambda)}(\mathrm{rdc}(\mathfrak{F}^\#))$. -/
theorem reflection_lambdaLK_eq
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X))
    (hfin : (A : Set X).Finite) :
    A ∈ @PreconvergenceApproachSpace.reflection _ lambdaLKSpace FF ↔
      (A : Set X) ⊆
        adherenceFamily (PreconvergenceApproachSpace.reflection X) (closedReduction_grill FF) := by
  refine ⟨reflection_lambdaLK_subset FF A, fun hsub ↦ ?_⟩
  rw [mem_reflection_iff, lambdaLKSpace_approach, lambdaLK_def]
  have hlt : ∀ x ∈ (A : Set X), adherence (closedReduction_grill FF) x < ⊤ :=
    fun x hxA ↦ (adherence_lt_top_iff_mem_adherenceFamily_reflection _ x).mpr (hsub hxA)
  rcases (A : Set X).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · obtain ⟨x₀, hx₀A, hmax⟩ :=
      hfin.exists_maximalFor (fun x ↦ adherence (closedReduction_grill FF) x) (A : Set X) hne
    have hsup_le :
        (⨆ x ∈ (A : Set X), adherence (closedReduction_grill FF) x) ≤
          adherence (closedReduction_grill FF) x₀ := by
      refine iSup₂_le fun x hxA ↦ ?_
      by_contra hnot
      have hgt : adherence (closedReduction_grill FF) x₀ < adherence (closedReduction_grill FF) x :=
        lt_of_not_ge hnot
      exact not_lt_of_ge (hmax hxA hgt.le) hgt
    exact lt_of_le_of_lt hsup_le (hlt x₀ hx₀A)

/-- Forward inclusion for the $\mathbf{Conv}$-reflection of $\lambda_{uK}$ on
$\mathcal{C}_{c(\lambda)}$ in a pre-approach space: $\lambda_{uK}(\mathfrak{F})(A) < \infty
\implies \mathrm{adh}_{c(\lambda)}(\mathrm{rdc}\,\mathfrak{F}) \subseteq A$. -/
theorem reflection_lambdaUK_subset [PreconvergenceApproachSpace.IsPreApproach X]
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X))
    (hA : A ∈ @PreconvergenceApproachSpace.reflection _ lambdaUKSpace FF) :
    adherenceFamily (PreconvergenceApproachSpace.coreflection X) (closedReduction FF) ⊆
      (A : Set X) := by
  rw [mem_reflection_iff, lambdaUKSpace_approach, lambdaUK_def] at hA
  intro x hx
  by_contra hxA
  have h0 : adherence (closedReduction FF) x = 0 :=
    (adherence_eq_zero_iff_mem_adherenceFamily_coreflection _ x).mpr hx
  have htop : (adherence (closedReduction FF) x)⁻¹ = ⊤ := by
    rw [h0, ENNReal.inv_zero]
  have hle : (adherence (closedReduction FF) x)⁻¹ < ⊤ :=
    lt_of_le_of_lt (le_iSup₂_of_le x hxA le_rfl) hA
  exact ne_of_lt hle htop

/-- Theorem `thm:convreflcorefl` (Part 4, on cofinite limit sets): in a pre-approach space
$(X, \lambda)$, for $A \in \mathcal{C}_{c(\lambda)}$ with finite complement,
$A \in \lim_{r(\lambda_{uK})}\mathfrak{F} \iff \mathrm{adh}_{c(\lambda)}(\mathrm{rdc}\,
\mathfrak{F}) \subseteq A$. -/
theorem reflection_lambdaUK_eq [PreconvergenceApproachSpace.IsPreApproach X]
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (A : ClosedSubsets (PreconvergenceApproachSpace.coreflection X))
    (hfin : (A : Set X)ᶜ.Finite) :
    A ∈ @PreconvergenceApproachSpace.reflection _ lambdaUKSpace FF ↔
      adherenceFamily (PreconvergenceApproachSpace.coreflection X) (closedReduction FF) ⊆
        (A : Set X) := by
  refine ⟨reflection_lambdaUK_subset FF A, fun hsub ↦ ?_⟩
  rw [mem_reflection_iff, lambdaUKSpace_approach, lambdaUK_def]
  have hlt : ∀ x ∈ (A : Set X)ᶜ, (adherence (closedReduction FF) x)⁻¹ < ⊤ := by
    intro x hxA
    have hne0 : adherence (closedReduction FF) x ≠ 0 := fun h0 ↦
      hxA (hsub ((adherence_eq_zero_iff_mem_adherenceFamily_coreflection _ x).mp h0))
    rw [lt_top_iff_ne_top, ne_eq, ENNReal.inv_eq_top]
    exact hne0
  rcases (A : Set X)ᶜ.eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · obtain ⟨x₀, hx₀A, hmax⟩ :=
      hfin.exists_maximalFor (fun x ↦ (adherence (closedReduction FF) x)⁻¹) (A : Set X)ᶜ hne
    have hsup_le :
        (⨆ x ∈ (A : Set X)ᶜ, (adherence (closedReduction FF) x)⁻¹) ≤
          (adherence (closedReduction FF) x₀)⁻¹ := by
      refine iSup₂_le fun x hxA ↦ ?_
      by_contra hnot
      have hgt :
          (adherence (closedReduction FF) x₀)⁻¹ < (adherence (closedReduction FF) x)⁻¹ :=
        lt_of_not_ge hnot
      exact not_lt_of_ge (hmax hxA hgt.le) hgt
    exact lt_of_le_of_lt hsup_le (hlt x₀ hx₀A)

omit [PreconvergenceApproachSpace X] in
/-- Topological specialization of Theorem `thm:convreflcorefl`: for a topological space $X$ with
induced approach space `ofTopologicalSpace X`, both the $\mathbf{Conv}$-coreflection and
$\mathbf{Conv}$-reflection of $\lambda_K$ on $\mathcal{C}_{r(\lambda_{\xi})}$ coincide with
Kuratowski convergence on $\mathcal{C}_X$. -/
theorem coreflection_lambdaK_ofTopologicalSpace [TopologicalSpace X]
    (FF : Filter (ClosedSubsets
      (@PreconvergenceApproachSpace.reflection X
        (PreconvergenceApproachSpace.ofTopologicalSpace X))))
    (A : ClosedSubsets
      (@PreconvergenceApproachSpace.reflection X
        (PreconvergenceApproachSpace.ofTopologicalSpace X))) :
    (A ∈ @PreconvergenceApproachSpace.coreflection _
        (@lambdaKReflectionSpace X (PreconvergenceApproachSpace.ofTopologicalSpace X)) FF ↔
      A ∈ kuratowskiLimit
        (@PreconvergenceApproachSpace.reflection X
          (PreconvergenceApproachSpace.ofTopologicalSpace X))
        FF) ∧
    (A ∈ @PreconvergenceApproachSpace.reflection _
        (@lambdaKReflectionSpace X (PreconvergenceApproachSpace.ofTopologicalSpace X)) FF ↔
      A ∈ kuratowskiLimit
        (@PreconvergenceApproachSpace.reflection X
          (PreconvergenceApproachSpace.ofTopologicalSpace X))
        FF) := by
  let _ := PreconvergenceApproachSpace.ofTopologicalSpace X
  have hpre : PreconvergenceApproachSpace.IsPreApproach X :=
    PreconvergenceApproachSpace.isPreApproach_ofTopologicalSpace X
  have hrefl_eq :
      @PreconvergenceApproachSpace.reflection X
          (PreconvergenceApproachSpace.ofTopologicalSpace X) =
        FilterConvergence.topologicalLimit X :=
    PreconvergenceApproachSpace.reflection_ofLimitOp X
      FilterConvergence.isKentSpace_topologicalLimit.1
  have hcorefl_eq :
      @PreconvergenceApproachSpace.coreflection X
          (PreconvergenceApproachSpace.ofTopologicalSpace X) =
        FilterConvergence.topologicalLimit X :=
    PreconvergenceApproachSpace.coreflection_ofLimitOp X
      FilterConvergence.isKentSpace_topologicalLimit.1
  have hvals : ∀ (G : Filter X) (x : X),
      @approach X (PreconvergenceApproachSpace.ofTopologicalSpace X) G x = 0 ∨
        @approach X (PreconvergenceApproachSpace.ofTopologicalSpace X) G x = ⊤ := by
    intro G x
    classical
    change (if x ∈ FilterConvergence.topologicalLimit X G then (0 : ℝ≥0∞) else ⊤) = 0 ∨
      (if x ∈ FilterConvergence.topologicalLimit X G then (0 : ℝ≥0∞) else ⊤) = ⊤
    split_ifs <;> simp
  have hadh_vals : ∀ (ℱ : Set (Set X)) (x : X),
      PreconvergenceApproachSpace.adherence ℱ x = 0 ∨
        PreconvergenceApproachSpace.adherence ℱ x = ⊤ := by
    intro ℱ x
    rw [adherence_def]
    by_cases hex : ∃ G : Filter X, Set.Meshes G.sets ℱ ∧
        @approach X (PreconvergenceApproachSpace.ofTopologicalSpace X) G x = 0
    · left
      rcases hex with ⟨G, hG, h0⟩
      exact le_antisymm ((iInf₂_le G hG).trans h0.le) bot_le
    · right
      push Not at hex
      refine le_antisymm le_top (le_iInf₂ fun G hG ↦ ?_)
      rcases hvals G x with h0 | htop
      · exact False.elim (hex G hG h0)
      · exact htop.ge
  have hclosed_eq :
      @PreconvergenceApproachSpace.coreflection X
          (PreconvergenceApproachSpace.ofTopologicalSpace X) =
        @PreconvergenceApproachSpace.reflection X
          (PreconvergenceApproachSpace.ofTopologicalSpace X) :=
    hcorefl_eq.trans hrefl_eq.symm
  have hu_iff :
      lambdaUK (Filter.map toClosedCoreflection FF) (toClosedCoreflection A) = 0 ↔
        A ∈ upperKuratowskiLimit
          (@PreconvergenceApproachSpace.reflection X
            (PreconvergenceApproachSpace.ofTopologicalSpace X))
          FF := by
    have hc := Set.ext_iff.mp (congrFun (coreflection_lambdaUK_eq (X := X)) FF) A
    simpa [mem_coreflection_iff, lambdaUKReflectionSpace_approach] using hc
  have hl_iff :
      lambdaLK (Filter.map toClosedCoreflection FF) (toClosedCoreflection A) = 0 ↔
        A ∈ lowerKuratowskiLimit
          (@PreconvergenceApproachSpace.reflection X
            (PreconvergenceApproachSpace.ofTopologicalSpace X))
          FF := by
    rw [lambdaLK_def, mem_lowerKuratowskiLimit_iff, coe_toClosedCoreflection]
    simp only [ENNReal.iSup_eq_zero]
    refine forall₂_congr fun x _ ↦ ?_
    rw [adherence_eq_zero_iff_mem_adherenceFamily_coreflection (X := X),
      congrFun (congrArg adherenceFamily hclosed_eq) _]
    refine ⟨fun ⟨G, hmesh, hxG⟩ ↦ ⟨G, fun S hS U hU ↦ ?_, hxG⟩,
      fun ⟨G, hmesh, hxG⟩ ↦ ⟨G, fun S hS U hU ↦ ?_, hxG⟩⟩
    · rcases mem_closedReduction_grill_iff.mp hU with ⟨H, hH, rfl⟩
      have hH' : toClosedCoreflection '' H ∈ (Filter.map toClosedCoreflection FF).grill := by
        intro s hs
        rcases hH (toClosedCoreflection ⁻¹' s) (Filter.mem_map.mp hs) with ⟨C, hCs, hCH⟩
        exact ⟨toClosedCoreflection C, hCs, ⟨C, hCH, rfl⟩⟩
      have hmemU :
          ⋃₀ (((↑) : ClosedSubsets (reflection _) → Set X) '' H) ∈
            closedReduction_grill (Filter.map toClosedCoreflection FF) := by
        refine mem_closedReduction_grill_iff.mpr ⟨toClosedCoreflection '' H, hH', ?_⟩
        simp [Set.image_image]
      exact hmesh hS _ hmemU
    · rcases mem_closedReduction_grill_iff.mp hU with ⟨H, hH, rfl⟩
      have hH' : toClosedCoreflection ⁻¹' H ∈ FF.grill := by
        intro s hs
        have hs' : toClosedCoreflection '' s ∈ Filter.map toClosedCoreflection FF :=
          Filter.mem_map.mpr
            (Filter.mem_of_superset hs (Set.subset_preimage_image toClosedCoreflection s))
        rcases hH (toClosedCoreflection '' s) hs' with ⟨_, ⟨C, hCs, rfl⟩, hCH⟩
        exact ⟨C, hCs, hCH⟩
      rcases hmesh hS
        (⋃₀ (((↑) : ClosedSubsets (reflection _) → Set X) '' (toClosedCoreflection ⁻¹' H)))
        (mem_closedReduction_grill_iff.mpr ⟨toClosedCoreflection ⁻¹' H, hH', rfl⟩) with
        ⟨y, hyS, hyU⟩
      refine ⟨y, hyS, ?_⟩
      rcases Set.mem_sUnion.mp hyU with ⟨S', ⟨C, hCH, rfl⟩, hyC⟩
      exact Set.mem_sUnion.mpr ⟨_, ⟨toClosedCoreflection C, hCH, rfl⟩, hyC⟩
  have hK_zero :
      lambdaK (Filter.map toClosedCoreflection FF) (toClosedCoreflection A) = 0 ↔
        A ∈ kuratowskiLimit
          (@PreconvergenceApproachSpace.reflection X
            (PreconvergenceApproachSpace.ofTopologicalSpace X))
          FF := by
    rw [lambdaK_def, sup_eq_zero, hu_iff, hl_iff, mem_kuratowskiLimit_iff]
  have hK_lt_top :
      lambdaK (Filter.map toClosedCoreflection FF) (toClosedCoreflection A) < ⊤ ↔
        lambdaK (Filter.map toClosedCoreflection FF) (toClosedCoreflection A) = 0 := by
    refine ⟨fun hlt ↦ ?_, fun h0 ↦ h0 ▸ ENNReal.zero_lt_top⟩
    rw [lambdaK_def, sup_lt_iff, lambdaUK_def, lambdaLK_def] at hlt
    rw [lambdaK_def, sup_eq_zero, lambdaUK_def, lambdaLK_def]
    simp only [ENNReal.iSup_eq_zero, ENNReal.inv_eq_zero]
    refine ⟨fun x hxA ↦ ?_, fun x hxA ↦ ?_⟩
    · rcases hadh_vals (closedReduction (Filter.map toClosedCoreflection FF)) x with h0 | htop
      · have hle : (adherence (closedReduction (Filter.map toClosedCoreflection FF)) x)⁻¹ < ⊤ :=
          lt_of_le_of_lt (le_iSup₂_of_le x hxA le_rfl) hlt.1
        rw [h0, ENNReal.inv_zero] at hle
        exact False.elim (lt_irrefl _ hle)
      · exact htop
    · rcases hadh_vals (closedReduction_grill (Filter.map toClosedCoreflection FF)) x with
        h0 | htop
      · exact h0
      · have hle : adherence (closedReduction_grill (Filter.map toClosedCoreflection FF)) x < ⊤ :=
          lt_of_le_of_lt (le_iSup₂_of_le x hxA le_rfl) hlt.2
        rw [htop] at hle
        exact False.elim (lt_irrefl _ hle)
  exact ⟨by simpa [mem_coreflection_iff, lambdaKReflectionSpace_approach] using hK_zero,
    by simpa [mem_reflection_iff, lambdaKReflectionSpace_approach] using hK_lt_top.trans hK_zero⟩

/-- Lemma (Section 3, filter-join intersection bound for $\lambda_{uK}$): for a family
$\mathcal{A} \subseteq \mathcal{C}_{c(\lambda)}$ and filters $(\mathfrak{F}_A)_{A \in \mathcal{A}}$
on $\mathcal{C}_{c(\lambda)}$ (whose join in the filter-refinement lattice is `⨅ A ∈ 𝒜, FF A` in
Lean's `Filter` order),
$\lambda_{uK}(\bigsqcup^{\mathrm{ref}}_{A \in \mathcal{A}} \mathfrak{F}_A)(\bigcap \mathcal{A})
\le \bigvee_{A \in \mathcal{A}} \lambda_{uK}(\mathfrak{F}_A)(A)$. -/
theorem lambdaUK_iSup_le
    (𝒜 : Set (ClosedSubsets (PreconvergenceApproachSpace.coreflection X)))
    (FF : ClosedSubsets (PreconvergenceApproachSpace.coreflection X) →
      Filter (ClosedSubsets (PreconvergenceApproachSpace.coreflection X))) :
    lambdaUK (⨅ A ∈ 𝒜, FF A)
      (⟨⋂ A ∈ 𝒜, (A : Set X),
          Set.sInter_image _ _ ▸
            FilterConvergence.isClosed_sInter fun _ ⟨A, _, hEq⟩ ↦
              hEq ▸ ClosedSubsets.isClosed A⟩ :
        ClosedSubsets _) ≤
      ⨆ A ∈ 𝒜, lambdaUK (FF A) A := by
  rw [lambdaUK_sInf]
  refine iSup₂_le fun A hA𝒜 ↦ ?_
  have hle : (⨅ B ∈ 𝒜, FF B) ≤ FF A := iInf₂_le A hA𝒜
  exact (lambdaUKSpace.monotone_approach hle A).trans (le_iSup₂_of_le A hA𝒜 le_rfl)

end CoreflectionReflectionAndSup

end

end Papers.arxiv_2602_12149
