module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.IIT

/-!
# Integrated Information Theory 3.0 Concepts, Constellations, and Core Complexes

Formalization of Section 2.4 (`2-IIT/2_IIT.tex`, Definitions 2.14–2.21) of
`arXiv:2605.12536v1`:

1. **Subsystem-parameterized core causes, core effects, and concepts (Sections 2.4.1–2.4.2)**:
   core cause `IsCoreCauseIn`, core effect `IsCoreEffectIn`, existence theorems
   `exists_isCoreCauseIn`, `exists_isCoreCauseIn_of_pos`, and `exists_isCoreEffectIn` on
   subsystems with reachable purviews, `Concept`,
   `IsValidConceptIn`, concept integrated information `conceptIntegratedInfo`, and concept
   repertoire `conceptRepertoireIn` with normalization `isProbDist_conceptRepertoireIn`.
2. **Finite constellations and Hausdorff constellation metric (Section 2.4.2)**:
   finite constellation `constellationIn`, element metric `entryDist` combining concept identity
   with truncated repertoire metric, `ConstellationMetric`, and the induced finite Hausdorff
   constellation metric `constellationHausdorffMetric` with all metric axioms verified.
3. **Explicit edge-cutting, $\Phi$, and core-complex exclusion (Sections 2.4.2–2.4.3)**:
   explicit bipartition edge-cutting matrix `cutTransitionMatrix` preserving row-stochasticity,
   bipartition characterization `bipartitions_nonempty_iff`, subsystem integrated conceptual
   information `integratedConceptualInfo` ($\Phi$), nonnegativity, singleton vanishing,
   `IsCoreComplex`, and the IIT exclusion principle `eq_of_isCoreComplex_of_inter_nonempty`.

## Main declarations

- `Papers.arxiv_2605_12536.IsCoreCauseIn`, `Papers.arxiv_2605_12536.IsCoreEffectIn`,
  `Papers.arxiv_2605_12536.exists_isCoreCauseIn`,
  `Papers.arxiv_2605_12536.hasReachableCause_subset_of_nonneg`,
  `Papers.arxiv_2605_12536.exists_isCoreCauseIn_of_pos`,
  `Papers.arxiv_2605_12536.exists_isCoreEffectIn`:
  core cause and core effect within a subsystem `S`.
- `Papers.arxiv_2605_12536.Concept`, `Papers.arxiv_2605_12536.IsValidConceptIn`,
  `Papers.arxiv_2605_12536.conceptIntegratedInfo`,
  `Papers.arxiv_2605_12536.conceptRepertoireIn`,
  `Papers.arxiv_2605_12536.ConstellationEntry`, `Papers.arxiv_2605_12536.constellationIn`:
  IIT 3.0 concepts and finite constellations within a subsystem `S`.
- `Papers.arxiv_2605_12536.ConstellationMetric`,
  `Papers.arxiv_2605_12536.constellationHausdorffMetric`,
  `Papers.arxiv_2605_12536.cutTransitionMatrix`, `Papers.arxiv_2605_12536.bipartitions`,
  `Papers.arxiv_2605_12536.integratedConceptualInfo`, `Papers.arxiv_2605_12536.IsCoreComplex`,
  `Papers.arxiv_2605_12536.eq_of_isCoreComplex_of_inter_nonempty`:
  constellation metrics, edge-cutting cuts, system-level $\Phi$, and core-complex exclusion.

## Source correspondence

Corresponds to Chapter 2 (`2-IIT/2_IIT.tex`, Section 2.4, Definitions 2.14–2.21)
of `arXiv:2605.12536v1`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2605_12536

section Chapter2SystemIntegration

variable {ι : Type*} {Ω : ι → Type*}

/-- **Core Cause** within a subsystem $\bm{S} \subseteq \iota$ (Definition 2.14, Eq. 2.7):
$\bm{V}_{\bm{M}}^{\mathrm{cause}} \in \mathrm{argmax}_{\bm{V} \in \mathcal{P}^*(\bm{S})}
\phi^{\mathrm{cause}}(\bm{V}^{-1}, \bm{M}^0 \mid \bm{x}^{-1}, \bm{x}^0)$, restricted to
nonempty purviews $\bm{V} \subseteq \bm{S}$ with reachable backward cause likelihood
`HasReachableCause P V V M xPrev x0`. -/
@[expose]
def IsCoreCauseIn [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (S M : Finset ι)
    (xPrev x0 : FullSpace Ω) (V : Finset ι) : Prop :=
  V.Nonempty ∧ V ⊆ S ∧ HasReachableCause P V V M xPrev x0 ∧
    ∀ V' : Finset ι, V'.Nonempty → V' ⊆ S → HasReachableCause P V' V' M xPrev x0 →
      interCauseInfo V' (d V') P M xPrev x0 ≤ interCauseInfo V (d V) P M xPrev x0

/-- **Core Effect** within a subsystem $\bm{S} \subseteq \iota$ (Definition 2.15, Eq. 2.10):
$\bm{W}_{\bm{M}}^{\mathrm{eff}} \in \mathrm{argmax}_{\bm{W} \in \mathcal{P}^*(\bm{S})}
\phi^{\mathrm{eff}}(\bm{M}^0, \bm{W}^1 \mid \bm{x}^0)$. -/
@[expose]
def IsCoreEffectIn [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (S M : Finset ι)
    (x0 : FullSpace Ω) (W : Finset ι) : Prop :=
  W.Nonempty ∧ W ⊆ S ∧ ∀ W' : Finset ι, W'.Nonempty → W' ⊆ S →
    interEffectInfo M W' (d W') P x0 ≤ interEffectInfo M W (d W) P x0

/-- Every mechanism $\bm{M}$ within a finite subsystem $\bm{S}$ admitting at least one nonempty
reachable purview $\bm{V}_0 \subseteq \bm{S}$ admits a core cause in $\mathcal{P}^*(\bm{S})$. -/
theorem exists_isCoreCauseIn [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)]
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) {S : Finset ι}
    (M : Finset ι) (xPrev x0 : FullSpace Ω)
    (hreach : ∃ V₀ : Finset ι, V₀.Nonempty ∧ V₀ ⊆ S ∧ HasReachableCause P V₀ V₀ M xPrev x0) :
    ∃ V : Finset ι, IsCoreCauseIn d P S M xPrev x0 V := by
  classical
  let cand : Finset (Finset ι) :=
    (S.powerset.erase ∅).filter fun V' ↦ HasReachableCause P V' V' M xPrev x0
  have hcand : cand.Nonempty := by
    rcases hreach with ⟨V₀, hV₀_ne, hV₀_S, hV₀_reach⟩
    exact ⟨V₀, Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hV₀_ne.ne_empty, Finset.mem_powerset.mpr hV₀_S⟩, hV₀_reach⟩⟩
  obtain ⟨V, hVmem, hVmax⟩ :=
    cand.exists_max_image (fun V' ↦ interCauseInfo V' (d V') P M xPrev x0) hcand
  rcases Finset.mem_filter.mp hVmem with ⟨hV_erase, hV_reach⟩
  have hV := Finset.mem_erase.mp hV_erase
  refine ⟨V, Finset.nonempty_iff_ne_empty.mpr hV.1, Finset.mem_powerset.mp hV.2, hV_reach,
    fun V' hV' hV'S hV'reach ↦ ?_⟩
  exact hVmax V' (Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hV'.ne_empty, Finset.mem_powerset.mpr hV'S⟩, hV'reach⟩)

/-- For an entrywise nonnegative transition matrix $\bm{P}$, purview-level reachability
`HasReachableCause P V V M xPrev x0` propagates to every sub-purview $\bm{U} \subseteq \bm{V}$
and sub-mechanism $\bm{N} \subseteq \bm{M}$, ruling out $0/0$ divisions in every
`condCauseDist` term of `interCauseInfo V`. -/
theorem hasReachableCause_subset_of_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hP_nn : ∀ x y, 0 ≤ P x y) {V U M N : Finset ι} (hUV : U ⊆ V) (hNM : N ⊆ M)
    {xPrev x0 : FullSpace Ω} (hreach : HasReachableCause P V V M xPrev x0) :
    HasReachableCause P V U N xPrev x0 := by
  have hV_term : ∀ v : SubsystemSpace Ω V,
      causeUnnormLikelihood P V V M xPrev x0 v =
        subMatrixMarginal P M (spliceSubsystem V v xPrev) (restrictSubsystem M x0) := fun v ↦ by
    rw [causeUnnormLikelihood_def]
    have h1 : ∀ w : SubsystemSpace Ω (V \ V), spliceSubsystem (V \ V) w xPrev = xPrev :=
      fun w ↦ by ext i; simp
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (SubsystemSpace Ω (V \ V)) : ℝ) = 1 := by
      rw [Finset.sdiff_self, card_subsystemSpace_empty]
      norm_num
    rw [hcard, one_mul]
  have hsp : ∀ v : SubsystemSpace Ω V,
      spliceSubsystem U (subsystemSplitEquiv hUV v).1
        (spliceSubsystem (V \ U) (subsystemSplitEquiv hUV v).2 xPrev) =
      spliceSubsystem V v xPrev := fun v ↦ by
    ext i
    by_cases hiU : i ∈ U
    · rw [spliceSubsystem_apply_of_mem _ _ _ hiU,
        spliceSubsystem_apply_of_mem _ _ _ (hUV hiU)]
      rfl
    · by_cases hiV : i ∈ V
      · have hiVU : i ∈ V \ U := Finset.mem_sdiff.mpr ⟨hiV, hiU⟩
        rw [spliceSubsystem_apply_of_not_mem _ _ _ hiU,
          spliceSubsystem_apply_of_mem _ _ _ hiVU,
          spliceSubsystem_apply_of_mem _ _ _ hiV]
        rfl
      · have hiVU : i ∉ V \ U := fun h ↦ hiV (Finset.mem_sdiff.mp h).1
        rw [spliceSubsystem_apply_of_not_mem _ _ _ hiU,
          spliceSubsystem_apply_of_not_mem _ _ _ hiVU,
          spliceSubsystem_apply_of_not_mem _ _ _ hiV]
  have hsum_eq :
      (∑ v : SubsystemSpace Ω V,
        subMatrixMarginal P N (spliceSubsystem V v xPrev) (restrictSubsystem N x0)) =
      ∑ u : SubsystemSpace Ω U, causeUnnormLikelihood P V U N xPrev x0 u := by
    symm
    simp_rw [causeUnnormLikelihood_def]
    calc
      (∑ u : SubsystemSpace Ω U, ∑ w : SubsystemSpace Ω (V \ U),
          subMatrixMarginal P N (spliceSubsystem U u (spliceSubsystem (V \ U) w xPrev))
            (restrictSubsystem N x0))
        = ∑ q : SubsystemSpace Ω U × SubsystemSpace Ω (V \ U),
            subMatrixMarginal P N (spliceSubsystem U q.1 (spliceSubsystem (V \ U) q.2 xPrev))
              (restrictSubsystem N x0) := by
            rw [Fintype.sum_prod_type]
      _ = ∑ v : SubsystemSpace Ω V,
            subMatrixMarginal P N
              (spliceSubsystem U (subsystemSplitEquiv hUV v).1
                (spliceSubsystem (V \ U) (subsystemSplitEquiv hUV v).2 xPrev))
              (restrictSubsystem N x0) := by
            rw [Equiv.sum_comp (subsystemSplitEquiv hUV)
              (fun q : SubsystemSpace Ω U × SubsystemSpace Ω (V \ U) ↦
                subMatrixMarginal P N
                  (spliceSubsystem U q.1 (spliceSubsystem (V \ U) q.2 xPrev))
                  (restrictSubsystem N x0))]
      _ = ∑ v : SubsystemSpace Ω V,
            subMatrixMarginal P N (spliceSubsystem V v xPrev) (restrictSubsystem N x0) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [hsp v]
  have hmarg_le : ∀ x : FullSpace Ω,
      subMatrixMarginal P M x (restrictSubsystem M x0) ≤
        subMatrixMarginal P N x (restrictSubsystem N x0) := fun x ↦ by
    simp_rw [subMatrixMarginal_def]
    refine Finset.sum_le_sum fun x' _ ↦ ?_
    split_ifs with hM hN
    · exact le_rfl
    · exfalso
      apply hN
      refine SubsystemSpace.ext fun ⟨i, hiN⟩ ↦ ?_
      rw [restrictSubsystem_apply, restrictSubsystem_apply]
      have hM_i := congrFun hM ⟨i, hNM hiN⟩
      rwa [restrictSubsystem_apply, restrictSubsystem_apply] at hM_i
    · exact hP_nn x x'
    · exact le_rfl
  rw [hasReachableCause_iff] at hreach ⊢
  simp_rw [hV_term] at hreach
  rw [← hsum_eq]
  exact lt_of_lt_of_le hreach
    (Finset.sum_le_sum fun v _ ↦ hmarg_le (spliceSubsystem V v xPrev))

/-- Every mechanism $\bm{M}$ within a nonempty finite subsystem $\bm{S}$ admits a core cause in
$\mathcal{P}^*(\bm{S})$ whenever $\bm{P}$ is entrywise nonnegative and
$\bm{P}(\bm{x}^{-1}, \bm{x}^0) > 0$. -/
theorem exists_isCoreCauseIn_of_pos [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)]
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP_nn : ∀ x y, 0 ≤ P x y)
    {S : Finset ι} (hS : S.Nonempty) (M : Finset ι)
    {xPrev x0 : FullSpace Ω} (hpos : 0 < P xPrev x0) :
    ∃ V : Finset ι, IsCoreCauseIn d P S M xPrev x0 V :=
  exists_isCoreCauseIn d P M xPrev x0
    ⟨S, hS, Finset.Subset.refl S, hasReachableCause_of_pos hP_nn S S M hpos⟩

/-- Every mechanism $\bm{M}$ within a nonempty finite subsystem $\bm{S}$ admits a core effect in
$\mathcal{P}^*(\bm{S})$. -/
theorem exists_isCoreEffectIn [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)]
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) {S : Finset ι} (hS : S.Nonempty)
    (M : Finset ι) (x0 : FullSpace Ω) :
    ∃ W : Finset ι, IsCoreEffectIn d P S M x0 W := by
  let cand : Finset (Finset ι) := S.powerset.erase ∅
  have hcand : cand.Nonempty := ⟨S, Finset.mem_erase.mpr
    ⟨hS.ne_empty, Finset.mem_powerset.mpr (Finset.Subset.refl S)⟩⟩
  obtain ⟨W, hWmem, hWmax⟩ :=
    cand.exists_max_image (fun W' ↦ interEffectInfo M W' (d W') P x0) hcand
  have hW := Finset.mem_erase.mp hWmem
  refine ⟨W, Finset.nonempty_iff_ne_empty.mpr hW.1, Finset.mem_powerset.mp hW.2,
    fun W' hW' hW'S ↦ ?_⟩
  exact hWmax W' (Finset.mem_erase.mpr ⟨hW'.ne_empty, Finset.mem_powerset.mpr hW'S⟩)

/-- **Concept** $c = (\bm{V}_{\bm{M}}^{-1}, \bm{M}^0, \bm{W}_{\bm{M}}^1)$ of a mechanism $\bm{M}$
(Definition 2.16). -/
structure Concept (ι : Type*) where
  /-- The core cause subsystem $\bm{V}_{\bm{M}}^{-1}$. -/
  coreCause : Finset ι
  /-- The mechanism subsystem $\bm{M}^0$. -/
  mechanism : Finset ι
  /-- The core effect subsystem $\bm{W}_{\bm{M}}^1$. -/
  coreEffect : Finset ι

@[ext]
lemma Concept.ext {c₁ c₂ : Concept ι} (hc : c₁.coreCause = c₂.coreCause)
    (hm : c₁.mechanism = c₂.mechanism) (he : c₁.coreEffect = c₂.coreEffect) :
    c₁ = c₂ := by
  cases c₁; cases c₂; simp_all

instance instDecidableEqConcept [DecidableEq ι] : DecidableEq (Concept ι) :=
  fun a b ↦
    decidable_of_iff
      (a.coreCause = b.coreCause ∧ a.mechanism = b.mechanism ∧ a.coreEffect = b.coreEffect)
      ⟨fun ⟨hc, hm, he⟩ ↦ Concept.ext hc hm he, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Predicate certifying that $c = (\bm{V}_{\bm{M}}, \bm{M}, \bm{W}_{\bm{M}})$ is a valid concept
of a nonempty mechanism $\bm{M} \subseteq \bm{S}$ whose cause and effect components are a core
cause and core effect within $\bm{S}$, with both purview-level reachable backward cause likelihood
`HasReachableCause P c.coreCause c.coreCause c.mechanism xPrev x0` (via `IsCoreCauseIn`) and
subsystem-level reachability `HasReachableCause P S c.coreCause c.mechanism xPrev x0`
(Definition 2.16). -/
@[expose]
def IsValidConceptIn [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (S : Finset ι)
    (xPrev x0 : FullSpace Ω) (c : Concept ι) : Prop :=
  c.mechanism.Nonempty ∧ c.mechanism ⊆ S ∧
    IsCoreCauseIn d P S c.mechanism xPrev x0 c.coreCause ∧
    IsCoreEffectIn d P S c.mechanism x0 c.coreEffect ∧
    HasReachableCause P S c.coreCause c.mechanism xPrev x0

/-- **Integrated Information of a Concept**
$\phi(c \mid \bm{x}^0) = \min\{\phi^{\mathrm{cause}}(\bm{V}_{\bm{M}}^{-1}, \bm{M}^0 \mid
\bm{x}^{-1}, \bm{x}^0), \phi^{\mathrm{eff}}(\bm{M}^0, \bm{W}_{\bm{M}}^1 \mid \bm{x}^0)\}$
(Definition 2.17, Eq. 2.11). -/
def conceptIntegratedInfo [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)]
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (c : Concept ι)
    (xPrev x0 : FullSpace Ω) : ℝ :=
  min (interCauseInfo c.coreCause (d c.coreCause) P c.mechanism xPrev x0)
    (interEffectInfo c.mechanism c.coreEffect (d c.coreEffect) P x0)

/-- Unfolding lemma for `conceptIntegratedInfo`. -/
lemma conceptIntegratedInfo_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)]
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (c : Concept ι)
    (xPrev x0 : FullSpace Ω) :
    conceptIntegratedInfo d P c xPrev x0 =
      min (interCauseInfo c.coreCause (d c.coreCause) P c.mechanism xPrev x0)
        (interEffectInfo c.mechanism c.coreEffect (d c.coreEffect) P x0) := by rfl

/-- Concept integrated information is nonnegative for every `ProbDistMetric` family. -/
theorem conceptIntegratedInfo_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)]
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (c : Concept ι)
    (xPrev x0 : FullSpace Ω) :
    0 ≤ conceptIntegratedInfo d P c xPrev x0 :=
  le_min (interCauseInfo_nonneg c.coreCause (d c.coreCause) P c.mechanism xPrev x0)
    (interEffectInfo_nonneg c.mechanism c.coreEffect (d c.coreEffect) P x0)

/-- **Concept Repertoire** within a subsystem $\bm{S} \subseteq \iota$:
$\mathrm{rep}_{\bm{S}}(c) = \zeta_{\bm{S}, \bm{M}}(\bm{V}_{\bm{M}}, \bm{M} \mid \bm{x}^0) \otimes
\mathrm{eff}_{\bm{M}, \bm{S}}(\bm{M}, \bm{W}_{\bm{M}} \mid \bm{x}^0)$ on
$\Omega_{\bm{S}} \times \Omega_{\bm{S}}$ (Definition 2.18, Eq. 2.12). -/
def conceptRepertoireIn [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (S : Finset ι) (c : Concept ι)
    (xPrev x0 : FullSpace Ω) (pair : SubsystemSpace Ω S × SubsystemSpace Ω S) : ℝ :=
  causeFunction P S c.mechanism c.coreCause c.mechanism xPrev x0 pair.1 *
    effectFunction P c.mechanism S c.mechanism c.coreEffect x0 pair.2

/-- Unfolding lemma for `conceptRepertoireIn`. -/
lemma conceptRepertoireIn_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (S : Finset ι)
    (c : Concept ι) (xPrev x0 : FullSpace Ω) (pair : SubsystemSpace Ω S × SubsystemSpace Ω S) :
    conceptRepertoireIn P S c xPrev x0 pair =
      causeFunction P S c.mechanism c.coreCause c.mechanism xPrev x0 pair.1 *
        effectFunction P c.mechanism S c.mechanism c.coreEffect x0 pair.2 := by rfl

/-- The concept repertoire $\mathrm{rep}_{\bm{S}}(c)$ is a valid probability distribution on
$\Omega_{\bm{S}} \times \Omega_{\bm{S}}$ whenever $\bm{P}$ is row-stochastic,
$\bm{V}_{\bm{M}}, \bm{W}_{\bm{M}} \subseteq \bm{S}$, and `HasReachableCause` holds. -/
theorem isProbDist_conceptRepertoireIn [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)]
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP : IsStochasticMatrix P)
    {S : Finset ι} {c : Concept ι} (hVc : c.coreCause ⊆ S) (hWc : c.coreEffect ⊆ S)
    (xPrev x0 : FullSpace Ω)
    (hreach : HasReachableCause P S c.coreCause c.mechanism xPrev x0) :
    IsProbDist (conceptRepertoireIn P S c xPrev x0) := by
  have h1 : IsProbDist
      (causeFunction P S c.mechanism c.coreCause c.mechanism xPrev x0) :=
    isProbDist_causeFunction hP hVc xPrev x0 hreach (fun _ hne ↦ absurd rfl hne)
  have h2 : IsProbDist
      (effectFunction P c.mechanism S c.mechanism c.coreEffect x0) :=
    isProbDist_effectFunction hP hWc x0
  rw [isProbDist_iff]
  refine ⟨fun ⟨u, v⟩ ↦ mul_nonneg (h1.nonneg u) (h2.nonneg v), ?_⟩
  dsimp [conceptRepertoireIn]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, h2.sum_eq_one, mul_one, h1.sum_eq_one]

/-- Every valid concept in `S` has a normalized `conceptRepertoireIn` distribution. -/
theorem IsValidConceptIn.isProbDist_repertoire [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)]
    {d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V)}
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP : IsStochasticMatrix P)
    {S : Finset ι} {xPrev x0 : FullSpace Ω} {c : Concept ι}
    (hc : IsValidConceptIn d P S xPrev x0 c) :
    IsProbDist (conceptRepertoireIn P S c xPrev x0) :=
  isProbDist_conceptRepertoireIn hP hc.2.2.1.2.1 hc.2.2.2.1.2.1 xPrev x0 hc.2.2.2.2

/-- A concept–repertoire entry in the constellation space of subsystem $\bm{S}$. -/
abbrev ConstellationEntry (Ω : ι → Type*) (S : Finset ι) :=
  Concept ι × (SubsystemSpace Ω S × SubsystemSpace Ω S → ℝ)

/-- **Constellation** $C(\bm{S} \mid \bm{x}^0)$ of a subsystem $\bm{S} \subseteq \iota$
(Definition 2.19, Eq. 2.13): the finite set of pairs $(c, \mathrm{rep}_{\bm{S}}(c))$ where
$c$ is a valid concept in $\bm{S}$ with $\phi(c \mid \bm{x}^0) > 0$. -/
def constellationIn [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (S : Finset ι)
    (xPrev x0 : FullSpace Ω) : Finset (ConstellationEntry Ω S) := by
  classical
  exact
    let nonEmptySubs := S.powerset.erase ∅
    let triples := nonEmptySubs ×ˢ nonEmptySubs ×ˢ nonEmptySubs
    let valid := triples.filter fun t ↦
      let c : Concept ι := ⟨t.1, t.2.1, t.2.2⟩
      IsValidConceptIn d P S xPrev x0 c ∧ 0 < conceptIntegratedInfo d P c xPrev x0
    valid.image fun t ↦
      let c : Concept ι := ⟨t.1, t.2.1, t.2.2⟩
      (c, conceptRepertoireIn P S c xPrev x0)

/-- Membership characterization for `constellationIn`. -/
theorem mem_constellationIn_iff [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)]
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (S : Finset ι)
    (xPrev x0 : FullSpace Ω) (e : ConstellationEntry Ω S) :
    e ∈ constellationIn d P S xPrev x0 ↔
      IsValidConceptIn d P S xPrev x0 e.1 ∧
        0 < conceptIntegratedInfo d P e.1 xPrev x0 ∧
        e.2 = conceptRepertoireIn P S e.1 xPrev x0 := by
  classical
  constructor
  · intro he
    simp only [constellationIn, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_erase, Finset.mem_powerset] at he
    rcases he with ⟨⟨V, M, W⟩, ⟨_, hval, hpos⟩, rfl⟩
    exact ⟨hval, hpos, rfl⟩
  · rintro ⟨hval, hpos, hrep⟩
    simp only [constellationIn, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_erase, Finset.mem_powerset]
    refine ⟨(e.1.coreCause, e.1.mechanism, e.1.coreEffect),
      ⟨⟨⟨hval.2.2.1.1.ne_empty, hval.2.2.1.2.1⟩,
        ⟨hval.1.ne_empty, hval.2.1⟩,
        ⟨hval.2.2.2.1.1.ne_empty, hval.2.2.2.1.2.1⟩⟩, ?_, ?_⟩, ?_⟩
    · simpa using hval
    · simpa using hpos
    · ext
      · rfl
      · rfl
      · rfl
      · simp [hrep]

/-- Every entry of `constellationIn` has a normalized probability repertoire when $\bm{P}$ is
row-stochastic. -/
theorem isProbDist_of_mem_constellationIn [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)]
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP : IsStochasticMatrix P) (S : Finset ι)
    (xPrev x0 : FullSpace Ω) {e : ConstellationEntry Ω S}
    (he : e ∈ constellationIn d P S xPrev x0) :
    IsProbDist e.2 := by
  obtain ⟨hval, _, hrep⟩ := (mem_constellationIn_iff d P S xPrev x0 e).mp he
  rw [hrep]
  exact hval.isProbDist_repertoire hP

/-- Metric on constellation entries $(c, r)$ combining discrete concept identity with the
truncated repertoire distance:
$$\delta(e_1, e_2) = \tfrac{1}{2} \mathbf{1}[c_1 \ne c_2] +
\tfrac{1}{2}\min\{1, d(r_1, r_2)\} \in [0, 1].$$ -/
def entryDist [DecidableEq ι] [∀ i, Fintype (Ω i)] {S : Finset ι}
    (d : ProbDistMetric (SubsystemSpace Ω S × SubsystemSpace Ω S))
    (e₁ e₂ : ConstellationEntry Ω S) : ℝ :=
  (1 / 2 : ℝ) * (if e₁.1 = e₂.1 then 0 else 1) + (1 / 2 : ℝ) * min 1 (d e₁.2 e₂.2)

lemma entryDist_nonneg [DecidableEq ι] [∀ i, Fintype (Ω i)] {S : Finset ι}
    (d : ProbDistMetric (SubsystemSpace Ω S × SubsystemSpace Ω S))
    (e₁ e₂ : ConstellationEntry Ω S) :
    0 ≤ entryDist d e₁ e₂ := by
  dsimp [entryDist]
  have h1 : (0 : ℝ) ≤ if e₁.1 = e₂.1 then 0 else 1 := by split_ifs <;> norm_num
  have h2 : 0 ≤ min 1 (d e₁.2 e₂.2) := le_min zero_le_one (d.nonneg _ _)
  linarith

lemma entryDist_le_one [DecidableEq ι] [∀ i, Fintype (Ω i)] {S : Finset ι}
    (d : ProbDistMetric (SubsystemSpace Ω S × SubsystemSpace Ω S))
    (e₁ e₂ : ConstellationEntry Ω S) :
    entryDist d e₁ e₂ ≤ 1 := by
  dsimp [entryDist]
  have h1 : (if e₁.1 = e₂.1 then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
  have h2 : min 1 (d e₁.2 e₂.2) ≤ 1 := min_le_left _ _
  linarith

lemma entryDist_self [DecidableEq ι] [∀ i, Fintype (Ω i)] {S : Finset ι}
    (d : ProbDistMetric (SubsystemSpace Ω S × SubsystemSpace Ω S))
    (e : ConstellationEntry Ω S) :
    entryDist d e e = 0 := by
  simp [entryDist, d.self_eq_zero]

lemma entryDist_symm [DecidableEq ι] [∀ i, Fintype (Ω i)] {S : Finset ι}
    (d : ProbDistMetric (SubsystemSpace Ω S × SubsystemSpace Ω S))
    (e₁ e₂ : ConstellationEntry Ω S) :
    entryDist d e₁ e₂ = entryDist d e₂ e₁ := by
  by_cases h : e₁.1 = e₂.1 <;> simp [entryDist, h, eq_comm, d.symm]

lemma entryDist_triangle [DecidableEq ι] [∀ i, Fintype (Ω i)] {S : Finset ι}
    (d : ProbDistMetric (SubsystemSpace Ω S × SubsystemSpace Ω S))
    (e₁ e₂ e₃ : ConstellationEntry Ω S) :
    entryDist d e₁ e₃ ≤ entryDist d e₁ e₂ + entryDist d e₂ e₃ := by
  dsimp [entryDist]
  have hc : (if e₁.1 = e₃.1 then (0 : ℝ) else 1) ≤
      (if e₁.1 = e₂.1 then 0 else 1) + (if e₂.1 = e₃.1 then 0 else 1) := by
    by_cases h12 : e₁.1 = e₂.1
    · by_cases h23 : e₂.1 = e₃.1
      · simp [h12, h23]
      · simp [h12, h23]
    · have hle : (if e₁.1 = e₃.1 then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
      have h2nn : (0 : ℝ) ≤ if e₂.1 = e₃.1 then 0 else 1 := by split_ifs <;> norm_num
      simp only [h12, ↓reduceIte]
      linarith
  have hm : min 1 (d e₁.2 e₃.2) ≤ min 1 (d e₁.2 e₂.2) + min 1 (d e₂.2 e₃.2) := by
    by_cases h12 : 1 ≤ d e₁.2 e₂.2
    · have h2nn : 0 ≤ min 1 (d e₂.2 e₃.2) := le_min zero_le_one (d.nonneg _ _)
      calc min 1 (d e₁.2 e₃.2) ≤ 1 := min_le_left _ _
        _ = min 1 (d e₁.2 e₂.2) := (min_eq_left h12).symm
        _ ≤ min 1 (d e₁.2 e₂.2) + min 1 (d e₂.2 e₃.2) := le_add_of_nonneg_right h2nn
    · by_cases h23 : 1 ≤ d e₂.2 e₃.2
      · have h1nn : 0 ≤ min 1 (d e₁.2 e₂.2) := le_min zero_le_one (d.nonneg _ _)
        calc min 1 (d e₁.2 e₃.2) ≤ 1 := min_le_left _ _
          _ = min 1 (d e₂.2 e₃.2) := (min_eq_left h23).symm
          _ ≤ min 1 (d e₁.2 e₂.2) + min 1 (d e₂.2 e₃.2) := le_add_of_nonneg_left h1nn
      · push Not at h12 h23
        calc min 1 (d e₁.2 e₃.2) ≤ d e₁.2 e₃.2 := min_le_right _ _
          _ ≤ d e₁.2 e₂.2 + d e₂.2 e₃.2 := d.triangle _ _ _
          _ = min 1 (d e₁.2 e₂.2) + min 1 (d e₂.2 e₃.2) := by
            rw [min_eq_right h12.le, min_eq_right h23.le]
  linarith

lemma entryDist_eq_zero_iff [DecidableEq ι] [∀ i, Fintype (Ω i)] {S : Finset ι}
    (d : ProbDistMetric (SubsystemSpace Ω S × SubsystemSpace Ω S))
    {e₁ e₂ : ConstellationEntry Ω S} (h₁ : IsProbDist e₁.2) (h₂ : IsProbDist e₂.2) :
    entryDist d e₁ e₂ = 0 ↔ e₁ = e₂ := by
  constructor
  · intro h0
    have ha_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (if e₁.1 = e₂.1 then 0 else 1) := by
      split_ifs <;> norm_num
    have hb_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) * min 1 (d e₁.2 e₂.2) :=
      mul_nonneg (by norm_num) (le_min zero_le_one (d.nonneg _ _))
    have h0' : (1 / 2 : ℝ) * (if e₁.1 = e₂.1 then 0 else 1) +
        (1 / 2 : ℝ) * min 1 (d e₁.2 e₂.2) = 0 := h0
    have ha0 : (1 / 2 : ℝ) * (if e₁.1 = e₂.1 then 0 else 1) = 0 := by linarith
    have hfst : e₁.1 = e₂.1 := by
      by_contra hne
      simp [hne] at ha0
    have hmin0 : min 1 (d e₁.2 e₂.2) = 0 := by linarith
    have hd0 : d e₁.2 e₂.2 = 0 := by
      rcases min_eq_iff.mp hmin0 with ⟨h1, _⟩ | ⟨_, _⟩
      · norm_num at h1
      · assumption
    have hsnd : e₁.2 = e₂.2 := d.eq_of_zero h₁ h₂ hd0
    exact Prod.ext hfst hsnd
  · intro h; subst h; exact entryDist_self d e₁

lemma half_le_entryDist_of_ne_fst [DecidableEq ι] [∀ i, Fintype (Ω i)] {S : Finset ι}
    (d : ProbDistMetric (SubsystemSpace Ω S × SubsystemSpace Ω S))
    {e₁ e₂ : ConstellationEntry Ω S} (hne : e₁.1 ≠ e₂.1) :
    (1 / 2 : ℝ) ≤ entryDist d e₁ e₂ := by
  dsimp [entryDist]
  have h2 : 0 ≤ (1 / 2 : ℝ) * min 1 (d e₁.2 e₂.2) :=
    mul_nonneg (by norm_num) (le_min zero_le_one (d.nonneg _ _))
  simp only [hne, ↓reduceIte, mul_one]
  linarith

/-- Directed Hausdorff distance from finite constellation `C₁` to `C₂` under bounded entry metric
`δ ∈ [0, 1]`, returning `0` when `C₁ = ∅` and `1` when `C₁ ≠ ∅` and `C₂ = ∅`. -/
def directedHausdorff {ι : Type*} {Ω : ι → Type*} {S : Finset ι}
    (δ : ConstellationEntry Ω S → ConstellationEntry Ω S → ℝ)
    (C₁ C₂ : Finset (ConstellationEntry Ω S)) : ℝ :=
  if h₁ : C₁.Nonempty then
    if h₂ : C₂.Nonempty then
      (C₁.image fun e₁ ↦ (C₂.image fun e₂ ↦ δ e₁ e₂).min' (h₂.image _)).max' (h₁.image _)
    else 1
  else 0

lemma directedHausdorff_nonneg {S : Finset ι}
    {δ : ConstellationEntry Ω S → ConstellationEntry Ω S → ℝ}
    (hnn : ∀ a b, 0 ≤ δ a b) (C₁ C₂ : Finset (ConstellationEntry Ω S)) :
    0 ≤ directedHausdorff δ C₁ C₂ := by
  dsimp [directedHausdorff]
  split_ifs with h₁ h₂
  · obtain ⟨e₁, he₁⟩ := h₁
    refine le_trans ?_ (Finset.le_max' _ _ (Finset.mem_image_of_mem _ he₁))
    rw [Finset.le_min'_iff]
    rintro _ hy
    rcases Finset.mem_image.mp hy with ⟨_, _, rfl⟩
    exact hnn _ _
  · norm_num
  · rfl

lemma directedHausdorff_le_one {S : Finset ι}
    {δ : ConstellationEntry Ω S → ConstellationEntry Ω S → ℝ}
    (hle : ∀ a b, δ a b ≤ 1) (C₁ C₂ : Finset (ConstellationEntry Ω S)) :
    directedHausdorff δ C₁ C₂ ≤ 1 := by
  dsimp [directedHausdorff]
  split_ifs with h₁ h₂
  · rw [Finset.max'_le_iff]
    rintro _ hy
    rcases Finset.mem_image.mp hy with ⟨e₁, _, rfl⟩
    obtain ⟨e₂, he₂⟩ := h₂
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ he₂)).trans (hle e₁ e₂)
  · rfl
  · norm_num

lemma directedHausdorff_self {S : Finset ι}
    {δ : ConstellationEntry Ω S → ConstellationEntry Ω S → ℝ}
    (hnn : ∀ a b, 0 ≤ δ a b) (hself : ∀ a, δ a a = 0)
    (C : Finset (ConstellationEntry Ω S)) :
    directedHausdorff δ C C = 0 := by
  apply le_antisymm _ (directedHausdorff_nonneg hnn C C)
  by_cases h : C.Nonempty
  · simp only [directedHausdorff, dite_eq_left h]
    rw [Finset.max'_le_iff]
    rintro _ hy
    rcases Finset.mem_image.mp hy with ⟨e, he, rfl⟩
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)).trans_eq (hself e)
  · simp [directedHausdorff, h]

lemma directedHausdorff_triangle {S : Finset ι}
    {δ : ConstellationEntry Ω S → ConstellationEntry Ω S → ℝ}
    (hnn : ∀ a b, 0 ≤ δ a b) (hle : ∀ a b, δ a b ≤ 1)
    (htri : ∀ a b c, δ a c ≤ δ a b + δ b c)
    (C₁ C₂ C₃ : Finset (ConstellationEntry Ω S)) :
    directedHausdorff δ C₁ C₃ ≤
      directedHausdorff δ C₁ C₂ + directedHausdorff δ C₂ C₃ := by
  by_cases h₁ : C₁.Nonempty
  · by_cases h₃ : C₃.Nonempty
    · by_cases h₂ : C₂.Nonempty
      · simp only [directedHausdorff, dite_eq_left h₁, dite_eq_left h₃, dite_eq_left h₂]
        rw [Finset.max'_le_iff]
        rintro _ hy
        rcases Finset.mem_image.mp hy with ⟨e₁, he₁, rfl⟩
        obtain ⟨e₂, he₂, hmin₁₂⟩ := C₂.exists_min_image (fun x ↦ δ e₁ x) h₂
        obtain ⟨e₃, he₃, hmin₂₃⟩ := C₃.exists_min_image (fun x ↦ δ e₂ x) h₃
        have hmin_le : (C₃.image fun x ↦ δ e₁ x).min' (h₃.image _) ≤ δ e₁ e₃ :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ he₃)
        have h₁₂ : δ e₁ e₂ = (C₂.image fun x ↦ δ e₁ x).min' (h₂.image _) := by
          apply le_antisymm
          · rw [Finset.le_min'_iff]
            rintro _ hx
            rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
            exact hmin₁₂ y hy
          · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ he₂)
        have h₂₃ : δ e₂ e₃ = (C₃.image fun x ↦ δ e₂ x).min' (h₃.image _) := by
          apply le_antisymm
          · rw [Finset.le_min'_iff]
            rintro _ hx
            rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
            exact hmin₂₃ y hy
          · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ he₃)
        have hm₁₂ : (C₂.image fun x ↦ δ e₁ x).min' (h₂.image _) ≤
            (C₁.image fun y ↦ (C₂.image fun x ↦ δ y x).min' (h₂.image _)).max'
              (h₁.image _) :=
          Finset.le_max' (C₁.image fun y ↦ (C₂.image fun x ↦ δ y x).min' (h₂.image _))
            _ (Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩)
        have hm₂₃ : (C₃.image fun x ↦ δ e₂ x).min' (h₃.image _) ≤
            (C₂.image fun y ↦ (C₃.image fun x ↦ δ y x).min' (h₃.image _)).max'
              (h₂.image _) :=
          Finset.le_max' (C₂.image fun y ↦ (C₃.image fun x ↦ δ y x).min' (h₃.image _))
            _ (Finset.mem_image.mpr ⟨e₂, he₂, rfl⟩)
        linarith [htri e₁ e₂ e₃]
      · have h12 : directedHausdorff δ C₁ C₂ = 1 := by simp [directedHausdorff, h₁, h₂]
        have h13 : directedHausdorff δ C₁ C₃ ≤ 1 := directedHausdorff_le_one hle C₁ C₃
        have h23 : 0 ≤ directedHausdorff δ C₂ C₃ := directedHausdorff_nonneg hnn C₂ C₃
        linarith
    · have h13 : directedHausdorff δ C₁ C₃ = 1 := by simp [directedHausdorff, h₁, h₃]
      by_cases h₂ : C₂.Nonempty
      · have h23 : directedHausdorff δ C₂ C₃ = 1 := by simp [directedHausdorff, h₂, h₃]
        have h12 : 0 ≤ directedHausdorff δ C₁ C₂ := directedHausdorff_nonneg hnn C₁ C₂
        linarith
      · have h12 : directedHausdorff δ C₁ C₂ = 1 := by simp [directedHausdorff, h₁, h₂]
        have h23 : 0 ≤ directedHausdorff δ C₂ C₃ := directedHausdorff_nonneg hnn C₂ C₃
        linarith
  · have h13 : directedHausdorff δ C₁ C₃ = 0 := by simp [directedHausdorff, h₁]
    rw [h13]
    exact add_nonneg (directedHausdorff_nonneg hnn C₁ C₂) (directedHausdorff_nonneg hnn C₂ C₃)

/-- Metric $D$ on finite constellations over subsystem `S` (Definitions 2.19–2.20), satisfying
nonnegativity, reflexivity, symmetry, the triangle inequality, and definiteness on valid
probability-repertoire constellations. -/
structure ConstellationMetric (Ω : ι → Type*) [DecidableEq ι] [∀ i, Fintype (Ω i)]
    (S : Finset ι) where
  /-- Distance between two finite constellations on `S`. -/
  toFun : Finset (ConstellationEntry Ω S) → Finset (ConstellationEntry Ω S) → ℝ
  /-- Nonnegativity of `toFun`. -/
  nonneg : ∀ C₁ C₂, 0 ≤ toFun C₁ C₂
  /-- Reflexivity of `toFun`. -/
  self_eq_zero : ∀ C, toFun C C = 0
  /-- Symmetry of `toFun`. -/
  symm : ∀ C₁ C₂, toFun C₁ C₂ = toFun C₂ C₁
  /-- Triangle inequality for `toFun`. -/
  triangle : ∀ C₁ C₂ C₃, toFun C₁ C₃ ≤ toFun C₁ C₂ + toFun C₂ C₃
  /-- Definiteness on constellations whose entries carry probability repertoires. -/
  eq_of_zero : ∀ {C₁ C₂}, (∀ e ∈ C₁, IsProbDist e.2) → (∀ e ∈ C₂, IsProbDist e.2) →
    toFun C₁ C₂ = 0 → C₁ = C₂

instance instCoeFunConstellationMetric [DecidableEq ι] [∀ i, Fintype (Ω i)] (S : Finset ι) :
    CoeFun (ConstellationMetric Ω S)
      (fun _ ↦ Finset (ConstellationEntry Ω S) → Finset (ConstellationEntry Ω S) → ℝ) where
  coe D := D.toFun

/-- Canonical finite Hausdorff constellation metric
$$D_H(C_1, C_2) = \max\bigl(\vec{d}_H(C_1, C_2),\, \vec{d}_H(C_2, C_1)\bigr)$$
induced by the entry metric `entryDist d`. -/
def constellationHausdorffMetric (Ω : ι → Type*) [DecidableEq ι] [∀ i, Fintype (Ω i)]
    (S : Finset ι) (d : ProbDistMetric (SubsystemSpace Ω S × SubsystemSpace Ω S)) :
    ConstellationMetric Ω S where
  toFun C₁ C₂ := max (directedHausdorff (entryDist d) C₁ C₂)
    (directedHausdorff (entryDist d) C₂ C₁)
  nonneg C₁ C₂ :=
    le_max_of_le_left (directedHausdorff_nonneg (entryDist_nonneg d) C₁ C₂)
  self_eq_zero C := by simp [directedHausdorff_self (entryDist_nonneg d) (entryDist_self d) C]
  symm C₁ C₂ := max_comm _ _
  triangle C₁ C₂ C₃ := by
    have h1 : directedHausdorff (entryDist d) C₁ C₃ ≤
        directedHausdorff (entryDist d) C₁ C₂ + directedHausdorff (entryDist d) C₂ C₃ :=
      directedHausdorff_triangle (entryDist_nonneg d) (entryDist_le_one d)
        (entryDist_triangle d) C₁ C₂ C₃
    have h2 : directedHausdorff (entryDist d) C₃ C₁ ≤
        directedHausdorff (entryDist d) C₃ C₂ + directedHausdorff (entryDist d) C₂ C₁ :=
      directedHausdorff_triangle (entryDist_nonneg d) (entryDist_le_one d)
        (entryDist_triangle d) C₃ C₂ C₁
    exact max_le
      (h1.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (h2.trans ((add_le_add (le_max_right _ _) (le_max_right _ _)).trans_eq (add_comm _ _)))
  eq_of_zero {C₁ C₂} h₁ h₂ h0 := by
    have hdir1 : directedHausdorff (entryDist d) C₁ C₂ = 0 :=
      le_antisymm ((le_max_left _ _).trans_eq h0)
        (directedHausdorff_nonneg (entryDist_nonneg d) C₁ C₂)
    have hdir2 : directedHausdorff (entryDist d) C₂ C₁ = 0 :=
      le_antisymm ((le_max_right _ _).trans_eq h0)
        (directedHausdorff_nonneg (entryDist_nonneg d) C₂ C₁)
    have hsub : ∀ {A B : Finset (ConstellationEntry Ω S)},
        (∀ e ∈ A, IsProbDist e.2) → (∀ e ∈ B, IsProbDist e.2) →
        directedHausdorff (entryDist d) A B = 0 → A ⊆ B := by
      intro A B hA hB hAB e heA
      have hAne : A.Nonempty := ⟨e, heA⟩
      by_cases hBne : B.Nonempty
      · simp only [directedHausdorff, dite_eq_left hAne, dite_eq_left hBne] at hAB
        have hmin_le : (B.image fun e₂ ↦ entryDist d e e₂).min' (hBne.image _) ≤ 0 :=
          (Finset.le_max' (A.image fun y ↦ (B.image fun e₂ ↦ entryDist d y e₂).min'
            (hBne.image _)) _ (Finset.mem_image.mpr ⟨e, heA, rfl⟩)).trans_eq hAB
        obtain ⟨e₂, he₂B, hmin⟩ := B.exists_min_image (fun x ↦ entryDist d e x) hBne
        have heq : entryDist d e e₂ ≤ 0 := by
          have hm : entryDist d e e₂ = (B.image fun x ↦ entryDist d e x).min' (hBne.image _) := by
            apply le_antisymm
            · rw [Finset.le_min'_iff]
              rintro _ hx
              rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
              exact hmin y hy
            · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ he₂B)
          linarith
        have hd0 := le_antisymm heq (entryDist_nonneg d e e₂)
        rwa [(entryDist_eq_zero_iff d (hA e heA) (hB e₂ he₂B)).mp hd0]
      · simp [directedHausdorff, hAne, hBne] at hAB
    exact Finset.Subset.antisymm (hsub h₁ h₂ hdir1) (hsub h₂ h₁ hdir2)

/-- Lower bound on `constellationHausdorffMetric` whenever `C₁` contains an entry whose concept
does not occur in `C₂`. -/
theorem half_le_constellationHausdorffMetric_of_not_fst [DecidableEq ι] [∀ i, Fintype (Ω i)]
    {S : Finset ι} (d : ProbDistMetric (SubsystemSpace Ω S × SubsystemSpace Ω S))
    {C₁ C₂ : Finset (ConstellationEntry Ω S)} {e₁ : ConstellationEntry Ω S}
    (he₁ : e₁ ∈ C₁) (hnot : ∀ e₂ ∈ C₂, e₁.1 ≠ e₂.1) :
    (1 / 2 : ℝ) ≤ constellationHausdorffMetric Ω S d C₁ C₂ := by
  refine le_trans ?_ (le_max_left _ _)
  have h1 : C₁.Nonempty := ⟨e₁, he₁⟩
  by_cases h2 : C₂.Nonempty
  · dsimp [constellationHausdorffMetric, directedHausdorff]
    rw [dite_eq_left h1, dite_eq_left h2]
    refine le_trans ?_ (Finset.le_max' (C₁.image fun y ↦ (C₂.image fun e₂ ↦
      entryDist d y e₂).min' (h2.image _)) _ (Finset.mem_image.mpr ⟨e₁, he₁, rfl⟩))
    rw [Finset.le_min'_iff]
    rintro _ hy
    rcases Finset.mem_image.mp hy with ⟨e₂, he₂, rfl⟩
    exact half_le_entryDist_of_ne_fst d (hnot e₂ he₂)
  · simp [directedHausdorff, h1, h2]
    norm_num

/-- **Edge-cutting partitioned transition matrix** $\bm{P}^{\bm{S}, z}$ across bipartition
$(Y', \bm{S} \setminus Y')$ with $Y' = \bm{S} \cap Y$ (Definition 2.20):
the cross-partition dependencies inside $\bm{S}$ are cut by replacing cross-inputs with uniform
perturbations while preserving the exterior past context $\bm{x}|_{\bm{S}_{\bot}}$ and assigning
uniform next states on $\bm{S}_{\bot}$. -/
def cutTransitionMatrix [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    (S Y : Finset ι) : Matrix (FullSpace Ω) (FullSpace Ω) ℝ :=
  fun x x' ↦
    let Y' := S ∩ Y
    condEffectDist P S Y' Y' x (restrictSubsystem Y' x') *
      condEffectDist P S (S \ Y') (S \ Y') x (restrictSubsystem (S \ Y') x') *
      (Fintype.card (SubsystemSpace Ω Sᶜ) : ℝ)⁻¹

lemma cutTransitionMatrix_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    (S Y : Finset ι) (x x' : FullSpace Ω) :
    cutTransitionMatrix P S Y x x' =
      let Y' := S ∩ Y
      condEffectDist P S Y' Y' x (restrictSubsystem Y' x') *
        condEffectDist P S (S \ Y') (S \ Y') x (restrictSubsystem (S \ Y') x') *
        (Fintype.card (SubsystemSpace Ω Sᶜ) : ℝ)⁻¹ := by rfl

private def fullSpaceCutEquiv [Fintype ι] [DecidableEq ι] (S Y : Finset ι) :
    FullSpace Ω ≃
      SubsystemSpace Ω Sᶜ × (SubsystemSpace Ω (S ∩ Y) × SubsystemSpace Ω (S \ (S ∩ Y))) where
  toFun x :=
    (restrictSubsystem Sᶜ x, (restrictSubsystem (S ∩ Y) x, restrictSubsystem (S \ (S ∩ Y)) x))
  invFun p i :=
    if hs : i ∈ S then
      if hy : i ∈ S ∩ Y then p.2.1 ⟨i, hy⟩
      else p.2.2 ⟨i, Finset.mem_sdiff.mpr ⟨hs, hy⟩⟩
    else p.1 ⟨i, Finset.mem_compl.mpr hs⟩
  left_inv x := by
    ext i
    dsimp only
    split_ifs <;> rfl
  right_inv p := by
    refine Prod.ext (SubsystemSpace.ext fun ⟨i, hi⟩ ↦ ?_)
      (Prod.ext (SubsystemSpace.ext fun ⟨i, hi⟩ ↦ ?_) (SubsystemSpace.ext fun ⟨i, hi⟩ ↦ ?_))
    · have hns : i ∉ S := Finset.mem_compl.mp hi
      dsimp only
      refine (restrictSubsystem_apply _ _ _).trans ?_
      exact dite_eq_right fun h ↦ absurd h hns
    · have his : i ∈ S := Finset.inter_subset_left hi
      dsimp only
      refine (restrictSubsystem_apply _ _ _).trans ?_
      exact (dite_eq_left his).trans (dite_eq_left hi)
    · have his : i ∈ S := (Finset.mem_sdiff.mp hi).1
      have hny : i ∉ S ∩ Y := (Finset.mem_sdiff.mp hi).2
      dsimp only
      refine (restrictSubsystem_apply _ _ _).trans ?_
      exact (dite_eq_left his).trans (dite_eq_right fun h ↦ absurd h hny)

/-- Edge-cutting preserves row-stochasticity: for any row-stochastic $\bm{P}$,
`cutTransitionMatrix P S Y` is a valid row-stochastic transition matrix. -/
theorem isStochasticMatrix_cutTransitionMatrix [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] [∀ i, DecidableEq (Ω i)]
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP : IsStochasticMatrix P)
    (S Y : Finset ι) :
    IsStochasticMatrix (cutTransitionMatrix P S Y) := by
  let Y' := S ∩ Y
  rw [isStochasticMatrix_iff]
  refine ⟨fun x x' ↦ ?_, fun x ↦ ?_⟩
  · rw [cutTransitionMatrix_def]
    refine mul_nonneg (mul_nonneg ((isProbDist_condEffectDist hP _ _ _ _).nonneg _)
      ((isProbDist_condEffectDist hP _ _ _ _).nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))
  · let p1 := condEffectDist P S Y' Y' x
    let p2 := condEffectDist P S (S \ Y') (S \ Y') x
    let eAll := fullSpaceCutEquiv (Ω := Ω) S Y
    have hsplit : ∀ (u₃ : SubsystemSpace Ω Sᶜ) (u₁ : SubsystemSpace Ω Y')
        (u₂ : SubsystemSpace Ω (S \ Y')),
        cutTransitionMatrix P S Y x (eAll.symm (u₃, (u₁, u₂))) =
          p1 u₁ * p2 u₂ * (Fintype.card (SubsystemSpace Ω Sᶜ) : ℝ)⁻¹ := fun u₃ u₁ u₂ ↦ by
      have hr1 : restrictSubsystem Y' (eAll.symm (u₃, (u₁, u₂))) = u₁ := by
        refine SubsystemSpace.ext fun ⟨i, hi⟩ ↦ ?_
        have hiS : i ∈ S := Finset.inter_subset_left hi
        change (if hs : i ∈ S then
          if hy : i ∈ Y' then u₁ ⟨i, hy⟩ else u₂ ⟨i, Finset.mem_sdiff.mpr ⟨hs, hy⟩⟩
          else u₃ ⟨i, Finset.mem_compl.mpr hs⟩) = u₁ ⟨i, hi⟩
        simp [hiS, hi]
      have hr2 : restrictSubsystem (S \ Y') (eAll.symm (u₃, (u₁, u₂))) = u₂ := by
        refine SubsystemSpace.ext fun ⟨i, hi⟩ ↦ ?_
        have hiS : i ∈ S := (Finset.mem_sdiff.mp hi).1
        have hny : i ∉ Y' := (Finset.mem_sdiff.mp hi).2
        change (if hs : i ∈ S then
          if hy : i ∈ Y' then u₁ ⟨i, hy⟩ else u₂ ⟨i, Finset.mem_sdiff.mpr ⟨hs, hy⟩⟩
          else u₃ ⟨i, Finset.mem_compl.mpr hs⟩) = u₂ ⟨i, hi⟩
        simp [hiS, hny]
      rw [cutTransitionMatrix_def]
      dsimp only [Y', p1, p2]
      rw [hr1, hr2]
    let hp1 : (∑ u₁ : SubsystemSpace Ω (S ∩ Y), p1 u₁) = 1 :=
      (isProbDist_condEffectDist hP S Y' Y' x).sum_eq_one
    let hp2 : (∑ u₂ : SubsystemSpace Ω (S \ (S ∩ Y)), p2 u₂) = 1 :=
      (isProbDist_condEffectDist hP S (S \ Y') (S \ Y') x).sum_eq_one
    rw [← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type]
    have hinner : ∀ u₃ : SubsystemSpace Ω Sᶜ,
        (∑ p : SubsystemSpace Ω (S ∩ Y) × SubsystemSpace Ω (S \ (S ∩ Y)),
          cutTransitionMatrix P S Y x (eAll.symm (u₃, p))) =
        (Fintype.card (SubsystemSpace Ω Sᶜ) : ℝ)⁻¹ := fun u₃ ↦ by
      rw [Fintype.sum_prod_type]
      simp_rw [hsplit u₃, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [show (∑ x_1 : SubsystemSpace Ω (S ∩ Y),
          p1 x_1 * ∑ x_2 : SubsystemSpace Ω (S \ (S ∩ Y)), p2 x_2) =
          (∑ x_1 : SubsystemSpace Ω (S ∩ Y), p1 x_1 * 1) from by simp_rw [hp2]]
      simp_rw [mul_one, hp1, one_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The finite set of nontrivial bipartitions of a system `S` (represented by nonempty proper
subsystems `Y ⊂ S`). -/
@[expose]
def bipartitions [DecidableEq ι] (S : Finset ι) : Finset (Finset ι) :=
  (S.powerset.erase ∅).erase S

@[grind =]
theorem mem_bipartitions [DecidableEq ι] {S Y : Finset ι} :
    Y ∈ bipartitions S ↔ Y ≠ S ∧ Y.Nonempty ∧ Y ⊆ S := by
  simp [bipartitions, Finset.nonempty_iff_ne_empty]

/-- `bipartitions S` is nonempty if and only if `S` has at least `2` elements. -/
theorem bipartitions_nonempty_iff [DecidableEq ι] {S : Finset ι} :
    (bipartitions S).Nonempty ↔ 2 ≤ S.card := by
  constructor
  · rintro ⟨Y, hY⟩
    rcases mem_bipartitions.mp hY with ⟨hne, hYne, hYS⟩
    by_contra hlt
    push Not at hlt
    have hYS_eq : Y = S :=
      Finset.eq_of_subset_of_card_le hYS (Nat.le_trans (Nat.lt_succ_iff.mp hlt) hYne.card_pos)
    exact hne hYS_eq
  · intro hS
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    refine ⟨{a}, mem_bipartitions.mpr ⟨?_, Finset.singleton_nonempty a,
      Finset.singleton_subset_iff.mpr ha⟩⟩
    intro heq
    have hcard := congrArg Finset.card heq
    simp only [Finset.card_singleton] at hcard
    omega

/-- Any subsystem with cardinality at most `1` has empty `bipartitions`. -/
theorem bipartitions_eq_empty_of_card_le_one [DecidableEq ι] {S : Finset ι} (hS : S.card ≤ 1) :
    bipartitions S = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty, bipartitions_nonempty_iff]
  omega

/-- **Integrated Conceptual Information**
$\Phi(\bm{S} \mid \bm{x}^0) = \min_{z \in \mathrm{Partitions}(\bm{S})}
D(C(\bm{S} \mid \bm{x}^0) \parallel C^z(\bm{S} \mid \bm{x}^0))$ (Definition 2.20, Eq. 2.14),
comparing the constellation of subsystem `S` under `P` against its constellations under the explicit
edge-cutting transition matrices `cutTransitionMatrix P S Y` for all nontrivial bipartitions
`Y ∈ bipartitions S`. -/
def integratedConceptualInfo [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)]
    (D : ∀ S : Finset ι, ConstellationMetric Ω S)
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    (S : Finset ι) (xPrev x0 : FullSpace Ω) : ℝ :=
  if h : (bipartitions S).Nonempty then
    ((bipartitions S).image (fun Y ↦
      (D S) (constellationIn d P S xPrev x0)
        (constellationIn d (cutTransitionMatrix P S Y) S xPrev x0))).min'
      (Finset.Nonempty.image h _)
  else 0

/-- Unfolding lemma for `integratedConceptualInfo`. -/
lemma integratedConceptualInfo_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)]
    (D : ∀ S : Finset ι, ConstellationMetric Ω S)
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    (S : Finset ι) (xPrev x0 : FullSpace Ω) :
    integratedConceptualInfo D d P S xPrev x0 =
      if h : (bipartitions S).Nonempty then
        ((bipartitions S).image (fun Y ↦
          (D S) (constellationIn d P S xPrev x0)
            (constellationIn d (cutTransitionMatrix P S Y) S xPrev x0))).min'
          (Finset.Nonempty.image h _)
      else 0 := by rfl

/-- `integratedConceptualInfo` is bounded above by the constellation distance $D(C \parallel C^z)$
for every nontrivial bipartition $Y \in \mathrm{bipartitions}(S)$. -/
theorem integratedConceptualInfo_le_of_mem [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)]
    (D : ∀ S : Finset ι, ConstellationMetric Ω S)
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    {S Y : Finset ι} (hY : Y ∈ bipartitions S) (xPrev x0 : FullSpace Ω) :
    integratedConceptualInfo D d P S xPrev x0 ≤
      (D S) (constellationIn d P S xPrev x0)
        (constellationIn d (cutTransitionMatrix P S Y) S xPrev x0) := by
  have hne : (bipartitions S).Nonempty := ⟨Y, hY⟩
  rw [integratedConceptualInfo_def, dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hY)

/-- Integrated conceptual information $\Phi$ is always nonnegative under any `ConstellationMetric`
family. -/
theorem integratedConceptualInfo_nonneg [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)]
    (D : ∀ S : Finset ι, ConstellationMetric Ω S)
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    (S : Finset ι) (xPrev x0 : FullSpace Ω) :
    0 ≤ integratedConceptualInfo D d P S xPrev x0 := by
  by_cases h : (bipartitions S).Nonempty
  · rw [integratedConceptualInfo_def, dite_eq_left h, Finset.le_min'_iff]
    rintro _ hy
    rcases Finset.mem_image.mp hy with ⟨_, _, rfl⟩
    exact (D S).nonneg _ _
  · rw [integratedConceptualInfo_def, dite_eq_right h]

/-- On singletons and the empty subsystem (`S.card ≤ 1`), `integratedConceptualInfo` vanishes. -/
theorem integratedConceptualInfo_eq_zero_of_card_le_one [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (D : ∀ S : Finset ι, ConstellationMetric Ω S)
    (d : ∀ V : Finset ι, ProbDistMetric (SubsystemSpace Ω V))
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    {S : Finset ι} (hS : S.card ≤ 1) (xPrev x0 : FullSpace Ω) :
    integratedConceptualInfo D d P S xPrev x0 = 0 := by
  have hempty : ¬ (bipartitions S).Nonempty := by
    rw [bipartitions_nonempty_iff]
    omega
  rw [integratedConceptualInfo_def, dite_eq_right hempty]

/-- **Core Complex** (Definition 2.21): a nonempty subsystem $\bm{Y}$ is a core complex under a
subsystem integrated conceptual information functional $\Phi$ if $\Phi(\bm{Y}) > \Phi(\bm{Z})$ for
every distinct subsystem $\bm{Z}$ that overlaps with $\bm{Y}$. -/
@[expose]
def IsCoreComplex [DecidableEq ι] (Φ : Finset ι → ℝ) (Y : Finset ι) : Prop :=
  Y.Nonempty ∧ ∀ Z : Finset ι, (Y ∩ Z).Nonempty → Z ≠ Y → Φ Z < Φ Y

/-- **IIT Exclusion Principle for Core Complexes** (Section 2.4.3): any two overlapping core
complexes must be identical. -/
theorem eq_of_isCoreComplex_of_inter_nonempty [DecidableEq ι] {Φ : Finset ι → ℝ}
    {Y Z : Finset ι} (hY : IsCoreComplex Φ Y) (hZ : IsCoreComplex Φ Z)
    (hinter : (Y ∩ Z).Nonempty) :
    Y = Z := by
  by_contra hne
  have h1 : Φ Z < Φ Y := hY.2 Z hinter (Ne.symm hne)
  have hinter' : (Z ∩ Y).Nonempty := by rwa [Finset.inter_comm]
  have h2 : Φ Y < Φ Z := hZ.2 Y hinter' hne
  linarith

end Chapter2SystemIntegration

end Papers.arxiv_2605_12536

end
