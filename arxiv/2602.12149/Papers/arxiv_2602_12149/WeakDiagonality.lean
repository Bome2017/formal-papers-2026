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

public import Papers.arxiv_2602_12149.KuratowskiHyperspace

/-!
# Weak Diagonality of Upper Kuratowski Convergence and the Day–Kelly–Kovár Corollary

This module formalizes Theorem `thm:weakdiagwhenuKpreapp` (in its sharp closed-hull formulation)
and its topological corollary (the Day–Kelly–Kovár theorem) from Section 3 of Ateş, Mynard, and
Sağıroğlu, *On some convergence approach structures on hyperspaces* (`arXiv:2602.12149v1`), under
standard Lean axioms:

- `Papers.«arxiv-2602.12149».weak_diagonality_lambdaUK_of_isPreApproach`: if $(X, \lambda)$ is an
  approach space and $\lambda_{uK}$ on $\mathcal{C}_{r(\lambda)}$ is a pre-approach space, then
  for every filter $\mathfrak{F}$ on $\mathcal{C}_{r(\lambda)}$, the $r(\lambda)$-closed hull
  $B_0 = \bigcap_{\mathcal{A} \in \mathfrak{F}} \mathrm{cl}_{r(\lambda)}(\bigcup_{C \in \mathcal{A}}
  C)$ is a point of $\mathfrak{F}$-diagonality of $\lambda_{uK}$ on $\mathcal{C}_{r(\lambda)}$
  (and coincides with $\mathrm{adh}_{r(\lambda)}(\mathrm{rdc}\,\mathfrak{F})$ whenever that
  adherence set equals $B_0$).
- `Papers.«arxiv-2602.12149».isTopologicalSpace_upperKuratowskiLimit_of_isPretopologicalSpace`: if
  $X$ is a topological space and the upper Kuratowski convergence $\lim_{uK}$ on $\mathcal{C}_X$ is
  pretopological, then its topological modification coincides with $\lim_{uK}$ (equivalently,
  $\lim_{uK}$ is topological).
-/

namespace Papers.arxiv_2602_12149

public section

open Filter Set PreconvergenceApproachSpace
open scoped ENNReal Topology

section WeakDiagonalityAndCorollary

variable {X : Type*} [PreconvergenceApproachSpace X]

/-- Pointwise $\mathcal{F}$-diagonality (Remark `rem:pointofdiag`, lines 803–806): $x_0 \in X$ is
a *point of $\mathcal{F}$-diagonality* of $(X, \lambda)$ if
$\lambda(\mathcal{G}(\mathcal{F}))(x_0) \le \lambda(\mathcal{F})(x_0) +
\bigvee_{t \in X} \lambda(\mathcal{G}(t))(t)$ for every $\mathcal{G} : X \to \mathbb{F}X$. -/
def IsFilterDiagonalAt (F : Filter X) (x₀ : X) : Prop :=
  ∀ G : X → Filter X,
    approach (F.bind G) x₀ ≤ approach F x₀ + ⨆ t : X, approach (G t) t

/-- Pointwise filter-diagonality (Remark `rem:pointofdiag`, lines 806–807): $x_0 \in X$ is a
*point of filter-diagonality* if it is a point of $\mathcal{F}$-diagonality for every filter
$\mathcal{F}$ on $X$. -/
def IsFilterDiagonalPoint (x₀ : X) : Prop :=
  ∀ F : Filter X, IsFilterDiagonalAt F x₀

/-- Pointwise adherence-diagonality (Remark `rem:pointofdiag`, lines 807–809): $x_0 \in X$ is a
*point of adherence-diagonality* if
$\mathrm{adh}_\lambda A(x_0) \le \mathrm{adh}_\lambda A^{(\varepsilon)}(x_0) + \varepsilon$ for
every $A \subseteq X$ and $\varepsilon \in [0, \infty]$. -/
def IsAdherenceDiagonalPoint (x₀ : X) : Prop :=
  ∀ (A : Set X) (ε : ℝ≥0∞),
    principalAdherence A x₀ ≤ principalAdherence (thickening A ε) x₀ + ε

/-- Remark `rem:pointofdiag` (Part 1): in any centered convergence approach space, every point of
filter-diagonality is a point of adherence-diagonality. -/
theorem IsFilterDiagonalPoint.isAdherenceDiagonalPoint
    [PreconvergenceApproachSpace.IsCentered X] {x₀ : X}
    (hx₀ : IsFilterDiagonalPoint x₀) : IsAdherenceDiagonalPoint x₀ := by
  classical
  intro A ε
  by_cases hε : ε = ⊤
  · subst hε
    rw [add_top]
    exact le_top
  by_cases ha : principalAdherence (thickening A ε) x₀ = ⊤
  · rw [ha, top_add]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  set δ₂ : ℝ≥0∞ := (δ : ℝ≥0∞) / 2
  have hδ₂ : 0 < δ₂ := ENNReal.div_pos (ENNReal.coe_pos.mpr hδ).ne' (by norm_num)
  have hlt :
      principalAdherence (thickening A ε) x₀ < principalAdherence (thickening A ε) x₀ + δ₂ :=
    ENNReal.lt_add_right ha hδ₂.ne'
  have hexF : ∃ F : Filter X, thickening A ε ∈ F.grill ∧
      approach F x₀ < principalAdherence (thickening A ε) x₀ + δ₂ := by
    by_contra hall
    push Not at hall
    rw [principalAdherence_eq_iInf_mem_grill] at hall hlt
    exact not_le_of_gt hlt (le_iInf₂ hall)
  rcases hexF with ⟨F, hthickF, hFlt⟩
  have hG_ex : ∀ t : X, ∃ G : Filter X,
      (t ∈ thickening A ε → A ∈ G.grill) ∧ approach G t ≤ ε + δ₂ := by
    intro t
    by_cases ht : t ∈ thickening A ε
    · have htlt : principalAdherence A t < ε + δ₂ :=
        lt_of_le_of_lt ht (ENNReal.lt_add_right hε hδ₂.ne')
      have hexG : ∃ G : Filter X, A ∈ G.grill ∧ approach G t < ε + δ₂ := by
        by_contra hall
        push Not at hall
        exact not_le_of_gt htlt
          (by rw [principalAdherence_eq_iInf_mem_grill]; exact le_iInf₂ hall)
      rcases hexG with ⟨G, hAG, hGt⟩
      exact ⟨G, fun _ ↦ hAG, hGt.le⟩
    · refine ⟨pure t, fun h ↦ False.elim (ht h), ?_⟩
      rw [approach_pure]
      exact bot_le
  choose G hG_grill hG_le using hG_ex
  have hAbind : A ∈ (F.bind G).grill := by
    rw [Filter.mem_grill_iff_compl_notMem]
    intro hAc
    rcases Filter.mem_bind.mp hAc with ⟨T, hTF, hT⟩
    rcases hthickF T hTF with ⟨t, htT, htA⟩
    exact Filter.mem_grill_iff_compl_notMem.mp (hG_grill t htA) (hT t htT)
  calc
    principalAdherence A x₀ ≤ approach (F.bind G) x₀ := by
      rw [principalAdherence_eq_iInf_mem_grill]
      exact iInf₂_le (F.bind G) hAbind
    _ ≤ approach F x₀ + ⨆ t : X, approach (G t) t := hx₀ F G
    _ ≤ (principalAdherence (thickening A ε) x₀ + δ₂) + (ε + δ₂) :=
      add_le_add hFlt.le (iSup_le hG_le)
    _ = principalAdherence (thickening A ε) x₀ + ε + (δ₂ + δ₂) := by ac_rfl
    _ = principalAdherence (thickening A ε) x₀ + ε + (δ : ℝ≥0∞) := by rw [ENNReal.add_halves]

/-- Remark `rem:pointofdiag` (Part 2): in a pre-approach space, filter-diagonality at $x_0$ is
equivalent to adherence-diagonality at $x_0$. -/
theorem isFilterDiagonalPoint_iff_isAdherenceDiagonalPoint
    [PreconvergenceApproachSpace.IsPreApproach X] (x₀ : X) :
    IsFilterDiagonalPoint x₀ ↔ IsAdherenceDiagonalPoint x₀ := by
  refine ⟨fun h ↦ h.isAdherenceDiagonalPoint, fun hdiag F G ↦ ?_⟩
  set ε : ℝ≥0∞ := ⨆ t : X, approach (G t) t
  rw [approach_eq_iSup_principalAdherence]
  refine iSup₂_le fun A hA ↦ ?_
  let H : Set X := {t : X | A ∈ (G t).grill}
  have hHF : H ∈ F.grill := by
    rw [Filter.mem_grill_iff_compl_notMem]
    intro hHc
    refine Filter.mem_grill_iff_compl_notMem.mp hA (Filter.mem_bind.mpr ⟨Hᶜ, hHc, fun t ht ↦ ?_⟩)
    exact by_contra fun hnot ↦ ht (Filter.mem_grill_iff_compl_notMem.mpr hnot)
  have hHsub : H ⊆ thickening A ε := by
    intro t ht
    rw [mem_thickening_iff, principalAdherence_eq_iInf_mem_grill]
    exact (iInf₂_le (G t) ht).trans (le_iSup (fun s ↦ approach (G s) s) t)
  have hthickF : thickening A ε ∈ F.grill := Filter.grill_mono_set hHsub hHF
  calc
    principalAdherence A x₀ ≤ principalAdherence (thickening A ε) x₀ + ε := hdiag A ε
    _ ≤ approach F x₀ + ε := by
      refine add_le_add_left ?_ ε
      rw [principalAdherence_eq_iInf_mem_grill]
      exact iInf₂_le F hthickF

/-- Theorem `thm:weakdiagwhenuKpreapp` (corrected closed-hull formulation): if $(X, \lambda)$ is a
preconvergence approach space and $\lambda_{uK}$ on $\mathcal{C}_{r(\lambda)}$ is a pre-approach
space, then for every filter $\mathfrak{F}$ on $\mathcal{C}_{r(\lambda)}$, the
$r(\lambda)$-closed set
$B_0 = \bigcap_{\mathcal{A} \in \mathfrak{F}} \mathrm{cl}_{r(\lambda)}(\bigcup_{C \in \mathcal{A}}
C)$ is a point of $\mathfrak{F}$-diagonality of $\lambda_{uK}$ on $\mathcal{C}_{r(\lambda)}$.
Moreover, whenever $\mathrm{adh}_{r(\lambda)}(\mathrm{rdc}\,\mathfrak{F}) = B_0$, that
adherence set belongs to $\mathcal{C}_{r(\lambda)}$ and is a point of $\mathfrak{F}$-diagonality.
-/
theorem weak_diagonality_lambdaUK_of_isPreApproach
    (huK : @PreconvergenceApproachSpace.IsPreApproach
      (ClosedSubsets (PreconvergenceApproachSpace.reflection X)) lambdaUKReflectionSpace)
    (FF : Filter (ClosedSubsets (PreconvergenceApproachSpace.reflection X))) :
    let B : Set (ClosedSubsets (PreconvergenceApproachSpace.reflection X)) →
        ClosedSubsets (PreconvergenceApproachSpace.reflection X) :=
      fun 𝒜 ↦ ⟨FilterConvergence.closure (PreconvergenceApproachSpace.reflection X)
          (⋃ C ∈ 𝒜, (C : Set X)),
        FilterConvergence.isClosed_closure (PreconvergenceApproachSpace.reflection X) _⟩
    let B₀ : ClosedSubsets (PreconvergenceApproachSpace.reflection X) :=
      ⟨⋂ 𝒜 ∈ FF, (B 𝒜 : Set X),
        Set.sInter_image _ _ ▸
          FilterConvergence.isClosed_sInter fun _ ⟨𝒜, _, hEq⟩ ↦
            hEq ▸ ClosedSubsets.isClosed (B 𝒜)⟩
    (∀ GG : ClosedSubsets (PreconvergenceApproachSpace.reflection X) →
        Filter (ClosedSubsets (PreconvergenceApproachSpace.reflection X)),
      @PreconvergenceApproachSpace.approach _ lambdaUKReflectionSpace (FF.bind GG) B₀ ≤
        @PreconvergenceApproachSpace.approach _ lambdaUKReflectionSpace FF B₀ +
          ⨆ C : ClosedSubsets (PreconvergenceApproachSpace.reflection X),
            @PreconvergenceApproachSpace.approach _ lambdaUKReflectionSpace (GG C) C) ∧
    (adherenceFamily (PreconvergenceApproachSpace.reflection X)
          (closedReduction FF) = (B₀ : Set X) →
      ∃ A₀ : ClosedSubsets (PreconvergenceApproachSpace.reflection X),
        (A₀ : Set X) =
          adherenceFamily (PreconvergenceApproachSpace.reflection X)
            (closedReduction FF) ∧
        ∀ GG : ClosedSubsets (PreconvergenceApproachSpace.reflection X) →
            Filter (ClosedSubsets (PreconvergenceApproachSpace.reflection X)),
          @PreconvergenceApproachSpace.approach _ lambdaUKReflectionSpace (FF.bind GG) A₀ ≤
            @PreconvergenceApproachSpace.approach _ lambdaUKReflectionSpace FF A₀ +
              ⨆ C : ClosedSubsets (PreconvergenceApproachSpace.reflection X),
                @PreconvergenceApproachSpace.approach _ lambdaUKReflectionSpace (GG C) C) := by
  let _ := lambdaUKReflectionSpace (X := X)
  intro B B₀
  have hdiag :
      ∀ GG : ClosedSubsets (PreconvergenceApproachSpace.reflection X) →
          Filter (ClosedSubsets (PreconvergenceApproachSpace.reflection X)),
        @PreconvergenceApproachSpace.approach _ lambdaUKReflectionSpace (FF.bind GG) B₀ ≤
          @PreconvergenceApproachSpace.approach _ lambdaUKReflectionSpace FF B₀ +
            ⨆ C : ClosedSubsets (PreconvergenceApproachSpace.reflection X),
              @PreconvergenceApproachSpace.approach _ lambdaUKReflectionSpace (GG C) C := by
    intro GG
    simp only [lambdaUKReflectionSpace_approach]
    have hB₀_eq :
        toClosedCoreflection B₀ =
          ⟨⋂ 𝒜 : {𝒜 | 𝒜 ∈ FF}, ((toClosedCoreflection (B 𝒜.1) :
              ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) : Set X),
            Set.sInter_range _ ▸
              FilterConvergence.isClosed_sInter fun _ ⟨𝒜, hEq⟩ ↦
                hEq ▸ ClosedSubsets.isClosed (toClosedCoreflection (B 𝒜.1))⟩ := by
      ext x
      change x ∈ ⋂ 𝒜 ∈ FF, (B 𝒜 : Set X) ↔ x ∈ ⋂ 𝒜 : {𝒜 | 𝒜 ∈ FF}, (B 𝒜.1 : Set X)
      simp only [Set.mem_iInter, Subtype.forall, Set.mem_ofPred_eq]
    have h1 := lambdaUK_iInter (Filter.map toClosedCoreflection (FF.bind GG))
      (fun 𝒜 : {𝒜 | 𝒜 ∈ FF} ↦ toClosedCoreflection (B 𝒜.1))
    have h2 := lambdaUK_iInter (Filter.map toClosedCoreflection FF)
      (fun 𝒜 : {𝒜 | 𝒜 ∈ FF} ↦ toClosedCoreflection (B 𝒜.1))
    rw [hB₀_eq, h1, h2]
    refine (iSup_le fun ⟨𝒜, h𝒜FF⟩ ↦ ?_).trans le_add_self
    have hbind_le : FF.bind GG ≤ ⨆ C ∈ 𝒜, GG C := by
      intro S hS
      rw [Filter.mem_bind]
      refine ⟨𝒜, h𝒜FF, fun C hC𝒜 ↦ ?_⟩
      exact (Filter.mem_iSup.mp ((Filter.mem_iSup.mp hS) C)) hC𝒜
    have hmono :
        lambdaUK (Filter.map toClosedCoreflection (FF.bind GG)) (toClosedCoreflection (B 𝒜)) ≤
          lambdaUK (Filter.map toClosedCoreflection (⨆ C ∈ 𝒜, GG C))
            (toClosedCoreflection (B 𝒜)) :=
      lambdaUKSpace.monotone_approach (Filter.map_mono hbind_le) (toClosedCoreflection (B 𝒜))
    have hsup :
        @approach _ lambdaUKReflectionSpace (⨆ C ∈ 𝒜, GG C) (B 𝒜) =
          ⨆ C ∈ 𝒜, @approach _ lambdaUKReflectionSpace (GG C) (B 𝒜) := by
      rw [approach_iSup]
      exact iSup_congr fun C ↦ approach_iSup _ (B 𝒜)
    refine hmono.trans ?_
    change @approach _ lambdaUKReflectionSpace (⨆ C ∈ 𝒜, GG C) (B 𝒜) ≤ _
    rw [hsup]
    refine iSup₂_le fun C hC𝒜 ↦ ?_
    have hsub :
        ((toClosedCoreflection C :
            ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) : Set X) ⊆
          ((toClosedCoreflection (B 𝒜) :
            ClosedSubsets (PreconvergenceApproachSpace.coreflection X)) : Set X) := by
      intro x hxC
      exact FilterConvergence.subset_closure (reflection X) _
        (Set.mem_iUnion₂.mpr ⟨C, hC𝒜, hxC⟩)
    exact (lambdaUK_anti_limit (Filter.map toClosedCoreflection (GG C)) hsub).trans
      (le_iSup (fun D : ClosedSubsets (PreconvergenceApproachSpace.reflection X) ↦
        lambdaUK (Filter.map toClosedCoreflection (GG D)) (toClosedCoreflection D)) C)
  exact ⟨hdiag, fun hAdh ↦ ⟨B₀, hAdh.symm, hdiag⟩⟩

omit [PreconvergenceApproachSpace X] in
/-- Corollary (Section 3, Day–Kelly–Kovár theorem): if $X$ is a topological space and the upper
Kuratowski convergence on $\mathcal{C}_X$ is pretopological, then its topological modification
coincides with upper Kuratowski convergence (equivalently, upper Kuratowski convergence on
$\mathcal{C}_X$ is topological). -/
theorem isTopologicalSpace_upperKuratowskiLimit_of_isPretopologicalSpace
    [TopologicalSpace X]
    (hpretop : FilterConvergence.IsPretopologicalSpace
      (upperKuratowskiLimit (FilterConvergence.topologicalLimit X))) :
    FilterConvergence.topologicalModification
      (upperKuratowskiLimit (FilterConvergence.topologicalLimit X)) =
      upperKuratowskiLimit (FilterConvergence.topologicalLimit X) := by
  let ξ := FilterConvergence.topologicalLimit X
  let L := upperKuratowskiLimit ξ
  let _ := PreconvergenceApproachSpace.ofTopologicalSpace X
  have hrefl :
      @PreconvergenceApproachSpace.reflection X
          (PreconvergenceApproachSpace.ofTopologicalSpace X) = ξ :=
    PreconvergenceApproachSpace.reflection_ofLimitOp X
      FilterConvergence.isKentSpace_topologicalLimit.1
  let toRefl :
      ClosedSubsets ξ →
        ClosedSubsets
          (@PreconvergenceApproachSpace.reflection X
            (PreconvergenceApproachSpace.ofTopologicalSpace X)) :=
    fun C ↦ ⟨(C : Set X), by rw [hrefl]; exact ClosedSubsets.isClosed C⟩
  let fromRefl :
      ClosedSubsets
          (@PreconvergenceApproachSpace.reflection X
            (PreconvergenceApproachSpace.ofTopologicalSpace X)) →
        ClosedSubsets ξ :=
    fun C ↦ ⟨(C : Set X), by rw [← hrefl]; exact ClosedSubsets.isClosed C⟩
  have hleft : Function.LeftInverse fromRefl toRefl := fun _ ↦ ClosedSubsets.ext rfl
  have hright : Function.RightInverse fromRefl toRefl := fun _ ↦ ClosedSubsets.ext rfl
  have huK_refl_eq :
      @PreconvergenceApproachSpace.coreflection _ lambdaUKReflectionSpace =
        upperKuratowskiLimit
          (@PreconvergenceApproachSpace.reflection X
            (PreconvergenceApproachSpace.ofTopologicalSpace X)) :=
    coreflection_lambdaUK_eq (X := X)
  have hvals : ∀ (G : Filter X) (x : X),
      @approach X (PreconvergenceApproachSpace.ofTopologicalSpace X) G x = 0 ∨
        @approach X (PreconvergenceApproachSpace.ofTopologicalSpace X) G x = ⊤ := by
    intro G x
    classical
    change (if x ∈ FilterConvergence.topologicalLimit X G then (0 : ℝ≥0∞) else ⊤) = 0 ∨
      (if x ∈ FilterConvergence.topologicalLimit X G then (0 : ℝ≥0∞) else ⊤) = ⊤
    split_ifs <;> simp
  have huK_app_iff :
      ∀ (FF : Filter
          (ClosedSubsets
            (@PreconvergenceApproachSpace.reflection X
              (PreconvergenceApproachSpace.ofTopologicalSpace X))))
        (A : ClosedSubsets
          (@PreconvergenceApproachSpace.reflection X
            (PreconvergenceApproachSpace.ofTopologicalSpace X))),
        (@approach _ lambdaUKReflectionSpace FF A = 0 ↔
          A ∈ upperKuratowskiLimit
            (@PreconvergenceApproachSpace.reflection X
              (PreconvergenceApproachSpace.ofTopologicalSpace X)) FF) ∧
        (@approach _ lambdaUKReflectionSpace FF A = 0 ∨
          @approach _ lambdaUKReflectionSpace FF A = ⊤) := by
    intro FF A
    have hc :
        @approach _ lambdaUKReflectionSpace FF A = 0 ↔
          A ∈ upperKuratowskiLimit
            (@PreconvergenceApproachSpace.reflection X
              (PreconvergenceApproachSpace.ofTopologicalSpace X)) FF :=
      Set.ext_iff.mp (congrFun huK_refl_eq FF) A
    refine ⟨hc, ?_⟩
    rw [lambdaUKReflectionSpace_approach, lambdaUK_def]
    by_cases h0 :
        ∀ x ∈ ((toClosedCoreflection A :
            ClosedSubsets
              (@PreconvergenceApproachSpace.coreflection X
                (PreconvergenceApproachSpace.ofTopologicalSpace X))) : Set X)ᶜ,
          (PreconvergenceApproachSpace.adherence
            (closedReduction (Filter.map toClosedCoreflection FF)) x)⁻¹ = 0
    · left
      exact ENNReal.iSup_eq_zero.mpr fun x ↦ ENNReal.iSup_eq_zero.mpr (h0 x)
    · right
      push Not at h0
      rcases h0 with ⟨x, hxA, hne0⟩
      rw [ne_eq, ENNReal.inv_eq_zero] at hne0
      have hadh0 :
          PreconvergenceApproachSpace.adherence
            (closedReduction (Filter.map toClosedCoreflection FF)) x = 0 := by
        rw [adherence_def] at hne0 ⊢
        by_contra hnot0
        have htop :
            (⨅ (G : Filter X) (_ : Set.Meshes G.sets
              (closedReduction (Filter.map toClosedCoreflection FF))),
              @approach X (PreconvergenceApproachSpace.ofTopologicalSpace X) G x) = ⊤ := by
          refine le_antisymm le_top (le_iInf₂ fun G hG ↦ ?_)
          rcases hvals G x with hG0 | hGtop
          · exact False.elim (hnot0 (le_antisymm ((iInf₂_le G hG).trans hG0.le) bot_le))
          · exact hGtop.ge
        exact hne0 htop
      have hinv_top :
          (PreconvergenceApproachSpace.adherence
            (closedReduction (Filter.map toClosedCoreflection FF)) x)⁻¹ = ⊤ := by
        rw [hadh0, ENNReal.inv_zero]
      exact le_antisymm le_top (hinv_top ▸ le_iSup₂_of_le x hxA le_rfl)
  have huK_preapp :
      @PreconvergenceApproachSpace.IsPreApproach
        (ClosedSubsets
          (@PreconvergenceApproachSpace.reflection X
            (PreconvergenceApproachSpace.ofTopologicalSpace X)))
        lambdaUKReflectionSpace := by
    let _ := lambdaUKReflectionSpace (X := X)
    refine @PreconvergenceApproachSpace.IsPreApproach.mk _ lambdaUKReflectionSpace
      isCentered_lambdaUKReflectionSpace fun 𝔇 A ↦ ?_
    refine le_antisymm ?_
      (iSup₂_le fun FF hFF ↦ lambdaUKReflectionSpace.monotone_approach (le_sSup hFF) A)
    by_cases hex : ∃ FF ∈ 𝔇, @approach _ lambdaUKReflectionSpace FF A = ⊤
    · rcases hex with ⟨FF, hFF, htop⟩
      exact le_top.trans (htop ▸ le_iSup₂_of_le FF hFF le_rfl)
    · push Not at hex
      have hall0 : ∀ FF ∈ 𝔇, @approach _ lambdaUKReflectionSpace FF A = 0 := by
        intro FF hFF
        rcases (huK_app_iff FF A).2 with h0 | htop
        · exact h0
        · exact False.elim (hex FF hFF htop)
      have hmem_L : ∀ FF ∈ 𝔇, fromRefl A ∈ L (Filter.map fromRefl FF) := by
        intro FF hFF
        have hmem_r :
            A ∈ upperKuratowskiLimit
              (@PreconvergenceApproachSpace.reflection X
                (PreconvergenceApproachSpace.ofTopologicalSpace X)) FF :=
          (huK_app_iff FF A).1.mp (hall0 FF hFF)
        rw [mem_upperKuratowskiLimit_iff] at hmem_r ⊢
        intro x hx
        rcases hx with ⟨G, hmesh, hxG⟩
        refine hmem_r ⟨G, fun S hS U hU ↦ ?_, hrefl.symm ▸ hxG⟩
        rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
        have hs_map : fromRefl '' s ∈ Filter.map fromRefl FF := by
          rw [Filter.mem_map]
          exact Filter.mem_of_superset hs (Set.subset_preimage_image fromRefl s)
        have hU' : ⋃₀ (((↑) : ClosedSubsets (reflection _) → Set X) '' s) ∈
            closedReduction (Filter.map fromRefl FF) := by
          refine mem_closedReduction_iff.mpr ⟨fromRefl '' s, hs_map, ?_⟩
          ext y
          simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]
          rfl
        exact hmesh hS _ hU'
      have hsup_mem : fromRefl A ∈ L (sSup ((fun FF ↦ Filter.map fromRefl FF) '' 𝔇)) :=
        hpretop.2 _ (Set.mem_iInter₂.mpr fun _ ⟨FF, hFF, hEq⟩ ↦ hEq ▸ hmem_L FF hFF)
      have hmap_sSup :
          Filter.map fromRefl (sSup 𝔇) = sSup ((fun FF ↦ Filter.map fromRefl FF) '' 𝔇) := by
        ext s
        simp only [Filter.mem_map, Filter.mem_sSup, Set.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂]
      rw [← hmap_sSup] at hsup_mem
      have hsSup_r :
          sSup 𝔇 ∈ {FF | A ∈ upperKuratowskiLimit
            (@PreconvergenceApproachSpace.reflection X
              (PreconvergenceApproachSpace.ofTopologicalSpace X)) FF} := by
        rw [Set.mem_ofPred_eq, mem_upperKuratowskiLimit_iff]
        intro x hx
        rcases hx with ⟨G, hmesh, hxG⟩
        refine hsup_mem ⟨G, fun S hS U hU ↦ ?_, hrefl ▸ hxG⟩
        rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
        have hs_pre : fromRefl ⁻¹' s ∈ sSup 𝔇 := Filter.mem_map.mp hs
        have hU' : ⋃₀ (((↑) : ClosedSubsets (reflection _) → Set X) '' (fromRefl ⁻¹' s)) ∈
            closedReduction (sSup 𝔇) :=
          mem_closedReduction_iff.mpr ⟨fromRefl ⁻¹' s, hs_pre, rfl⟩
        rcases hmesh hS _ hU' with ⟨y, hyS, hyU⟩
        refine ⟨y, hyS, ?_⟩
        rcases Set.mem_sUnion.mp hyU with ⟨S', ⟨C, hCs, rfl⟩, hyC⟩
        exact Set.mem_sUnion.mpr ⟨_, ⟨fromRefl C, hCs, rfl⟩, hyC⟩
      rw [(huK_app_iff (sSup 𝔇) A).1.mpr hsSup_r]
      exact bot_le
  have hdiag_L :
      ∀ (FF : Filter (ClosedSubsets ξ)) (GG : ClosedSubsets ξ → Filter (ClosedSubsets ξ)),
        (∀ C : ClosedSubsets ξ, C ∈ L (GG C)) →
        (⟨adherenceFamily ξ (closedReduction FF), by
          rw [FilterConvergence.isClosed_iff_adherence_subset]
          intro x ⟨G, hmesh, hxG⟩
          by_contra hx_not
          have hcl : FilterConvergence.IsClosed ξ (adherenceFamily ξ (closedReduction FF)) := by
            have hEq : adherenceFamily ξ (closedReduction FF) =
                ⋂ U ∈ closedReduction FF, closure U := by
              ext y
              rw [mem_adherenceFamily_iff_meshes_nhds
                FilterConvergence.isPretopologicalSpace_topologicalLimit]
              simp only [Set.mem_iInter, mem_closure_iff_nhds_ne_bot]
              have hnhds : FilterConvergence.nhds ξ y = 𝓝 y := by
                rw [FilterConvergence.nhds_def]
                exact le_antisymm (sSup_le fun _ hG ↦ hG) (le_sSup (le_rfl : 𝓝 y ≤ 𝓝 y))
              rw [hnhds]
              refine ⟨fun h U hU ↦ (Filter.inf_principal_neBot_iff.mpr fun V hV ↦ ?_).ne,
                fun h V hV U hU ↦ (Filter.inf_principal_neBot_iff.mp ⟨h U hU⟩ V hV)⟩
              rcases h hV U hU with ⟨z, hzV, hzU⟩
              exact ⟨z, hzV, hzU⟩
            rw [hEq]
            exact Set.sInter_image _ _ ▸
              FilterConvergence.isClosed_sInter fun _ ⟨U, _, hUeq⟩ ↦
                hUeq ▸ isClosed_topologicalLimit_iff.mpr isClosed_closure
          exact hx_not (hcl hmesh hxG)⟩ : ClosedSubsets ξ) ∈ L (FF.bind GG) := by
    intro FF GG hGG
    let FF' : Filter
        (ClosedSubsets
          (@PreconvergenceApproachSpace.reflection X
            (PreconvergenceApproachSpace.ofTopologicalSpace X))) := Filter.map toRefl FF
    let GG' :
        ClosedSubsets
            (@PreconvergenceApproachSpace.reflection X
              (PreconvergenceApproachSpace.ofTopologicalSpace X)) →
          Filter
            (ClosedSubsets
              (@PreconvergenceApproachSpace.reflection X
                (PreconvergenceApproachSpace.ofTopologicalSpace X))) :=
      fun C ↦ Filter.map toRefl (GG (fromRefl C))
    let B' : Set (ClosedSubsets
        (@PreconvergenceApproachSpace.reflection X
          (PreconvergenceApproachSpace.ofTopologicalSpace X))) →
      ClosedSubsets
        (@PreconvergenceApproachSpace.reflection X
          (PreconvergenceApproachSpace.ofTopologicalSpace X)) :=
      fun 𝒜 ↦ ⟨FilterConvergence.closure
          (@PreconvergenceApproachSpace.reflection X
            (PreconvergenceApproachSpace.ofTopologicalSpace X)) (⋃ C ∈ 𝒜, (C : Set X)),
        FilterConvergence.isClosed_closure _ _⟩
    let B₀' : ClosedSubsets
        (@PreconvergenceApproachSpace.reflection X
          (PreconvergenceApproachSpace.ofTopologicalSpace X)) :=
      ⟨⋂ 𝒜 ∈ FF', (B' 𝒜 : Set X),
        Set.sInter_image _ _ ▸
          FilterConvergence.isClosed_sInter fun _ ⟨𝒜, _, hEq⟩ ↦
            hEq ▸ ClosedSubsets.isClosed (B' 𝒜)⟩
    have hweak :
        @approach _ lambdaUKReflectionSpace (FF'.bind GG') B₀' ≤
          @approach _ lambdaUKReflectionSpace FF' B₀' +
            ⨆ C : ClosedSubsets
                (@PreconvergenceApproachSpace.reflection X
                  (PreconvergenceApproachSpace.ofTopologicalSpace X)),
              @approach _ lambdaUKReflectionSpace (GG' C) C :=
      (@weak_diagonality_lambdaUK_of_isPreApproach X
        (PreconvergenceApproachSpace.ofTopologicalSpace X) huK_preapp FF').1 GG'
    have hGG'_zero :
        (⨆ C : ClosedSubsets
            (@PreconvergenceApproachSpace.reflection X
              (PreconvergenceApproachSpace.ofTopologicalSpace X)),
          @approach _ lambdaUKReflectionSpace (GG' C) C) = 0 := by
      rw [ENNReal.iSup_eq_zero]
      intro C
      rw [(huK_app_iff (GG' C) C).1, mem_upperKuratowskiLimit_iff]
      intro x hx
      rcases hx with ⟨G, hmesh, hxG⟩
      have hmemG : fromRefl C ∈ L (GG (fromRefl C)) := hGG (fromRefl C)
      rw [mem_upperKuratowskiLimit_iff] at hmemG
      refine hmemG ⟨G, fun S hS U hU ↦ ?_, hrefl.symm ▸ hxG⟩
      rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
      have hs' : toRefl '' s ∈ GG' C := by
        rw [Filter.mem_map]
        exact Filter.mem_of_superset hs (Set.subset_preimage_image toRefl s)
      have hU' : ⋃₀ (((↑) : ClosedSubsets ξ → Set X) '' s) ∈
          closedReduction (GG' C) := by
        refine mem_closedReduction_iff.mpr ⟨toRefl '' s, hs', ?_⟩
        ext y
        simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]
        rfl
      exact hmesh hS _ hU'
    have hFF'_zero : @approach _ lambdaUKReflectionSpace FF' B₀' = 0 := by
      rw [(huK_app_iff FF' B₀').1, mem_upperKuratowskiLimit_iff]
      intro x hx
      rcases hx with ⟨G, hmesh, hxG⟩
      change x ∈ ⋂ 𝒜 ∈ FF', (B' 𝒜 : Set X)
      simp only [Set.mem_iInter]
      intro 𝒜 h𝒜FF'
      refine FilterConvergence.mem_closure_iff.mpr fun B hBcl hsub ↦ hBcl (fun S hS ↦ ?_) hxG
      have hU : ⋃₀ (((↑) : ClosedSubsets (reflection _) → Set X) '' 𝒜) ∈
          closedReduction FF' :=
        mem_closedReduction_iff.mpr ⟨𝒜, h𝒜FF', rfl⟩
      rcases hmesh hS _ hU with ⟨y, hyS, hyU⟩
      rcases Set.mem_sUnion.mp hyU with ⟨_, ⟨C, hC𝒜, rfl⟩, hyC⟩
      exact ⟨y, hyS, hsub (Set.mem_iUnion₂.mpr ⟨C, hC𝒜, hyC⟩)⟩
    rw [hFF'_zero, hGG'_zero, add_zero, nonpos_iff_eq_zero, (huK_app_iff (FF'.bind GG') B₀').1,
      mem_upperKuratowskiLimit_iff] at hweak
    refine mem_upperKuratowskiLimit_iff.mpr ?_
    intro x hx
    rcases hx with ⟨G, hmesh, hxG⟩
    have hx' : x ∈ (B₀' : Set X) := by
      refine hweak ⟨G, fun S hS U hU ↦ ?_, hrefl ▸ hxG⟩
      rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
      have hpre : toRefl ⁻¹' s ∈ FF.bind GG := by
        rcases Filter.mem_bind.mp hs with ⟨t, htFF', htGG'⟩
        refine Filter.mem_bind.mpr ⟨toRefl ⁻¹' t, Filter.mem_map.mp htFF', fun C hCt ↦ ?_⟩
        have hsC : toRefl ⁻¹' s ∈ GG (fromRefl (toRefl C)) :=
          Filter.mem_map.mp (htGG' (toRefl C) hCt)
        rwa [hleft C] at hsC
      have hU' : ⋃₀ (((↑) : ClosedSubsets ξ → Set X) '' (toRefl ⁻¹' s)) ∈
          closedReduction (FF.bind GG) :=
        mem_closedReduction_iff.mpr ⟨toRefl ⁻¹' s, hpre, rfl⟩
      rcases hmesh hS _ hU' with ⟨y, hyS, hyU⟩
      refine ⟨y, hyS, ?_⟩
      rcases Set.mem_sUnion.mp hyU with ⟨_, ⟨C, hCs, rfl⟩, hyC⟩
      exact Set.mem_sUnion.mpr ⟨_, ⟨toRefl C, hCs, rfl⟩, hyC⟩
    change x ∈ ⋂ 𝒜 ∈ FF', (B' 𝒜 : Set X) at hx'
    simp only [Set.mem_iInter] at hx'
    have hcl_eq : ∀ U : Set X, FilterConvergence.closure ξ U = closure U := by
      intro U
      ext y
      rw [FilterConvergence.mem_closure_iff, mem_closure_iff_nhds_ne_bot]
      refine ⟨fun h ↦ (Filter.inf_principal_neBot_iff.mpr fun V hV ↦ ?_).ne,
        fun h B hBcl hUB ↦ ?_⟩
      · by_contra hemp
        have hdisj : Disjoint V U :=
          Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hemp)
        rcases mem_nhds_iff.mp hV with ⟨W, hWV, hWopen, hyW⟩
        have hWc : FilterConvergence.IsClosed ξ Wᶜ :=
          isClosed_topologicalLimit_iff.mpr hWopen.isClosed_compl
        have hUWc : U ⊆ Wᶜ := fun z hzU hzW ↦
          Set.disjoint_left.mp hdisj (hWV hzW) hzU
        exact h Wᶜ hWc hUWc hyW
      · have hBcl' : _root_.IsClosed B := isClosed_topologicalLimit_iff.mp hBcl
        exact hBcl'.closure_subset_iff.mpr hUB (mem_closure_iff_nhds_ne_bot.mpr h)
    have hnhds : FilterConvergence.nhds ξ x = 𝓝 x := by
      rw [FilterConvergence.nhds_def]
      exact le_antisymm (sSup_le fun _ hG ↦ hG) (le_sSup (le_rfl : 𝓝 x ≤ 𝓝 x))
    change x ∈ adherenceFamily ξ (closedReduction FF)
    rw [mem_adherenceFamily_iff_meshes_nhds
      FilterConvergence.isPretopologicalSpace_topologicalLimit, hnhds]
    intro V hV U hU
    rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
    have hs' : toRefl '' s ∈ FF' := by
      rw [Filter.mem_map]
      exact Filter.mem_of_superset hs (Set.subset_preimage_image toRefl s)
    have hx_cl := hx' (toRefl '' s) hs'
    change x ∈ FilterConvergence.closure
      (@PreconvergenceApproachSpace.reflection X
        (PreconvergenceApproachSpace.ofTopologicalSpace X))
      (⋃ C ∈ toRefl '' s, (C : Set X)) at hx_cl
    rw [congrFun (congrArg FilterConvergence.closure hrefl) _, hcl_eq,
      mem_closure_iff_nhds_ne_bot] at hx_cl
    rcases (Filter.inf_principal_neBot_iff.mp ⟨hx_cl⟩ V hV) with ⟨y, hyV, hyU⟩
    refine ⟨y, hyV, ?_⟩
    rcases Set.mem_iUnion₂.mp hyU with ⟨_, ⟨C, hCs, rfl⟩, hyC⟩
    exact Set.mem_sUnion.mpr ⟨_, ⟨C, hCs, rfl⟩, hyC⟩
  have hadh_idem :
      ∀ 𝒰 : Set (ClosedSubsets ξ),
        FilterConvergence.adherence L (FilterConvergence.adherence L 𝒰) ⊆
          FilterConvergence.adherence L 𝒰 := by
    intro 𝒰 A hA
    rcases hA with ⟨FF, hAdhFF, hAFF⟩
    let FF' : Filter (ClosedSubsets ξ) := FF ⊓ 𝓟 (FilterConvergence.adherence L 𝒰)
    have hFF'_le : FF' ≤ FF := inf_le_left
    have hAFF' : A ∈ L FF' := hpretop.1.1 hFF'_le hAFF
    have hne : FF'.NeBot := Filter.mem_grill_iff_inf_principal_neBot.mp hAdhFF
    have hG_ex : ∀ C : ClosedSubsets ξ,
        ∃ G : Filter (ClosedSubsets ξ),
          C ∈ L G ∧ (C ∈ FilterConvergence.adherence L 𝒰 → 𝒰 ∈ G.grill) := by
      intro C
      by_cases hC : C ∈ FilterConvergence.adherence L 𝒰
      · rcases hC with ⟨G, hUG, hCG⟩
        exact ⟨G, hCG, fun _ ↦ hUG⟩
      · exact ⟨pure C, hpretop.1.2 C, fun h ↦ False.elim (hC h)⟩
    choose GG hGG_lim hGG_grill using hG_ex
    have hU_bind : 𝒰 ∈ (FF'.bind GG).grill := by
      intro S hS
      rcases Filter.mem_bind.mp hS with ⟨t, htFF', htGG⟩
      have hinter : (t ∩ FilterConvergence.adherence L 𝒰) ∈ FF' :=
        Filter.inter_mem htFF' (Filter.mem_inf_of_right (Filter.mem_principal_self _))
      rcases hne.nonempty_of_mem hinter with ⟨C, hCt, hCAdh⟩
      exact hGG_grill C hCAdh S (htGG C hCt)
    have hA₀_bind := hdiag_L FF' GG hGG_lim
    refine ⟨FF'.bind GG, hU_bind, ?_⟩
    exact mem_upperKuratowskiLimit_iff.mpr
      ((mem_upperKuratowskiLimit_iff.mp hA₀_bind).trans (mem_upperKuratowskiLimit_iff.mp hAFF'))
  ext FF A
  refine ⟨fun hA ↦ ?_, fun hA ↦ FilterConvergence.isFiner_topologicalModification L FF hA⟩
  rw [FilterConvergence.mem_topologicalModification_iff] at hA
  have hcl_op : TopologicalSpace.IsKuratowskiClosureOp (FilterConvergence.adherence L) :=
    ⟨FilterConvergence.isCechClosureOp_adherence hpretop.1, fun U ↦
      Set.Subset.antisymm (hadh_idem U)
        ((FilterConvergence.isCechClosureOp_adherence hpretop.1).subset _)⟩
  rw [← FilterConvergence.adherenceLimit_adherence hpretop,
    FilterConvergence.mem_adherenceLimit_iff]
  intro 𝒰 hUFF
  have hsub : 𝒰 ⊆ FilterConvergence.adherence L 𝒰 := hcl_op.1.subset 𝒰
  have hgrill : FilterConvergence.adherence L 𝒰 ∈ FF.grill :=
    Filter.grill_mono_set hsub hUFF
  have hclosed : FilterConvergence.IsClosed L (FilterConvergence.adherence L 𝒰) := by
    rw [FilterConvergence.isClosed_iff_adherence_subset]
    exact (hcl_op.2 𝒰).subset
  exact hA (FilterConvergence.adherence L 𝒰) hgrill hclosed

end WeakDiagonalityAndCorollary

end

end Papers.arxiv_2602_12149
