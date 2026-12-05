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
# Counterexamples for Classical and Kuratowski Hyperspace Structures

This module formalizes compiling counterexamples under standard Lean axioms for statement
discrepancies in Sections 1 and 3 of `CapHyperforsubmissionArXiV.tex`
(`arXiv:2602.12149v1`; see `CocompactFell.lean` for the Section 4 compactness-measure
counterexample `not_closed_hereditary_measureOfCompactness_counterexample`):

1. `thm_convreflcorefl_reflection_lambdaLK_counterexample`: counterexample to Theorem
   `thm:convreflcorefl` ("Moreover..." part 1, lines 1216–1219), showing that without finiteness
   assumptions on $A \in \mathcal{C}_{c(\lambda)}$, one can have
   $A \subseteq \mathrm{adh}_{r(\lambda)}(\mathrm{rdc}(\mathfrak{F}^\#))$ while
   $\lambda_{lK}(\mathfrak{F})(A) = \infty$.
2. `thm_convreflcorefl_reflection_lambdaUK_counterexample`: counterexample to Theorem
   `thm:convreflcorefl` ("Moreover..." part 2, lines 1220–1222), showing that without cofiniteness
   assumptions on $A \in \mathcal{C}_{c(\lambda)}$, one can have
   $\mathrm{adh}_{c(\lambda)}(\mathrm{rdc}\,\mathfrak{F}) \subseteq A$ while
   $\lambda_{uK}(\mathfrak{F})(A) = \infty$.
3. `thm_weakdiagwhenuKpreapp_counterexample`: counterexample to Theorem
   `thm:weakdiagwhenuKpreapp` (lines 1265–1297), constructing an approach space $(X, \lambda)$ on
   `Unit ⊕ ℕ ⊕ (ℕ × ℕ)` for which $\lambda_{uK}$ restricted to $\mathcal{C}_{r(\lambda)}$ is a
   pre-approach space (`IsPreApproach`), yet there exists a filter $\mathfrak{F}$ on
   $\mathcal{C}_{r(\lambda)}$ whose adherence set
   $\mathrm{adh}_{r(\lambda)}(\mathrm{rdc}\,\mathfrak{F})$ is not $r(\lambda)$-closed.
4. `lem_grillrdc_saturated_counterexample`: counterexample to the literal saturated grill
   equivalence in Lemma `lem:grillrdc` (lines 378–382) when $\emptyset \in \mathcal{C}_X$ is not
   punctured from $\mathcal{H}$.
-/

namespace Papers.arxiv_2602_12149

public section

open Filter Set PreconvergenceApproachSpace
open scoped ENNReal Topology

section MetricApproachHelpers

@[instance_reducible]
private noncomputable def metricApproachSpace {X : Type*} (d : X → X → ℝ≥0∞) :
    PreconvergenceApproachSpace X where
  approach F x := ⨆ S ∈ F.grill, ⨅ y ∈ S, d x y
  monotone_approach _ _ hFG _ :=
    iSup₂_le fun S hSF ↦ le_iSup₂_of_le S (Filter.grill_mono_filter hFG hSF) le_rfl

private lemma isCentered_metricApproachSpace {X : Type*} {d : X → X → ℝ≥0∞}
    (hrefl : ∀ x : X, d x x = 0) :
    @PreconvergenceApproachSpace.IsCentered X (metricApproachSpace d) := by
  let _ := metricApproachSpace d
  refine ⟨fun x ↦ le_antisymm (iSup₂_le fun S hS ↦ ?_) bot_le⟩
  rcases hS {x} (Filter.mem_pure.mpr rfl) with ⟨y, hyx, hyS⟩
  have hy_eq : y = x := Set.mem_singleton_iff.mp hyx
  subst hy_eq
  exact (iInf₂_le y hyS).trans (hrefl y).le

private lemma isPreApproach_metricApproachSpace {X : Type*} {d : X → X → ℝ≥0∞}
    (hrefl : ∀ x : X, d x x = 0) :
    @PreconvergenceApproachSpace.IsPreApproach X (metricApproachSpace d) := by
  let _ := metricApproachSpace d
  refine @PreconvergenceApproachSpace.IsPreApproach.mk X (metricApproachSpace d)
    (isCentered_metricApproachSpace hrefl) fun D x ↦ ?_
  refine le_antisymm ?_
    (iSup₂_le fun F hFD ↦ (metricApproachSpace d).monotone_approach (le_sSup hFD) x)
  refine iSup₂_le fun S hS ↦ ?_
  have hex : ∃ F ∈ D, S ∈ F.grill := by
    by_contra hall
    push Not at hall
    exact Filter.mem_grill_iff_compl_notMem.mp hS
      (Filter.mem_sSup.mpr fun F hF ↦ by_contra fun hnot ↦
        hall F hF (Filter.mem_grill_iff_compl_notMem.mpr hnot))
  rcases hex with ⟨F, hFD, hSF⟩
  exact le_iSup₂_of_le F hFD (le_iSup₂_of_le S hSF le_rfl)

private lemma isApproach_metricApproachSpace {X : Type*} {d : X → X → ℝ≥0∞}
    (hrefl : ∀ x : X, d x x = 0)
    (htri : ∀ x y z : X, d x z ≤ d x y + d y z) :
    @PreconvergenceApproachSpace.IsApproach X (metricApproachSpace d) := by
  let _ := metricApproachSpace d
  refine @PreconvergenceApproachSpace.IsApproach.mk X (metricApproachSpace d)
    (isPreApproach_metricApproachSpace hrefl) fun F G x₀ ↦ ?_
  set M : ℝ≥0∞ := ⨆ t : X, approach (G t) t
  refine iSup₂_le fun S hS ↦ ?_
  let H : Set X := {t : X | S ∈ (G t).grill}
  have hHF : H ∈ F.grill := by
    rw [Filter.mem_grill_iff_compl_notMem]
    intro hHc
    refine Filter.mem_grill_iff_compl_notMem.mp hS (Filter.mem_bind.mpr ⟨Hᶜ, hHc, fun t ht ↦ ?_⟩)
    exact by_contra fun hnot ↦ ht (Filter.mem_grill_iff_compl_notMem.mpr hnot)
  have ht_le : ∀ t ∈ H, (⨅ y ∈ S, d x₀ y) ≤ d x₀ t + M := by
    intro t htH
    rw [← tsub_le_iff_left]
    have hM_ge : (⨅ y ∈ S, d t y) ≤ M :=
      (le_iSup₂_of_le S htH le_rfl).trans (le_iSup (fun s : X ↦ approach (G s) s) t)
    refine (le_iInf₂ fun y hyS ↦ ?_).trans hM_ge
    rw [tsub_le_iff_left]
    exact (iInf₂_le y hyS).trans (htri x₀ t y)
  have hsub_le : (⨅ y ∈ S, d x₀ y) - M ≤ approach F x₀ := by
    refine (le_iInf₂ fun t htH ↦ ?_).trans (le_iSup₂_of_le H hHF le_rfl)
    rw [tsub_le_iff_right]
    exact ht_le t htH
  exact tsub_le_iff_right.mp hsub_le

end MetricApproachHelpers

section CounterexampleOne

private noncomputable def natLinearMetric (m n : ℕ) : ℝ≥0∞ := by
  classical exact if m = n then 0 else (m : ℝ≥0∞) + (n : ℝ≥0∞) + 1

private lemma natLinearMetric_refl (n : ℕ) : natLinearMetric n n = 0 := by
  classical
  change (if n = n then (0 : ℝ≥0∞) else _) = 0
  simp

private lemma natLinearMetric_ne {m n : ℕ} (h : m ≠ n) :
    natLinearMetric m n = (m : ℝ≥0∞) + (n : ℝ≥0∞) + 1 := by
  classical
  change (if m = n then (0 : ℝ≥0∞) else (m : ℝ≥0∞) + (n : ℝ≥0∞) + 1) = _
  simp [h]

private lemma natLinearMetric_tri (m n k : ℕ) :
    natLinearMetric m k ≤ natLinearMetric m n + natLinearMetric n k := by
  by_cases hmk : m = k
  · subst hmk
    rw [natLinearMetric_refl]
    exact bot_le
  by_cases hmn : m = n
  · subst hmn
    rw [natLinearMetric_refl, zero_add]
  by_cases hnk : n = k
  · subst hnk
    rw [natLinearMetric_refl, add_zero]
  rw [natLinearMetric_ne hmk, natLinearMetric_ne hmn, natLinearMetric_ne hnk]
  norm_cast
  omega

@[instance_reducible]
private noncomputable def natLinearSpace : PreconvergenceApproachSpace ℕ :=
  metricApproachSpace natLinearMetric

private lemma isApproach_natLinearSpace :
    @PreconvergenceApproachSpace.IsApproach ℕ natLinearSpace :=
  isApproach_metricApproachSpace natLinearMetric_refl natLinearMetric_tri

private lemma isClosed_coreflection_natLinearSpace_singleton_zero :
    FilterConvergence.IsClosed (@PreconvergenceApproachSpace.coreflection ℕ natLinearSpace)
      ({0} : Set ℕ) := by
  let _ := natLinearSpace
  intro G hG x hx
  rw [mem_coreflection_iff] at hx
  have hle : natLinearMetric x 0 ≤ 0 := by
    have h1 : (⨅ y ∈ ({0} : Set ℕ), natLinearMetric x y) ≤ 0 :=
      (le_iSup₂_of_le ({0} : Set ℕ) hG le_rfl).trans hx.le
    exact (le_iInf₂ fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]).trans h1
  by_contra hx0
  rw [natLinearMetric_ne hx0] at hle
  have hpos : (0 : ℝ≥0∞) < (x : ℝ≥0∞) + (0 : ℕ) + 1 := by
    norm_cast
    omega
  exact not_lt_of_ge hle hpos

private lemma iSup_natCast_add_one_ennreal :
    (⨆ n : ℕ, ((n : ℝ≥0∞) + 1)) = ⊤ := by
  refine le_antisymm le_top (le_of_forall_lt fun c hc ↦ ?_)
  obtain ⟨n, hn⟩ := exists_nat_gt c.toReal
  have hcn : c < (n : ℝ≥0∞) + 1 := by
    by_cases hn0 : n = 0
    · subst hn0
      have hc0 : c.toReal < 0 := by simpa using hn
      have hc_eq : c = 0 := by
        have htr0 : c.toReal = 0 := le_antisymm hc0.le ENNReal.toReal_nonneg
        rw [← ENNReal.ofReal_toReal hc.ne, htr0, ENNReal.ofReal_zero]
      rw [hc_eq]
      simp
    · have hlt : ENNReal.ofReal c.toReal < ENNReal.ofReal (n : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))).mpr hn
      rw [ENNReal.ofReal_toReal hc.ne, ENNReal.ofReal_natCast] at hlt
      exact hlt.trans_le le_self_add
  exact lt_of_lt_of_le hcn (le_iSup (fun k : ℕ ↦ (k : ℝ≥0∞) + 1) n)

/-- Counterexample to Theorem `thm:convreflcorefl` ("Moreover..." part 1,
`CapHyperforsubmissionArXiV.tex`, lines 1216–1219): there exist an approach space $(X, \lambda)$,
a $c(\lambda)$-closed subset $A \in \mathcal{C}_{c(\lambda)}$, and a filter $\mathfrak{F}$ on
$\mathcal{C}_{c(\lambda)}$ such that
$A \subseteq \mathrm{adh}_{r(\lambda)}(\mathrm{rdc}(\mathfrak{F}^\#))$, yet
$\lambda_{lK}(\mathfrak{F})(A) = \bigvee_{x \in A}
\alpha_\lambda(\mathrm{rdc}(\mathfrak{F}^\#))(x) = \infty$, so
$A \notin \lim_{r(\lambda_{lK})} \mathfrak{F}$. -/
theorem thm_convreflcorefl_reflection_lambdaLK_counterexample :
    ∃ (inst : PreconvergenceApproachSpace ℕ)
      (_ : @PreconvergenceApproachSpace.IsApproach ℕ inst)
      (A : ClosedSubsets (@PreconvergenceApproachSpace.coreflection ℕ inst))
      (FF : Filter (ClosedSubsets (@PreconvergenceApproachSpace.coreflection ℕ inst))),
      (A : Set ℕ) ⊆
        adherenceFamily (@PreconvergenceApproachSpace.reflection ℕ inst)
          (closedReduction_grill FF) ∧
      (⨆ x ∈ (A : Set ℕ),
        @PreconvergenceApproachSpace.adherence ℕ inst (closedReduction_grill FF) x) = ⊤ := by
  let _ := natLinearSpace
  let A : ClosedSubsets (@PreconvergenceApproachSpace.coreflection ℕ natLinearSpace) := ⊤
  let A₀ : ClosedSubsets (@PreconvergenceApproachSpace.coreflection ℕ natLinearSpace) :=
    ⟨{0}, isClosed_coreflection_natLinearSpace_singleton_zero⟩
  let FF : Filter (ClosedSubsets (@PreconvergenceApproachSpace.coreflection ℕ natLinearSpace)) :=
    pure A₀
  have hzero_mem : ∀ U ∈ closedReduction_grill FF, (0 : ℕ) ∈ U := by
    intro U hU
    rcases mem_closedReduction_grill_iff.mp hU with ⟨H, hH, rfl⟩
    rcases hH {A₀} (Filter.mem_pure.mpr rfl) with ⟨B, hBA₀, hBH⟩
    rw [Set.mem_singleton_iff.mp hBA₀] at hBH
    exact Set.mem_sUnion.mpr ⟨(A₀ : Set ℕ), ⟨A₀, hBH, rfl⟩, rfl⟩
  have hsingleton_mem : ({0} : Set ℕ) ∈ closedReduction_grill FF := by
    refine mem_closedReduction_grill_iff.mpr ⟨{A₀}, fun s hs ↦ ?_, ?_⟩
    · exact ⟨A₀, Filter.mem_pure.mp hs, rfl⟩
    · ext x
      simp only [Set.mem_sUnion, Set.mem_image, Set.mem_singleton_iff, exists_eq_left,
        exists_eq_left']
      rfl
  refine ⟨natLinearSpace, isApproach_natLinearSpace, A, FF, ?_, ?_⟩
  · intro n _
    refine ⟨pure 0, fun S hS U hU ↦ ⟨0, Filter.mem_pure.mp hS, hzero_mem U hU⟩, ?_⟩
    rw [mem_reflection_iff]
    have hle : (⨆ S ∈ Filter.grill (pure (0 : ℕ)), ⨅ y ∈ S, natLinearMetric n y) ≤
        (n : ℝ≥0∞) + 1 := by
      refine iSup₂_le fun S hS ↦ ?_
      rcases hS {0} (Filter.mem_pure.mpr rfl) with ⟨y, hy0, hyS⟩
      rw [Set.mem_singleton_iff.mp hy0] at hyS
      refine (iInf₂_le 0 hyS).trans ?_
      by_cases hn0 : n = 0
      · subst hn0
        rw [natLinearMetric_refl]
        exact bot_le
      · rw [natLinearMetric_ne hn0]
        simp
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top n, ENNReal.one_lt_top⟩)
  · refine le_antisymm le_top ?_
    rw [← iSup_natCast_add_one_ennreal]
    refine iSup_le fun n ↦ ?_
    have hn_mem : n + 1 ∈ (A : Set ℕ) := trivial
    refine le_trans ?_ (le_iSup₂_of_le (n + 1) hn_mem le_rfl)
    rw [adherence_def]
    refine le_iInf₂ fun G hG ↦ ?_
    have h0G : ({0} : Set ℕ) ∈ G.grill := (Set.meshes_filter_iff.mp hG) hsingleton_mem
    have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    have hstep : ((n : ℝ≥0∞) + 1) ≤ natLinearMetric (n + 1) 0 := by
      rw [natLinearMetric_ne hne]
      simp
    have hinf_eq :
        (⨅ y ∈ ({0} : Set ℕ), natLinearMetric (n + 1) y) = natLinearMetric (n + 1) 0 :=
      le_antisymm (iInf₂_le (0 : ℕ) (Set.mem_singleton 0))
        (le_iInf₂ fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy])
    exact hstep.trans (hinf_eq ▸ le_iSup₂_of_le ({0} : Set ℕ) h0G le_rfl)

end CounterexampleOne

section CounterexampleTwo

private noncomputable def natReciprocalMetric (m n : ℕ) : ℝ≥0∞ := by
  classical
  exact if m = n then 0
    else if m = 0 then (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)
    else if n = 0 then (1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1)
    else (1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1) + (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)

private lemma natReciprocalMetric_refl (n : ℕ) : natReciprocalMetric n n = 0 := by
  classical
  change (if n = n then (0 : ℝ≥0∞) else _) = 0
  simp

private lemma natReciprocalMetric_zero_right {m : ℕ} (hm : m ≠ 0) :
    natReciprocalMetric m 0 = (1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1) := by
  classical
  change (if m = 0 then (0 : ℝ≥0∞) else if m = 0 then _ else if (0 : ℕ) = 0 then _ else _) = _
  simp [hm]

private lemma natReciprocalMetric_zero_left {n : ℕ} (hn : n ≠ 0) :
    natReciprocalMetric 0 n = (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) := by
  classical
  change (if (0 : ℕ) = n then (0 : ℝ≥0∞) else if (0 : ℕ) = 0 then _ else _) = _
  simp [Ne.symm hn]

private lemma natReciprocalMetric_of_ne {m n : ℕ} (hmn : m ≠ n) (hm : m ≠ 0) (hn : n ≠ 0) :
    natReciprocalMetric m n =
      (1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1) + (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) := by
  classical
  change (if m = n then (0 : ℝ≥0∞) else if m = 0 then _ else if n = 0 then _ else _) = _
  simp [hmn, hm, hn]

private lemma natReciprocalMetric_tri (m n k : ℕ) :
    natReciprocalMetric m k ≤ natReciprocalMetric m n + natReciprocalMetric n k := by
  by_cases hmk : m = k
  · subst hmk
    rw [natReciprocalMetric_refl]
    exact bot_le
  by_cases hmn : m = n
  · subst hmn
    rw [natReciprocalMetric_refl, zero_add]
  by_cases hnk : n = k
  · subst hnk
    rw [natReciprocalMetric_refl, add_zero]
  by_cases hm0 : m = 0
  · subst hm0
    have hk0 : k ≠ 0 := Ne.symm hmk
    have hn0 : n ≠ 0 := Ne.symm hmn
    rw [natReciprocalMetric_zero_left hk0, natReciprocalMetric_zero_left hn0,
      natReciprocalMetric_of_ne hnk hn0 hk0]
    exact le_add_self.trans le_add_self
  by_cases hk0 : k = 0
  · subst hk0
    have hn0 : n ≠ 0 := hnk
    rw [natReciprocalMetric_zero_right hm0, natReciprocalMetric_of_ne hmn hm0 hn0,
      natReciprocalMetric_zero_right hn0]
    exact le_self_add.trans le_self_add
  by_cases hn0 : n = 0
  · subst hn0
    rw [natReciprocalMetric_of_ne hmk hm0 hk0, natReciprocalMetric_zero_right hm0,
      natReciprocalMetric_zero_left hk0]
  rw [natReciprocalMetric_of_ne hmk hm0 hk0, natReciprocalMetric_of_ne hmn hm0 hn0,
    natReciprocalMetric_of_ne hnk hn0 hk0]
  calc
    (1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1) + (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1)
        ≤ ((1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1) + (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) +
          (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1) :=
        add_le_add_left le_self_add _
    _ ≤ ((1 : ℝ≥0∞) / ((m : ℝ≥0∞) + 1) + (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) +
          ((1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) + (1 : ℝ≥0∞) / ((k : ℝ≥0∞) + 1)) :=
        add_le_add_right le_add_self _

@[instance_reducible]
private noncomputable def natReciprocalSpace : PreconvergenceApproachSpace ℕ :=
  metricApproachSpace natReciprocalMetric

private lemma isApproach_natReciprocalSpace :
    @PreconvergenceApproachSpace.IsApproach ℕ natReciprocalSpace :=
  isApproach_metricApproachSpace natReciprocalMetric_refl natReciprocalMetric_tri

private lemma isClosed_coreflection_natReciprocalSpace_singleton_zero :
    FilterConvergence.IsClosed (@PreconvergenceApproachSpace.coreflection ℕ natReciprocalSpace)
      ({0} : Set ℕ) := by
  let _ := natReciprocalSpace
  intro G hG x hx
  rw [mem_coreflection_iff] at hx
  have hle : natReciprocalMetric x 0 ≤ 0 := by
    have h1 : (⨅ y ∈ ({0} : Set ℕ), natReciprocalMetric x y) ≤ 0 :=
      (le_iSup₂_of_le ({0} : Set ℕ) hG le_rfl).trans hx.le
    exact (le_iInf₂ fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]).trans h1
  by_contra hx0
  rw [natReciprocalMetric_zero_right hx0] at hle
  have hpos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / ((x : ℝ≥0∞) + 1) :=
    ENNReal.div_pos (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) (by simp)
  exact not_lt_of_ge hle hpos

/-- Counterexample to Theorem `thm:convreflcorefl` ("Moreover..." part 2,
`CapHyperforsubmissionArXiV.tex`, lines 1220–1222): there exist an approach space $(X, \lambda)$,
a $c(\lambda)$-closed subset $A \in \mathcal{C}_{c(\lambda)}$, and a filter $\mathfrak{F}$ on
$\mathcal{C}_{c(\lambda)}$ such that
$\mathrm{adh}_{c(\lambda)}(\mathrm{rdc}\,\mathfrak{F}) \subseteq A$, yet
$\lambda_{uK}(\mathfrak{F})(A) = \bigvee_{x \in A^c}
(\alpha_\lambda(\mathrm{rdc}\,\mathfrak{F})(x))^{-1} = \infty$, so
$A \notin \lim_{r(\lambda_{uK})} \mathfrak{F}$. -/
theorem thm_convreflcorefl_reflection_lambdaUK_counterexample :
    ∃ (inst : PreconvergenceApproachSpace ℕ)
      (_ : @PreconvergenceApproachSpace.IsApproach ℕ inst)
      (A : ClosedSubsets (@PreconvergenceApproachSpace.coreflection ℕ inst))
      (FF : Filter (ClosedSubsets (@PreconvergenceApproachSpace.coreflection ℕ inst))),
      adherenceFamily (@PreconvergenceApproachSpace.coreflection ℕ inst)
          (closedReduction FF) ⊆ (A : Set ℕ) ∧
      (⨆ x ∈ (A : Set ℕ)ᶜ,
        (@PreconvergenceApproachSpace.adherence ℕ inst (closedReduction FF) x)⁻¹) = ⊤ := by
  let _ := natReciprocalSpace
  let A : ClosedSubsets (@PreconvergenceApproachSpace.coreflection ℕ natReciprocalSpace) :=
    ⟨{0}, isClosed_coreflection_natReciprocalSpace_singleton_zero⟩
  let FF :
      Filter (ClosedSubsets (@PreconvergenceApproachSpace.coreflection ℕ natReciprocalSpace)) :=
    pure A
  have hsingleton_mem : ({0} : Set ℕ) ∈ closedReduction FF := by
    refine mem_closedReduction_iff.mpr ⟨{A}, Filter.mem_pure.mpr rfl, ?_⟩
    ext x
    simp only [Set.mem_sUnion, Set.mem_image, Set.mem_singleton_iff, exists_eq_left,
      exists_eq_left']
    rfl
  have hzero_mem : ∀ U ∈ closedReduction FF, (0 : ℕ) ∈ U := by
    intro U hU
    rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
    exact Set.mem_sUnion.mpr ⟨(A : Set ℕ), ⟨A, Filter.mem_pure.mp hs, rfl⟩, rfl⟩
  refine ⟨natReciprocalSpace, isApproach_natReciprocalSpace, A, FF, ?_, ?_⟩
  · intro x ⟨G, hMesh, hxG⟩
    exact isClosed_coreflection_natReciprocalSpace_singleton_zero
      ((Set.meshes_filter_iff.mp hMesh) hsingleton_mem) hxG
  · refine le_antisymm le_top ?_
    rw [← iSup_natCast_add_one_ennreal]
    refine iSup_le fun n ↦ ?_
    have hn_mem : n + 1 ∈ (A : Set ℕ)ᶜ := by
      change n + 1 ∉ ({0} : Set ℕ)
      simp
    refine le_trans ?_ (le_iSup₂_of_le (n + 1) hn_mem le_rfl)
    have hadh_le :
        @PreconvergenceApproachSpace.adherence ℕ natReciprocalSpace (closedReduction FF) (n + 1) ≤
          (1 : ℝ≥0∞) / (((n + 1 : ℕ) : ℝ≥0∞) + 1) := by
      rw [adherence_def]
      refine (iInf₂_le (pure 0) fun S hS U hU ↦
        ⟨0, Filter.mem_pure.mp hS, hzero_mem U hU⟩).trans ?_
      refine iSup₂_le fun S hS ↦ ?_
      rcases hS {0} (Filter.mem_pure.mpr rfl) with ⟨y, hy0, hyS⟩
      rw [Set.mem_singleton_iff.mp hy0] at hyS
      refine (iInf₂_le 0 hyS).trans ?_
      rw [natReciprocalMetric_zero_right (Nat.succ_ne_zero n)]
    have hinv :
        ((1 : ℝ≥0∞) / (((n + 1 : ℕ) : ℝ≥0∞) + 1))⁻¹ ≤
          (@PreconvergenceApproachSpace.adherence ℕ natReciprocalSpace
            (closedReduction FF) (n + 1))⁻¹ :=
      ENNReal.inv_le_inv' hadh_le
    have hcalc : ((1 : ℝ≥0∞) / (((n + 1 : ℕ) : ℝ≥0∞) + 1))⁻¹ = ((n + 1 : ℕ) : ℝ≥0∞) + 1 := by
      rw [one_div, inv_inv]
    rw [hcalc] at hinv
    push_cast at hinv
    exact (le_self_add : (n : ℝ≥0∞) + 1 ≤ (n : ℝ≥0∞) + 1 + 1).trans hinv

end CounterexampleTwo

section CounterexampleThree

private abbrev WeakDiagSpace : Type :=
  Unit ⊕ ℕ ⊕ (ℕ × ℕ)

private def wdTop : WeakDiagSpace :=
  Sum.inl ()

private def wdMid (k : ℕ) : WeakDiagSpace :=
  Sum.inr (Sum.inl k)

private def wdBot (k m : ℕ) : WeakDiagSpace :=
  Sum.inr (Sum.inr (k, m))

private def wdMidRange : Set WeakDiagSpace :=
  Set.range wdMid

private def wdBotRow (k : ℕ) : Set WeakDiagSpace :=
  Set.range (wdBot k)

private def wdTopFilter : Filter WeakDiagSpace :=
  Filter.map wdMid Filter.cofinite

private def wdRowFilter (k : ℕ) : Filter WeakDiagSpace :=
  Filter.map (wdBot k) Filter.cofinite

private def wdTopLim : Filter WeakDiagSpace :=
  pure wdTop ⊔ wdTopFilter

private def wdRowLim (k : ℕ) : Filter WeakDiagSpace :=
  pure (wdMid k) ⊔ wdRowFilter k

private lemma wdMid_injective : Function.Injective wdMid := by
  intro a b h
  cases h
  rfl

private lemma wdBot_injective (k : ℕ) : Function.Injective (wdBot k) := by
  intro a b h
  cases h
  rfl

private lemma wdMidRange_mem_wdTopFilter : wdMidRange ∈ wdTopFilter := by
  rw [wdTopFilter, Filter.mem_map]
  exact Filter.univ_mem' fun k ↦ ⟨k, rfl⟩

private lemma wdBotRow_mem_wdRowFilter (k : ℕ) : wdBotRow k ∈ wdRowFilter k := by
  rw [wdRowFilter, Filter.mem_map]
  exact Filter.univ_mem' fun m ↦ ⟨m, rfl⟩

private noncomputable def weakDiagApproach (F : Filter WeakDiagSpace) (z : WeakDiagSpace) :
    ℝ≥0∞ := by
  classical
  exact if F ≤ pure z then 0
    else if z = wdTop ∧ F ≤ wdTopLim then 1
    else if hz : ∃ k : ℕ, z = wdMid k ∧ F ≤ wdRowLim k then
      ((Classical.choose hz : ℕ) : ℝ≥0∞) + 1
    else ⊤

private lemma weakDiagApproach_le_pure {F : Filter WeakDiagSpace} {z : WeakDiagSpace}
    (h : F ≤ pure z) :
    weakDiagApproach F z = 0 := by
  classical
  simp [weakDiagApproach, h]

private lemma weakDiagApproach_top_of_le {F : Filter WeakDiagSpace}
    (hnot : ¬ F ≤ pure wdTop) (h : F ≤ wdTopLim) :
    weakDiagApproach F wdTop = 1 := by
  classical
  simp [weakDiagApproach, hnot, h]

private lemma weakDiagApproach_mid_of_le {F : Filter WeakDiagSpace} (k : ℕ)
    (hnot : ¬ F ≤ pure (wdMid k)) (h : F ≤ wdRowLim k) :
    weakDiagApproach F (wdMid k) = (k : ℝ≥0∞) + 1 := by
  classical
  have hex : ∃ j : ℕ, wdMid k = wdMid j ∧ F ≤ wdRowLim j := ⟨k, rfl, h⟩
  have htop : ¬ (wdMid k = wdTop ∧ F ≤ wdTopLim) := by
    rintro ⟨h1, _⟩
    cases h1
  unfold weakDiagApproach
  split_ifs
  congr 2
  have h1 := (Classical.choose_spec ‹∃ j : ℕ, wdMid k = wdMid j ∧ F ≤ wdRowLim j›).1
  exact wdMid_injective h1.symm

private lemma weakDiagApproach_lt_top_iff (F : Filter WeakDiagSpace) (z : WeakDiagSpace) :
    weakDiagApproach F z < ⊤ ↔
      F ≤ pure z ∨ (z = wdTop ∧ F ≤ wdTopLim) ∨ (∃ k : ℕ, z = wdMid k ∧ F ≤ wdRowLim k) := by
  classical
  unfold weakDiagApproach
  split_ifs with h1 h2 h3
  · simp [h1]
  · simp [h2, ENNReal.one_lt_top]
  · simp only [h3, or_true, iff_true]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top _, ENNReal.one_lt_top⟩
  · simp [h1, h2, h3]

private lemma weakDiagApproach_eq_top_of_not_lt {F : Filter WeakDiagSpace} {z : WeakDiagSpace}
    (h : ¬ weakDiagApproach F z < ⊤) :
    weakDiagApproach F z = ⊤ :=
  top_le_iff.mp (not_lt.mp h)

@[instance_reducible]
private noncomputable def weakDiagCounterSpace : PreconvergenceApproachSpace WeakDiagSpace where
  approach := weakDiagApproach
  monotone_approach F G hFG z := by
    by_cases hFpure : F ≤ pure z
    · rw [weakDiagApproach_le_pure hFpure]
      exact bot_le
    by_cases hGtop : weakDiagApproach G z = ⊤
    · rw [hGtop]
      exact le_top
    rcases (weakDiagApproach_lt_top_iff G z).mp (lt_top_iff_ne_top.mpr hGtop) with
      hGpure | ⟨rfl, hGlim⟩ | ⟨k, rfl, hGk⟩
    · exact False.elim (hFpure (hFG.trans hGpure))
    · rw [weakDiagApproach_top_of_le hFpure (hFG.trans hGlim)]
      by_cases hGpure : G ≤ pure wdTop
      · exact False.elim (hFpure (hFG.trans hGpure))
      · rw [weakDiagApproach_top_of_le hGpure hGlim]
    · rw [weakDiagApproach_mid_of_le k hFpure (hFG.trans hGk)]
      by_cases hGpure : G ≤ pure (wdMid k)
      · exact False.elim (hFpure (hFG.trans hGpure))
      · rw [weakDiagApproach_mid_of_le k hGpure hGk]

private lemma isPreApproach_weakDiagCounterSpace :
    @PreconvergenceApproachSpace.IsPreApproach WeakDiagSpace weakDiagCounterSpace := by
  let _ := weakDiagCounterSpace
  refine @PreconvergenceApproachSpace.IsPreApproach.mk WeakDiagSpace weakDiagCounterSpace
    ⟨fun z ↦ weakDiagApproach_le_pure le_rfl⟩ fun D z ↦ ?_
  refine le_antisymm ?_
    (iSup₂_le fun F hFD ↦ weakDiagCounterSpace.monotone_approach (le_sSup hFD) z)
  change weakDiagApproach (sSup D) z ≤ ⨆ F ∈ D, weakDiagApproach F z
  by_cases hpure : ∀ F ∈ D, F ≤ pure z
  · rw [weakDiagApproach_le_pure (sSup_le hpure)]
    exact bot_le
  rcases z with ⟨⟩ | k | ⟨k, m⟩
  · change weakDiagApproach (sSup D) wdTop ≤ ⨆ F ∈ D, weakDiagApproach F wdTop
    by_cases htop : ∀ F ∈ D, F ≤ wdTopLim
    · have hnot_sup : ¬ sSup D ≤ pure wdTop := fun h ↦ hpure fun F hF ↦ (le_sSup hF).trans h
      rw [weakDiagApproach_top_of_le hnot_sup (sSup_le htop)]
      push Not at hpure
      rcases hpure with ⟨F, hFD, hFnot⟩
      exact (weakDiagApproach_top_of_le hFnot (htop F hFD)).ge.trans
        (le_iSup₂_of_le F hFD le_rfl)
    · push Not at htop
      rcases htop with ⟨F, hFD, hFnot⟩
      have hFtop : weakDiagApproach F wdTop = ⊤ := by
        refine weakDiagApproach_eq_top_of_not_lt fun hlt ↦ ?_
        rcases (weakDiagApproach_lt_top_iff F wdTop).mp hlt with hp | ⟨_, ht⟩ | ⟨k, hk, _⟩
        · exact hFnot (hp.trans le_sup_left)
        · exact hFnot ht
        · cases hk
      exact le_top.trans (hFtop ▸ le_iSup₂_of_le F hFD le_rfl)
  · change weakDiagApproach (sSup D) (wdMid k) ≤ ⨆ F ∈ D, weakDiagApproach F (wdMid k)
    by_cases hrow : ∀ F ∈ D, F ≤ wdRowLim k
    · have hnot_sup : ¬ sSup D ≤ pure (wdMid k) :=
        fun h ↦ hpure fun F hF ↦ (le_sSup hF).trans h
      rw [weakDiagApproach_mid_of_le k hnot_sup (sSup_le hrow)]
      push Not at hpure
      rcases hpure with ⟨F, hFD, hFnot⟩
      exact (weakDiagApproach_mid_of_le k hFnot (hrow F hFD)).ge.trans
        (le_iSup₂_of_le F hFD le_rfl)
    · push Not at hrow
      rcases hrow with ⟨F, hFD, hFnot⟩
      have hFtop : weakDiagApproach F (wdMid k) = ⊤ := by
        refine weakDiagApproach_eq_top_of_not_lt fun hlt ↦ ?_
        rcases (weakDiagApproach_lt_top_iff F (wdMid k)).mp hlt with hp | ⟨h1, _⟩ | ⟨j, hkj, hj⟩
        · exact hFnot (hp.trans le_sup_left)
        · cases h1
        · cases hkj
          exact hFnot hj
      exact le_top.trans (hFtop ▸ le_iSup₂_of_le F hFD le_rfl)
  · push Not at hpure
    rcases hpure with ⟨F, hFD, hFnot⟩
    have hFtop : weakDiagApproach F (wdBot k m) = ⊤ := by
      refine weakDiagApproach_eq_top_of_not_lt fun hlt ↦ ?_
      rcases (weakDiagApproach_lt_top_iff F (wdBot k m)).mp hlt with hp | ⟨h1, _⟩ | ⟨j, h2, _⟩
      · exact hFnot hp
      · cases h1
      · cases h2
    exact le_top.trans (hFtop ▸ le_iSup₂_of_le F hFD le_rfl)

private lemma isApproach_weakDiagCounterSpace :
    @PreconvergenceApproachSpace.IsApproach WeakDiagSpace weakDiagCounterSpace := by
  let _ := weakDiagCounterSpace
  refine @PreconvergenceApproachSpace.IsApproach.mk WeakDiagSpace weakDiagCounterSpace
    isPreApproach_weakDiagCounterSpace fun F G z₀ ↦ ?_
  change weakDiagApproach (F.bind G) z₀ ≤
    weakDiagApproach F z₀ + ⨆ t : WeakDiagSpace, weakDiagApproach (G t) t
  by_cases hFtop : weakDiagApproach F z₀ = ⊤
  · rw [hFtop, top_add]
    exact le_top
  set M : ℝ≥0∞ := ⨆ t : WeakDiagSpace, weakDiagApproach (G t) t
  by_cases hMtop : M = ⊤
  · rw [hMtop, add_top]
    exact le_top
  have hGlt : ∀ t : WeakDiagSpace, weakDiagApproach (G t) t < ⊤ := fun t ↦
    lt_of_le_of_lt (le_iSup (fun s : WeakDiagSpace ↦ weakDiagApproach (G s) s) t)
      (lt_top_iff_ne_top.mpr hMtop)
  rcases (weakDiagApproach_lt_top_iff F z₀).mp (lt_top_iff_ne_top.mpr hFtop) with
    hFpure | ⟨rfl, hFlim⟩ | ⟨k, rfl, hFrow⟩
  · have hbind : F.bind G ≤ G z₀ := fun S hS ↦
      Filter.mem_bind.mpr ⟨{z₀}, hFpure (Filter.mem_pure.mpr rfl), fun t ht ↦
        Set.mem_singleton_iff.mp ht ▸ hS⟩
    exact (weakDiagCounterSpace.monotone_approach hbind z₀).trans
      ((le_iSup (fun s : WeakDiagSpace ↦ weakDiagApproach (G s) s) z₀).trans le_add_self)
  · obtain ⟨N, hN⟩ := exists_nat_gt M.toReal
    have hMN : M < (N : ℝ≥0∞) + 1 := by
      by_cases hN0 : N = 0
      · subst hN0
        have hM0 : M = 0 := by
          have htr0 : M.toReal = 0 := le_antisymm (by simpa using hN.le) ENNReal.toReal_nonneg
          rw [← ENNReal.ofReal_toReal hMtop, htr0, ENNReal.ofReal_zero]
        rw [hM0]
        simp
      · have hlt : ENNReal.ofReal M.toReal < ENNReal.ofReal (N : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))).mpr hN
        rw [ENNReal.ofReal_toReal hMtop, ENNReal.ofReal_natCast] at hlt
        exact hlt.trans_le le_self_add
    have hGtop : G wdTop ≤ wdTopLim := by
      rcases (weakDiagApproach_lt_top_iff (G wdTop) wdTop).mp (hGlt wdTop) with
        hp | ⟨_, ht⟩ | ⟨k, hk, _⟩
      · exact hp.trans le_sup_left
      · exact ht
      · cases hk
    have hGmid : ∀ j : ℕ, N ≤ j → G (wdMid j) ≤ pure (wdMid j) := by
      intro j hjN
      rcases (weakDiagApproach_lt_top_iff (G (wdMid j)) (wdMid j)).mp (hGlt (wdMid j)) with
        hp | ⟨h1, _⟩ | ⟨i, hji, hi⟩
      · exact hp
      · cases h1
      · cases hji
        by_cases hji_pure : G (wdMid j) ≤ pure (wdMid j)
        · exact hji_pure
        · exfalso
          have hval : weakDiagApproach (G (wdMid j)) (wdMid j) = (j : ℝ≥0∞) + 1 :=
            weakDiagApproach_mid_of_le j hji_pure hi
          have hleM : (j : ℝ≥0∞) + 1 ≤ M :=
            hval ▸ le_iSup (fun s : WeakDiagSpace ↦ weakDiagApproach (G s) s) (wdMid j)
          have hNle : (N : ℝ≥0∞) + 1 ≤ (j : ℝ≥0∞) + 1 :=
            add_le_add_left (Nat.cast_le.mpr hjN) 1
          exact not_lt_of_ge (hNle.trans hleM) hMN
    have hbind : F.bind G ≤ wdTopLim := by
      intro S hS
      rcases Filter.mem_sup.mp hS with ⟨hStop, hScof⟩
      rw [wdTopFilter, Filter.mem_map, Filter.mem_cofinite] at hScof
      let T : Set WeakDiagSpace := {wdTop} ∪ (S ∩ (wdMid '' {j : ℕ | N ≤ j}))
      have hT_lim : T ∈ wdTopLim := by
        rw [wdTopLim, Filter.mem_sup]
        refine ⟨Or.inl rfl, ?_⟩
        rw [wdTopFilter, Filter.mem_map, Filter.mem_cofinite]
        have hsub : (wdMid ⁻¹' T)ᶜ ⊆ (wdMid ⁻¹' S)ᶜ ∪ {j : ℕ | j < N} := by
          intro j hj
          by_cases hjN : j < N
          · exact Or.inr hjN
          · left
            intro hjS
            exact hj (Or.inr ⟨hjS, ⟨j, Nat.le_of_not_lt hjN, rfl⟩⟩)
        exact (hScof.union (Set.finite_lt_nat N)).subset hsub
      refine Filter.mem_bind.mpr ⟨T, hFlim hT_lim, fun t htT ↦ ?_⟩
      rcases htT with rfl | ⟨htS, j, hjN, rfl⟩
      · exact hGtop hS
      · exact hGmid j hjN (Filter.mem_pure.mpr htS)
    by_cases hFpure : F ≤ pure wdTop
    · rw [weakDiagApproach_le_pure hFpure, zero_add]
      by_cases hbpure : F.bind G ≤ pure wdTop
      · rw [weakDiagApproach_le_pure hbpure]
        exact bot_le
      · rw [weakDiagApproach_top_of_le hbpure hbind]
        by_cases hGpure : G wdTop ≤ pure wdTop
        · exfalso
          apply hbpure
          intro S hS
          refine Filter.mem_bind.mpr ⟨{wdTop}, hFpure (Filter.mem_pure.mpr rfl), fun t ht ↦ ?_⟩
          rw [Set.mem_singleton_iff.mp ht]
          exact hGpure hS
        · exact (weakDiagApproach_top_of_le hGpure hGtop).ge.trans
            (le_iSup (fun s : WeakDiagSpace ↦ weakDiagApproach (G s) s) wdTop)
    · rw [weakDiagApproach_top_of_le hFpure hFlim]
      by_cases hbpure : F.bind G ≤ pure wdTop
      · rw [weakDiagApproach_le_pure hbpure]
        exact bot_le
      · rw [weakDiagApproach_top_of_le hbpure hbind]
        exact le_self_add
  · have hGmid : G (wdMid k) ≤ wdRowLim k := by
      rcases (weakDiagApproach_lt_top_iff (G (wdMid k)) (wdMid k)).mp (hGlt (wdMid k)) with
        hp | ⟨h1, _⟩ | ⟨j, hkj, hj⟩
      · exact hp.trans le_sup_left
      · cases h1
      · cases hkj
        exact hj
    have hGbot : ∀ m : ℕ, G (wdBot k m) ≤ pure (wdBot k m) := by
      intro m
      rcases (weakDiagApproach_lt_top_iff (G (wdBot k m)) (wdBot k m)).mp (hGlt (wdBot k m)) with
        hp | ⟨h1, _⟩ | ⟨j, h2, _⟩
      · exact hp
      · cases h1
      · cases h2
    have hbind : F.bind G ≤ wdRowLim k := by
      intro S hS
      rcases Filter.mem_sup.mp hS with ⟨hSmid, hScof⟩
      rw [wdRowFilter, Filter.mem_map, Filter.mem_cofinite] at hScof
      let T : Set WeakDiagSpace := {wdMid k} ∪ (S ∩ wdBotRow k)
      have hT_lim : T ∈ wdRowLim k := by
        rw [wdRowLim, Filter.mem_sup]
        refine ⟨Or.inl rfl, ?_⟩
        rw [wdRowFilter, Filter.mem_map, Filter.mem_cofinite]
        have hsub : ((wdBot k) ⁻¹' T)ᶜ ⊆ ((wdBot k) ⁻¹' S)ᶜ := by
          intro m hm hkS
          exact hm (Or.inr ⟨hkS, ⟨m, rfl⟩⟩)
        exact hScof.subset hsub
      refine Filter.mem_bind.mpr ⟨T, hFrow hT_lim, fun t htT ↦ ?_⟩
      rcases htT with rfl | ⟨htS, m, rfl⟩
      · exact hGmid hS
      · exact hGbot m (Filter.mem_pure.mpr htS)
    by_cases hFpure : F ≤ pure (wdMid k)
    · rw [weakDiagApproach_le_pure hFpure, zero_add]
      by_cases hbpure : F.bind G ≤ pure (wdMid k)
      · rw [weakDiagApproach_le_pure hbpure]
        exact bot_le
      · rw [weakDiagApproach_mid_of_le k hbpure hbind]
        by_cases hGpure : G (wdMid k) ≤ pure (wdMid k)
        · exfalso
          apply hbpure
          intro S hS
          refine Filter.mem_bind.mpr ⟨{wdMid k}, hFpure (Filter.mem_pure.mpr rfl), fun t ht ↦ ?_⟩
          rw [Set.mem_singleton_iff.mp ht]
          exact hGpure hS
        · exact (weakDiagApproach_mid_of_le k hGpure hGmid).ge.trans
            (le_iSup (fun s : WeakDiagSpace ↦ weakDiagApproach (G s) s) (wdMid k))
    · rw [weakDiagApproach_mid_of_le k hFpure hFrow]
      by_cases hbpure : F.bind G ≤ pure (wdMid k)
      · rw [weakDiagApproach_le_pure hbpure]
        exact bot_le
      · rw [weakDiagApproach_mid_of_le k hbpure hbind]
        exact le_self_add

private lemma wdTop_notMem_of_isClosed_reflection {A : Set WeakDiagSpace}
    (hA : FilterConvergence.IsClosed (@PreconvergenceApproachSpace.reflection WeakDiagSpace
      weakDiagCounterSpace) A)
    (hnot : wdTop ∉ A) :
    (A ∩ wdMidRange).Finite := by
  have hnot_grill : A ∉ wdTopFilter.grill := by
    intro hgrill
    apply hnot
    refine hA (Filter.grill_mono_filter (le_sup_right : wdTopFilter ≤ wdTopLim) hgrill) ?_
    change weakDiagApproach wdTopLim wdTop < ⊤
    by_cases hp : wdTopLim ≤ pure wdTop
    · rw [weakDiagApproach_le_pure hp]
      exact ENNReal.zero_lt_top
    · rw [weakDiagApproach_top_of_le hp le_rfl]
      exact ENNReal.one_lt_top
  rw [Filter.mem_grill_iff_compl_notMem, not_not, wdTopFilter, Filter.mem_map,
    Filter.mem_cofinite] at hnot_grill
  have hsub : A ∩ wdMidRange ⊆ wdMid '' (wdMid ⁻¹' Aᶜ)ᶜ := by
    rintro z ⟨hzA, k, rfl⟩
    exact ⟨k, fun hkc ↦ hkc hzA, rfl⟩
  exact (hnot_grill.image wdMid).subset hsub

private lemma wdMid_notMem_of_isClosed_reflection {A : Set WeakDiagSpace}
    (hA : FilterConvergence.IsClosed (@PreconvergenceApproachSpace.reflection WeakDiagSpace
      weakDiagCounterSpace) A)
    {k : ℕ} (hnot : wdMid k ∉ A) :
    (A ∩ wdBotRow k).Finite := by
  have hnot_grill : A ∉ (wdRowFilter k).grill := by
    intro hgrill
    apply hnot
    refine hA (Filter.grill_mono_filter (le_sup_right : wdRowFilter k ≤ wdRowLim k) hgrill) ?_
    change weakDiagApproach (wdRowLim k) (wdMid k) < ⊤
    by_cases hp : wdRowLim k ≤ pure (wdMid k)
    · rw [weakDiagApproach_le_pure hp]
      exact ENNReal.zero_lt_top
    · rw [weakDiagApproach_mid_of_le k hp le_rfl]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top k, ENNReal.one_lt_top⟩
  rw [Filter.mem_grill_iff_compl_notMem, not_not, wdRowFilter, Filter.mem_map,
    Filter.mem_cofinite] at hnot_grill
  have hsub : A ∩ wdBotRow k ⊆ (wdBot k) '' ((wdBot k) ⁻¹' Aᶜ)ᶜ := by
    rintro z ⟨hzA, m, rfl⟩
    exact ⟨m, fun hmc ↦ hmc hzA, rfl⟩
  exact (hnot_grill.image (wdBot k)).subset hsub

@[instance_reducible]
private noncomputable def weakDiagUKReflSpace :
    PreconvergenceApproachSpace
      (ClosedSubsets (@PreconvergenceApproachSpace.reflection WeakDiagSpace
        weakDiagCounterSpace)) where
  approach FF A :=
    ⨆ x ∈ (A : Set WeakDiagSpace)ᶜ,
      (@PreconvergenceApproachSpace.adherence WeakDiagSpace weakDiagCounterSpace
        (closedReduction FF) x)⁻¹
  monotone_approach FF GG hFG A := by
    let _ := weakDiagCounterSpace
    refine iSup₂_le fun x hx ↦ le_iSup₂_of_le x hx (ENNReal.inv_le_inv' ?_)
    rw [adherence_def, adherence_def]
    refine le_iInf₂ fun G hG ↦ iInf₂_le G (fun S hS U hU ↦ hG hS _ ?_)
    rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
    exact mem_closedReduction_iff.mpr ⟨s, hFG hs, rfl⟩

private lemma exists_mem_ultrafilter_of_finset_mem {α : Type*} (U : Ultrafilter α) (S : Finset α)
    (hS : (↑S : Set α) ∈ U) :
    ∃ y ∈ S, (U : Filter α) = pure y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty] at hS
    exact False.elim (U.empty_notMem hS)
  | insert a S' _ ih =>
    rw [Finset.coe_insert, Set.insert_eq] at hS
    rcases Ultrafilter.union_mem_iff.mp hS with haU | hS'U
    · refine ⟨a, Finset.mem_insert_self a S', ?_⟩
      refine le_antisymm (Filter.le_pure_iff.mpr haU) fun s hsU ↦ by_contra fun hns ↦ ?_
      have hemp : ({a} ∩ s : Set α) = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr hns)
      exact U.empty_notMem (hemp ▸ Filter.inter_mem haU hsU)
    · rcases ih hS'U with ⟨y, hyS', hUy⟩
      exact ⟨y, Finset.mem_insert_of_mem hyS', hUy⟩

private lemma exists_mem_adherence_eq_zero_of_finite_meshes
    {FF : Filter (ClosedSubsets (@PreconvergenceApproachSpace.reflection WeakDiagSpace
      weakDiagCounterSpace))}
    {K : Set WeakDiagSpace} (hKfin : K.Finite)
    (hKmesh : ∀ U ∈ closedReduction FF, (K ∩ U).Nonempty) :
    ∃ y ∈ K, @PreconvergenceApproachSpace.adherence WeakDiagSpace weakDiagCounterSpace
      (closedReduction FF) y = 0 := by
  let _ := weakDiagCounterSpace
  have hBasis := @isBasis_closedReduction WeakDiagSpace
    (@PreconvergenceApproachSpace.reflection WeakDiagSpace weakDiagCounterSpace) FF
  have hne : (Filter.generate (closedReduction FF) ⊓ 𝓟 K).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    rcases Filter.mem_generate_iff.mp hU with ⟨T, hTsub, hTfin, hTs⟩
    obtain ⟨F, rfl⟩ := hTfin.exists_finset_coe
    have hEx : ∀ G : Finset (Set WeakDiagSpace),
        (↑G : Set (Set WeakDiagSpace)) ⊆ closedReduction FF →
        ∃ V ∈ closedReduction FF, V ⊆ ⋂₀ (↑G : Set (Set WeakDiagSpace)) := by
      intro G
      induction G using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨⋃₀ (((↑) : ClosedSubsets (@PreconvergenceApproachSpace.reflection WeakDiagSpace
            weakDiagCounterSpace) → Set WeakDiagSpace) '' Set.univ),
          mem_closedReduction_iff.mpr ⟨Set.univ, Filter.univ_mem, rfl⟩,
          fun _ _ ↦ by simp⟩
      | insert W T' _ ih =>
        intro hFsub
        rcases ih fun V hV ↦ hFsub (Finset.mem_insert_of_mem hV) with ⟨V₁, hV₁, hV₁sub⟩
        rcases hBasis.inter (hFsub (Finset.mem_insert_self W T')) hV₁ with ⟨V₂, hV₂, hV₂sub⟩
        refine ⟨V₂, hV₂, ?_⟩
        rw [Finset.coe_insert, Set.sInter_insert]
        exact Set.subset_inter (fun y hy ↦ (hV₂sub hy).1) fun y hy ↦ hV₁sub (hV₂sub hy).2
    rcases hEx F hTsub with ⟨V, hV, hVsub⟩
    rcases hKmesh V hV with ⟨y, hyK, hyV⟩
    exact ⟨y, hTs (hVsub hyV), hyK⟩
  rcases Ultrafilter.exists_le (Filter.generate (closedReduction FF) ⊓ 𝓟 K) with ⟨U, hU⟩
  have hUK : K ∈ U := Filter.le_principal_iff.mp (hU.trans inf_le_right)
  have hUfin : (↑hKfin.toFinset : Set WeakDiagSpace) ∈ U := by
    rwa [Set.Finite.coe_toFinset]
  rcases exists_mem_ultrafilter_of_finset_mem U hKfin.toFinset hUfin with ⟨y, hyFin, hUy⟩
  have hyK : y ∈ K := hKfin.mem_toFinset.mp hyFin
  refine ⟨y, hyK, le_antisymm ?_ bot_le⟩
  rw [adherence_def]
  refine (iInf₂_le (pure y) fun S hS V hV ↦ ?_).trans (weakDiagApproach_le_pure le_rfl).le
  have hVgen : V ∈ Filter.generate (closedReduction FF) := Filter.mem_generate_of_mem hV
  have hVy : y ∈ V := by
    have hVU : V ∈ (U : Filter WeakDiagSpace) := (hU.trans inf_le_left) hVgen
    rw [hUy] at hVU
    exact Filter.mem_pure.mp hVU
  exact ⟨y, Filter.mem_pure.mp hS, hVy⟩

private lemma weakDiagUKRefl_branch_of_cofinite_row
    {𝔇 : Set (Filter (ClosedSubsets (@PreconvergenceApproachSpace.reflection WeakDiagSpace
      weakDiagCounterSpace)))}
    {A : ClosedSubsets (@PreconvergenceApproachSpace.reflection WeakDiagSpace
      weakDiagCounterSpace)}
    {G : Filter WeakDiagSpace}
    (hGmesh : Set.Meshes G.sets (closedReduction (sSup 𝔇)))
    (hex_mem : ∀ S : Set WeakDiagSpace,
      (∀ 𝒜 ∈ sSup 𝔇, (S ∩ ⋃₀ (((↑) : ClosedSubsets _ → Set WeakDiagSpace) '' 𝒜)).Nonempty) →
      ∃ FF ∈ 𝔇, ∀ 𝒜 ∈ FF,
        (S ∩ ⋃₀ (((↑) : ClosedSubsets _ → Set WeakDiagSpace) '' 𝒜)).Nonempty)
    (hpure_branch : ∀ y ∈ (A : Set WeakDiagSpace)ᶜ,
      (∀ 𝒜 ∈ sSup 𝔇, (({y} : Set WeakDiagSpace) ∩
        ⋃₀ (((↑) : ClosedSubsets _ → Set WeakDiagSpace) '' 𝒜)).Nonempty) →
      (@PreconvergenceApproachSpace.adherence WeakDiagSpace weakDiagCounterSpace
        (closedReduction (sSup 𝔇)) y)⁻¹ ≤
        ⨆ FF ∈ 𝔇, @approach _ weakDiagUKReflSpace FF A)
    {z₀ : WeakDiagSpace} (hz₀Ac : z₀ ∈ (A : Set WeakDiagSpace)ᶜ)
    {f : ℕ → WeakDiagSpace} (hf : Function.Injective f)
    {c : ℝ≥0∞}
    (hfin : ((A : Set WeakDiagSpace) ∩ Set.range f).Finite)
    (hGlim : G ≤ pure z₀ ⊔ Filter.map f Filter.cofinite)
    (halpha_ge : ∀ H : Filter WeakDiagSpace, ¬ H ≤ pure z₀ →
      c ≤ weakDiagApproach H z₀)
    (hadh_le : ∀ FF : Filter (ClosedSubsets (@PreconvergenceApproachSpace.reflection WeakDiagSpace
      weakDiagCounterSpace)),
      Set.Meshes (Filter.map f Filter.cofinite).sets (closedReduction FF) →
      @PreconvergenceApproachSpace.adherence WeakDiagSpace weakDiagCounterSpace
        (closedReduction FF) z₀ ≤ c) :
    (@PreconvergenceApproachSpace.adherence WeakDiagSpace weakDiagCounterSpace
      (closedReduction (sSup 𝔇)) z₀)⁻¹ ≤
      ⨆ FF ∈ 𝔇, @approach _ weakDiagUKReflSpace FF A := by
  let _ := weakDiagCounterSpace
  let _ := weakDiagUKReflSpace
  by_cases hx_all : ∀ 𝒜 ∈ sSup 𝔇, (({z₀} : Set WeakDiagSpace) ∩
      ⋃₀ (((↑) : ClosedSubsets _ → Set WeakDiagSpace) '' 𝒜)).Nonempty
  · exact hpure_branch z₀ hz₀Ac hx_all
  have hα_ge : c ≤ @PreconvergenceApproachSpace.adherence WeakDiagSpace weakDiagCounterSpace
      (closedReduction (sSup 𝔇)) z₀ := by
    rw [adherence_def]
    refine le_iInf₂ fun H hH ↦ ?_
    by_cases hHpure : H ≤ pure z₀
    · exfalso
      apply hx_all
      intro 𝒜 h𝒜
      have hU : ⋃₀ (((↑) : ClosedSubsets _ → Set WeakDiagSpace) '' 𝒜) ∈
          closedReduction (sSup 𝔇) :=
        mem_closedReduction_iff.mpr ⟨𝒜, h𝒜, rfl⟩
      rcases hH (a := {z₀}) (hHpure (Filter.mem_pure.mpr rfl)) _ hU with ⟨y, hyz₀, hyU⟩
      exact ⟨z₀, rfl, Set.mem_singleton_iff.mp hyz₀ ▸ hyU⟩
    · exact halpha_ge H hHpure
  let S_A : Set WeakDiagSpace := {z₀} ∪ (Set.range f \ (A : Set WeakDiagSpace))
  have hSA_sub : S_A ⊆ (A : Set WeakDiagSpace)ᶜ := by
    rintro y (rfl | ⟨_, hyA⟩)
    · exact hz₀Ac
    · exact hyA
  have hSA_mem : S_A ∈ pure z₀ ⊔ Filter.map f Filter.cofinite := by
    rw [Filter.mem_sup]
    refine ⟨Filter.mem_pure.mpr (Or.inl rfl), ?_⟩
    rw [Filter.mem_map, Filter.mem_cofinite]
    have hsub : (f ⁻¹' S_A)ᶜ ⊆ f ⁻¹' ((A : Set WeakDiagSpace) ∩ Set.range f) := by
      intro j hj
      by_cases hjA : f j ∈ (A : Set WeakDiagSpace)
      · exact ⟨hjA, ⟨j, rfl⟩⟩
      · exact False.elim (hj (Or.inr ⟨⟨j, rfl⟩, hjA⟩))
    exact (hfin.preimage hf.injOn).subset hsub
  have hSA_all : ∀ 𝒜 ∈ sSup 𝔇,
      (S_A ∩ ⋃₀ (((↑) : ClosedSubsets _ → Set WeakDiagSpace) '' 𝒜)).Nonempty := by
    intro 𝒜 h𝒜
    have hU : ⋃₀ (((↑) : ClosedSubsets _ → Set WeakDiagSpace) '' 𝒜) ∈
        closedReduction (sSup 𝔇) :=
      mem_closedReduction_iff.mpr ⟨𝒜, h𝒜, rfl⟩
    exact hGmesh (hGlim hSA_mem) _ hU
  rcases hex_mem S_A hSA_all with ⟨FF, hFF, hFFSA⟩
  refine (ENNReal.inv_le_inv' hα_ge).trans (le_trans ?_ (le_iSup₂_of_le FF hFF le_rfl))
  by_cases hmesh_f : Set.Meshes (Filter.map f Filter.cofinite).sets (closedReduction FF)
  · exact (ENNReal.inv_le_inv' (hadh_le FF hmesh_f)).trans (le_iSup₂_of_le z₀ hz₀Ac le_rfl)
  · simp only [Set.meshes_iff, not_forall, Set.not_nonempty_iff_eq_empty] at hmesh_f
    rcases hmesh_f with ⟨T, hTf, U₀, hU₀, hdisj⟩
    have hTf' : T ∈ Filter.map f Filter.cofinite := hTf
    rw [Filter.mem_map, Filter.mem_cofinite] at hTf'
    have hKfin : (S_A ∩ U₀).Finite := by
      have hsub : S_A ∩ U₀ ⊆ {z₀} ∪ (f '' (f ⁻¹' T)ᶜ) := by
        rintro y ⟨rfl | ⟨⟨j, rfl⟩, _⟩, hyU₀⟩
        · exact Or.inl rfl
        · right
          refine ⟨j, fun hjT ↦ ?_, rfl⟩
          have hmem : f j ∈ T ∩ U₀ := ⟨hjT, hyU₀⟩
          rw [hdisj] at hmem
          exact hmem
      exact ((Set.finite_singleton z₀).union (hTf'.image f)).subset hsub
    have hKmesh : ∀ U ∈ closedReduction FF, ((S_A ∩ U₀) ∩ U).Nonempty := by
      intro U hU
      rcases (isBasis_closedReduction FF).inter hU₀ hU with ⟨V, hV, hVsub⟩
      rcases mem_closedReduction_iff.mp hV with ⟨𝒜, h𝒜FF, rfl⟩
      rcases hFFSA 𝒜 h𝒜FF with ⟨y, hySA, hyV⟩
      exact ⟨y, ⟨hySA, (hVsub hyV).1⟩, (hVsub hyV).2⟩
    rcases exists_mem_adherence_eq_zero_of_finite_meshes hKfin hKmesh with ⟨y, ⟨hySA, _⟩, hy0⟩
    have hy_top : (@PreconvergenceApproachSpace.adherence WeakDiagSpace weakDiagCounterSpace
        (closedReduction FF) y)⁻¹ = ⊤ := by
      rw [hy0, ENNReal.inv_zero]
    exact le_top.trans (hy_top ▸ le_iSup₂_of_le y (hSA_sub hySA) le_rfl)

private lemma isPreApproach_weakDiagUKReflSpace :
    @PreconvergenceApproachSpace.IsPreApproach _ weakDiagUKReflSpace := by
  let _ := weakDiagCounterSpace
  let _ := weakDiagUKReflSpace
  have hcent : @PreconvergenceApproachSpace.IsCentered _ weakDiagUKReflSpace := by
    refine ⟨fun A ↦ ?_⟩
    dsimp only [approach, weakDiagUKReflSpace]
    rw [ENNReal.iSup_eq_zero]
    intro x
    rw [ENNReal.iSup_eq_zero]
    intro hxAc
    rw [ENNReal.inv_eq_zero, adherence_def]
    refine le_antisymm le_top (le_iInf₂ fun G hG ↦ ?_)
    have hAmem : (A : Set WeakDiagSpace) ∈ closedReduction (pure A) := by
      refine mem_closedReduction_iff.mpr ⟨{A}, Filter.mem_pure.mpr rfl, ?_⟩
      ext y
      simp only [Set.mem_sUnion, Set.mem_image, Set.mem_singleton_iff, exists_eq_left,
        exists_eq_left']
    have hAG : (A : Set WeakDiagSpace) ∈ G.grill := (Set.meshes_filter_iff.mp hG) hAmem
    change ⊤ ≤ weakDiagApproach G x
    rw [weakDiagApproach_eq_top_of_not_lt fun hlt ↦ hxAc (A.2 hAG hlt)]
  refine @PreconvergenceApproachSpace.IsPreApproach.mk _ weakDiagUKReflSpace hcent fun 𝔇 A ↦ ?_
  refine le_antisymm ?_
    (iSup₂_le fun FF hFF ↦ weakDiagUKReflSpace.monotone_approach (le_sSup hFF) A)
  refine iSup₂_le fun x hxAc ↦ ?_
  set α : ℝ≥0∞ := @PreconvergenceApproachSpace.adherence WeakDiagSpace weakDiagCounterSpace
    (closedReduction (sSup 𝔇)) x
  by_cases hαtop : α = ⊤
  · rw [hαtop, ENNReal.inv_top]
    exact bot_le
  have hexG : ∃ G : Filter WeakDiagSpace,
      Set.Meshes G.sets (closedReduction (sSup 𝔇)) ∧ weakDiagApproach G x < ⊤ := by
    by_contra hall
    simp only [not_exists, not_and] at hall
    have htop : α = ⊤ := by
      dsimp only [α]
      rw [adherence_def]
      refine le_antisymm le_top (le_iInf₂ fun G hG ↦ ?_)
      change ⊤ ≤ weakDiagApproach G x
      rw [weakDiagApproach_eq_top_of_not_lt (hall G hG)]
    exact hαtop htop
  rcases hexG with ⟨G, hGmesh, hGx⟩
  have hex_mem : ∀ S : Set WeakDiagSpace,
      (∀ 𝒜 ∈ sSup 𝔇, (S ∩ ⋃₀ (((↑) : ClosedSubsets _ → Set WeakDiagSpace) '' 𝒜)).Nonempty) →
      ∃ FF ∈ 𝔇, ∀ 𝒜 ∈ FF,
        (S ∩ ⋃₀ (((↑) : ClosedSubsets _ → Set WeakDiagSpace) '' 𝒜)).Nonempty := by
    intro S hSall
    let ℋ : Set (ClosedSubsets (@PreconvergenceApproachSpace.reflection WeakDiagSpace
        weakDiagCounterSpace)) :=
      {C | (S ∩ (C : Set WeakDiagSpace)).Nonempty}
    have hHc : ℋᶜ ∉ sSup 𝔇 := by
      intro hmem
      rcases hSall ℋᶜ hmem with ⟨y, hyS, _, ⟨C, hCHc, rfl⟩, hyC⟩
      exact hCHc ⟨y, hyS, hyC⟩
    have hexF : ∃ FF ∈ 𝔇, ℋᶜ ∉ FF := by
      by_contra hall
      push Not at hall
      exact hHc (Filter.mem_sSup.mpr hall)
    rcases hexF with ⟨FF, hFF, hHcFF⟩
    refine ⟨FF, hFF, fun 𝒜 h𝒜FF ↦ ?_⟩
    by_contra hemp
    apply hHcFF
    refine Filter.mem_of_superset h𝒜FF fun C hC𝒜 hCH ↦ ?_
    rcases hCH with ⟨y, hyS, hyC⟩
    exact hemp ⟨y, hyS, Set.mem_sUnion.mpr ⟨(C : Set WeakDiagSpace), ⟨C, hC𝒜, rfl⟩, hyC⟩⟩
  have hpure_branch : ∀ y ∈ (A : Set WeakDiagSpace)ᶜ,
      (∀ 𝒜 ∈ sSup 𝔇, (({y} : Set WeakDiagSpace) ∩
        ⋃₀ (((↑) : ClosedSubsets _ → Set WeakDiagSpace) '' 𝒜)).Nonempty) →
      (@PreconvergenceApproachSpace.adherence WeakDiagSpace weakDiagCounterSpace
        (closedReduction (sSup 𝔇)) y)⁻¹ ≤
        ⨆ FF ∈ 𝔇, @approach _ weakDiagUKReflSpace FF A := by
    intro y hyAc hy_all
    rcases hex_mem {y} hy_all with ⟨FF, hFF, hFFy⟩
    have hadh0 : @PreconvergenceApproachSpace.adherence WeakDiagSpace weakDiagCounterSpace
        (closedReduction FF) y = 0 := by
      rw [adherence_def]
      refine le_antisymm ?_ bot_le
      refine (iInf₂_le (pure y) fun S hS U hU ↦ ?_).trans (weakDiagApproach_le_pure le_rfl).le
      rcases mem_closedReduction_iff.mp hU with ⟨𝒜, h𝒜FF, rfl⟩
      rcases hFFy 𝒜 h𝒜FF with ⟨z, hzy, hzU⟩
      rw [Set.mem_singleton_iff.mp hzy] at hzU
      exact ⟨y, Filter.mem_pure.mp hS, hzU⟩
    have hinv_top : (@PreconvergenceApproachSpace.adherence WeakDiagSpace weakDiagCounterSpace
        (closedReduction FF) y)⁻¹ = ⊤ := by
      rw [hadh0, ENNReal.inv_zero]
    exact le_top.trans (hinv_top ▸ le_iSup₂_of_le FF hFF (le_iSup₂_of_le y hyAc le_rfl))
  rcases (weakDiagApproach_lt_top_iff G x).mp hGx with hGpure | ⟨rfl, hGtop⟩ | ⟨k, rfl, hGk⟩
  · refine hpure_branch x hxAc fun 𝒜 h𝒜 ↦ ?_
    have hU : ⋃₀ (((↑) : ClosedSubsets _ → Set WeakDiagSpace) '' 𝒜) ∈
        closedReduction (sSup 𝔇) :=
      mem_closedReduction_iff.mpr ⟨𝒜, h𝒜, rfl⟩
    rcases hGmesh (a := {x}) (hGpure (Filter.mem_pure.mpr rfl)) _ hU with ⟨y, hyx, hyU⟩
    exact ⟨x, rfl, Set.mem_singleton_iff.mp hyx ▸ hyU⟩
  · refine weakDiagUKRefl_branch_of_cofinite_row (c := 1) hGmesh hex_mem hpure_branch hxAc
      wdMid_injective (wdTop_notMem_of_isClosed_reflection A.2 hxAc) hGtop ?_ ?_
    · intro H hHpure
      by_cases hHlim : H ≤ wdTopLim
      · rw [weakDiagApproach_top_of_le hHpure hHlim]
      · rw [weakDiagApproach_eq_top_of_not_lt fun hlt ↦ ?_]
        · exact le_top
        · rcases (weakDiagApproach_lt_top_iff H wdTop).mp hlt with hp | ⟨_, ht⟩ | ⟨j, hj, _⟩
          · exact hHpure hp
          · exact hHlim ht
          · cases hj
    · intro FF hmesh
      rw [adherence_def]
      refine (iInf₂_le wdTopFilter hmesh).trans ?_
      change weakDiagApproach wdTopFilter wdTop ≤ 1
      by_cases hp : wdTopFilter ≤ pure wdTop
      · rw [weakDiagApproach_le_pure hp]
        exact zero_le_one
      · rw [weakDiagApproach_top_of_le hp le_sup_right]
  · refine weakDiagUKRefl_branch_of_cofinite_row (c := (k : ℝ≥0∞) + 1) hGmesh hex_mem
      hpure_branch hxAc (wdBot_injective k) (wdMid_notMem_of_isClosed_reflection A.2 hxAc)
      hGk ?_ ?_
    · intro H hHpure
      by_cases hHlim : H ≤ wdRowLim k
      · rw [weakDiagApproach_mid_of_le k hHpure hHlim]
      · rw [weakDiagApproach_eq_top_of_not_lt fun hlt ↦ ?_]
        · exact le_top
        · rcases (weakDiagApproach_lt_top_iff H (wdMid k)).mp hlt with hp | ⟨h1, _⟩ | ⟨j, hkj, hj⟩
          · exact hHpure hp
          · cases h1
          · cases hkj
            exact hHlim hj
    · intro FF hmesh
      rw [adherence_def]
      refine (iInf₂_le (wdRowFilter k) hmesh).trans ?_
      change weakDiagApproach (wdRowFilter k) (wdMid k) ≤ (k : ℝ≥0∞) + 1
      by_cases hp : wdRowFilter k ≤ pure (wdMid k)
      · rw [weakDiagApproach_le_pure hp]
        exact bot_le
      · rw [weakDiagApproach_mid_of_le k hp le_sup_right]

private def wdCol (m : ℕ) : Set WeakDiagSpace :=
  {z : WeakDiagSpace | ∃ k : ℕ, z = wdBot k m}

private lemma isClosed_reflection_wdCol (m : ℕ) :
    FilterConvergence.IsClosed (@PreconvergenceApproachSpace.reflection WeakDiagSpace
      weakDiagCounterSpace) (wdCol m) := by
  intro G hG z hz
  rw [mem_reflection_iff] at hz
  change weakDiagApproach G z < ⊤ at hz
  rcases (weakDiagApproach_lt_top_iff G z).mp hz with hp | ⟨rfl, hGtop⟩ | ⟨k, rfl, hGk⟩
  · rcases hG {z} (hp (Filter.mem_pure.mpr rfl)) with ⟨y, hyz, hycol⟩
    exact Set.mem_singleton_iff.mp hyz ▸ hycol
  · exfalso
    have hmem : wdMidRange ∪ {wdTop} ∈ wdTopLim := by
      rw [wdTopLim, Filter.mem_sup]
      exact ⟨Or.inr rfl, Filter.mem_of_superset wdMidRange_mem_wdTopFilter Set.subset_union_left⟩
    rcases hG (wdMidRange ∪ {wdTop}) (hGtop hmem) with ⟨y, hy1, ⟨k, hy2⟩⟩
    rw [hy2] at hy1
    rcases hy1 with ⟨j, hj⟩ | hj
    · cases hj
    · cases hj
  · exfalso
    let S : Set WeakDiagSpace := {wdMid k} ∪ {wdBot k n | n ≠ m}
    have hS : S ∈ wdRowLim k := by
      rw [wdRowLim, Filter.mem_sup]
      refine ⟨Or.inl rfl, ?_⟩
      rw [wdRowFilter, Filter.mem_map, Filter.mem_cofinite]
      have hsub : ((wdBot k) ⁻¹' S)ᶜ ⊆ {m} := by
        intro n hn
        by_contra hnm
        exact hn (Or.inr ⟨n, hnm, rfl⟩)
      exact (Set.finite_singleton m).subset hsub
    rcases hG S (hGk hS) with ⟨y, hyS, ⟨j, hycol⟩⟩
    rw [hycol] at hyS
    rcases hyS with h1 | ⟨n, hnm, h2⟩
    · cases h1
    · cases h2
      exact hnm rfl

private def wdClosedCol (m : ℕ) :
    ClosedSubsets (@PreconvergenceApproachSpace.reflection WeakDiagSpace weakDiagCounterSpace) :=
  ⟨wdCol m, isClosed_reflection_wdCol m⟩

private noncomputable def wdTailFilter :
    Filter (ClosedSubsets (@PreconvergenceApproachSpace.reflection WeakDiagSpace
      weakDiagCounterSpace)) :=
  Filter.map wdClosedCol Filter.atTop

private def wdTailUnion (M : ℕ) : Set WeakDiagSpace :=
  {z : WeakDiagSpace | ∃ k m : ℕ, M ≤ m ∧ z = wdBot k m}

private lemma wdTailUnion_mem_closedReduction (M : ℕ) :
    wdTailUnion M ∈ closedReduction wdTailFilter := by
  refine mem_closedReduction_iff.mpr ⟨wdClosedCol '' {m : ℕ | M ≤ m}, ?_, ?_⟩
  · rw [wdTailFilter, Filter.mem_map]
    exact Filter.mem_of_superset (Filter.mem_atTop M) fun m hm ↦ ⟨m, hm, rfl⟩
  · ext z
    simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and, wdTailUnion,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨m, hm, k, hz⟩ ↦ ⟨k, m, hm, hz⟩, fun ⟨k, m, hm, hz⟩ ↦ ⟨m, hm, k, hz⟩⟩

private lemma exists_wdTailUnion_subset {U : Set WeakDiagSpace}
    (hU : U ∈ closedReduction wdTailFilter) :
    ∃ M : ℕ, wdTailUnion M ⊆ U := by
  rcases mem_closedReduction_iff.mp hU with ⟨s, hs, rfl⟩
  rw [wdTailFilter, Filter.mem_map, Filter.mem_atTop_sets] at hs
  rcases hs with ⟨M, hM⟩
  refine ⟨M, fun z ⟨k, m, hm, hz⟩ ↦ ?_⟩
  exact Set.mem_sUnion.mpr
    ⟨(wdClosedCol m : Set WeakDiagSpace), ⟨wdClosedCol m, hM m hm, rfl⟩, ⟨k, hz⟩⟩

private lemma adherenceFamily_wdTailFilter_eq :
    adherenceFamily (@PreconvergenceApproachSpace.reflection WeakDiagSpace weakDiagCounterSpace)
      (closedReduction wdTailFilter) = wdMidRange := by
  ext z
  simp only [mem_adherenceFamily_iff, mem_reflection_iff, wdMidRange, Set.mem_range]
  change (∃ G, Set.Meshes G.sets (closedReduction wdTailFilter) ∧ weakDiagApproach G z < ⊤) ↔ _
  constructor
  · rintro ⟨G, hMesh, hzG⟩
    rcases (weakDiagApproach_lt_top_iff G z).mp hzG with hp | ⟨rfl, hGtop⟩ | ⟨k, rfl, _⟩
    · exfalso
      rcases z with ⟨⟩ | k | ⟨k, m₀⟩
      · have h0 := wdTailUnion_mem_closedReduction 0
        rcases hMesh (a := {wdTop}) (hp (Filter.mem_pure.mpr rfl)) _ h0 with
          ⟨y, hytop, k, m, _, hybot⟩
        rw [Set.mem_singleton_iff.mp hytop] at hybot
        cases hybot
      · have h0 := wdTailUnion_mem_closedReduction 0
        rcases hMesh (a := {wdMid k}) (hp (Filter.mem_pure.mpr rfl)) _ h0 with
          ⟨y, hymid, j, m, _, hybot⟩
        rw [Set.mem_singleton_iff.mp hymid] at hybot
        cases hybot
      · have h1 := wdTailUnion_mem_closedReduction (m₀ + 1)
        rcases hMesh (a := {wdBot k m₀}) (hp (Filter.mem_pure.mpr rfl)) _ h1 with
          ⟨y, hy1, j, m, hm, hy2⟩
        rw [Set.mem_singleton_iff.mp hy1] at hy2
        cases hy2
        omega
    · exfalso
      have hmem : wdMidRange ∪ {wdTop} ∈ wdTopLim := by
        rw [wdTopLim, Filter.mem_sup]
        exact ⟨Or.inr rfl, Filter.mem_of_superset wdMidRange_mem_wdTopFilter Set.subset_union_left⟩
      rcases hMesh (hGtop hmem) _ (wdTailUnion_mem_closedReduction 0) with ⟨y, hy1, k, m, _, hy2⟩
      rw [hy2] at hy1
      rcases hy1 with ⟨j, hj⟩ | hj
      · cases hj
      · cases hj
    · exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨wdRowFilter k, fun S hS U hU ↦ ?_, ?_⟩
    · rcases exists_wdTailUnion_subset hU with ⟨M, hMU⟩
      have hS' : S ∈ wdRowFilter k := hS
      rw [wdRowFilter, Filter.mem_map, Filter.mem_cofinite] at hS'
      have hsub : ((wdBot k) ⁻¹' S)ᶜ ∪ {m : ℕ | m < M} ≠ Set.univ := by
        intro huniv
        exact Set.infinite_univ (huniv ▸ hS'.union (Set.finite_lt_nat M))
      have hex : ∃ m : ℕ, m ∉ ((wdBot k) ⁻¹' S)ᶜ ∪ {m : ℕ | m < M} := by
        by_contra hall
        push Not at hall
        apply hsub
        ext m
        exact ⟨fun _ ↦ trivial, fun _ ↦ hall m⟩
      rcases hex with ⟨m, hm⟩
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, not_not, Set.mem_ofPred_eq,
        not_or, not_lt] at hm
      exact ⟨wdBot k m, hm.1, hMU ⟨k, m, hm.2, rfl⟩⟩
    · by_cases hp : wdRowFilter k ≤ pure (wdMid k)
      · rw [weakDiagApproach_le_pure hp]
        exact ENNReal.zero_lt_top
      · rw [weakDiagApproach_mid_of_le k hp le_sup_right]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top k, ENNReal.one_lt_top⟩

private lemma not_isClosed_reflection_wdMidRange :
    ¬ FilterConvergence.IsClosed (@PreconvergenceApproachSpace.reflection WeakDiagSpace
      weakDiagCounterSpace) wdMidRange := by
  intro hcl
  have hne : wdTopFilter.NeBot := Filter.map_neBot
  have hinf : wdTopFilter ⊓ 𝓟 wdMidRange = wdTopFilter :=
    inf_of_le_left (Filter.le_principal_iff.mpr wdMidRange_mem_wdTopFilter)
  have hmem : wdMidRange ∈ wdTopLim.grill := by
    refine Filter.grill_mono_filter (le_sup_right : wdTopFilter ≤ wdTopLim) ?_
    rw [Filter.mem_grill_iff_inf_principal_neBot, hinf]
    exact hne
  have hlim : wdTop ∈ @PreconvergenceApproachSpace.reflection WeakDiagSpace
      weakDiagCounterSpace wdTopLim := by
    rw [mem_reflection_iff]
    change weakDiagApproach wdTopLim wdTop < ⊤
    by_cases hp : wdTopLim ≤ pure wdTop
    · rw [weakDiagApproach_le_pure hp]
      exact ENNReal.zero_lt_top
    · rw [weakDiagApproach_top_of_le hp le_rfl]
      exact ENNReal.one_lt_top
  rcases hcl hmem hlim with ⟨k, hk⟩
  cases hk

/-- Counterexample to Theorem `thm:weakdiagwhenuKpreapp`
(`CapHyperforsubmissionArXiV.tex`, lines 1265–1297): there exist a type $X$, a genuine
approach space structure $\lambda$ on $X$ (`IsApproach`), a pre-approach space structure
$\lambda_{uK}^{\mathrm{refl}}$ on $\mathcal{C}_{r(\lambda)}$ whose convergence distance is
$\lambda_{uK}^{\mathrm{refl}}(\mathfrak{F})(A) = \bigvee_{x \in A^c}
(\alpha_\lambda(\mathrm{rdc}\,\mathfrak{F})(x))^{-1}$, and a filter $\mathfrak{F}$ on
$\mathcal{C}_{r(\lambda)}$ such that $\mathrm{adh}_{r(\lambda)}(\mathrm{rdc}\,\mathfrak{F})$ is
not $r(\lambda)$-closed (hence does not define a point of $\mathcal{C}_{r(\lambda)}$ at which
$\mathfrak{F}$-diagonality could hold). -/
theorem thm_weakdiagwhenuKpreapp_counterexample :
    ∃ (X : Type) (inst : PreconvergenceApproachSpace X)
      (_ : @PreconvergenceApproachSpace.IsApproach X inst)
      (uKRefl : PreconvergenceApproachSpace
        (ClosedSubsets (@PreconvergenceApproachSpace.reflection X inst)))
      (_ : @PreconvergenceApproachSpace.IsPreApproach _ uKRefl)
      (FF : Filter (ClosedSubsets (@PreconvergenceApproachSpace.reflection X inst))),
      (∀ (GG : Filter (ClosedSubsets (@PreconvergenceApproachSpace.reflection X inst)))
        (A : ClosedSubsets (@PreconvergenceApproachSpace.reflection X inst)),
        @PreconvergenceApproachSpace.approach _ uKRefl GG A =
          ⨆ x ∈ (A : Set X)ᶜ,
            (@PreconvergenceApproachSpace.adherence X inst (closedReduction GG) x)⁻¹) ∧
      ¬ FilterConvergence.IsClosed (@PreconvergenceApproachSpace.reflection X inst)
        (adherenceFamily (@PreconvergenceApproachSpace.reflection X inst)
          (closedReduction FF)) := by
  refine ⟨WeakDiagSpace, weakDiagCounterSpace, isApproach_weakDiagCounterSpace,
    weakDiagUKReflSpace, isPreApproach_weakDiagUKReflSpace, wdTailFilter,
    fun _ _ ↦ rfl, ?_⟩
  rw [adherenceFamily_wdTailFilter_eq]
  exact not_isClosed_reflection_wdMidRange

end CounterexampleThree

section CounterexampleFourAndFive

/-- Counterexample to the literal saturated grill equivalence in Lemma `lem:grillrdc`
(`CapHyperforsubmissionArXiV.tex`, lines 378–382): on $\mathbb{N}$ with the discrete topology
(where $\emptyset \in \mathcal{C}_{\mathbb{N}}$), the erected filter
$\mathfrak{F} = e^\natural(\{0\}^\uparrow) \neq \{\emptyset\}^\uparrow$ is a proper saturated
filter and $\mathcal{H} = e(\{1\})$ is a saturated subset of $\mathcal{C}_{\mathbb{N}}$ satisfying
$\mathcal{H} \in \mathfrak{F}^\#$, yet $\mathrm{rdc}\,\mathcal{H} \notin
(\mathrm{rdc}\,\mathfrak{F})^\#$. -/
theorem lem_grillrdc_saturated_counterexample :
    ∃ (X : Type) (τ : TopologicalSpace X)
      (FF : Filter (ClosedSubsets (@FilterConvergence.topologicalLimit X τ)))
      (H : Set (ClosedSubsets (@FilterConvergence.topologicalLimit X τ))),
      FF.NeBot ∧
      IsSaturatedFilter FF ∧
      IsSaturatedSet H ∧
      H ∈ FF.grill ∧
      ⋃₀ (((↑) : ClosedSubsets (@FilterConvergence.topologicalLimit X τ) → Set X) '' H) ∉
        Set.grill (closedReduction FF) := by
  let τ : TopologicalSpace ℕ := ⊥
  let L := @FilterConvergence.topologicalLimit ℕ τ
  let FF : Filter (ClosedSubsets L) := erectedFilter L (pure 0)
  let H : Set (ClosedSubsets L) := erectedSet L {1}
  have hNeBot : FF.NeBot := by
    refine Filter.neBot_iff.mpr fun hbot ↦ ?_
    have hemp : (∅ : Set (ClosedSubsets L)) ∈ FF := by
      rw [hbot]
      exact Filter.mem_bot
    rcases mem_erectedFilter_iff.mp hemp with ⟨A, _, hA⟩
    exact hA ((mem_erectedSet_iff (C := (⊥ : ClosedSubsets L))).mpr (Set.empty_subset A))
  have hGrill : H ∈ FF.grill := by
    intro s hs
    rcases mem_erectedFilter_iff.mp hs with ⟨A, _, hAs⟩
    exact ⟨⊥, hAs (mem_erectedSet_iff.mpr (Set.empty_subset A)),
      mem_erectedSet_iff.mpr (Set.empty_subset {1})⟩
  have hNotRdc :
      ⋃₀ (((↑) : ClosedSubsets L → Set ℕ) '' H) ∉ Set.grill (closedReduction FF) := by
    intro hmem
    have hU : ⋃₀ (((↑) : ClosedSubsets L → Set ℕ) '' erectedSet L {0}) ∈ closedReduction FF :=
      mem_closedReduction_iff.mpr
        ⟨erectedSet L {0}, mem_erectedFilter_iff.mpr ⟨{0}, rfl, Set.Subset.rfl⟩, rfl⟩
    rcases hmem _ hU with ⟨x, hxH, hxF⟩
    rcases Set.mem_sUnion.mp hxH with ⟨_, ⟨C₁, hC₁, rfl⟩, hx₁⟩
    rcases Set.mem_sUnion.mp hxF with ⟨_, ⟨C₂, hC₂, rfl⟩, hx₂⟩
    have h1 : x = 1 := hC₁ hx₁
    have h0 : x = 0 := hC₂ hx₂
    omega
  exact ⟨ℕ, τ, FF, H, hNeBot, isSaturatedFilter_erectedFilter L (pure 0),
    isSaturatedSet_erectedSet L {1}, hGrill, hNotRdc⟩

end CounterexampleFourAndFive

end

end Papers.arxiv_2602_12149
