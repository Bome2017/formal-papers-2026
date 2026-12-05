module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Lorenzetti, George Weiss, "The
   strong stability of the Perron-Frobenius semigroup and almost global attractivity",
   arXiv:2607.07331 (arXiv:2607.07331v1), https://arxiv.org/abs/2607.07331, DOI:
   https://doi.org/10.1016/j.sysconle.2025.106029. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.NonUniformStability
public import Papers.arxiv_2607_07331.PerronFrobenius

/-!
# Strong Stability of the Perron-Frobenius Semigroup and Almost Global Attractivity

This module formalizes Section 6 of Pietro Lorenzetti and George Weiss,
*"The strong stability of the Perron-Frobenius semigroup and almost global attractivity"*
(`arXiv:2607.07331v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_07331.isClosed_attractorNeighborhood`,
  `Papers.arxiv_2607_07331.isInvariantSet_attractorNeighborhood`,
  `Papers.arxiv_2607_07331.isAlmostGlobalAttractorInFiniteTime_attractorNeighborhood`
- `Papers.arxiv_2607_07331.escapeBeforeSet`, `Papers.arxiv_2607_07331.absorptionEscapeSet`,
  `Papers.arxiv_2607_07331.exceptionalSet`, `Papers.arxiv_2607_07331.absorptionDensitySet`
- `Papers.arxiv_2607_07331.almost_global_attractivity_or_escape_iff_stronglyStable`,
  `Papers.arxiv_2607_07331.not_isStronglyStable_perronFrobeniusSemigroup_neg_id_compl_zero`,
  `Papers.arxiv_2607_07331.isAlmostGlobalAttractor_iff_stronglyStable`

## Source correspondence

- `art165.tex` (`arXiv:2607.07331v1`), Section 6:
  - `\label{prop_L_e}`, `\label{eq:aGAS_ft}` (L969–988): `isClosed_attractorNeighborhood`,
    `isInvariantSet_attractorNeighborhood`,
    `isAlmostGlobalAttractorInFiniteTime_attractorNeighborhood`.
  - `\label{eq:N_e}` (L1031–1102): `escapeBeforeSet`, `absorptionEscapeSet`, `exceptionalSet`,
    `absorptionDensitySet`, `image_perronFrobeniusOp_absorptionDensitySet`,
    `dense_iUnion_absorptionDensitySet`, `measure_exceptionalSet_eq_zero_of_isStronglyStable`.
  - `\label{thm:main}`, `\label{eq:PF_str_st}` (L1013–1029):
    `almost_global_attractivity_or_escape_iff_stronglyStable`.
  - Remark at L1103–1111: `not_isStronglyStable_perronFrobeniusSemigroup_neg_id_compl_zero`.
  - `\label{cor:main}` (L1156–1167): `isAlmostGlobalAttractor_iff_stronglyStable`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_07331

open Filter Function Manifold MeasureTheory Metric Set TauCeti TauCeti.Semigroups ODE
open scoped ContDiff Manifold Topology ENNReal NNReal

section AttractorNeighborhood

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Every invariant set $\Lambda$ is contained in $\Lambda_\varepsilon$. -/
theorem subset_attractorNeighborhood {Λ : Set (EuclideanSpace ℝ (Fin n))}
    (hΛ : IsInvariantSet f Λ) (ε : ℝ) : Λ ⊆ attractorNeighborhood f Λ ε := fun _ hx ↦
  mem_attractorNeighborhood.mpr fun _ ht0 ht ↦ by
    rw [infEDist_zero_of_mem (hΛ.flow_mem hx ht0 ht)]; exact bot_le

/-- Monotonicity of $\Lambda_\varepsilon$ with respect to $\varepsilon$. -/
theorem attractorNeighborhood_mono (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    attractorNeighborhood f Λ ε₁ ⊆ attractorNeighborhood f Λ ε₂ := fun _ hx ↦
  mem_attractorNeighborhood.mpr fun t ht0 ht ↦
    (mem_attractorNeighborhood.mp hx t ht0 ht).trans (ENNReal.ofReal_le_ofReal hε)

private lemma continuous_infEDist_set (Λ : Set (EuclideanSpace ℝ (Fin n))) :
    Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ infEDist y Λ := by
  by_cases hΛ : Λ.Nonempty
  · have heq : (fun y ↦ infEDist y Λ) = fun y ↦ ENNReal.ofReal (infDist y Λ) :=
      funext fun _ ↦ (infEDist_eq_ofReal_iff hΛ infDist_nonneg).mpr rfl
    rw [heq]; exact ENNReal.continuous_ofReal.comp (continuous_infDist_pt Λ)
  · rw [Set.not_nonempty_iff_eq_empty.mp hΛ]; simp only [infEDist_empty]; exact continuous_const

/-- For $f \in C^1(\mathbb{R}^n; \mathbb{R}^n)$, $\Lambda_\varepsilon$ is closed. -/
theorem isClosed_attractorNeighborhood (hf : ContDiff ℝ 1 f) (Λ : Set (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) : IsClosed (attractorNeighborhood f Λ ε) := by
  have hrep : attractorNeighborhood f Λ ε = ⋂ (t : ℝ) (_ : 0 ≤ t),
      (flowDomainSlice f t ∩ (flow f t) ⁻¹' {y | ENNReal.ofReal ε < infEDist y Λ})ᶜ := by
    ext x; simp only [mem_attractorNeighborhood, mem_iInter, mem_compl_iff, mem_inter_iff,
      mem_flowDomainSlice, mem_preimage, Set.mem_ofPred_eq, not_and, not_lt]
  rw [hrep]; refine isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ isClosed_compl_iff.mpr ?_
  obtain ⟨hop, hcd⟩ := isOpen_and_contDiffOn_flowDomainSlice hf t
  exact hcd.continuousOn.isOpen_inter_preimage hop
    (isOpen_Ioi.preimage (continuous_infEDist_set Λ))

/-- For $f \in C^1(\mathbb{R}^n; \mathbb{R}^n)$, $\Lambda_\varepsilon$ is an invariant set. -/
theorem isInvariantSet_attractorNeighborhood (hf : ContDiff ℝ 1 f)
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    IsInvariantSet f (attractorNeighborhood f Λ ε) :=
  isInvariantSet_iff.mpr ⟨isClosed_attractorNeighborhood hf Λ ε, fun _ hx t ht0 ht ↦
    mem_attractorNeighborhood.mpr fun s hs0 hs ↦ by
      obtain ⟨hts, hfl⟩ := flow_add_of_mem_step hf ht hs
      rw [hfl]; exact mem_attractorNeighborhood.mp hx (t + s) (add_nonneg ht0 hs0) hts⟩

/-- Forward preimage invariance of $\Lambda_\varepsilon^c$ via `flowPreimageSet`. -/
theorem flowPreimageSet_compl_attractorNeighborhood_subset (hf : ContDiff ℝ 1 f)
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    flowPreimageSet f t (attractorNeighborhood f Λ ε)ᶜ ⊆ (attractorNeighborhood f Λ ε)ᶜ :=
  (isInvariantSet_iff_flowPreimageSet_compl_subset.mp
    (isInvariantSet_attractorNeighborhood hf Λ ε)).2 t ht

/-- Forward preimage invariance of $\Lambda_\varepsilon^c$ via `ODE.flowPreimage`. -/
theorem flowPreimage_compl_attractorNeighborhood_subset (hf : ContDiff ℝ 1 f)
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (t : ℝ) (ht : 0 ≤ t) :
    ODE.flowPreimage (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f t
      (attractorNeighborhood f Λ ε)ᶜ ⊆ (attractorNeighborhood f Λ ε)ᶜ := by
  rw [← flowPreimageSet_def]; exact flowPreimageSet_compl_attractorNeighborhood_subset hf Λ ε ht

/-- If $\Lambda$ is an almost global attractor for $\dot{x} = f(x)$, then for every
$\varepsilon > 0$ the set $\Lambda_\varepsilon$ is an almost global attractor in finite time. -/
theorem isAlmostGlobalAttractorInFiniteTime_attractorNeighborhood (hf : ContDiff ℝ 1 f)
    {Λ : Set (EuclideanSpace ℝ (Fin n))} (hΛ : IsAlmostGlobalAttractor f Λ) {ε : ℝ} (hε : 0 < ε) :
    IsAlmostGlobalAttractorInFiniteTime f (attractorNeighborhood f Λ ε) := by
  refine isAlmostGlobalAttractorInFiniteTime_iff.mpr
    ⟨isInvariantSet_attractorNeighborhood hf Λ ε, ?_⟩
  filter_upwards [(isAlmostGlobalAttractor_iff_ae.mp hΛ).2] with x₀ hx₀
  obtain ⟨hdom, hlim⟩ := convergesToSet_iff.mp hx₀
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    (hlim.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
  refine ⟨max T₀ 0, le_max_right T₀ 0, mem_flowPreimageSet.mpr
    ⟨hdom _ (le_max_right T₀ 0), mem_attractorNeighborhood.mpr fun s _ hs ↦ ?_⟩⟩
  obtain ⟨_, hfl⟩ := flow_add_of_mem_step hf (hdom _ (le_max_right T₀ 0)) hs
  rw [hfl]; exact hT₀ (max T₀ 0 + s) (by linarith [le_max_left T₀ 0])

end AttractorNeighborhood

section EscapeAbsorption

variable {n : ℕ}

/-- Finite-time escape sublevel set $E_k = \{x_0 \in \mathbb{R}^n \mid \sup I_{x_0} < k\}$. -/
def escapeBeforeSet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x₀ | ∃ b : ℝ, IsLUB (flowInterval f x₀) b ∧ b < (k : ℝ)}

/-- Unfolding equation for `escapeBeforeSet`. -/
theorem escapeBeforeSet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    escapeBeforeSet f k = {x₀ | ∃ b : ℝ, IsLUB (flowInterval f x₀) b ∧ b < (k : ℝ)} := by rfl

/-- Membership characterization for `escapeBeforeSet`. -/
@[simp, grind =] theorem mem_escapeBeforeSet
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ escapeBeforeSet f k ↔ ∃ b : ℝ, IsLUB (flowInterval f x₀) b ∧ b < (k : ℝ) := by rfl

/-- Combined absorption and escape set
$A_k = (\phi_k^{-1}(\Lambda_\varepsilon) \cup E_k) \cap \Lambda_\varepsilon^c$. -/
def absorptionEscapeSet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (flowPreimageSet f (k : ℝ) (attractorNeighborhood f Λ ε) ∪ escapeBeforeSet f k) ∩
    (attractorNeighborhood f Λ ε)ᶜ

/-- Unfolding equation for `absorptionEscapeSet`. -/
theorem absorptionEscapeSet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (k : ℕ) :
    absorptionEscapeSet f Λ ε k =
      (flowPreimageSet f (k : ℝ) (attractorNeighborhood f Λ ε) ∪ escapeBeforeSet f k) ∩
        (attractorNeighborhood f Λ ε)ᶜ := by rfl

/-- Membership characterization for `absorptionEscapeSet`. -/
@[simp, grind =] theorem mem_absorptionEscapeSet
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Λ : Set (EuclideanSpace ℝ (Fin n))}
    {ε : ℝ} {k : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ absorptionEscapeSet f Λ ε k ↔
      (x₀ ∈ flowPreimageSet f (k : ℝ) (attractorNeighborhood f Λ ε) ∨ x₀ ∈ escapeBeforeSet f k) ∧
        x₀ ∈ (attractorNeighborhood f Λ ε)ᶜ := by rfl

/-- Exceptional set $N_\varepsilon = \Lambda_\varepsilon^c \setminus \bigcup_k A_k$. -/
def exceptionalSet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (attractorNeighborhood f Λ ε)ᶜ \ ⋃ k : ℕ, absorptionEscapeSet f Λ ε k

/-- Unfolding equation for `exceptionalSet`. -/
theorem exceptionalSet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    exceptionalSet f Λ ε =
      (attractorNeighborhood f Λ ε)ᶜ \ ⋃ k : ℕ, absorptionEscapeSet f Λ ε k := by rfl

/-- Membership characterization for `exceptionalSet`. -/
@[simp, grind =] theorem mem_exceptionalSet
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Λ : Set (EuclideanSpace ℝ (Fin n))}
    {ε : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ exceptionalSet f Λ ε ↔
      x₀ ∈ (attractorNeighborhood f Λ ε)ᶜ ∧ x₀ ∉ ⋃ k : ℕ, absorptionEscapeSet f Λ ε k := by rfl

/-- Antitonicity of $N_\varepsilon$: $\varepsilon_1 \le \varepsilon_2 \implies
N_{\varepsilon_2} \subseteq N_{\varepsilon_1}$. -/
theorem exceptionalSet_antitone (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    exceptionalSet f Λ ε₂ ⊆ exceptionalSet f Λ ε₁ := fun _ hx ↦ by
  obtain ⟨hx₂, hnu⟩ := mem_exceptionalSet.mp hx; have hm := attractorNeighborhood_mono f Λ hε
  refine mem_exceptionalSet.mpr ⟨fun h₁ ↦ hx₂ (hm h₁), fun hu ↦ hnu ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp hu
  exact mem_iUnion.mpr ⟨k, mem_absorptionEscapeSet.mpr
    ⟨(mem_absorptionEscapeSet.mp hk).1.imp_left (flowPreimageSet_mono f (k : ℝ) hm ·), hx₂⟩⟩

/-- Subset $\mathcal{D}_k \subseteq L^1(\Lambda_\varepsilon^c)$ of densities vanishing a.e. on
$\Lambda_\varepsilon^c \setminus A_k$. -/
def absorptionDensitySet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (k : ℕ) :
    Set (Lp ℝ 1 (volume.restrict (attractorNeighborhood f Λ ε)ᶜ)) :=
  {ρ | ∀ᵐ x ∂(volume.restrict ((attractorNeighborhood f Λ ε)ᶜ \ absorptionEscapeSet f Λ ε k)),
    ρ x = 0}

/-- Unfolding equation for `absorptionDensitySet`. -/
theorem absorptionDensitySet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (k : ℕ) :
    absorptionDensitySet f Λ ε k =
      {ρ | ∀ᵐ x ∂(volume.restrict ((attractorNeighborhood f Λ ε)ᶜ \ absorptionEscapeSet f Λ ε k)),
        ρ x = 0} := by rfl

/-- Membership characterization for `absorptionDensitySet`. -/
@[simp, grind =] theorem mem_absorptionDensitySet
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Λ : Set (EuclideanSpace ℝ (Fin n))}
    {ε : ℝ} {k : ℕ} {ρ : Lp ℝ 1 (volume.restrict (attractorNeighborhood f Λ ε)ᶜ)} :
    ρ ∈ absorptionDensitySet f Λ ε k ↔
      ∀ᵐ x ∂(volume.restrict ((attractorNeighborhood f Λ ε)ᶜ \ absorptionEscapeSet f Λ ε k)),
        ρ x = 0 := by rfl

/-- Disjointness of $\phi_k^{-1}(\Lambda_\varepsilon^c)$ and $A_k$ for all $k \in \mathbb{N}$. -/
theorem disjoint_flowPreimageSet_compl_absorptionEscapeSet
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (k : ℕ) :
    Disjoint (flowPreimageSet f (k : ℝ) (attractorNeighborhood f Λ ε)ᶜ)
      (absorptionEscapeSet f Λ ε k) :=
  Set.disjoint_left.mpr fun _ hx_pre hx_Ak ↦ by
    obtain ⟨hk_mem, hk_not⟩ := mem_flowPreimageSet.mp hx_pre
    rcases (mem_absorptionEscapeSet.mp hx_Ak).1 with hpre | ⟨b, hb, hbk⟩
    · exact hk_not (mem_flowPreimageSet.mp hpre).2
    · linarith [hb.1 hk_mem]

variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

private lemma mem_flowInterval_of_not_bddAbove (hf : ContDiff ℝ 1 f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbdd : ¬ BddAbove (flowInterval f x₀)) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ flowInterval f x₀ := by
  rw [flowInterval_def] at hbdd ⊢
  exact not_not.mp ((ODE.bddAbove_flowInterval_iff_not_Ici_subset hf x₀).not.mp hbdd) ht

private lemma flow_mem_of_le_time (hf : ContDiff ℝ 1 f) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsInvariantSet f S) {x : EuclideanSpace ℝ (Fin n)} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (ht₁ : t₁ ∈ flowInterval f x) (ht₂ : t₂ ∈ flowInterval f x) (hx₁ : flow f t₁ x ∈ S) :
    flow f t₂ x ∈ S := by
  have hsum : t₁ + (t₂ - t₁) = t₂ := add_sub_cancel _ _
  obtain ⟨hstep_mem, hstep_eq⟩ := flow_add_of_mem hf ht₁ (hsum.symm ▸ ht₂)
  rw [hsum] at hstep_eq; rw [← hstep_eq]; exact hS.flow_mem hx₁ (sub_nonneg.mpr hle) hstep_mem

private lemma bddAbove_iff_mem_iUnion_escapeBeforeSet (hf : ContDiff ℝ 1 f)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    BddAbove (flowInterval f x₀) ↔ x₀ ∈ ⋃ k : ℕ, escapeBeforeSet f k := by
  rw [flowInterval_def, ODE.bddAbove_flowInterval_iff_exists_isLUB_lt hf x₀, mem_iUnion]
  exact exists_congr fun _ ↦ by rw [mem_escapeBeforeSet, flowInterval_def]

private lemma measurableSet_absorptionEscapeSet (hf : ContDiff ℝ 1 f)
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (k : ℕ) :
    MeasurableSet (absorptionEscapeSet f Λ ε k) := by
  have heq : escapeBeforeSet f k = {x₀ | ∃ b : ℝ,
      IsLUB {t : ℝ | (t, x₀) ∈ flowDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f} b ∧
        b < (k : ℝ)} := by ext x₀; simp only [mem_escapeBeforeSet, flowInterval_def]; rfl
  have hcl := isClosed_attractorNeighborhood hf Λ ε
  rw [absorptionEscapeSet_def, flowPreimageSet_def, heq]
  exact ((ODE.measurableSet_flowPreimage hf (k : ℝ) hcl.measurableSet).union
    (ODE.measurableSet_exists_isLUB_flowInterval_lt hf (k : ℝ))).inter
      hcl.isOpen_compl.measurableSet

/-- Annihilation at time $k$: $\mathbb{T}_k(\mathcal{D}_k) = \{0\}$ for all $k \in \mathbb{N}$. -/
theorem image_perronFrobeniusOp_absorptionDensitySet (hf : ContDiff ℝ 1 f)
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (k : ℕ) :
    perronFrobeniusOperator hf (isInvariantSet_attractorNeighborhood hf Λ ε)
      (Nat.cast_nonneg k) '' absorptionDensitySet f Λ ε k = {0} := by
  rw [perronFrobeniusOperator_def]
  have hs := (isClosed_attractorNeighborhood hf Λ ε).isOpen_compl.measurableSet
  have hk := flowPreimage_compl_attractorNeighborhood_subset hf Λ ε (k : ℝ) (Nat.cast_nonneg k)
  ext η; simp only [mem_image, mem_singleton_iff]
  refine ⟨fun ⟨ρ, hρ, h⟩ ↦ h ▸ norm_eq_zero.mp ?_,
    fun h ↦ h ▸ ⟨0, mem_absorptionDensitySet.mpr
      (ae_mono (Measure.restrict_mono sdiff_subset le_rfl) (Lp.coeFn_zero ℝ 1 _)), map_zero _⟩⟩
  have hdisj := disjoint_flowPreimageSet_compl_absorptionEscapeSet f Λ ε k
  have hsub : ODE.flowPreimage (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) f (k : ℝ)
      (attractorNeighborhood f Λ ε)ᶜ ⊆
      (attractorNeighborhood f Λ ε)ᶜ \ absorptionEscapeSet f Λ ε k := fun x hx ↦
    ⟨hk hx, Set.disjoint_left.mp hdisj (by rwa [flowPreimageSet_def])⟩
  rw [ODE.norm_perronFrobeniusOp_apply_eq volume hf hs (k : ℝ) hk ρ]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (mem_absorptionDensitySet.mp hρ)]
    with x hx using by simp [hx]

/-- Density of $\bigcup_{k \in \mathbb{N}} \mathcal{D}_k$ in $L^1(\Lambda_\varepsilon^c)$ whenever
$\mu(N_\varepsilon) = 0$. -/
theorem dense_iUnion_absorptionDensitySet (hf : ContDiff ℝ 1 f)
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (hN : volume (exceptionalSet f Λ ε) = 0) :
    Dense (⋃ k : ℕ, absorptionDensitySet f Λ ε k) := by
  let s := (attractorNeighborhood f Λ ε)ᶜ; let ν := volume.restrict s
  have hs : MeasurableSet s := (isClosed_attractorNeighborhood hf Λ ε).isOpen_compl.measurableSet
  have hN_meas : MeasurableSet (exceptionalSet f Λ ε) := by
    rw [exceptionalSet_def]
    exact hs.diff (MeasurableSet.iUnion (measurableSet_absorptionEscapeSet hf Λ ε))
  refine Metric.dense_iff.mpr fun ρ δ hδ ↦ ?_
  have hρ_int : Integrable (fun x ↦ |ρ x|) ν := (memLp_one_iff_integrable.mp (Lp.memLp ρ)).norm
  let ρk : ℕ → Lp ℝ 1 ν := fun k ↦
    (MemLp.indicator (measurableSet_absorptionEscapeSet hf Λ ε k).nullMeasurableSet
      (Lp.memLp ρ)).toLp ((absorptionEscapeSet f Λ ε k).indicator ⇑ρ)
  have hρk_mem : ∀ k : ℕ, ρk k ∈ absorptionDensitySet f Λ ε k := fun k ↦ by
    have hAk := measurableSet_absorptionEscapeSet hf Λ ε k; rw [mem_absorptionDensitySet]
    filter_upwards [ae_mono (Measure.restrict_mono sdiff_subset le_rfl)
      (MemLp.coeFn_toLp (MemLp.indicator hAk.nullMeasurableSet (Lp.memLp ρ))),
      ae_restrict_mem (hs.diff hAk)] with x hx hxm using by rw [hx, indicator_of_notMem hxm.2]
  have hnorm_eq : ∀ k : ℕ, ‖ρ - ρk k‖ =
      ∫ x, ((absorptionEscapeSet f Λ ε k)ᶜ).indicator (fun y ↦ |ρ y|) x ∂ν := fun k ↦ by
    have hAk := measurableSet_absorptionEscapeSet hf Λ ε k
    rw [lp1_norm_eq_integral_abs ν (ρ - ρk k)]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ρ (ρk k),
      MemLp.coeFn_toLp (MemLp.indicator hAk.nullMeasurableSet (Lp.memLp ρ))] with x hsub hcoe
    rw [hsub, Pi.sub_apply, hcoe]; by_cases hx : x ∈ absorptionEscapeSet f Λ ε k <;> simp [hx]
  have htend : Tendsto (fun k : ℕ ↦ ‖ρ - ρk k‖) atTop
      (𝓝 (∫ x, (exceptionalSet f Λ ε).indicator (fun y ↦ |ρ y|) x ∂ν)) := by
    simp_rw [hnorm_eq]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ |ρ x|)
      (fun k ↦ hρ_int.aestronglyMeasurable.indicator
        (measurableSet_absorptionEscapeSet hf Λ ε k).compl) hρ_int
      (fun k ↦ Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ absorptionEscapeSet f Λ ε k <;> simp [hx]) ?_
    filter_upwards [ae_restrict_mem hs] with x hx_s
    by_cases hx_union : x ∈ ⋃ k : ℕ, absorptionEscapeSet f Λ ε k
    · rw [indicator_of_notMem fun hm ↦ (mem_exceptionalSet.mp hm).2 hx_union]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hx_union
      obtain ⟨hor, hx_not⟩ := mem_absorptionEscapeSet.mp hk₀
      by_cases hbdd : BddAbove (flowInterval f x)
      · obtain ⟨K, hK⟩ := mem_iUnion.mp ((bddAbove_iff_mem_iUnion_escapeBeforeSet hf x).mp hbdd)
        obtain ⟨b, hb, hbK⟩ := mem_escapeBeforeSet.mp hK
        filter_upwards [eventually_ge_atTop K] with k hk
        simp [mem_absorptionEscapeSet.mpr
          ⟨Or.inr (mem_escapeBeforeSet.mpr ⟨b, hb, hbK.trans_le (Nat.cast_le.mpr hk)⟩), hx_not⟩]
      · have hne : x ∉ escapeBeforeSet f k₀ := fun he ↦
          hbdd (mem_escapeBeforeSet.mp he).choose_spec.1.bddAbove
        obtain ⟨hk₀_m, hfk₀⟩ := mem_flowPreimageSet.mp (hor.resolve_right hne)
        filter_upwards [eventually_ge_atTop k₀] with k hk
        have hkm := mem_flowInterval_of_not_bddAbove hf hbdd (Nat.cast_nonneg k)
        have hfk := flow_mem_of_le_time hf (isInvariantSet_attractorNeighborhood hf Λ ε)
          (Nat.cast_le.mpr hk) hk₀_m hkm hfk₀
        simp [mem_absorptionEscapeSet.mpr ⟨Or.inl (mem_flowPreimageSet.mpr ⟨hkm, hfk⟩), hx_not⟩]
    · rw [indicator_of_mem (mem_exceptionalSet.mpr ⟨hx_s, hx_union⟩)]
      exact tendsto_const_nhds.congr fun k ↦ (indicator_of_mem
        (mem_compl fun hk ↦ hx_union (mem_iUnion.mpr ⟨k, hk⟩)) (fun y ↦ |ρ y|)).symm
  have hνN : ν (exceptionalSet f Λ ε) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le s _).trans_eq hN)
  rw [integral_indicator hN_meas, Measure.restrict_eq_zero.mpr hνN,
    integral_zero_measure] at htend
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend δ hδ
  refine ⟨ρk k, ?_, mem_iUnion.mpr ⟨k, hρk_mem k⟩⟩
  rw [mem_ball, dist_comm, dist_eq_norm]
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hk k le_rfl

private lemma setIntegral_abs_indicatorConstLp_one
    {s B M : Set (EuclideanSpace ℝ (Fin n))} (hB_meas : MeasurableSet B) (hBM : B ⊆ M)
    (hMs : M ⊆ s) (hνB : (volume.restrict s) B ≠ ⊤) :
    ∫ x in M, |indicatorConstLp 1 hB_meas hνB (1 : ℝ) x| ∂volume = (volume B).toReal := by
  have hc : (indicatorConstLp 1 hB_meas hνB (1 : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict s] B.indicator fun _ ↦ (1 : ℝ) := indicatorConstLp_coeFn
  have hae : ∀ᵐ x ∂(volume.restrict M),
      |indicatorConstLp 1 hB_meas hνB (1 : ℝ) x| = B.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [ae_mono (Measure.restrict_mono hMs le_rfl) hc] with x hx
    rw [hx]; by_cases hxB : x ∈ B <;> simp [hxB]
  rw [integral_congr_ae hae, integral_indicator hB_meas, Measure.restrict_restrict hB_meas,
    inter_eq_self_of_subset_left hBM, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]

private lemma not_isStronglyStable_of_indicator_ball
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : ContDiff ℝ 1 g)
    {s B : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (hinv : ∀ t : ℝ, 0 ≤ t → ODE.flowPreimage (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) g t s ⊆ s)
    (hB_meas : MeasurableSet B) (hB_ne : volume B ≠ 0) (hB_lt : volume B < ⊤)
    (hB_pre : ∀ t : ℝ, 0 ≤ t →
      B ⊆ ODE.flowPreimage (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) g t s) :
    ¬ StronglyContinuousSemigroup.IsStronglyStable
      (ContractionSemigroup.toStronglyContinuousSemigroup
        (ODE.perronFrobeniusSemigroup volume g hg hs hinv)) := fun hstab ↦ by
  have hνB : (volume.restrict s) B ≠ ⊤ := ((Measure.restrict_apply_le s B).trans_lt hB_lt).ne
  let ρ := indicatorConstLp 1 hB_meas hνB (1 : ℝ)
  let S := ODE.perronFrobeniusSemigroup volume g hg hs hinv
  have ht0 := tendsto_zero_iff_norm_tendsto_zero.mp
    ((StronglyContinuousSemigroup.isStronglyStable_iff _).mp hstab ρ)
  have htc : Tendsto (fun t : ℝ ↦ ‖S.realOperator t ρ‖) atTop (𝓝 (volume B).toReal) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [ODE.perronFrobeniusSemigroup_realOperator_of_nonneg volume g hg hs hinv ht,
      ODE.norm_perronFrobeniusOp_apply_eq volume hg hs t (hinv t ht) ρ,
      setIntegral_abs_indicatorConstLp_one hB_meas (hB_pre t ht) (hinv t ht) hνB]
  exact (ENNReal.toReal_pos hB_ne hB_lt.ne).ne' (tendsto_nhds_unique htc ht0)

/-- Ball-indicator converse: if the Perron-Frobenius semigroup on $L^1(\Lambda_\varepsilon^c)$ is
strongly stable, then $\mu(N_\varepsilon) = 0$. -/
theorem measure_exceptionalSet_eq_zero_of_isStronglyStable (hf : ContDiff ℝ 1 f)
    (Λ : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ)
    (hstab : StronglyContinuousSemigroup.IsStronglyStable
      (perronFrobeniusSemigroupOnCompl hf
        (isInvariantSet_attractorNeighborhood hf Λ ε)).toStronglyContinuousSemigroup) :
    volume (exceptionalSet f Λ ε) = 0 := by
  rw [perronFrobeniusSemigroupOnCompl_def] at hstab
  by_contra hne
  have huniv : (univ : Set (EuclideanSpace ℝ (Fin n))) = ⋃ m : ℕ, ball 0 ((m : ℝ) + 1) := by
    ext x; simp only [mem_univ, mem_iUnion, mem_ball, dist_zero_right, true_iff]
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖; exact ⟨m, hm.trans (by linarith)⟩
  obtain ⟨m, hm_ne⟩ : ∃ m : ℕ, volume (exceptionalSet f Λ ε ∩ ball 0 ((m : ℝ) + 1)) ≠ 0 := by
    by_contra h_all; push Not at h_all
    exact hne (by rw [← inter_univ (exceptionalSet f Λ ε), huniv, inter_iUnion]
                  exact measure_iUnion_null h_all)
  have hs := (isClosed_attractorNeighborhood hf Λ ε).isOpen_compl.measurableSet
  have hN_meas : MeasurableSet (exceptionalSet f Λ ε) := by
    rw [exceptionalSet_def]
    exact hs.diff (MeasurableSet.iUnion (measurableSet_absorptionEscapeSet hf Λ ε))
  refine not_isStronglyStable_of_indicator_ball hf hs
    (flowPreimage_compl_attractorNeighborhood_subset hf Λ ε) (hN_meas.inter measurableSet_ball)
    hm_ne ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top)
    (fun t ht x hx ↦ ?_) hstab
  obtain ⟨hx_not, hx_nu⟩ := mem_exceptionalSet.mp hx.1
  have hnb : ¬ BddAbove (flowInterval f x) := fun hbdd ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.mp ((bddAbove_iff_mem_iUnion_escapeBeforeSet hf x).mp hbdd)
    exact hx_nu (mem_iUnion.mpr ⟨k, mem_absorptionEscapeSet.mpr ⟨Or.inr hk, hx_not⟩⟩)
  have ht_mem := mem_flowInterval_of_not_bddAbove hf hnb ht
  rw [← flowPreimageSet_def]; refine mem_flowPreimageSet.mpr ⟨ht_mem, fun hmem ↦ ?_⟩
  obtain ⟨k, htk⟩ := exists_nat_ge t
  have hk_mem := mem_flowInterval_of_not_bddAbove hf hnb (Nat.cast_nonneg k)
  exact hx_nu (mem_iUnion.mpr ⟨k, mem_absorptionEscapeSet.mpr ⟨Or.inl (mem_flowPreimageSet.mpr
    ⟨hk_mem, flow_mem_of_le_time hf (isInvariantSet_attractorNeighborhood hf Λ ε)
      htk ht_mem hk_mem hmem⟩), hx_not⟩⟩)

end EscapeAbsorption

section MainResults

variable {n : ℕ}

/-- Main equivalence between almost-everywhere finite-time escape or convergence to a nonempty
invariant set $\Lambda \subseteq \mathbb{R}^n$ and strong stability of the Perron-Frobenius
semigroup on $L^1(\Lambda_\varepsilon^c)$ for every $\varepsilon > 0$. -/
theorem almost_global_attractivity_or_escape_iff_stronglyStable
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f)
    {Λ : Set (EuclideanSpace ℝ (Fin n))} (hΛ_ne : Λ.Nonempty) (hΛ_inv : IsInvariantSet f Λ) :
    (∀ᵐ x₀ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      BddAbove (flowInterval f x₀) ∨ ConvergesToSet f Λ x₀) ↔
      ∀ ε : ℝ, 0 < ε → StronglyContinuousSemigroup.IsStronglyStable
        (perronFrobeniusSemigroupOnCompl hf
          (isInvariantSet_attractorNeighborhood hf Λ ε)).toStronglyContinuousSemigroup := by
  constructor
  · intro hae ε hε
    rw [perronFrobeniusSemigroupOnCompl_def]
    have hN : volume (exceptionalSet f Λ ε) = 0 := by
      refine measure_mono_null (s := exceptionalSet f Λ ε)
        (t := {x₀ | ¬ (BddAbove (flowInterval f x₀) ∨ ConvergesToSet f Λ x₀)})
        (fun x₀ hx₀ hor ↦ ?_) (ae_iff.mp hae)
      obtain ⟨hx_not, hx_nu⟩ := mem_exceptionalSet.mp hx₀
      rcases hor with hbdd | hconv
      · obtain ⟨k, hk⟩ := mem_iUnion.mp ((bddAbove_iff_mem_iUnion_escapeBeforeSet hf x₀).mp hbdd)
        exact hx_nu (mem_iUnion.mpr ⟨k, mem_absorptionEscapeSet.mpr ⟨Or.inr hk, hx_not⟩⟩)
      · obtain ⟨hdom, hlim⟩ := (convergesToSet_iff_infDist hΛ_ne).mp hconv
        obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim ε hε; obtain ⟨k, hkT⟩ := exists_nat_gt T
        have hk_m : (k : ℝ) ∈ flowInterval f x₀ := hdom (k : ℝ) (Nat.cast_nonneg k)
        have hfk : flow f (k : ℝ) x₀ ∈ attractorNeighborhood f Λ ε :=
          (mem_attractorNeighborhood_iff_infDist hΛ_ne hε.le).mpr fun s _ hs ↦ by
            obtain ⟨_, hfl⟩ := flow_add_of_mem_step hf hk_m hs
            have hd := hT ((k : ℝ) + s) (by linarith)
            rw [hfl]; rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at hd; exact hd.le
        exact hx_nu (mem_iUnion.mpr ⟨k, mem_absorptionEscapeSet.mpr
          ⟨Or.inl (mem_flowPreimageSet.mpr ⟨hk_m, hfk⟩), hx_not⟩⟩)
    have hs := (isClosed_attractorNeighborhood hf Λ ε).isOpen_compl.measurableSet
    have hinv := flowPreimage_compl_attractorNeighborhood_subset hf Λ ε
    let S := ODE.perronFrobeniusSemigroup volume f hf hs hinv
    refine (StronglyContinuousSemigroup.isStronglyStable_iff _).mpr fun ρ ↦
      Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
    obtain ⟨η, hη_ball, hη_mem⟩ :=
      Metric.dense_iff.mp (dense_iUnion_absorptionDensitySet hf Λ ε hN) ρ δ hδ
    obtain ⟨k, hk⟩ := mem_iUnion.mp hη_mem; refine ⟨(k : ℝ), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht
    have hη0 : S.realOperator t η = 0 := by
      obtain ⟨d, hd, rfl⟩ : ∃ d : ℝ, 0 ≤ d ∧ d + (k : ℝ) = t :=
        ⟨t - (k : ℝ), sub_nonneg.mpr ht, sub_add_cancel t (k : ℝ)⟩
      have himg := image_perronFrobeniusOp_absorptionDensitySet hf Λ ε k
      rw [perronFrobeniusOperator_def] at himg
      have hTk : ODE.perronFrobeniusOp volume f hf hs (k : ℝ) (hinv (k : ℝ) (Nat.cast_nonneg k))
          η = 0 := mem_singleton_iff.mp (himg ▸ ⟨η, hk, rfl⟩)
      rw [ODE.perronFrobeniusSemigroup_realOperator_of_nonneg volume f hf hs hinv ht0,
        ODE.perronFrobeniusOp_comp_of_mul_nonneg volume hf hs d (k : ℝ)
          (mul_nonneg hd (Nat.cast_nonneg k)) (hinv d hd) (hinv (k : ℝ) (Nat.cast_nonneg k))
          (hinv (d + (k : ℝ)) ht0), ContinuousLinearMap.comp_apply, hTk, map_zero]
    have hsp : S.realOperator t ρ = S.realOperator t (ρ - η) + S.realOperator t η := by
      rw [← (S.realOperator t).map_add, sub_add_cancel]
    rw [dist_zero_right, hsp, hη0, add_zero,
      ODE.perronFrobeniusSemigroup_realOperator_of_nonneg volume f hf hs hinv ht0]
    exact (ODE.norm_perronFrobeniusOp_apply_le volume hf hs t (hinv t ht0) (ρ - η)).trans_lt
      (by simpa [mem_ball, dist_comm, dist_eq_norm] using hη_ball)
  · intro hstab
    have hN_zero : volume (⋃ m : ℕ, exceptionalSet f Λ (1 / ((m : ℝ) + 1))) = 0 :=
      measure_iUnion_null fun m ↦
        measure_exceptionalSet_eq_zero_of_isStronglyStable hf Λ _ (hstab _ (by positivity))
    filter_upwards [compl_mem_ae_iff.mpr hN_zero] with x₀ hx₀
    refine or_iff_not_imp_left.mpr fun hnot_bdd ↦ ?_
    have hdom : ∀ t : ℝ, 0 ≤ t → t ∈ flowInterval f x₀ := fun _ ht ↦
      mem_flowInterval_of_not_bddAbove hf hnot_bdd ht
    refine (convergesToSet_iff_infDist hΛ_ne).mpr ⟨hdom, ?_⟩
    by_cases hxΛ : x₀ ∈ Λ
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (infDist_zero_of_mem (hΛ_inv.flow_mem hxΛ ht (hdom t ht))).symm
    · refine Metric.tendsto_atTop.mpr fun r hr ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
      let εm : ℝ := 1 / ((m : ℝ) + 1); have hεm : 0 < εm := by positivity
      have hx_not_Nm : x₀ ∉ exceptionalSet f Λ εm := fun hmem ↦ hx₀ (mem_iUnion.mpr ⟨m, hmem⟩)
      obtain ⟨T, hT0, hflow_T⟩ : ∃ T : ℝ, 0 ≤ T ∧ flow f T x₀ ∈ attractorNeighborhood f Λ εm := by
        by_cases hx_nbhd : x₀ ∈ attractorNeighborhood f Λ εm
        · exact ⟨0, le_rfl, by rwa [flow_zero]⟩
        · obtain ⟨k, hk⟩ := mem_iUnion.mp
            (by_contra fun hnu ↦ hx_not_Nm (mem_exceptionalSet.mpr ⟨hx_nbhd, hnu⟩))
          exact ⟨(k : ℝ), Nat.cast_nonneg k, (mem_flowPreimageSet.mp
            ((mem_absorptionEscapeSet.mp hk).1.resolve_right fun hesc ↦
              hnot_bdd (mem_escapeBeforeSet.mp hesc).choose_spec.1.bddAbove)).2⟩
      refine ⟨T, fun t ht ↦ ?_⟩
      have hft := flow_mem_of_le_time hf (isInvariantSet_attractorNeighborhood hf Λ εm)
        ht (hdom T hT0) (hdom t (hT0.trans ht)) hflow_T
      have hle : infDist (flow f t x₀) Λ ≤ εm := by
        simpa only [flow_zero] using (mem_attractorNeighborhood_iff_infDist hΛ_ne hεm.le).mp
          hft 0 le_rfl (zero_mem_flowInterval hf _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]; exact hle.trans_lt hm

/-- Forward preimage invariance of $\{0\}^c$ under $\dot{x} = -x$. -/
theorem flowPreimage_neg_id_compl_zero (t : ℝ) (_ : 0 ≤ t) :
    ODE.flowPreimage (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (fun x ↦ -x) t
      ({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ ⊆ ({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ := by
  intro x hx; rw [← flowPreimageSet_def, mem_flowPreimageSet, flow_apply] at hx
  rw [mem_compl_iff, mem_singleton_iff]; rintro rfl
  have h2 := hx.2; rw [(ODE.flowOf_neg_id t (0 : EuclideanSpace ℝ (Fin n))).2, smul_zero] at h2
  exact h2 (mem_singleton 0)

private lemma flowPreimage_neg_id_compl_zero_eq (t : ℝ) (ht : 0 ≤ t) :
    ODE.flowPreimage (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (fun x ↦ -x) t
      ({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ = ({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ := by
  refine Subset.antisymm (flowPreimage_neg_id_compl_zero t ht) fun x hx ↦ ?_
  rw [← flowPreimageSet_def, mem_flowPreimageSet, mem_flowInterval, flow_apply,
    (ODE.flowOf_neg_id t x).2]
  exact ⟨(ODE.flowOf_neg_id t x).1.mem_flowDomain t x, smul_ne_zero (Real.exp_ne_zero (-t)) hx⟩

/-- On $\mathbb{R}^n$, $\{0\}$ is a global attractor for $\dot{x} = -x$. -/
theorem isGlobalAttractor_neg_id_singleton_zero :
    IsGlobalAttractor (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) {0} := by
  refine isGlobalAttractor_iff.mpr ⟨isInvariantSet_iff.mpr ⟨isClosed_singleton, ?_⟩, fun x₀ ↦ ?_⟩
  · intro x hx t _ _; rw [mem_singleton_iff] at hx ⊢; subst hx
    rw [flow_apply, (ODE.flowOf_neg_id t (0 : EuclideanSpace ℝ (Fin n))).2, smul_zero]
  · refine (convergesToSet_iff_infDist (singleton_nonempty 0)).mpr
      ⟨fun t _ ↦ mem_flowInterval.mpr ((ODE.flowOf_neg_id t x₀).1.mem_flowDomain t x₀), ?_⟩
    have heq : (fun t : ℝ ↦ infDist (flow (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) t x₀) {0}) =
        fun t : ℝ ↦ Real.exp (-t) * ‖x₀‖ := funext fun t ↦ by
      rw [infDist_singleton, dist_zero_right, flow_apply, (ODE.flowOf_neg_id t x₀).2,
        norm_smul, Real.norm_of_nonneg (Real.exp_pos (-t)).le]
    rw [heq]; simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ‖x₀‖

/-- On $\mathbb{R}^n$, $\{0\}$ is an invariant set for $\dot{x} = -x$. -/
theorem isInvariantSet_neg_id_singleton_zero :
    IsInvariantSet (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) {0} :=
  (isGlobalAttractor_iff.mp isGlobalAttractor_neg_id_singleton_zero).1

/-- On $L^1(\{0\}^c)$, the Perron-Frobenius semigroup of $\dot{x} = -x$ is isometric. -/
theorem isometry_perronFrobeniusSemigroup_neg_id_compl_zero (t : ℝ≥0) :
    Isometry (perronFrobeniusSemigroupOnCompl contDiff_neg
      (isInvariantSet_neg_id_singleton_zero (n := n)) t) := by
  rw [perronFrobeniusSemigroupOnCompl_def]
  refine AddMonoidHomClass.isometry_of_norm _ fun ρ ↦ ?_
  rw [ODE.perronFrobeniusSemigroup_apply, ODE.norm_perronFrobeniusOp_apply_eq volume contDiff_neg
    isClosed_singleton.isOpen_compl.measurableSet t.1 (flowPreimage_neg_id_compl_zero t.1 t.2) ρ,
    flowPreimage_neg_id_compl_zero_eq t.1 t.2, lp1_norm_eq_integral_abs]

/-- Counterexample showing $\Lambda_\varepsilon$ cannot be replaced by $\Lambda$: for $n > 0$ and
$\dot{x} = -x$, $\Lambda = \{0\}$ is a global attractor, yet the Perron-Frobenius semigroup on
$L^1(\Lambda^c)$ is isometric on a nontrivial space and hence not strongly stable. -/
theorem not_isStronglyStable_perronFrobeniusSemigroup_neg_id_compl_zero (hn : 0 < n) :
    IsGlobalAttractor (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) {0} ∧
      (∀ t : ℝ≥0, Isometry (perronFrobeniusSemigroupOnCompl contDiff_neg
        (isInvariantSet_neg_id_singleton_zero (n := n)) t)) ∧
      ¬ StronglyContinuousSemigroup.IsStronglyStable
        (perronFrobeniusSemigroupOnCompl contDiff_neg
          (isInvariantSet_neg_id_singleton_zero (n := n))).toStronglyContinuousSemigroup := by
  refine ⟨isGlobalAttractor_neg_id_singleton_zero,
    isometry_perronFrobeniusSemigroup_neg_id_compl_zero, ?_⟩
  rw [perronFrobeniusSemigroupOnCompl_def]
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hB : ball v (1 / 2) ⊆ ({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ := fun y hy h0 ↦ by
    have hv : ‖v‖ = 1 := by simp [v]
    rw [mem_singleton_iff.mp h0, mem_ball, dist_zero_left, hv] at hy; linarith
  exact not_isStronglyStable_of_indicator_ball contDiff_neg
    isClosed_singleton.isOpen_compl.measurableSet flowPreimage_neg_id_compl_zero
    measurableSet_ball (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr (by positivity)))
    measure_ball_lt_top fun t ht ↦ (flowPreimage_neg_id_compl_zero_eq t ht).symm ▸ hB

/-- For an almost forward complete $C^1$ system $\dot{x} = f(x)$ and a nonempty invariant set
$\Lambda \subseteq \mathbb{R}^n$, $\Lambda$ is an almost global attractor if and only if the
Perron-Frobenius semigroup on $L^1(\Lambda_\varepsilon^c)$ is strongly stable for every
$\varepsilon > 0$. -/
theorem isAlmostGlobalAttractor_iff_stronglyStable
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f)
    (hafc : IsAlmostForwardComplete f) {Λ : Set (EuclideanSpace ℝ (Fin n))}
    (hΛ_ne : Λ.Nonempty) (hΛ_inv : IsInvariantSet f Λ) :
    IsAlmostGlobalAttractor f Λ ↔
      ∀ ε : ℝ, 0 < ε → StronglyContinuousSemigroup.IsStronglyStable
        (perronFrobeniusSemigroupOnCompl hf
          (isInvariantSet_attractorNeighborhood hf Λ ε)).toStronglyContinuousSemigroup := by
  rw [← almost_global_attractivity_or_escape_iff_stronglyStable hf hΛ_ne hΛ_inv,
    isAlmostGlobalAttractor_iff_ae]
  refine ⟨fun ⟨_, hc⟩ ↦ by filter_upwards [hc] with _ h using Or.inr h, fun hor ↦ ⟨hΛ_inv, ?_⟩⟩
  filter_upwards [hor, compl_mem_ae_iff.mpr (isAlmostForwardComplete_iff.mp hafc)]
    with _ hx₀ h using hx₀.resolve_left h

end MainResults

end Papers.arxiv_2607_07331
