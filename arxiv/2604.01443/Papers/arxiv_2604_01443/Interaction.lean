module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nidhish Shah, Shaurjya Mandal, Asfandyar
   Azhar, "All Substitution Is Local", arXiv:2604.01443 (v1), https://arxiv.org/abs/2604.01443.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.ValueOfInformation

/-!
# Second-Order Information Interaction and the Localization Principle

This module formalizes Sections 2 and 3 of Nidhish Shah, Shaurjya Mandal, and Asfandyar Azhar,
*"All Substitution Is Local"* (`arXiv:2604.01443v1`), built on top of
`PaperLib.Probability.Bayesian.ValueOfInformation`:

1. **Second-order interaction**: `Papers.arxiv_2604_01443.deltaVoI`, measuring how observing
   channel $i$ changes the expected Value of Information of channel $j$ at prior belief $b$.
2. **Auxiliary convex value functions and subgradients**: the post-observation expected optimal
   value `Papers.arxiv_2604_01443.postValue` ($g$), its global piecewise-linear convex
   extension `Papers.arxiv_2604_01443.postValuePWLC`, the prior optimal value
   `Papers.arxiv_2604_01443.priorValue` ($h$), convexity theorems, and explicit constructive
   subgradients `Papers.arxiv_2604_01443.postValueSubgrad` and
   `Papers.arxiv_2604_01443.priorValueSubgrad` in `TauCeti.subdifferential`.
3. **Bregman decomposition**: `Papers.arxiv_2604_01443.complementForce`,
   `Papers.arxiv_2604_01443.substituteForce`, their nonnegativity and Jensen-gap identities,
   and `Papers.arxiv_2604_01443.bregman_decomposition` (together with
   `Papers.arxiv_2604_01443.bregman_decomposition_of_mem_subdifferential` for arbitrary simplex
   subgradients).
4. **Conditional independence and joint channels**:
   `Papers.arxiv_2604_01443.jointInteraction`, the sequential-to-product identity
   `Papers.arxiv_2604_01443.expectedPost_postValue_eq_expectedPost_prod`,
   `Papers.arxiv_2604_01443.deltaVoI_eq_jointInteraction_prod`, and
   `Papers.arxiv_2604_01443.deltaVoI_eq_jointInteraction_of_isCondIndep`.
5. **Independence from channel ordering and costs**:
   `Papers.arxiv_2604_01443.netVoI`, `Papers.arxiv_2604_01443.netDeltaVoI`,
   `Papers.arxiv_2604_01443.netDeltaVoI_eq_deltaVoI`, and
   `Papers.arxiv_2604_01443.deltaVoI_reward_add_const`.
6. **Interior complementarity and decision-irrelevance**:
   `Papers.arxiv_2604_01443.mem_decisionRegion_of_forall_posterior_mem`,
   `Papers.arxiv_2604_01443.substituteForce_eq_zero_of_forall_posterior_mem`,
   `Papers.arxiv_2604_01443.voi_eq_zero_of_forall_posterior_mem`,
   `Papers.arxiv_2604_01443.interior_complementarity`, and
   `Papers.arxiv_2604_01443.jointInteraction_nonneg_of_forall_posterior_mem`.
7. **Converse (boundary-crossing necessity)**:
   `substituteForce_pos_of_deltaVoI_lt_zero`,
   `exists_posterior_notMem_decisionRegion_of_deltaVoI_lt_zero`,
   `substitution_requires_boundary_crossing`,
   `exists_posterior_disjoint_decisionRegions_of_mem_interior_of_deltaVoI_lt_zero`,
   and `exists_posterior_notMem_decisionRegion_of_jointInteraction_lt_zero`.

## Main declarations

- `Papers.arxiv_2604_01443.deltaVoI`, `Papers.arxiv_2604_01443.postValue`,
  `Papers.arxiv_2604_01443.priorValue`, `Papers.arxiv_2604_01443.postValuePWLC`,
  `Papers.arxiv_2604_01443.postValueSubgrad`, `Papers.arxiv_2604_01443.priorValueSubgrad`.
- `Papers.arxiv_2604_01443.complementForce`, `Papers.arxiv_2604_01443.substituteForce`,
  `Papers.arxiv_2604_01443.bregman_decomposition`,
  `Papers.arxiv_2604_01443.bregman_decomposition_of_mem_subdifferential`.
- `Papers.arxiv_2604_01443.jointInteraction`,
  `Papers.arxiv_2604_01443.expectedPost_postValue_eq_expectedPost_prod`,
  `Papers.arxiv_2604_01443.deltaVoI_eq_jointInteraction_prod`,
  `Papers.arxiv_2604_01443.deltaVoI_eq_jointInteraction_of_isCondIndep`.
- `Papers.arxiv_2604_01443.netVoI`, `Papers.arxiv_2604_01443.netDeltaVoI`,
  `Papers.arxiv_2604_01443.netDeltaVoI_eq_deltaVoI`,
  `Papers.arxiv_2604_01443.deltaVoI_reward_add_const`.
- `Papers.arxiv_2604_01443.interior_complementarity`,
  `Papers.arxiv_2604_01443.jointInteraction_nonneg_of_forall_posterior_mem`,
  `Papers.arxiv_2604_01443.substitution_requires_boundary_crossing`,
  `exists_posterior_disjoint_decisionRegions_of_mem_interior_of_deltaVoI_lt_zero`,
  `exists_posterior_notMem_decisionRegion_of_jointInteraction_lt_zero`.

## Source correspondence

- `chapters/preliminaries.tex`:
  `\label{sec:setup}`, `\eqref{eq:g}`, `\eqref{eq:h}`,
  `\eqref{eq:bregman-jensen}`.
- `chapters/methodology.tex`:
  `\label{sec:localization}`, `\label{thm:converse}`.
-/

@[expose] public section

open scoped BigOperators
open PaperLib.ProbabilityTheory ProbabilityTheory TauCeti

namespace Papers.arxiv_2604_01443

private lemma marginalProb_mul_totalPosterior_eq {S O : Type*} [Fintype S] [Fintype O]
    {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) (k : ObsChannel S O) (o : O) (s : S) :
    marginalProb b k o * totalPosterior b k o s = k.prob s o * b s := by
  classical
  by_cases h : marginalProb b k o = 0
  · rw [totalPosterior_of_eq_zero h, h, zero_mul]
    have hsum : ∑ s', k.prob s' o * b s' = 0 := by simpa [marginalProb_def] using h
    have hterm : k.prob s o * b s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ mul_nonneg (k.nonneg s' o) (hb s')).mp hsum
        s (Finset.mem_univ s)
    exact hterm.symm
  · rw [totalPosterior_of_ne_zero h, discretePosterior_apply, mul_div_cancel₀ _ h]

private lemma mul_sup'_of_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) :
    c * s.sup' hs f = s.sup' hs fun i ↦ c * f i := by
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun i hi ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc)
  rw [hmax]
  exact Finset.le_sup' (fun i ↦ c * f i) hi₀

private lemma convexOn_univ_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

/-! ### Second-order interaction -/

section SecondOrderInteraction

variable {S A O₁ O₂ : Type*} [Fintype S] [Fintype A] [Nonempty A] [Fintype O₁] [Fintype O₂]

/-- The second-order interaction $\Delta\mathrm{VoI}(j \mid i, b)$ between observation channels
$i$ and $j$ at belief $b$, defined as the expected Value of Information of $j$ after observing
$i$ minus the prior Value of Information of $j$. -/
noncomputable def deltaVoI (R : A → S → ℝ) (i : ObsChannel S O₁) (j : ObsChannel S O₂)
    (b : S → ℝ) : ℝ :=
  expectedPost (valueOfInfo R j) b i - valueOfInfo R j b

/-- Unfolding formula for `deltaVoI`. -/
lemma deltaVoI_def (R : A → S → ℝ) (i : ObsChannel S O₁) (j : ObsChannel S O₂) (b : S → ℝ) :
    deltaVoI R i j b = expectedPost (valueOfInfo R j) b i - valueOfInfo R j b :=
  rfl

/-- Dependent-conditional expansion of `deltaVoI` omitting zero-probability outcomes of `i`. -/
lemma deltaVoI_eq_sum_dite (R : A → S → ℝ) (i : ObsChannel S O₁) (j : ObsChannel S O₂)
    (b : S → ℝ) :
    deltaVoI R i j b =
      (∑ o₁, @dite ℝ (marginalProb b i o₁ = 0) (Classical.propDecidable _)
        (fun _ ↦ 0) (fun h ↦ marginalProb b i o₁ * valueOfInfo R j (discretePosterior b i o₁ h))) -
        valueOfInfo R j b := by
  rw [deltaVoI_def, expectedPost_eq_sum_dite]

end SecondOrderInteraction

/-! ### Auxiliary convex value functions and subgradients -/

section AuxiliaryFunctions

variable {S A O : Type*} [Fintype S] [Fintype A] [Nonempty A] [Fintype O]

/-- The post-observation expected optimal value $g(b) = \mathbb{E}_{o \sim m_{b, j}}[V^*(B'(o))]$
induced by channel $j$ at belief $b$. -/
noncomputable def postValue (R : A → S → ℝ) (j : ObsChannel S O) (b : S → ℝ) : ℝ :=
  expectedPost (optimalValue R) b j

/-- Unfolding formula for `postValue`. -/
lemma postValue_def (R : A → S → ℝ) (j : ObsChannel S O) (b : S → ℝ) :
    postValue R j b = expectedPost (optimalValue R) b j :=
  rfl

/-- The prior optimal value $h(b) = V^*(b)$ at belief $b$. -/
def priorValue (R : A → S → ℝ) (b : S → ℝ) : ℝ :=
  optimalValue R b

/-- Unfolding formula for `priorValue`. -/
lemma priorValue_def (R : A → S → ℝ) (b : S → ℝ) :
    priorValue R b = optimalValue R b :=
  rfl

/-- The Value of Information of channel $j$ equals $g(b) - h(b)$. -/
lemma voi_eq_postValue_sub_priorValue (R : A → S → ℝ) (j : ObsChannel S O) (b : S → ℝ) :
    valueOfInfo R j b = postValue R j b - priorValue R b := by
  rw [valueOfInfo_def, postValue_def, priorValue_def]

/-- The global piecewise-linear convex extension of `postValue` to all vectors
$b : S \to \mathbb{R}$, given by
$\sum_{o \in O} \max_{a \in A} \sum_{s \in S} R(a, s) j(o \mid s) b(s)$. -/
def postValuePWLC (R : A → S → ℝ) (j : ObsChannel S O) (b : S → ℝ) : ℝ :=
  ∑ o : O, Finset.univ.sup' Finset.univ_nonempty fun a ↦ ∑ s, R a s * j.prob s o * b s

/-- Unfolding formula for `postValuePWLC`. -/
lemma postValuePWLC_def (R : A → S → ℝ) (j : ObsChannel S O) (b : S → ℝ) :
    postValuePWLC R j b =
      ∑ o : O, Finset.univ.sup' Finset.univ_nonempty fun a ↦ ∑ s, R a s * j.prob s o * b s :=
  rfl

private lemma marginalProb_mul_optimalValue_totalPosterior (R : A → S → ℝ)
    (j : ObsChannel S O) {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) (o : O) :
    marginalProb b j o * optimalValue R (totalPosterior b j o) =
      Finset.univ.sup' Finset.univ_nonempty fun a ↦ ∑ s, R a s * j.prob s o * b s := by
  classical
  by_cases hmarg : marginalProb b j o = 0
  · rw [hmarg, zero_mul]
    have hsum : ∑ s, j.prob s o * b s = 0 := by simpa [marginalProb_def] using hmarg
    have hterm : ∀ s, j.prob s o * b s = 0 := fun s ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ mul_nonneg (j.nonneg s' o) (hb s')).mp hsum
        s (Finset.mem_univ s)
    have hzero : (fun a : A ↦ ∑ s, R a s * j.prob s o * b s) = fun _ ↦ 0 := by
      ext a
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [mul_assoc, hterm s, mul_zero]
    rw [hzero]
    exact (Finset.sup'_const Finset.univ_nonempty (0 : ℝ)).symm
  · rw [totalPosterior_of_ne_zero hmarg, optimalValue_def,
      mul_sup'_of_nonneg Finset.univ_nonempty (marginalProb_nonneg hb j o)]
    refine congrArg (Finset.univ.sup' Finset.univ_nonempty) ?_
    ext a
    rw [expectedReward_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [discretePosterior_apply, mul_left_comm, mul_div_cancel₀ _ hmarg, mul_assoc]

/-- On every pointwise nonnegative belief vector $b$, `postValue R j b` agrees with its
piecewise-linear convex extension `postValuePWLC R j b`. -/
lemma postValue_eq_postValuePWLC (R : A → S → ℝ) (j : ObsChannel S O)
    {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) :
    postValue R j b = postValuePWLC R j b := by
  rw [postValue_def, expectedPost_def, postValuePWLC_def]
  exact Finset.sum_congr rfl fun o _ ↦ marginalProb_mul_optimalValue_totalPosterior R j hb o

/-- The piecewise-linear extension `postValuePWLC R j` is convex on $\mathbb{R}^S$. -/
theorem convexOn_postValuePWLC (R : A → S → ℝ) (j : ObsChannel S O) :
    ConvexOn ℝ Set.univ (postValuePWLC R j) := by
  have hsum : ConvexOn ℝ Set.univ
      (fun b : S → ℝ ↦ ∑ o : O, optimalValue (fun a s ↦ R a s * j.prob s o) b) :=
    convexOn_univ_sum Finset.univ _ fun o _ ↦ convexOn_optimalValue (fun a s ↦ R a s * j.prob s o)
  refine hsum.congr fun b _ ↦ ?_
  simp only [optimalValue_def, expectedReward_def, postValuePWLC_def]

/-- The post-observation value function `postValue R j` is convex on the nonnegative orthant
$\{b : S \to \mathbb{R} \mid \forall s,\, 0 \le b(s)\}$. -/
theorem convexOn_postValue (R : A → S → ℝ) (j : ObsChannel S O) :
    ConvexOn ℝ {b : S → ℝ | ∀ s, 0 ≤ b s} (postValue R j) := by
  have hΩ : Convex ℝ {b : S → ℝ | ∀ s, 0 ≤ b s} := by
    intro x hx y hy a b ha hb _ s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx s)) (mul_nonneg hb (hy s))
  exact ((convexOn_postValuePWLC R j).subset (Set.subset_univ _) hΩ).congr
    fun _ hb ↦ (postValue_eq_postValuePWLC R j hb).symm

/-- The prior optimal value function `priorValue R` is convex on $\mathbb{R}^S$. -/
theorem convexOn_priorValue (R : A → S → ℝ) :
    ConvexOn ℝ Set.univ (priorValue R) :=
  convexOn_optimalValue R

/-- Constructive subgradient of `postValuePWLC R j` (and of `postValue R j` on the nonnegative
orthant) at belief $b$, summing $s \mapsto R(a^*_o, s) j(o \mid s)$ over optimal outcome actions
$a^*_o$. -/
noncomputable def postValueSubgrad (R : A → S → ℝ) (j : ObsChannel S O) (b : S → ℝ) : S → ℝ :=
  fun s ↦ ∑ o : O,
    R (Classical.choose (exists_eq_optimalValue (fun a s' ↦ R a s' * j.prob s' o) b)) s *
      j.prob s o

/-- Unfolding formula for `postValueSubgrad`. -/
lemma postValueSubgrad_def (R : A → S → ℝ) (j : ObsChannel S O) (b : S → ℝ) :
    postValueSubgrad R j b = fun s ↦ ∑ o : O,
      R (Classical.choose (exists_eq_optimalValue (fun a s' ↦ R a s' * j.prob s' o) b)) s *
        j.prob s o :=
  rfl

/-- At every belief vector $b \in \mathbb{R}^S$, `postValueSubgrad R j b` belongs to the global
subdifferential of `postValuePWLC R j` at $b$. -/
lemma postValueSubgrad_mem_subdifferential_pwlc (R : A → S → ℝ) (j : ObsChannel S O)
    (b : S → ℝ) :
    postValueSubgrad R j b ∈
      TauCeti.subdifferential (beliefPairing S) (fun x ↦ (postValuePWLC R j x : EReal)) b := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro x'
  let Ro : O → A → S → ℝ := fun o a s ↦ R a s * j.prob s o
  let aOpt : O → A := fun o ↦ Classical.choose (exists_eq_optimalValue (Ro o) b)
  have hsub : ∀ o : O,
      optimalValue (Ro o) b + beliefPairing S (x' - b) (Ro o (aOpt o)) ≤
        optimalValue (Ro o) x' := fun o ↦
    (TauCeti.mem_subdifferential_coe_iff (beliefPairing S) (optimalValue (Ro o))).mp
      (expectedReward_mem_subdifferential_optimalValue
        (Classical.choose_spec (exists_eq_optimalValue (Ro o) b))) x'
  have hpwlc : ∀ z : S → ℝ, postValuePWLC R j z = ∑ o : O, optimalValue (Ro o) z := fun z ↦ by
    simp only [postValuePWLC_def, optimalValue_def, expectedReward_def, Ro]
  have hpair : beliefPairing S (x' - b) (postValueSubgrad R j b) =
      ∑ o : O, beliefPairing S (x' - b) (Ro o (aOpt o)) := by
    simp only [beliefPairing_apply, postValueSubgrad_def, Pi.sub_apply, Finset.mul_sum, Ro, aOpt]
    exact Finset.sum_comm
  rw [hpwlc b, hpwlc x', hpair, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun o _ ↦ hsub o

/-- For any two pointwise nonnegative vectors $p, b : S \to \mathbb{R}$, the Bregman divergence of
`postValue R j` with subgradient `postValueSubgrad R j b` from $p$ to $b$ is nonnegative. -/
lemma bregmanDiv_postValue_nonneg (R : A → S → ℝ) (j : ObsChannel S O)
    {p b : S → ℝ} (hb : ∀ s, 0 ≤ b s) (hp : ∀ s, 0 ≤ p s) :
    0 ≤ bregmanDiv (postValue R j) (postValueSubgrad R j b) p b := by
  have hsub := bregmanDiv_nonneg_of_mem_subdifferential (p := p)
    (postValueSubgrad_mem_subdifferential_pwlc R j b)
  simpa only [bregmanDiv_def, postValue_eq_postValuePWLC R j hb,
    postValue_eq_postValuePWLC R j hp] using hsub

/-- On any probability distribution $b$, `postValueSubgrad R j b` belongs to the simplex-restricted
subdifferential of `postValue R j` at $b$. -/
lemma postValueSubgrad_mem_subdifferential_simplex (R : A → S → ℝ) (j : ObsChannel S O)
    {b : S → ℝ} [DecidablePred (· ∈ {x : S → ℝ | IsProbDist x})] (hb : IsProbDist b) :
    postValueSubgrad R j b ∈
      TauCeti.subdifferential (beliefPairing S)
        (fun x ↦ if IsProbDist x then (postValue R j x : EReal) else ⊤) b := by
  refine (TauCeti.mem_subdifferential_ite_iff (beliefPairing S)
    (Ω := {x : S → ℝ | IsProbDist x}) (u := postValue R j) hb).mpr fun x' hx' ↦ ?_
  have hsub := (TauCeti.mem_subdifferential_coe_iff (beliefPairing S) (postValuePWLC R j)).mp
    (postValueSubgrad_mem_subdifferential_pwlc R j b) x'
  rwa [postValue_eq_postValuePWLC R j hb.nonneg, postValue_eq_postValuePWLC R j hx'.nonneg]

/-- Constructive subgradient of `priorValue R` at belief $b$, given by the reward vector
$R(a^*, \cdot)$ of an action $a^*$ attaining `optimalValue R b`. -/
noncomputable def priorValueSubgrad (R : A → S → ℝ) (b : S → ℝ) : S → ℝ :=
  R (Classical.choose (exists_eq_optimalValue R b))

/-- Unfolding formula for `priorValueSubgrad`. -/
lemma priorValueSubgrad_def (R : A → S → ℝ) (b : S → ℝ) :
    priorValueSubgrad R b = R (Classical.choose (exists_eq_optimalValue R b)) :=
  rfl

/-- At every belief vector $b \in \mathbb{R}^S$, `priorValueSubgrad R b` belongs to the global
subdifferential of `priorValue R` at $b$. -/
lemma priorValueSubgrad_mem_subdifferential (R : A → S → ℝ) (b : S → ℝ) :
    priorValueSubgrad R b ∈
      TauCeti.subdifferential (beliefPairing S) (fun x ↦ (priorValue R x : EReal)) b :=
  expectedReward_mem_subdifferential_optimalValue
    (Classical.choose_spec (exists_eq_optimalValue R b))

/-- On any probability distribution $b$, `priorValueSubgrad R b` belongs to the simplex-restricted
subdifferential of `priorValue R` at $b$. -/
lemma priorValueSubgrad_mem_subdifferential_simplex (R : A → S → ℝ)
    {b : S → ℝ} [DecidablePred (· ∈ {x : S → ℝ | IsProbDist x})] (hb : IsProbDist b) :
    priorValueSubgrad R b ∈
      TauCeti.subdifferential (beliefPairing S)
        (fun x ↦ if IsProbDist x then (priorValue R x : EReal) else ⊤) b := by
  refine (TauCeti.mem_subdifferential_ite_iff (beliefPairing S)
    (Ω := {x : S → ℝ | IsProbDist x}) (u := priorValue R) hb).mpr fun x' _ ↦ ?_
  exact (TauCeti.mem_subdifferential_coe_iff (beliefPairing S) (priorValue R)).mp
    (priorValueSubgrad_mem_subdifferential R b) x'

end AuxiliaryFunctions

/-! ### Bregman decomposition of second-order interaction -/

section BregmanDecomposition

variable {S A O₁ O₂ : Type*} [Fintype S] [Fintype A] [Nonempty A] [Fintype O₁] [Fintype O₂]

/-- The complement force $\mathbb{E}[D_g(B'(o_i) \| b)]$ measuring how much channel $i$ moves
beliefs toward regions where channel $j$ is more informative. -/
noncomputable def complementForce (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) (b : S → ℝ) : ℝ :=
  expectedBregmanDiv (postValue R j) (postValueSubgrad R j b) b i

/-- Unfolding formula for `complementForce`. -/
lemma complementForce_def (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) (b : S → ℝ) :
    complementForce R i j b =
      expectedBregmanDiv (postValue R j) (postValueSubgrad R j b) b i :=
  rfl

/-- The substitute force $\mathbb{E}[D_h(B'(o_i) \| b)]$ measuring how much channel $i$ resolves
the current decision problem. -/
noncomputable def substituteForce (R : A → S → ℝ) (i : ObsChannel S O₁) (b : S → ℝ) : ℝ :=
  expectedBregmanDiv (priorValue R) (priorValueSubgrad R b) b i

/-- Unfolding formula for `substituteForce`. -/
lemma substituteForce_def (R : A → S → ℝ) (i : ObsChannel S O₁) (b : S → ℝ) :
    substituteForce R i b = expectedBregmanDiv (priorValue R) (priorValueSubgrad R b) b i :=
  rfl

/-- By the Bayesian martingale identity, `complementForce` equals the Jensen gap of `postValue`. -/
lemma complementForce_eq_jensenGap (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) {b : S → ℝ} (hb : IsProbDist b) :
    complementForce R i j b = jensenGap (postValue R j) b i :=
  expectedBregmanDiv_eq_jensenGap (postValue R j) (postValueSubgrad R j b) hb i

/-- By the Bayesian martingale identity, `substituteForce` equals the Jensen gap of
`priorValue`. -/
lemma substituteForce_eq_jensenGap (R : A → S → ℝ) (i : ObsChannel S O₁)
    {b : S → ℝ} (hb : IsProbDist b) :
    substituteForce R i b = jensenGap (priorValue R) b i :=
  expectedBregmanDiv_eq_jensenGap (priorValue R) (priorValueSubgrad R b) hb i

/-- The substitute force of channel $i$ equals the Value of Information `valueOfInfo R i b`. -/
lemma substituteForce_eq_voi (R : A → S → ℝ) (i : ObsChannel S O₁)
    {b : S → ℝ} (hb : IsProbDist b) :
    substituteForce R i b = valueOfInfo R i b :=
  (substituteForce_eq_jensenGap R i hb).trans (valueOfInfo_eq_jensenGap R i b).symm

/-- The complement force is nonnegative on every prior probability distribution. -/
theorem complementForce_nonneg (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) {b : S → ℝ} (hb : IsProbDist b) :
    0 ≤ complementForce R i j b := by
  rw [complementForce_def, expectedBregmanDiv_def, expectedPost_def]
  exact Finset.sum_nonneg fun o _ ↦ mul_nonneg (marginalProb_nonneg hb.nonneg i o)
    (bregmanDiv_postValue_nonneg R j hb.nonneg (isProbDist_totalPosterior hb i o).nonneg)

/-- The substitute force is nonnegative on every prior probability distribution. -/
theorem substituteForce_nonneg (R : A → S → ℝ) (i : ObsChannel S O₁)
    {b : S → ℝ} (hb : IsProbDist b) :
    0 ≤ substituteForce R i b := by
  rw [substituteForce_eq_voi R i hb]
  exact valueOfInfo_nonneg R i hb

/-- **Bregman decomposition of second-order interaction**: on any prior probability distribution
$b$, $\Delta\mathrm{VoI}(j \mid i, b) = \mathrm{complementForce} - \mathrm{substituteForce}$. -/
theorem bregman_decomposition (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) {b : S → ℝ} (hb : IsProbDist b) :
    deltaVoI R i j b = complementForce R i j b - substituteForce R i b := by
  have hexp : expectedPost (valueOfInfo R j) b i =
      expectedPost (postValue R j) b i - expectedPost (priorValue R) b i := by
    rw [← expectedPost_sub]
    congr 1
    funext p
    exact voi_eq_postValue_sub_priorValue R j p
  rw [complementForce_eq_jensenGap R i j hb, substituteForce_eq_jensenGap R i hb,
    deltaVoI_def, hexp, voi_eq_postValue_sub_priorValue, jensenGap_def, jensenGap_def]
  ring

/-- **Bregman decomposition for arbitrary simplex subgradients**: for any simplex subgradients
$\xi_g \in \partial_{\Delta} g(b)$ and $\xi_h \in \partial_{\Delta} h(b)$,
$\Delta\mathrm{VoI}(j \mid i, b) = \mathbb{E}[D_g^{\xi_g}(B' \| b)] -
\mathbb{E}[D_h^{\xi_h}(B' \| b)]$ and both expected Bregman divergences are nonnegative. -/
theorem bregman_decomposition_of_mem_subdifferential
    [DecidablePred (· ∈ {x : S → ℝ | IsProbDist x})]
    (R : A → S → ℝ) (i : ObsChannel S O₁) (j : ObsChannel S O₂)
    {b ξg ξh : S → ℝ} (hb : IsProbDist b)
    (hξg : ξg ∈ TauCeti.subdifferential (beliefPairing S)
      (fun x ↦ if IsProbDist x then (postValue R j x : EReal) else ⊤) b)
    (hξh : ξh ∈ TauCeti.subdifferential (beliefPairing S)
      (fun x ↦ if IsProbDist x then (priorValue R x : EReal) else ⊤) b) :
    deltaVoI R i j b =
      expectedBregmanDiv (postValue R j) ξg b i - expectedBregmanDiv (priorValue R) ξh b i ∧
    0 ≤ expectedBregmanDiv (postValue R j) ξg b i ∧
    0 ≤ expectedBregmanDiv (priorValue R) ξh b i := by
  have hg_eq : expectedBregmanDiv (postValue R j) ξg b i = complementForce R i j b := by
    rw [expectedBregmanDiv_eq_jensenGap (postValue R j) ξg hb i,
      complementForce_eq_jensenGap R i j hb]
  have hh_eq : expectedBregmanDiv (priorValue R) ξh b i = substituteForce R i b := by
    rw [expectedBregmanDiv_eq_jensenGap (priorValue R) ξh hb i,
      substituteForce_eq_jensenGap R i hb]
  refine ⟨?_, ?_, ?_⟩
  · rw [hg_eq, hh_eq, bregman_decomposition R i j hb]
  · rw [expectedBregmanDiv_def, expectedPost_def]
    exact Finset.sum_nonneg fun o _ ↦ mul_nonneg (marginalProb_nonneg hb.nonneg i o)
      (bregmanDiv_nonneg_of_mem_subdifferential_on (Ω := {x : S → ℝ | IsProbDist x})
        (isProbDist_totalPosterior hb i o) hb hξg)
  · rw [expectedBregmanDiv_def, expectedPost_def]
    exact Finset.sum_nonneg fun o _ ↦ mul_nonneg (marginalProb_nonneg hb.nonneg i o)
      (bregmanDiv_nonneg_of_mem_subdifferential_on (Ω := {x : S → ℝ | IsProbDist x})
        (isProbDist_totalPosterior hb i o) hb hξh)

end BregmanDecomposition

/-! ### Conditional independence and joint channels -/

section JointChannels

variable {S A O₁ O₂ : Type*} [Fintype S] [Fintype A] [Nonempty A] [Fintype O₁] [Fintype O₂]

/-- The joint interaction $\mathrm{VoI}(k, b) - \mathrm{VoI}(k.\mathrm{fst}, b) -
\mathrm{VoI}(k.\mathrm{snd}, b)$ of an arbitrary joint observation channel
$k : \mathrm{ObsChannel}\, S\, (O_1 \times O_2)$. -/
noncomputable def jointInteraction (R : A → S → ℝ) (k : ObsChannel S (O₁ × O₂))
    (b : S → ℝ) : ℝ :=
  valueOfInfo R k b - valueOfInfo R k.fst b - valueOfInfo R k.snd b

/-- Unfolding formula for `jointInteraction`. -/
lemma jointInteraction_def (R : A → S → ℝ) (k : ObsChannel S (O₁ × O₂)) (b : S → ℝ) :
    jointInteraction R k b = valueOfInfo R k b - valueOfInfo R k.fst b - valueOfInfo R k.snd b :=
  rfl

/-- Iterated posterior expectation of `postValue R j` under channel `i` equals the posterior
expectation of `optimalValue R` under the conditionally independent product channel `i.prod j`. -/
theorem expectedPost_postValue_eq_expectedPost_prod (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) {b : S → ℝ} (hb : IsProbDist b) :
    expectedPost (postValue R j) b i = expectedPost (optimalValue R) b (i.prod j) := by
  rw [← postValue_def R (i.prod j) b, postValue_eq_postValuePWLC R (i.prod j) hb.nonneg,
    expectedPost_def, postValuePWLC_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o₁ _ ↦ ?_
  rw [postValue_eq_postValuePWLC R j (isProbDist_totalPosterior hb i o₁).nonneg,
    postValuePWLC_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o₂ _ ↦ ?_
  rw [mul_sup'_of_nonneg Finset.univ_nonempty (marginalProb_nonneg hb.nonneg i o₁)]
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) ?_
  ext a
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmul := marginalProb_mul_totalPosterior_eq hb.nonneg i o₁ s
  calc marginalProb b i o₁ * (R a s * j.prob s o₂ * totalPosterior b i o₁ s)
      = R a s * j.prob s o₂ * (marginalProb b i o₁ * totalPosterior b i o₁ s) := by ring
    _ = R a s * j.prob s o₂ * (i.prob s o₁ * b s) := by rw [hmul]
    _ = R a s * (i.prod j).prob s (o₁, o₂) * b s := by
      rw [ObsChannel.prod_prob_apply]
      ring

/-- For any two channels $i$ and $j$, `deltaVoI R i j b` equals
`jointInteraction R (i.prod j) b`. -/
theorem deltaVoI_eq_jointInteraction_prod (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) {b : S → ℝ} (hb : IsProbDist b) :
    deltaVoI R i j b = jointInteraction R (i.prod j) b := by
  have hexp : expectedPost (valueOfInfo R j) b i =
      expectedPost (postValue R j) b i - expectedPost (optimalValue R) b i := by
    rw [← expectedPost_sub]
    congr 1
    funext p
    rw [valueOfInfo_def, postValue_def]
  rw [deltaVoI_def, hexp, expectedPost_postValue_eq_expectedPost_prod R i j hb,
    jointInteraction_def, ObsChannel.fst_prod, ObsChannel.snd_prod,
    valueOfInfo_def, valueOfInfo_def, valueOfInfo_def]
  ring

/-- For any conditionally independent joint channel $k$, `deltaVoI R k.fst k.snd b` equals
`jointInteraction R k b`. -/
theorem deltaVoI_eq_jointInteraction_of_isCondIndep (R : A → S → ℝ)
    (k : ObsChannel S (O₁ × O₂)) {b : S → ℝ} (hb : IsProbDist b) (hk : k.IsCondIndep) :
    deltaVoI R k.fst k.snd b = jointInteraction R k b := by
  rw [ObsChannel.isCondIndep_def] at hk
  rw [deltaVoI_eq_jointInteraction_prod R k.fst k.snd hb, ← hk]

end JointChannels

/-! ### Independence from channel ordering and costs -/

section CostInvariance

variable {S A O O₁ O₂ : Type*} [Fintype S] [Fintype A] [Nonempty A]
  [Fintype O] [Fintype O₁] [Fintype O₂]

/-- The net Value of Information of channel $k$ with per-use cost `cost` at belief $b$. -/
noncomputable def netVoI (R : A → S → ℝ) (cost : ℝ) (k : ObsChannel S O) (b : S → ℝ) : ℝ :=
  valueOfInfo R k b - cost

/-- Unfolding formula for `netVoI`. -/
lemma netVoI_def (R : A → S → ℝ) (cost : ℝ) (k : ObsChannel S O) (b : S → ℝ) :
    netVoI R cost k b = valueOfInfo R k b - cost :=
  rfl

/-- The second-order interaction computed using net Values of Information with separate per-use
costs `costI` and `costJ`. -/
noncomputable def netDeltaVoI (R : A → S → ℝ) (_costI costJ : ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) (b : S → ℝ) : ℝ :=
  expectedPost (netVoI R costJ j) b i - netVoI R costJ j b

/-- Unfolding formula for `netDeltaVoI`. -/
lemma netDeltaVoI_def (R : A → S → ℝ) (costI costJ : ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) (b : S → ℝ) :
    netDeltaVoI R costI costJ i j b = expectedPost (netVoI R costJ j) b i - netVoI R costJ j b :=
  rfl

/-- Separate per-use channel costs cancel identically in `netDeltaVoI`. -/
theorem netDeltaVoI_eq_deltaVoI (R : A → S → ℝ) (costI costJ : ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) {b : S → ℝ} (hb : IsProbDist b) :
    netDeltaVoI R costI costJ i j b = deltaVoI R i j b := by
  have hexp : expectedPost (netVoI R costJ j) b i =
      expectedPost (valueOfInfo R j) b i - costJ := by
    nth_rw 2 [← expectedPost_const costJ hb i]
    rw [← expectedPost_sub]
    congr 1
  rw [netDeltaVoI_def, hexp, netVoI_def, deltaVoI_def]
  ring

/-- Adding an arbitrary constant $c \in \mathbb{R}$ to all rewards leaves `deltaVoI` unchanged. -/
theorem deltaVoI_reward_add_const (R : A → S → ℝ) (c : ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) {b : S → ℝ} (hb : IsProbDist b) :
    deltaVoI (fun a s ↦ R a s + c) i j b = deltaVoI R i j b := by
  rw [deltaVoI_def, deltaVoI_def, expectedPost_def, expectedPost_def,
    valueOfInfo_add_const R c j hb]
  congr 1
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [valueOfInfo_add_const R c j (isProbDist_totalPosterior hb i o)]

end CostInvariance

/-! ### Interior complementarity and decision-irrelevance -/

section InteriorComplementarity

variable {S A O₁ O₂ : Type*} [Fintype S] [Fintype O₁] [Fintype O₂]

/-- If every positive-probability posterior of channel $i$ lies in the closed decision region
`decisionRegion R a`, then the prior $b$ also lies in `decisionRegion R a`. -/
lemma mem_decisionRegion_of_forall_posterior_mem (R : A → S → ℝ) (i : ObsChannel S O₁)
    {b : S → ℝ} (hb : IsProbDist b) (a : A)
    (hpost : ∀ o (h : marginalProb b i o ≠ 0), discretePosterior b i o h ∈ decisionRegion R a) :
    b ∈ decisionRegion R a := by
  rw [mem_decisionRegion_iff]
  refine ⟨hb, fun a' ↦ ?_⟩
  have hexp : ∀ a'', expectedReward R a'' b =
      ∑ o, marginalProb b i o * expectedReward R a'' (totalPosterior b i o) := by
    intro a''
    rw [expectedReward_def]
    calc ∑ s, R a'' s * b s
        = ∑ s, R a'' s * ∑ o, marginalProb b i o * totalPosterior b i o s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [sum_marginalProb_mul_totalPosterior_eq hb.nonneg i s]
      _ = ∑ o, marginalProb b i o * ∑ s, R a'' s * totalPosterior b i o s := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ o, marginalProb b i o * expectedReward R a'' (totalPosterior b i o) := by
          simp_rw [expectedReward_def]
  rw [hexp a', hexp a]
  refine Finset.sum_le_sum fun o _ ↦ ?_
  by_cases ho : marginalProb b i o = 0
  · rw [ho, zero_mul, zero_mul]
  · rw [totalPosterior_of_ne_zero ho]
    exact mul_le_mul_of_nonneg_left
      (((mem_decisionRegion_iff R a (discretePosterior b i o ho)).mp (hpost o ho)).2 a')
      (marginalProb_nonneg hb.nonneg i o)

private lemma forall_totalPosterior_mem_decisionRegion (R : A → S → ℝ) (i : ObsChannel S O₁)
    {b : S → ℝ} (hb : IsProbDist b) (a : A)
    (hpost : ∀ o (h : marginalProb b i o ≠ 0), discretePosterior b i o h ∈ decisionRegion R a) :
    ∀ o, totalPosterior b i o ∈ decisionRegion R a := by
  have hb_mem := mem_decisionRegion_of_forall_posterior_mem R i hb a hpost
  intro o
  by_cases ho : marginalProb b i o = 0
  · rw [totalPosterior_of_eq_zero ho]
    exact hb_mem
  · rw [totalPosterior_of_ne_zero ho]
    exact hpost o ho

variable [Fintype A] [Nonempty A]

/-- When all positive-probability posteriors of channel $i$ remain in `decisionRegion R a`,
channel $i$ is decision-irrelevant: its Value of Information is zero. -/
theorem voi_eq_zero_of_forall_posterior_mem (R : A → S → ℝ) (i : ObsChannel S O₁)
    {b : S → ℝ} (hb : IsProbDist b) (a : A)
    (hpost : ∀ o (h : marginalProb b i o ≠ 0), discretePosterior b i o h ∈ decisionRegion R a) :
    valueOfInfo R i b = 0 :=
  valueOfInfo_eq_zero_of_forall_mem_decisionRegion R i hb a
    (forall_totalPosterior_mem_decisionRegion R i hb a hpost)

/-- When all positive-probability posteriors of channel $i$ remain in `decisionRegion R a`,
the substitute force of channel $i$ vanishes. -/
theorem substituteForce_eq_zero_of_forall_posterior_mem (R : A → S → ℝ) (i : ObsChannel S O₁)
    {b : S → ℝ} (hb : IsProbDist b) (a : A)
    (hpost : ∀ o (h : marginalProb b i o ≠ 0), discretePosterior b i o h ∈ decisionRegion R a) :
    substituteForce R i b = 0 := by
  rw [substituteForce_eq_voi R i hb]
  exact voi_eq_zero_of_forall_posterior_mem R i hb a hpost

/-- **Interior complementarity**: if all positive-probability posteriors of channel $i$ lie in
the same closed decision region `decisionRegion R a`, then $\Delta\mathrm{VoI}(j \mid i, b) \ge 0$
for any channel $j$ (even without conditional independence). -/
theorem interior_complementarity (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) {b : S → ℝ} (hb : IsProbDist b) (a : A)
    (hpost : ∀ o (h : marginalProb b i o ≠ 0), discretePosterior b i o h ∈ decisionRegion R a) :
    0 ≤ deltaVoI R i j b := by
  rw [bregman_decomposition R i j hb,
    substituteForce_eq_zero_of_forall_posterior_mem R i hb a hpost, sub_zero]
  exact complementForce_nonneg R i j hb

/-- **Interior complementarity for arbitrary correlated joint channels**: if all
positive-probability posteriors of the first coordinate channel $k.\mathrm{fst}$ lie in the same
closed decision region `decisionRegion R a`, then the joint interaction
`jointInteraction R k b` is nonnegative. -/
theorem jointInteraction_nonneg_of_forall_posterior_mem (R : A → S → ℝ)
    (k : ObsChannel S (O₁ × O₂)) {b : S → ℝ} (hb : IsProbDist b) (a : A)
    (hpost : ∀ o₁ (h : marginalProb b k.fst o₁ ≠ 0),
      discretePosterior b k.fst o₁ h ∈ decisionRegion R a) :
    0 ≤ jointInteraction R k b := by
  rw [jointInteraction_def, voi_eq_zero_of_forall_posterior_mem R k.fst hb a hpost, sub_zero,
    sub_nonneg]
  exact valueOfInfo_comp_snd_le R k hb

end InteriorComplementarity

/-! ### Converse: substitution requires boundary-crossing -/

section BoundaryCrossingConverse

variable {S A O₁ O₂ : Type*} [Fintype S] [Fintype A] [Nonempty A] [Fintype O₁] [Fintype O₂]

/-- Whenever $\Delta\mathrm{VoI}(j \mid i, b) < 0$, the substitute force of channel $i$ is
strictly positive. -/
theorem substituteForce_pos_of_deltaVoI_lt_zero (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) {b : S → ℝ} (hb : IsProbDist b) (hlt : deltaVoI R i j b < 0) :
    0 < substituteForce R i b := by
  have hdecomp := bregman_decomposition R i j hb
  have hcomp := complementForce_nonneg R i j hb
  linarith

/-- Whenever $\Delta\mathrm{VoI}(j \mid i, b) < 0$, for every action $a$ there is a
positive-probability outcome of $i$ whose posterior leaves `decisionRegion R a`. -/
theorem exists_posterior_notMem_decisionRegion_of_deltaVoI_lt_zero (R : A → S → ℝ)
    (i : ObsChannel S O₁) (j : ObsChannel S O₂) {b : S → ℝ} (hb : IsProbDist b)
    (hlt : deltaVoI R i j b < 0) (a : A) :
    ∃ o, ∃ (h : marginalProb b i o ≠ 0), discretePosterior b i o h ∉ decisionRegion R a := by
  by_contra! hpost
  exact not_le_of_gt hlt (interior_complementarity R i j hb a hpost)

/-- **Converse (substitution requires boundary-crossing)**: if
$\Delta\mathrm{VoI}(j \mid i, b) < 0$, then for every action $a$ optimal at $b$, some
positive-probability posterior of $i$ leaves `decisionRegion R a`, and in particular some
positive-probability posterior has a strictly different set of optimal actions from $b$. -/
theorem substitution_requires_boundary_crossing (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) {b : S → ℝ} (hb : IsProbDist b) (hlt : deltaVoI R i j b < 0) :
    (∀ a, b ∈ decisionRegion R a →
      ∃ o, ∃ (h : marginalProb b i o ≠ 0), discretePosterior b i o h ∉ decisionRegion R a) ∧
    ∃ o, ∃ (h : marginalProb b i o ≠ 0),
      {a | discretePosterior b i o h ∈ decisionRegion R a} ≠ {a | b ∈ decisionRegion R a} := by
  have hleave : ∀ a, ∃ o, ∃ (h : marginalProb b i o ≠ 0),
      discretePosterior b i o h ∉ decisionRegion R a :=
    exists_posterior_notMem_decisionRegion_of_deltaVoI_lt_zero R i j hb hlt
  refine ⟨fun a _ ↦ hleave a, ?_⟩
  obtain ⟨a₀, ha₀⟩ := exists_mem_decisionRegion_of_isProbDist R hb
  obtain ⟨o, h, hnot⟩ := hleave a₀
  refine ⟨o, h, fun heq ↦ hnot ?_⟩
  have ha₀' : a₀ ∈ {a | discretePosterior b i o h ∈ decisionRegion R a} := by
    rw [heq]
    exact ha₀
  exact ha₀'

/-- When $b$ lies in the strict interior decision region `interiorDecisionRegion R a` and
$\Delta\mathrm{VoI}(j \mid i, b) < 0$, some positive-probability posterior of $i$ leaves
`decisionRegion R a` and has a disjoint set of optimal actions from $b$. -/
theorem exists_posterior_disjoint_decisionRegions_of_mem_interior_of_deltaVoI_lt_zero
    (R : A → S → ℝ) (i : ObsChannel S O₁) (j : ObsChannel S O₂)
    {b : S → ℝ} (hb : IsProbDist b) (hlt : deltaVoI R i j b < 0)
    {a : A} (hint : b ∈ interiorDecisionRegion R a) :
    ∃ o, ∃ (h : marginalProb b i o ≠ 0),
      discretePosterior b i o h ∉ decisionRegion R a ∧
      Disjoint {a' | b ∈ decisionRegion R a'}
        {a' | discretePosterior b i o h ∈ decisionRegion R a'} := by
  obtain ⟨o, h, hnot⟩ :=
    exists_posterior_notMem_decisionRegion_of_deltaVoI_lt_zero R i j hb hlt a
  refine ⟨o, h, hnot, Set.disjoint_left.mpr fun a' hb_a' hp_a' ↦ ?_⟩
  have ha_eq : a' = a := by
    by_contra hne
    have hlt' := ((mem_interiorDecisionRegion_iff R a b).mp hint).2 a' hne
    have hle' := ((mem_decisionRegion_iff R a' b).mp hb_a').2 a
    linarith
  subst ha_eq
  exact hnot hp_a'

/-- **Converse for arbitrary correlated joint channels**: if `jointInteraction R k b < 0`, then
for every action $a$ optimal at $b$, some positive-probability posterior of $k.\mathrm{fst}$ leaves
`decisionRegion R a`, and some positive-probability posterior of $k.\mathrm{fst}$ has a
different set of optimal actions from $b$. -/
theorem exists_posterior_notMem_decisionRegion_of_jointInteraction_lt_zero
    (R : A → S → ℝ) (k : ObsChannel S (O₁ × O₂)) {b : S → ℝ}
    (hb : IsProbDist b) (hlt : jointInteraction R k b < 0) :
    (∀ a, b ∈ decisionRegion R a → ∃ o₁, ∃ (h : marginalProb b k.fst o₁ ≠ 0),
      discretePosterior b k.fst o₁ h ∉ decisionRegion R a) ∧
    ∃ o₁, ∃ (h : marginalProb b k.fst o₁ ≠ 0),
      {a | discretePosterior b k.fst o₁ h ∈ decisionRegion R a} ≠ {a | b ∈ decisionRegion R a} := by
  have hleave : ∀ a, ∃ o₁, ∃ (h : marginalProb b k.fst o₁ ≠ 0),
      discretePosterior b k.fst o₁ h ∉ decisionRegion R a := by
    intro a
    by_contra! hpost
    exact not_le_of_gt hlt (jointInteraction_nonneg_of_forall_posterior_mem R k hb a hpost)
  refine ⟨fun a _ ↦ hleave a, ?_⟩
  obtain ⟨a₀, ha₀⟩ := exists_mem_decisionRegion_of_isProbDist R hb
  obtain ⟨o₁, h, hnot⟩ := hleave a₀
  refine ⟨o₁, h, fun heq ↦ hnot ?_⟩
  have ha₀' : a₀ ∈ {a | discretePosterior b k.fst o₁ h ∈ decisionRegion R a} := by
    rw [heq]
    exact ha₀
  exact ha₀'

end BoundaryCrossingConverse

end Papers.arxiv_2604_01443
