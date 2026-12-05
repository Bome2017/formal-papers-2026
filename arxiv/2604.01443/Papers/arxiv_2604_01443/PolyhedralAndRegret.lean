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

public import Papers.arxiv_2604_01443.Interaction

/-!
# Piecewise-Linear Structure and Regret Interpretation

This module formalizes Appendix A and Appendix B of Nidhish Shah, Shaurjya Mandal, and Asfandyar
Azhar, *"All Substitution Is Local"* (`arXiv:2604.01443v1`), on top of
`Papers.arxiv_2604_01443.Interaction`:

1. **Piecewise-linear structure**: unnormalized posterior-value cancellation
   (`Papers.arxiv_2604_01443.unnorm_posterior_value` and
   `Papers.arxiv_2604_01443.unnorm_posterior_value_of_ne_zero`), the representation of expected
   posterior optimal value as a sum of maxima of linear functionals
   (`Papers.arxiv_2604_01443.expected_value_as_sup_linear`), the global alternating-sum extension
   `Papers.arxiv_2604_01443.deltaVoIPWLC` agreeing with `Papers.arxiv_2604_01443.deltaVoI` on
   the nonnegative orthant (`Papers.arxiv_2604_01443.deltaVoI_eq_pwlc_alternating_sum`), and
   piecewise-affine (`TauCeti.IsPiecewiseAffineOn`), piecewise-linear (`TauCeti.IsPLOn`), and
   continuity (`ContinuousOn`) theorems on the nonnegative orthant and on the probability simplex.
2. **Regret interpretation**: identification of the prior-value Bregman divergence
   `bregmanDiv (priorValue R) (R a) b' b` with expected regret `regret R a b'` on the decision
   region `decisionRegion R a` (`Papers.arxiv_2604_01443.bregmanDiv_priorValue_eq_regret`), its
   posterior expectation identity
   (`Papers.arxiv_2604_01443.expectedBregmanDiv_priorValue_eq_expectedPost_regret`), and the
   identification of `Papers.arxiv_2604_01443.substituteForce` with expected posterior regret
   (`Papers.arxiv_2604_01443.substituteForce_eq_expectedPost_regret`).

## Main declarations

- `Papers.arxiv_2604_01443.unnorm_posterior_value`,
  `Papers.arxiv_2604_01443.unnorm_posterior_value_of_ne_zero`,
  `Papers.arxiv_2604_01443.expected_value_as_sup_linear`.
- `Papers.arxiv_2604_01443.deltaVoIPWLC`, `Papers.arxiv_2604_01443.deltaVoIPWLC_def`,
  `Papers.arxiv_2604_01443.deltaVoI_eq_pwlc_alternating_sum`.
- `Papers.arxiv_2604_01443.isPiecewiseAffineOn_postValuePWLC`,
  `Papers.arxiv_2604_01443.isPiecewiseAffineOn_deltaVoIPWLC`,
  `Papers.arxiv_2604_01443.isPiecewiseAffineOn_deltaVoI_nonneg`,
  `Papers.arxiv_2604_01443.isPiecewiseAffineOn_deltaVoI`,
  `Papers.arxiv_2604_01443.isPLOn_deltaVoI`, `Papers.arxiv_2604_01443.continuousOn_deltaVoI`.
- `Papers.arxiv_2604_01443.bregmanDiv_priorValue_eq_regret`,
  `Papers.arxiv_2604_01443.expectedBregmanDiv_priorValue_eq_expectedPost_regret`,
  `Papers.arxiv_2604_01443.substituteForce_eq_expectedPost_regret`.

## Source correspondence

- `chapters/appendix.tex`:
  `\label{app:polyhedral}`, `\label{app:regret}`.
-/

@[expose] public section

open scoped BigOperators
open PaperLib.ProbabilityTheory ProbabilityTheory TauCeti

namespace Papers.arxiv_2604_01443

private lemma mul_sup'_of_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) :
    c * s.sup' hs f = s.sup' hs fun i ↦ c * f i := by
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  refine le_antisymm ?_ (Finset.sup'_le hs _ fun i hi ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc)
  rw [hmax]
  exact Finset.le_sup' (fun i ↦ c * f i) hi₀

private lemma totalPosterior_nonneg {S O : Type*} [Fintype S] [Fintype O]
    {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) (k : ObsChannel S O) (o : O) (s : S) :
    0 ≤ totalPosterior b k o s := by
  classical
  by_cases h : marginalProb b k o = 0
  · rw [totalPosterior_of_eq_zero h]
    exact hb s
  · rw [totalPosterior_of_ne_zero h, discretePosterior_apply]
    exact div_nonneg (mul_nonneg (k.nonneg s o) (hb s)) (marginalProb_nonneg hb k o)

private lemma marginalProb_mul_totalPosterior_eq {S O : Type*} [Fintype S] [Fintype O]
    {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) (k : ObsChannel S O) (o : O) (s : S) :
    marginalProb b k o * totalPosterior b k o s = k.prob s o * b s := by
  classical
  by_cases h : marginalProb b k o = 0
  · rw [totalPosterior_of_eq_zero h, h, zero_mul]
    have hsum : ∑ s', k.prob s' o * b s' = 0 := by rwa [marginalProb_def] at h
    have hterm : k.prob s o * b s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ mul_nonneg (k.nonneg s' o) (hb s')).mp hsum
        s (Finset.mem_univ s)
    exact hterm.symm
  · rw [totalPosterior_of_ne_zero h, discretePosterior_apply, mul_div_cancel₀ _ h]

private lemma isPiecewiseAffineOn_add {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {f g : E → F} {V : Set E}
    (hf : TauCeti.IsPiecewiseAffineOn f V) (hg : TauCeti.IsPiecewiseAffineOn g V) :
    TauCeti.IsPiecewiseAffineOn (fun x ↦ f x + g x) V := by
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hf
  obtain ⟨m, D, B, hD, hDcov, hDeq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hg
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := Fin n × Fin m)
    (C := fun p ↦ C p.1 ∩ D p.2) (A := fun p ↦ A p.1 + B p.2)
    (fun p ↦ (hC p.1).inter (hD p.2)) ?_ ?_
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hx)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hDcov hx)
    exact Set.mem_iUnion.2 ⟨(i, j), hi, hj⟩
  · rintro ⟨i, j⟩ x ⟨hxV, hxC, hxD⟩
    simp only [ContinuousAffineMap.add_apply, heq i ⟨hxV, hxC⟩, hDeq j ⟨hxV, hxD⟩]

private lemma isPiecewiseAffineOn_neg {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {f : E → F} {V : Set E} (hf : TauCeti.IsPiecewiseAffineOn f V) :
    TauCeti.IsPiecewiseAffineOn (fun x ↦ -f x) V := by
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hf
  exact TauCeti.isPiecewiseAffineOn_iff.2
    ⟨n, C, fun i ↦ -A i, hC, hcov, fun i x hx ↦ by
      simp only [ContinuousAffineMap.neg_apply, heq i hx]⟩

private lemma isPiecewiseAffineOn_sub {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {f g : E → F} {V : Set E}
    (hf : TauCeti.IsPiecewiseAffineOn f V) (hg : TauCeti.IsPiecewiseAffineOn g V) :
    TauCeti.IsPiecewiseAffineOn (fun x ↦ f x - g x) V := by
  simpa only [sub_eq_add_neg] using isPiecewiseAffineOn_add hf (isPiecewiseAffineOn_neg hg)

private lemma isPiecewiseAffineOn_sum {E F ι : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    (s : Finset ι) (f : ι → E → F) (V : Set E)
    (hf : ∀ i ∈ s, TauCeti.IsPiecewiseAffineOn (f i) V) :
    TauCeti.IsPiecewiseAffineOn (fun x ↦ ∑ i ∈ s, f i x) V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (fun x : E ↦ ∑ i ∈ (∅ : Finset ι), f i x) =
        ⇑(ContinuousAffineMap.const ℝ E (0 : F)) := by
      ext x
      simp
    rw [hzero]
    exact TauCeti.isPiecewiseAffineOn_continuousAffineMap _ V
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact isPiecewiseAffineOn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Appendix A: Piecewise-linear structure -/

section PolyhedralStructure

variable {S A O O₁ O₂ : Type*} [Fintype S] [Fintype A] [Nonempty A]
  [Fintype O] [Fintype O₁] [Fintype O₂]

/-- For any observation channel $k$ and pointwise nonnegative belief vector $b$, the
unnormalized posterior-value product $m_{b, k}(o) V^*(B'(o))$ equals the maximum over $a \in A$
of the linear functional $\sum_{s \in S} R(a, s) k(o \mid s) b(s)$. -/
theorem unnorm_posterior_value (R : A → S → ℝ) (k : ObsChannel S O)
    {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) (o : O) :
    marginalProb b k o * optimalValue R (totalPosterior b k o) =
      Finset.univ.sup' Finset.univ_nonempty fun a ↦ ∑ s, R a s * k.prob s o * b s := by
  classical
  by_cases hmarg : marginalProb b k o = 0
  · rw [hmarg, zero_mul]
    have hsum : ∑ s, k.prob s o * b s = 0 := by rwa [marginalProb_def] at hmarg
    have hterm : ∀ s, k.prob s o * b s = 0 := fun s ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ mul_nonneg (k.nonneg s' o) (hb s')).mp hsum
        s (Finset.mem_univ s)
    have hzero : (fun a : A ↦ ∑ s, R a s * k.prob s o * b s) = fun _ ↦ 0 := by
      ext a
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [mul_assoc, hterm s, mul_zero]
    rw [hzero]
    exact (Finset.sup'_const Finset.univ_nonempty (0 : ℝ)).symm
  · rw [totalPosterior_of_ne_zero hmarg, optimalValue_def,
      mul_sup'_of_nonneg Finset.univ_nonempty (marginalProb_nonneg hb k o)]
    refine congrArg (Finset.univ.sup' Finset.univ_nonempty) ?_
    ext a
    rw [expectedReward_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [discretePosterior_apply, mul_left_comm, mul_div_cancel₀ _ hmarg, mul_assoc]

/-- On any positive-probability outcome $o$, the unnormalized posterior-value product
$m_{b, k}(o) V^*(b(\cdot \mid o))$ equals $\max_{a \in A} \sum_{s \in S} R(a, s) k(o \mid s)
b(s)$. -/
theorem unnorm_posterior_value_of_ne_zero (R : A → S → ℝ) (k : ObsChannel S O)
    {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) {o : O} (hmarg : marginalProb b k o ≠ 0) :
    marginalProb b k o * optimalValue R (discretePosterior b k o hmarg) =
      Finset.univ.sup' Finset.univ_nonempty fun a ↦ ∑ s, R a s * k.prob s o * b s := by
  rw [← totalPosterior_of_ne_zero hmarg]
  exact unnorm_posterior_value R k hb o

/-- On every pointwise nonnegative belief vector $b$, the expected posterior optimal value
`expectedPost (optimalValue R) b k` agrees with `postValuePWLC R k b`. -/
theorem expected_value_as_sup_linear (R : A → S → ℝ) (k : ObsChannel S O)
    {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) :
    expectedPost (optimalValue R) b k = postValuePWLC R k b := by
  rw [← postValue_def, postValue_eq_postValuePWLC R k hb]

/-- The global piecewise-linear alternating-sum extension of `deltaVoI` to $\mathbb{R}^S$, given
by $F_{ij}(b) - F_i(b) - F_j(b) + h(b)$ where $F_k = \mathrm{postValuePWLC}\, R\, k$ and
$h = \mathrm{priorValue}\, R$. -/
def deltaVoIPWLC (R : A → S → ℝ) (i : ObsChannel S O₁) (j : ObsChannel S O₂)
    (b : S → ℝ) : ℝ :=
  postValuePWLC R (i.prod j) b - postValuePWLC R i b - postValuePWLC R j b + priorValue R b

/-- Unfolding formula for `deltaVoIPWLC`. -/
lemma deltaVoIPWLC_def (R : A → S → ℝ) (i : ObsChannel S O₁) (j : ObsChannel S O₂)
    (b : S → ℝ) :
    deltaVoIPWLC R i j b =
      postValuePWLC R (i.prod j) b - postValuePWLC R i b - postValuePWLC R j b +
        priorValue R b :=
  rfl

private lemma expectedPost_postValue_eq_pwlc_prod (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) :
    expectedPost (postValue R j) b i = postValuePWLC R (i.prod j) b := by
  rw [expectedPost_def, postValuePWLC_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o₁ _ ↦ ?_
  rw [postValue_eq_postValuePWLC R j (totalPosterior_nonneg hb i o₁),
    postValuePWLC_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o₂ _ ↦ ?_
  rw [mul_sup'_of_nonneg Finset.univ_nonempty (marginalProb_nonneg hb i o₁)]
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) ?_
  ext a
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmul := marginalProb_mul_totalPosterior_eq hb i o₁ s
  calc marginalProb b i o₁ * (R a s * j.prob s o₂ * totalPosterior b i o₁ s)
      = R a s * j.prob s o₂ * (marginalProb b i o₁ * totalPosterior b i o₁ s) := by ring
    _ = R a s * j.prob s o₂ * (i.prob s o₁ * b s) := by rw [hmul]
    _ = R a s * (i.prod j).prob s (o₁, o₂) * b s := by
      rw [ObsChannel.prod_prob_apply]
      ring

/-- On every pointwise nonnegative belief vector $b$, `deltaVoI R i j b` decomposes as the
alternating sum `deltaVoIPWLC R i j b` of four piecewise-linear convex functions. -/
theorem deltaVoI_eq_pwlc_alternating_sum (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) {b : S → ℝ} (hb : ∀ s, 0 ≤ b s) :
    deltaVoI R i j b = deltaVoIPWLC R i j b := by
  have hexp_voi : expectedPost (valueOfInfo R j) b i =
      expectedPost (postValue R j) b i - expectedPost (priorValue R) b i := by
    rw [← expectedPost_sub]
    congr 1
    funext p
    exact voi_eq_postValue_sub_priorValue R j p
  have hexp_prior : expectedPost (priorValue R) b i = postValuePWLC R i b := by
    have hprior : priorValue R = optimalValue R := funext (priorValue_def R)
    rw [hprior, expected_value_as_sup_linear R i hb]
  rw [deltaVoI_def, hexp_voi, voi_eq_postValue_sub_priorValue,
    expectedPost_postValue_eq_pwlc_prod R i j hb, hexp_prior,
    postValue_eq_postValuePWLC R j hb, deltaVoIPWLC_def]
  ring

/-- The piecewise-linear convex extension `postValuePWLC R k` is piecewise affine on
$\mathbb{R}^S$ in the sense of `TauCeti.IsPiecewiseAffineOn`. -/
theorem isPiecewiseAffineOn_postValuePWLC (R : A → S → ℝ) (k : ObsChannel S O) :
    TauCeti.IsPiecewiseAffineOn (postValuePWLC R k) (Set.univ : Set (S → ℝ)) := by
  have hsum : TauCeti.IsPiecewiseAffineOn
      (fun b : S → ℝ ↦ ∑ o : O, optimalValue (fun a s ↦ R a s * k.prob s o) b) Set.univ :=
    isPiecewiseAffineOn_sum Finset.univ _ Set.univ fun o _ ↦
      isPiecewiseAffineOn_optimalValue (fun a s ↦ R a s * k.prob s o)
  refine hsum.congr fun b _ ↦ ?_
  simp only [postValuePWLC_def, optimalValue_def, expectedReward_def]

/-- The global alternating-sum extension `deltaVoIPWLC R i j` is piecewise affine on
$\mathbb{R}^S$ in the sense of `TauCeti.IsPiecewiseAffineOn`. -/
theorem isPiecewiseAffineOn_deltaVoIPWLC (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) :
    TauCeti.IsPiecewiseAffineOn (deltaVoIPWLC R i j) (Set.univ : Set (S → ℝ)) := by
  have hprior : TauCeti.IsPiecewiseAffineOn (priorValue R) (Set.univ : Set (S → ℝ)) :=
    (isPiecewiseAffineOn_optimalValue R).congr fun b _ ↦ priorValue_def R b
  have hcomb : TauCeti.IsPiecewiseAffineOn
      (fun b ↦ ((postValuePWLC R (i.prod j) b - postValuePWLC R i b) -
        postValuePWLC R j b) + priorValue R b)
      (Set.univ : Set (S → ℝ)) :=
    isPiecewiseAffineOn_add
      (isPiecewiseAffineOn_sub
        (isPiecewiseAffineOn_sub
          (isPiecewiseAffineOn_postValuePWLC R (i.prod j))
          (isPiecewiseAffineOn_postValuePWLC R i))
        (isPiecewiseAffineOn_postValuePWLC R j))
      hprior
  exact hcomb.congr fun b _ ↦ deltaVoIPWLC_def R i j b

/-- The second-order interaction `deltaVoI R i j` is piecewise affine on the nonnegative orthant
$\{b : S \to \mathbb{R} \mid \forall s,\, 0 \le b(s)\}$. -/
theorem isPiecewiseAffineOn_deltaVoI_nonneg (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) :
    TauCeti.IsPiecewiseAffineOn (deltaVoI R i j) {b : S → ℝ | ∀ s, 0 ≤ b s} :=
  ((isPiecewiseAffineOn_deltaVoIPWLC R i j).mono (Set.subset_univ _)).congr
    fun _ hb ↦ deltaVoI_eq_pwlc_alternating_sum R i j hb

/-- The second-order interaction `deltaVoI R i j` is piecewise affine on the probability simplex
$\{b : S \to \mathbb{R} \mid \mathrm{IsProbDist}\, b\}$. -/
theorem isPiecewiseAffineOn_deltaVoI (R : A → S → ℝ) (i : ObsChannel S O₁)
    (j : ObsChannel S O₂) :
    TauCeti.IsPiecewiseAffineOn (deltaVoI R i j) {b : S → ℝ | IsProbDist b} :=
  (isPiecewiseAffineOn_deltaVoI_nonneg R i j).mono fun _ hb ↦ hb.nonneg

/-- The second-order interaction `deltaVoI R i j` is piecewise linear on the probability simplex
$\{b : S \to \mathbb{R} \mid \mathrm{IsProbDist}\, b\}$ in the sense of `TauCeti.IsPLOn`. -/
theorem isPLOn_deltaVoI (R : A → S → ℝ) (i : ObsChannel S O₁) (j : ObsChannel S O₂) :
    TauCeti.IsPLOn (deltaVoI R i j) {b : S → ℝ | IsProbDist b} :=
  (isPiecewiseAffineOn_deltaVoI R i j).isPLOn

/-- The second-order interaction `deltaVoI R i j` is continuous on the probability simplex
$\{b : S \to \mathbb{R} \mid \mathrm{IsProbDist}\, b\}$. -/
theorem continuousOn_deltaVoI (R : A → S → ℝ) (i : ObsChannel S O₁) (j : ObsChannel S O₂) :
    ContinuousOn (deltaVoI R i j) {b : S → ℝ | IsProbDist b} :=
  (isPiecewiseAffineOn_deltaVoI R i j).continuousOn

end PolyhedralStructure

/-! ### Appendix B: Regret interpretation -/

section RegretInterpretation

variable {S A O : Type*} [Fintype S] [Fintype A] [Nonempty A] [Fintype O]

/-- Whenever belief $b$ lies in the decision region `decisionRegion R a`, the Bregman divergence
of `priorValue R` with subgradient $R(a, \cdot)$ from $b'$ to $b$ equals the expected regret
`regret R a b'`. -/
theorem bregmanDiv_priorValue_eq_regret (R : A → S → ℝ) {a : A} {b : S → ℝ}
    (hb : b ∈ decisionRegion R a) (b' : S → ℝ) :
    bregmanDiv (priorValue R) (R a) b' b = regret R a b' := by
  have hprior : priorValue R = optimalValue R := funext (priorValue_def R)
  rw [hprior]
  exact bregmanDiv_optimalValue_eq_regret_of_mem hb

/-- Whenever belief $b$ lies in the decision region `decisionRegion R a`, the expected Bregman
divergence of `priorValue R` with subgradient $R(a, \cdot)$ under channel $i$ equals the
expected posterior regret `expectedPost (regret R a) b i`. -/
theorem expectedBregmanDiv_priorValue_eq_expectedPost_regret (R : A → S → ℝ)
    (i : ObsChannel S O) {a : A} {b : S → ℝ} (hb : b ∈ decisionRegion R a) :
    expectedBregmanDiv (priorValue R) (R a) b i = expectedPost (regret R a) b i := by
  rw [expectedBregmanDiv_def]
  congr 1
  ext p
  exact bregmanDiv_priorValue_eq_regret R hb p

/-- Whenever belief $b$ lies in the decision region `decisionRegion R a`, the substitute force
`substituteForce R i b` equals the expected posterior regret `expectedPost (regret R a) b i`. -/
theorem substituteForce_eq_expectedPost_regret (R : A → S → ℝ) (i : ObsChannel S O)
    {a : A} {b : S → ℝ} (hb : b ∈ decisionRegion R a) :
    substituteForce R i b = expectedPost (regret R a) b i :=
  (substituteForce_eq_voi R i ((mem_decisionRegion_iff R a b).mp hb).1).trans
    (valueOfInfo_eq_expectedPost_regret hb i)

end RegretInterpretation

end Papers.arxiv_2604_01443
