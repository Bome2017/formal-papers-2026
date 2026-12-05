module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan
   Tao, "New Bounds for Exact Penalized Cardinality-Constrained Optimization with
   Pseudonormality Conditions", arXiv:2605.16687, https://arxiv.org/abs/2605.16687. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16687.CardinalityPenalty.ConstraintQualifications
public import Papers.arxiv_2605_16687.ClassicalNLP.ExactPenalty
public import Papers.arxiv_2605_16687.PSM.StrongConvexity
public import Papers.arxiv_2605_16687.SPSM.StrongConvexity

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Formalization Notes Counterexamples for `arXiv:2605.16687`

Constructs explicit counterexamples on canonical `EuclideanSpace ℝ (Fin n)` carriers under
standard Lean axioms demonstrating the six mathematical discrepancies identified in
`main.tex` (`arXiv:2605.16687v1`).

## Main declarations

- `erratum1_literalOmegaPseudonormal_always_holds`,
  `erratum1_literalOmegaPseudonormal_no_exactPenalty`: Erratum 1 (`main.tex:595-602`,
  Definition 2.2 and `main.tex:624-625`, Lemma 2.2), showing that restricting
  $\{x^k\} \subseteq \Omega$ makes pseudonormality vacuously true everywhere and invalidates
  exact $\ell_1$ penalization.
- `erratum2_limitingNormalCone_formula_fails_when_card_lt`: Erratum 2 (`main.tex:566`, Section 2.2),
  disproving $N_S(x^*) = \bigcup_{J \in \mathcal{J}(x^*)} S_{\overline{J}}$ when
  $|\Gamma(x^*)| < s$.
- `erratum3_kkt_frechetNormalCone_fails`: Erratum 3 (`main.tex:688`, Theorem 3.1), disproving
  $-\nabla f(x^*) - \sum_i \lambda_i^* \nabla g_i(x^*) - \sum_j \mu_j^* \nabla h_j(x^*) \in
  \widehat{N}_S(x^*)$ at a strict global minimizer with $n = 3, s = 2, |\Gamma(x^*)| = 1 < s$
  satisfying `HasRestrictedMFCQ`, `HasCCMFCQ 2`, and `HasMaxCCMFCQ 2`, while explicitly
  witnessing M-stationarity in $N_S(x^*)$.
- `erratum4_abs_convex_eq_constraint_nonconvex_penalty`: Erratum 4 (`main.tex:813-820`,
  Assumption 4.1), showing on $\mathbb{R}^2$ ($s = 1 < 2$) that a smooth, globally $1$-Lipschitz,
  convex equality constraint $h_0$ still yields a non-convex exact penalty $F_1$.
- `erratum5_polyak_rho_inequality_inconsistent`: Erratum 5 (`main.tex:961` vs `1008`,
  Theorem 4.2(3)), instantiating all Theorem 4.2 Polyak hypotheses on $\mathbb{R}^2$ ($s = 1 < 2$)
  with $F_\tau(x^k) \to F_\tau(\tilde{x}) = \rho$ while refuting
  $\rho \ge F_\tau(\tilde{x}) + L_\tau \|x^*\|$.
- `erratum6_printed_rhs_lt_proved_rhs`, `erratum6_printed_bound_counterexample`: Erratum 6
  (`main.tex:1030`, Theorem 4.3 `\eqref{3-41}`), showing the printed $\|x^*\|^2$ factor strictly
  underestimates $\|x^*\|$ for $0 < \|x^*\| < 1$ and exhibiting a full Theorem 4.3 instance
  ($n = 2, s = 1, k = 5$) violating `\eqref{3-41}` while satisfying the repaired bound.
-/

public section

open Filter Set Finset
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2605_16687

/-! ### Erratum 1: Literal $\Omega$-Restricted Pseudonormality (Definition 2.2 & Lemma 2.2) -/

section Erratum1

/-- Under the literal wording of Definition 2.2 (`main.tex:595-602`) requiring
$\{x^k\} \subseteq \Omega$, pseudonormality holds unconditionally at every point $x^*$ of every
nonlinear program because $g_i(x^k) \le 0$ and $h_j(x^k) = 0$ on $\Omega$. -/
theorem erratum1_literalOmegaPseudonormal_always_holds {n m p : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsLiteralOmegaPseudonormal g h xStar := by
  rw [isLiteralOmegaPseudonormal_def]
  rintro ⟨lam, mu, seq, hfeas, _, hlam_nonneg, _, _, hpos⟩
  obtain ⟨hh0, hg0⟩ := isFeasible_toNonlinearProgram_iff.mp (hfeas 0)
  have hsum_g : ∑ i : Fin m, lam i * g i (seq 0) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg i) (hg0 i)
  have hsum_h : ∑ j : Fin p, mu j * h j (seq 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hh0 j, mul_zero]
  linarith [hpos 0]

/-- Counterexample to Lemma 2.2 (`main.tex:624-625`) under literal Definition 2.2: on
$\mathbb{R}^1$ with $f(x) = x_0 + x_0^2$ (bounded below by $-1/4$ on $\mathbb{R}$),
$g_0(x) = x_0^2 \le 0$, and $x^* = 0$, $x^*$ is a strict global minimizer of $f$ on
$\Omega = \{0\}$ and satisfies literal $\Omega$-pseudonormality, yet
$F_\tau(x) = x_0 + (\tau + 1) x_0^2$ fails to have a local minimum at $0$ for every $\tau > 0$. -/
theorem erratum1_literalOmegaPseudonormal_no_exactPenalty :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 + (x 0) ^ 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (x 0) ^ 2
    let h : Fin 0 → EuclideanSpace ℝ (Fin 1) → ℝ := Fin.elim0
    (toNonlinearProgram f g h).feasibleSet = {(0 : EuclideanSpace ℝ (Fin 1))} ∧
      (∀ x, -(1 / 4 : ℝ) ≤ f x) ∧
      (∀ x ∈ (toNonlinearProgram f g h).feasibleSet, x ≠ 0 → f 0 < f x) ∧
      Optimization.IsStrictLocalMinOn f (toNonlinearProgram f g h).feasibleSet 0 ∧
      ContDiff ℝ ⊤ f ∧
      (∀ i, ContDiff ℝ ⊤ (g i)) ∧
      (∀ j, ContDiff ℝ ⊤ (h j)) ∧
      IsLiteralOmegaPseudonormal g h 0 ∧
      ∀ tau > (0 : ℝ), ¬ IsLocalMin (exactPenaltyObj f g h tau) 0 := by
  intro f g h
  have hfeas_eq :
      (toNonlinearProgram f g h).feasibleSet = {(0 : EuclideanSpace ℝ (Fin 1))} := by
    ext x
    simp only [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      isFeasible_toNonlinearProgram_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hg⟩ ↦ ?_, fun hx ↦ ?_⟩
    · have hx0 : x 0 = 0 := by
        have hsq : (x 0) ^ 2 ≤ 0 := hg 0
        nlinarith [sq_nonneg (x 0)]
      ext i
      fin_cases i
      exact hx0
    · rw [hx]
      exact ⟨fun j ↦ Fin.elim0 j, fun i ↦ by fin_cases i; simp [g]⟩
  have hlow : ∀ x, -(1 / 4 : ℝ) ≤ f x := fun x ↦ by
    dsimp only [f]
    nlinarith [sq_nonneg (x 0 + 1 / 2)]
  have hstrict_glob : ∀ x ∈ (toNonlinearProgram f g h).feasibleSet, x ≠ 0 → f 0 < f x := by
    intro x hx hne
    rw [hfeas_eq, Set.mem_singleton_iff] at hx
    exact absurd hx hne
  have hstrict_loc :
      Optimization.IsStrictLocalMinOn f (toNonlinearProgram f g h).feasibleSet 0 := by
    rw [Optimization.isStrictLocalMinOn_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun x hx hne ↦ hstrict_glob x hx hne⟩
    rw [hfeas_eq]
    exact Set.mem_singleton 0
  let coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (PiLp.proj (2 : ENNReal) (fun _ : Fin 1 ↦ ℝ) 0).toContinuousLinearMap
  have hcoord0_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = coord0 := rfl
  have hf_smooth : ContDiff ℝ ⊤ f := by
    have heq : f = fun x ↦ coord0 x + coord0 x ^ 2 := by
      ext x; simp [f, coord0]
    rw [heq]
    exact coord0.contDiff.add (coord0.contDiff.pow 2)
  have hg_smooth : ∀ i, ContDiff ℝ ⊤ (g i) := fun i ↦ by
    fin_cases i
    have heq : g 0 = fun x ↦ coord0 x ^ 2 := by
      ext x; simp [g, coord0]
    rw [heq]
    exact coord0.contDiff.pow 2
  have hh_smooth : ∀ j, ContDiff ℝ ⊤ (h j) := fun j ↦ Fin.elim0 j
  refine ⟨hfeas_eq, hlow, hstrict_glob, hstrict_loc, hf_smooth, hg_smooth, hh_smooth,
    erratum1_literalOmegaPseudonormal_always_holds g h 0, fun tau htau hmin ↦ ?_⟩
  let c : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 fun _ ↦ -t
  have hc_cont : Continuous c :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_neg)
  have hc0 : c 0 = 0 := by
    ext i
    simp [c]
  have htend : Tendsto c (𝓝 (0 : ℝ)) (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) := by
    simpa [hc0] using hc_cont.tendsto 0
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      exactPenaltyObj f g h tau 0 ≤ exactPenaltyObj f g h tau (c t) :=
    (htend.mono_left nhdsWithin_le_nhds).eventually hmin
  obtain ⟨t, ht_le, ht_mem⟩ :=
    (hev.and (Ioo_mem_nhdsGT (div_pos zero_lt_one (by linarith : 0 < tau + 1)))).exists
  have hpen0 : exactPenaltyObj f g h tau 0 = 0 := by
    simp [exactPenaltyObj_def, constraintViolation_def, f, g]
  have hpent : exactPenaltyObj f g h tau (c t) = -t + (tau + 1) * t ^ 2 := by
    rw [exactPenaltyObj_def, constraintViolation_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, f, g, c]
    change -t + (-t) ^ 2 + tau * (max 0 ((-t) ^ 2) + ∑ j : Fin 0, _) = _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, neg_sq,
      max_eq_right (sq_nonneg t)]
    ring
  rw [hpen0, hpent] at ht_le
  have htau_t : (tau + 1) * t < 1 := (lt_div_iff₀' (by linarith : 0 < tau + 1)).mp ht_mem.2
  have hneg_val : -t + (tau + 1) * t ^ 2 < 0 := by
    have : -t + (tau + 1) * t ^ 2 = t * ((tau + 1) * t - 1) := by ring
    rw [this]
    nlinarith [ht_mem.1]
  linarith

end Erratum1

/-! ### Erratum 2: Limiting Normal Cone of $S(n, s)$ When $|\Gamma(x^*)| < s$ (Section 2.2) -/

section Erratum2

/-- Counterexample to the limiting normal cone formula (`main.tex:566`): for $n = 2$, $s = 1$, and
$x^* = 0$ (where $|\Gamma(x^*)| = 0 < 1$), taking $J = \emptyset \in \mathcal{J}(0)$ puts
$(1, 1) \in S_{\overline{\emptyset}} = \mathbb{R}^2$, whereas $N_S(0)$ consists only of
coordinate axes ($|J| = 1$), so $(1, 1) \notin N_S(0)$. -/
theorem erratum2_limitingNormalCone_formula_fails_when_card_lt :
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    v ∈ (⋃ J ∈ superSupportFamily 1 xStar, subspaceOfSupport Jᶜ) ∧
      v ∉ VariationalAnalysis.innerLimitingNormalCone (sparseSet 2 1) xStar ∧
      VariationalAnalysis.innerLimitingNormalCone (sparseSet 2 1) xStar ≠
        ⋃ J ∈ superSupportFamily 1 xStar, subspaceOfSupport Jᶜ := by
  intro xStar v
  have hv_in_union : v ∈ ⋃ J ∈ superSupportFamily 1 xStar, subspaceOfSupport Jᶜ := by
    refine Set.mem_iUnion₂.mpr ⟨(∅ : Finset (Fin 2)), ?_, ?_⟩
    · rw [mem_superSupportFamily_iff]
      exact ⟨by simp [xStar], by simp⟩
    · rw [mem_subspaceOfSupport_iff]
      intro i _
      simp
  have hv_not_cone : v ∉ VariationalAnalysis.innerLimitingNormalCone (sparseSet 2 1) xStar := by
    rw [innerLimitingNormalCone_sparseSet_eq_iUnion (by decide : 1 ≤ 2) (zero_mem_sparseSet 2 1)]
    rintro hv_mem
    obtain ⟨J, hJ_filt, hvJ⟩ := Set.mem_iUnion₂.mp hv_mem
    obtain ⟨_, hJ_card⟩ := mem_maximalSuperSupportFamily_iff.mp hJ_filt
    have hsupp_v : supportSet v = Finset.univ := by
      ext i
      simp [v]
    rw [mem_subspaceOfSupport_iff, hsupp_v] at hvJ
    have hcard_le : (Finset.univ : Finset (Fin 2)).card ≤ Jᶜ.card := Finset.card_le_card hvJ
    rw [Finset.card_compl, Finset.card_univ, Fintype.card_fin, hJ_card] at hcard_le
    omega
  refine ⟨hv_in_union, hv_not_cone, fun heq ↦ hv_not_cone ?_⟩
  rw [heq]
  exact hv_in_union

end Erratum2

/-! ### Erratum 3: Fréchet Normal Cone in the KKT Condition (Theorem 3.1) -/

section Erratum3

private lemma gradient_affine_three (w : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, y⟫_ℝ + c) x = w := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, y⟫_ℝ + c) =
      fun y ↦ (innerSL ℝ w) y + c := rfl
  rw [heq]
  have hgrad : ∇ (fun y ↦ (innerSL ℝ w) y + c) x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (innerSL ℝ w) :=
    (((innerSL ℝ w).hasFDerivAt (x := x)).add_const c).hasGradientAt.gradient
  rw [hgrad]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm_apply_apply w

/-- Counterexample to `\eqref{BCMKKT}` in Theorem 3.1 (`main.tex:688`): on $\mathbb{R}^3$ with
$s = 2$, $x^* = (1, 0, 0)$ (so $|\Gamma(x^*)| = 1 < 2$),
$f(x) = -2(x_0 - 1) - x_1 - x_2 + (x_0 - 1)^2 + x_1^2 + x_2^2$,
$g_0(x) = x_0 - 1 + x_1 - x_2 \le 0$, and $g_1(x) = x_0 - 1 - x_1 + x_2 \le 0$:
$x^*$ is a strict global minimizer over $\Omega \cap S(3, 2)$ satisfying restricted MFCQ,
`HasCCMFCQ 2`, and `HasMaxCCMFCQ 2`, yet $\widehat{N}_S(x^*) = \{0\}$ while
$-\nabla f(x^*) - \sum_i \lambda_i \nabla g_i(x^*) = (2 - \lambda_0 - \lambda_1,\,
1 - \lambda_0 + \lambda_1,\, 1 + \lambda_0 - \lambda_1) \ne 0$ for all $\lambda$, whereas
M-stationarity in $N_S(x^*)$ holds at $\lambda^* = (3/2, 1/2)$. -/
theorem erratum3_kkt_frechetNormalCone_fails :
    let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      -2 * (x 0 - 1) - x 1 - x 2 + (x 0 - 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i x ↦
      if i = 0 then x 0 - 1 + x 1 - x 2 else x 0 - 1 - x 1 + x 2
    let h : Fin 0 → EuclideanSpace ℝ (Fin 3) → ℝ := Fin.elim0
    xStar ∈ (toNonlinearProgram f g h).feasibleSet ∩ sparseSet 3 2 ∧
      (supportSet xStar).card < 2 ∧
      IsMinOn f ((toNonlinearProgram f g h).feasibleSet ∩ sparseSet 3 2) xStar ∧
      Optimization.IsStrictLocalMinOn f
        ((toNonlinearProgram f g h).feasibleSet ∩ sparseSet 3 2) xStar ∧
      HasRestrictedMFCQ g h xStar ∧
      HasCCMFCQ 2 g h xStar ∧
      HasMaxCCMFCQ 2 g h xStar ∧
      (¬ ∃ (lam : Fin 2 → ℝ) (mu : Fin 0 → ℝ),
        (∀ i, 0 ≤ lam i) ∧
          -∇ f xStar - (∑ i : Fin 2, lam i • ∇ (g i) xStar) -
            (∑ j : Fin 0, mu j • ∇ (h j) xStar) ∈
            VariationalAnalysis.innerFrechetNormalCone (sparseSet 3 2) xStar) ∧
      (let lamStar : Fin 2 → ℝ := ![3 / 2, 1 / 2]
       let muStar : Fin 0 → ℝ := Fin.elim0
       (∀ i, 0 ≤ lamStar i) ∧
         (∀ i, lamStar i * g i xStar = 0) ∧
         -∇ f xStar - (∑ i : Fin 2, lamStar i • ∇ (g i) xStar) -
           (∑ j : Fin 0, muStar j • ∇ (h j) xStar) ∈
           VariationalAnalysis.innerLimitingNormalCone (sparseSet 3 2) xStar) := by
  intro xStar f g h
  have hsupp : supportSet xStar = {(0 : Fin 3)} := by
    ext i
    rw [mem_supportSet_iff, Finset.mem_singleton]
    fin_cases i <;> simp [xStar]
  have hcard_lt : (supportSet xStar).card < 2 := by
    rw [hsupp, Finset.card_singleton]
    omega
  have hx_sparse : xStar ∈ sparseSet 3 2 := by
    rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm]
    exact hcard_lt.le
  have hg_val0 : g 0 xStar = 0 := by simp [g, xStar]
  have hg_val1 : g 1 xStar = 0 := by simp [g, xStar]
  have hx_feas : xStar ∈ (toNonlinearProgram f g h).feasibleSet := by
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasible_toNonlinearProgram_iff]
    refine ⟨fun j ↦ Fin.elim0 j, fun i ↦ ?_⟩
    fin_cases i
    · dsimp; rw [hg_val0]
    · dsimp; rw [hg_val1]
  have hx_inter : xStar ∈ (toNonlinearProgram f g h).feasibleSet ∩ sparseSet 3 2 :=
    ⟨hx_feas, hx_sparse⟩
  have hfxStar : f xStar = 0 := by simp [f, xStar]
  have hstrict_glob :
      ∀ x ∈ (toNonlinearProgram f g h).feasibleSet ∩ sparseSet 3 2,
        x ≠ xStar → f xStar < f x := by
    intro x ⟨hx_f, hx_s⟩ hne
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      isFeasible_toNonlinearProgram_iff] at hx_f
    have hg0 : x 0 - 1 + x 1 - x 2 ≤ 0 := by simpa [g] using hx_f.2 0
    have hg1 : x 0 - 1 - x 1 + x 2 ≤ 0 := by simpa [g] using hx_f.2 1
    have hcard : (supportSet x).card ≤ 2 := by
      simpa [card_supportSet_eq_l0Norm] using mem_sparseSet_iff.mp hx_s
    have hzero_coord : x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0 := by
      by_contra hnone
      push Not at hnone
      have hsub : (Finset.univ : Finset (Fin 3)) ⊆ supportSet x := by
        intro i _
        rw [mem_supportSet_iff]
        fin_cases i <;> [exact hnone.1; exact hnone.2.1; exact hnone.2.2]
      have hthree : (3 : ℕ) ≤ (supportSet x).card := by
        simpa using Finset.card_le_card hsub
      omega
    have hne_coord : x 0 - 1 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra heq
      push Not at heq
      apply hne
      ext i
      fin_cases i
      · simp [xStar]; linarith [heq.1]
      · simp [xStar, heq.2.1]
      · simp [xStar, heq.2.2]
    have hsq_pos : 0 < (x 0 - 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rcases hne_coord with h0 | h1 | h2
      · have h0s : 0 < (x 0 - 1) ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
      · have h1s : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 2)]
      · have h2s : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2
        nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1)]
    rw [hfxStar]
    dsimp only [f]
    rcases hzero_coord with hx0 | hx1 | hx2
    · rw [hx0]
      nlinarith [sq_nonneg (x 1 - 1 / 2), sq_nonneg (x 2 - 1 / 2)]
    · rw [hx1] at hg0 hg1 ⊢
      nlinarith
    · rw [hx2] at hg0 hg1 ⊢
      nlinarith
  have hmin : IsMinOn f ((toNonlinearProgram f g h).feasibleSet ∩ sparseSet 3 2) xStar := by
    intro x hx
    change f xStar ≤ f x
    by_cases hne : x = xStar
    · rw [hne]
    · exact (hstrict_glob x hx hne).le
  have hstrict_loc :
      Optimization.IsStrictLocalMinOn f
        ((toNonlinearProgram f g h).feasibleSet ∩ sparseSet 3 2) xStar := by
    rw [Optimization.isStrictLocalMinOn_iff]
    exact ⟨hx_inter, Filter.Eventually.of_forall hstrict_glob⟩
  let wf : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(-2 : ℝ), -1, -1]
  let wg0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 1, -1]
  let wg1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), -1, 1]
  have hgrad_f : ∇ f xStar = wf := by
    have heq : f = fun y ↦ (⟪wf, y⟫_ℝ + 2) + ‖y - xStar‖ ^ 2 := by
      ext y
      rw [norm_sq_sub_eq_sum]
      simp only [wf, xStar, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, f]
      ring
    have hdiff_lin : DifferentiableAt ℝ (fun y ↦ ⟪wf, y⟫_ℝ + 2) xStar :=
      ((innerSL ℝ wf).differentiableAt).add (differentiableAt_const (2 : ℝ))
    have hdiff_sq := differentiableAt_norm_sq_sub xStar xStar
    have hfderiv : fderiv ℝ f xStar =
        fderiv ℝ (fun y ↦ ⟪wf, y⟫_ℝ + 2) xStar + fderiv ℝ (fun y ↦ ‖y - xStar‖ ^ 2) xStar := by
      rw [heq]
      exact fderiv_fun_add hdiff_lin hdiff_sq
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (fderiv ℝ f xStar) = wf
    rw [hfderiv, map_add]
    change ∇ (fun y ↦ ⟪wf, y⟫_ℝ + 2) xStar + ∇ (fun y ↦ ‖y - xStar‖ ^ 2) xStar = wf
    rw [gradient_affine_three, gradient_norm_sq_sub, sub_self, smul_zero, add_zero]
  have hgrad_g0 : ∇ (g 0) xStar = wg0 := by
    have heq : g 0 = fun y ↦ ⟪wg0, y⟫_ℝ + (-1) := by
      ext y
      simp only [wg0, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, g, ↓reduceIte]
      ring
    rw [heq]
    exact gradient_affine_three wg0 (-1) xStar
  have hgrad_g1 : ∇ (g 1) xStar = wg1 := by
    have heq : g 1 = fun y ↦ ⟪wg1, y⟫_ℝ + (-1) := by
      ext y
      simp only [wg1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, g, one_ne_zero,
        ↓reduceIte]
      ring
    rw [heq]
    exact gradient_affine_three wg1 (-1) xStar
  have hrmfcq : HasRestrictedMFCQ g h xStar := by
    rw [hasRestrictedMFCQ_iff]
    refine ⟨linearIndependent_empty_type, WithLp.toLp 2 ![(-1 : ℝ), 0, 0], ?_, ?_,
      fun j ↦ Fin.elim0 j⟩
    · rw [mem_subspaceOfSupport_iff, hsupp]
      intro i hi
      rw [mem_supportSet_iff] at hi
      rw [Finset.mem_singleton]
      fin_cases i <;> simp at hi ⊢
    · intro i _
      fin_cases i
      · dsimp; rw [hgrad_g0]; simp [wg0, PiLp.inner_apply, Fin.sum_univ_three]
      · dsimp; rw [hgrad_g1]; simp [wg1, PiLp.inner_apply, Fin.sum_univ_three]
  have hccmfcq : HasCCMFCQ 2 g h xStar := hrmfcq.hasCCMFCQ 2
  have hmax_ccmfcq : HasMaxCCMFCQ 2 g h xStar := hccmfcq.hasMaxCCMFCQ
  refine ⟨hx_inter, hcard_lt, hmin, hstrict_loc, hrmfcq, hccmfcq, hmax_ccmfcq, ?_, ?_⟩
  · rintro ⟨lam, mu, _, hkkt⟩
    have hcone : VariationalAnalysis.innerFrechetNormalCone (sparseSet 3 2) xStar = {0} :=
      innerFrechetNormalCone_sparseSet_eq_singleton_zero_of_card_lt hx_sparse hcard_lt
    rw [hcone, Set.mem_singleton_iff] at hkkt
    have hc1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hkkt
    have hc2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hkkt
    simp only [Fin.sum_univ_two, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
      PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul, hgrad_f, hgrad_g0, hgrad_g1, wf, wg0, wg1, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.isValue] at hc1 hc2
    linarith
  · intro lamStar muStar
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [lamStar], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> [dsimp; dsimp] <;> simp [hg_val0, hg_val1]
    · rw [innerLimitingNormalCone_sparseSet_eq_iUnion (by decide : 2 ≤ 3) hx_sparse]
      refine Set.mem_iUnion₂.mpr ⟨({0, 1} : Finset (Fin 3)),
        mem_maximalSuperSupportFamily_iff.mpr ⟨?_, by decide⟩, ?_⟩
      · rw [hsupp]
        decide
      · rw [mem_subspaceOfSupport_iff]
        intro k hk
        rw [mem_supportSet_iff] at hk
        rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
        fin_cases k
        · exfalso
          apply hk
          simp only [Fin.sum_univ_two, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
            PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            hgrad_f, hgrad_g0, hgrad_g1, wf, wg0, wg1, lamStar, Matrix.cons_val_zero,
            Fin.isValue]
          norm_num
        · exfalso
          apply hk
          simp only [Fin.sum_univ_two, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
            PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            hgrad_f, hgrad_g0, hgrad_g1, wf, wg0, wg1, lamStar, Matrix.cons_val_one,
            Matrix.cons_val_zero, Fin.isValue]
          norm_num
        · simp

end Erratum3

/-! ### Erratum 4: Non-Convexity of $|h_j(x)|$ for Convex Equality Constraints (Assumption 4.1) -/

section Erratum4

private lemma sq_add_nine_sixteenths_cs (a b : ℝ) :
    a * b + 9 / 16 ≤ Real.sqrt (a ^ 2 + 9 / 16) * Real.sqrt (b ^ 2 + 9 / 16) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (a - b)]

/-- Counterexample to the convexity remark in Assumption 4.1 (`main.tex:813-820`): on
$\mathbb{R}^2$ ($s = 1 < 2 = n$) with $f(x) = 0$ and smooth, globally $1$-Lipschitz, convex
equality constraint $h_0(x) = \sqrt{x_0^2 + 9/16} - 5/4$, the exact $\ell_1$ penalty $F_1(x) =
|h_0(x)|$ is non-convex since $F_1(0) = 1/2 > 0 = \frac{1}{2} F_1(-1, 0) + \frac{1}{2}
F_1(1, 0)$. -/
theorem erratum4_abs_convex_eq_constraint_nonconvex_penalty :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let g : Fin 0 → EuclideanSpace ℝ (Fin 2) → ℝ := Fin.elim0
    let h : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ x ↦ Real.sqrt ((x 0) ^ 2 + 9 / 16) - 5 / 4
    0 < (1 : ℕ) ∧ (1 : ℕ) < 2 ∧
      ContDiff ℝ ⊤ f ∧
      (∀ i, ContDiff ℝ ⊤ (g i)) ∧
      (∀ j, ContDiff ℝ ⊤ (h j)) ∧
      LipschitzWith 0 f ∧
      (∀ i, LipschitzWith 0 (g i)) ∧
      (∀ j, LipschitzWith 1 (h j)) ∧
      ConvexOn ℝ Set.univ f ∧
      (∀ i, ConvexOn ℝ Set.univ (g i)) ∧
      (∀ j, ConvexOn ℝ Set.univ (h j)) ∧
      ¬ ConvexOn ℝ Set.univ (exactPenaltyObj f g h 1) := by
  intro f g h
  have hf_cd : ContDiff ℝ ⊤ f := contDiff_const
  have hg_cd : ∀ i, ContDiff ℝ ⊤ (g i) := fun i ↦ Fin.elim0 i
  let coord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 0).toContinuousLinearMap
  have hh_cd : ∀ j, ContDiff ℝ ⊤ (h j) := by
    intro j
    fin_cases j
    have heq : h 0 = fun x ↦ Real.sqrt (coord0 x ^ 2 + 9 / 16) - 5 / 4 := by
      ext x
      simp [h, coord0]
    rw [heq]
    have hrad : ContDiff ℝ ⊤ (fun x ↦ coord0 x ^ 2 + (9 / 16 : ℝ)) :=
      (coord0.contDiff.pow 2).add contDiff_const
    exact (hrad.sqrt fun x ↦ by positivity).sub contDiff_const
  have hf_lip : LipschitzWith 0 f := LipschitzWith.const' 0
  have hg_lip : ∀ i, LipschitzWith 0 (g i) := fun i ↦ Fin.elim0 i
  have hh_lip : ∀ j, LipschitzWith 1 (h j) := by
    intro j
    fin_cases j
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have hsub : h 0 x - h 0 y =
        Real.sqrt ((x 0) ^ 2 + 9 / 16) - Real.sqrt ((y 0) ^ 2 + 9 / 16) := by
      dsimp only [h]; ring
    rw [hsub]
    have hsq_le :
        (Real.sqrt ((x 0) ^ 2 + 9 / 16) - Real.sqrt ((y 0) ^ 2 + 9 / 16)) ^ 2 ≤
          (x 0 - y 0) ^ 2 := by
      have hx_sq : Real.sqrt ((x 0) ^ 2 + 9 / 16) ^ 2 = (x 0) ^ 2 + 9 / 16 :=
        Real.sq_sqrt (by positivity)
      have hy_sq : Real.sqrt ((y 0) ^ 2 + 9 / 16) ^ 2 = (y 0) ^ 2 + 9 / 16 :=
        Real.sq_sqrt (by positivity)
      nlinarith [sq_add_nine_sixteenths_cs (x 0) (y 0)]
    have habs : |Real.sqrt ((x 0) ^ 2 + 9 / 16) - Real.sqrt ((y 0) ^ 2 + 9 / 16)| ≤
        |x 0 - y 0| := sq_le_sq.mp hsq_le
    have hcoord : |x 0 - y 0| ≤ dist x y := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (x - y) 0
    exact habs.trans hcoord
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_const (0 : ℝ) convex_univ
  have hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i) := fun i ↦ Fin.elim0 i
  have hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j) := by
    intro j
    fin_cases j
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [h, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hlin5 : a * (Real.sqrt ((x 0) ^ 2 + 9 / 16) - 5 / 4) +
        b * (Real.sqrt ((y 0) ^ 2 + 9 / 16) - 5 / 4) =
        a * Real.sqrt ((x 0) ^ 2 + 9 / 16) + b * Real.sqrt ((y 0) ^ 2 + 9 / 16) - 5 / 4 := by
      linear_combination -(5 / 4) * hab
    rw [hlin5, sub_le_sub_iff_right]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hx_sq : Real.sqrt ((x 0) ^ 2 + 9 / 16) ^ 2 = (x 0) ^ 2 + 9 / 16 :=
      Real.sq_sqrt (by positivity)
    have hy_sq : Real.sqrt ((y 0) ^ 2 + 9 / 16) ^ 2 = (y 0) ^ 2 + 9 / 16 :=
      Real.sq_sqrt (by positivity)
    have hcs := sq_add_nine_sixteenths_cs (x 0) (y 0)
    have hdiff :
        (a * Real.sqrt ((x 0) ^ 2 + 9 / 16) + b * Real.sqrt ((y 0) ^ 2 + 9 / 16)) ^ 2 -
          ((a * x 0 + b * y 0) ^ 2 + 9 / 16) =
        a ^ 2 * (Real.sqrt ((x 0) ^ 2 + 9 / 16) ^ 2 - ((x 0) ^ 2 + 9 / 16)) +
        b ^ 2 * (Real.sqrt ((y 0) ^ 2 + 9 / 16) ^ 2 - ((y 0) ^ 2 + 9 / 16)) +
        2 * a * b * (Real.sqrt ((x 0) ^ 2 + 9 / 16) * Real.sqrt ((y 0) ^ 2 + 9 / 16) -
          (x 0 * y 0 + 9 / 16)) +
        (9 / 16) * ((a + b) ^ 2 - 1) := by ring
    rw [hx_sq, hy_sq, hab] at hdiff
    have hprod : 0 ≤ 2 * a * b *
        (Real.sqrt ((x 0) ^ 2 + 9 / 16) * Real.sqrt ((y 0) ^ 2 + 9 / 16) -
          (x 0 * y 0 + 9 / 16)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hcs)
    linarith
  refine ⟨Nat.zero_lt_one, by omega, hf_cd, hg_cd, hh_cd, hf_lip, hg_lip, hh_lip,
    hf_conv, hg_conv, hh_conv, fun hconv ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hmid_ineq := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid_zero : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = 0 := by
    ext i
    fin_cases i <;> simp [x, y]
  rw [hmid_zero] at hmid_ineq
  have hsq0 : Real.sqrt ((9 / 16 : ℝ)) = 3 / 4 := by
    rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq1 : Real.sqrt ((25 / 16 : ℝ)) = 5 / 4 := by
    rw [show (25 / 16 : ℝ) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hF0 : exactPenaltyObj f g h 1 0 = 1 / 2 := by
    simp only [exactPenaltyObj_def, constraintViolation_def, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, zero_add, f, h, PiLp.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [hsq0]
    norm_num
  have hFx : exactPenaltyObj f g h 1 x = 0 := by
    simp only [exactPenaltyObj_def, constraintViolation_def, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, zero_add, f, h, x, Matrix.cons_val_zero,
      Fin.isValue]
    norm_num [hsq1]
  have hFy : exactPenaltyObj f g h 1 y = 0 := by
    simp only [exactPenaltyObj_def, constraintViolation_def, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, zero_add, f, h, y, Matrix.cons_val_zero,
      Fin.isValue]
    norm_num [hsq1]
  rw [hF0, hFx, hFy] at hmid_ineq
  norm_num at hmid_ineq

end Erratum4

/-! ### Erratum 5: Inconsistent Target-Level Inequality in Polyak Convergence (Theorem 4.2(3)) -/

section Erratum5

/-- Concrete CCO instantiation refuting the printed inequality $\rho \ge F_\tau(\tilde{x}) +
L_\tau \|x^*\|$ in Theorem 4.2(3) (`main.tex:961` vs `1008`): on $\mathbb{R}^2$ ($s = 1 < 2 = n$)
with $f = 0$, $h_0(y) = y_0 - 1$, $\tau = 1$ ($F_\tau(y) = |y_0 - 1|$), $x^* = (1, 0)$,
$L_\tau = 1$, $\rho = 1$, $s_k = 1/2$, and $x^k = (2 + (1/2)^{k-1}, 0)$, every hypothesis of
Theorem 4.2 holds (`psm_polyak_full_converges`) and $x^k \to \tilde{x} = (2, 0)$ with
$F_\tau(\tilde{x}) = 1 = \rho$, yet $\rho = 1 < 2 = F_\tau(\tilde{x}) + L_\tau \|x^*\|$. -/
theorem erratum5_polyak_rho_inequality_inconsistent :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let g : Fin 0 → EuclideanSpace ℝ (Fin 2) → ℝ := Fin.elim0
    let h : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 0 - 1
    let F_tau : EuclideanSpace ℝ (Fin 2) → ℝ := exactPenaltyObj f g h 1
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 ![2 + (1 / 2 : ℝ) ^ (k - 1), 0]
    let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    let sSeq : ℕ → ℝ := fun _ ↦ 1 / 2
    let L_tau : ℝ := 1
    let rho : ℝ := 1
    let beta : ℝ := 1
    let alpha : ℕ → ℝ := fun k ↦ sSeq k * (F_tau (x k) - rho) / ‖d k‖ ^ 2
    let xTilde : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
    0 < (1 : ℕ) ∧ (1 : ℕ) < 2 ∧
      ConvexOn ℝ Set.univ F_tau ∧
      LipschitzWith 1 F_tau ∧
      xStar ∈ sparseSet 2 1 ∧
      IsMinOn F_tau (sparseSet 2 1) xStar ∧
      (∀ k ≥ 1, d k ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x k)) ∧
      (∀ k ≥ 1, ‖d k‖ ≤ L_tau) ∧
      (∀ k ≥ 1, x k ∈ sparseSet 2 1) ∧
      (∀ k ≥ 1, IsSparseProj 1 (x k - alpha k • d k) (x (k + 1))) ∧
      F_tau xStar + L_tau * ‖xStar‖ ≤ rho ∧
      (∀ k ≥ 1, rho < F_tau (x k)) ∧
      (∀ k ≥ 1, 0 < sSeq k ∧ sSeq k ≤ beta) ∧
      beta < 2 ∧
      ¬ Summable sSeq ∧
      xTilde ∈ sparseSet 2 1 ∧
      Tendsto x atTop (𝓝 xTilde) ∧
      Tendsto (fun k ↦ F_tau (x k)) atTop (𝓝 rho) ∧
      F_tau xTilde = rho ∧
      ¬ (rho ≥ F_tau xTilde + L_tau * ‖xStar‖) := by
  intro f g h F_tau xStar x d sSeq L_tau rho beta alpha xTilde
  have hF_eval : ∀ y : EuclideanSpace ℝ (Fin 2), F_tau y = |y 0 - 1| := fun y ↦ by
    simp [F_tau, exactPenaltyObj_def, constraintViolation_def, f, h]
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_const (0 : ℝ) convex_univ
  have hh_aff : ∀ j, ConvexOn ℝ Set.univ (h j) ∧ ConcaveOn ℝ Set.univ (h j) := fun j ↦ by
    fin_cases j
    exact affine_convexOn_concaveOn ⟨xStar, -1, fun y ↦ by
      simp [h, xStar, PiLp.inner_apply, Fin.sum_univ_two]; ring⟩
  have hF_conv : ConvexOn ℝ Set.univ F_tau :=
    convexOn_exactPenaltyObj (by norm_num) hf_conv (fun i ↦ Fin.elim0 i)
      (fun j ↦ (hh_aff j).1) (fun j ↦ (hh_aff j).2)
  have hF_lip : LipschitzWith 1 F_tau := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, hF_eval u, hF_eval v]
    have habs : abs (|u 0 - 1| - |v 0 - 1|) ≤ |(u 0 - 1) - (v 0 - 1)| :=
      abs_abs_sub_abs_le_abs_sub _ _
    have hsub : |(u 0 - 1) - (v 0 - 1)| = |u 0 - v 0| := by ring_nf
    have hcoord : |u 0 - v 0| ≤ dist u v := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (u - v) 0
    exact habs.trans (hsub.symm ▸ hcoord)
  have hxStar_mem : xStar ∈ sparseSet 2 1 := by
    rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm]
    have hsub : supportSet xStar ⊆ {(0 : Fin 2)} := by
      intro i hi
      rw [mem_supportSet_iff] at hi
      fin_cases i
      · exact Finset.mem_singleton_self 0
      · exfalso; apply hi; simp [xStar]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hxStar_min : IsMinOn F_tau (sparseSet 2 1) xStar := fun y _ ↦ by
    change F_tau xStar ≤ F_tau y
    rw [hF_eval xStar, hF_eval y]
    have hx0 : xStar 0 = 1 := by simp [xStar]
    rw [hx0, sub_self, abs_zero]
    exact abs_nonneg _
  have hF_xk : ∀ k : ℕ, F_tau (x k) = 1 + (1 / 2 : ℝ) ^ (k - 1) := fun k ↦ by
    rw [hF_eval (x k)]
    have hx0 : x k 0 = 2 + (1 / 2 : ℝ) ^ (k - 1) := by simp [x]
    have hpos : 0 < 2 + (1 / 2 : ℝ) ^ (k - 1) - 1 := by
      have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (k - 1) := by positivity
      linarith
    rw [hx0, abs_of_pos hpos]
    ring
  have hd_norm : ∀ k : ℕ, ‖d k‖ = 1 := fun k ↦ by
    have hsq : ‖d k‖ ^ 2 = 1 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, d]
    nlinarith [norm_nonneg (d k)]
  have hd_sub : ∀ k ≥ 1,
      d k ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x k) := fun k _ ↦ by
    rw [mem_erealSubdifferential_coe_iff]
    intro y
    rw [hF_eval y, hF_xk k]
    have hx0 : x k 0 = 2 + (1 / 2 : ℝ) ^ (k - 1) := by simp [x]
    have hinn : ⟪d k, y - x k⟫_ℝ = y 0 - x k 0 := by
      simp [d, PiLp.inner_apply, Fin.sum_univ_two]
    rw [hinn, hx0]
    linarith [le_abs_self (y 0 - 1)]
  have hx_sparse : ∀ k : ℕ, x k ∈ sparseSet 2 1 := fun k ↦ by
    rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm]
    have hsub : supportSet (x k) ⊆ {(0 : Fin 2)} := by
      intro i hi
      rw [mem_supportSet_iff] at hi
      fin_cases i
      · exact Finset.mem_singleton_self 0
      · exfalso; apply hi; simp [x]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hproj : ∀ k ≥ 1, IsSparseProj 1 (x k - alpha k • d k) (x (k + 1)) := fun k hk ↦ by
    have hstep : x k - alpha k • d k = x (k + 1) := by
      have ha : alpha k = (1 / 2 : ℝ) ^ k := by
        dsimp only [alpha, sSeq]
        rw [hF_xk k, hd_norm k]
        dsimp only [rho]
        have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
        calc (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ) ^ (k - 1) - 1) / 1 ^ 2
            = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) := by ring
          _ = (1 / 2 : ℝ) ^ ((k - 1) + 1) := (pow_succ _ _).symm
          _ = (1 / 2 : ℝ) ^ k := by rw [hk1]
      rw [ha]
      have hpow_step : (1 / 2 : ℝ) ^ (k - 1) - (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
        have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel hk
        have heq : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) * (1 / 2 : ℝ) := by
          conv_lhs => rw [← hk1, pow_succ]
        linarith
      simp only [one_div, inv_pow] at hpow_step
      ext i
      fin_cases i
      · simp [x, d]; linarith
      · simp [x, d]
    rw [hstep, isSparseProj_iff]
    exact ⟨hx_sparse (k + 1), fun w _ ↦ by simp⟩
  have hxStar_norm : ‖xStar‖ = 1 := by
    have hsq : ‖xStar‖ ^ 2 = 1 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, xStar]
    nlinarith [norm_nonneg xStar]
  have hxStar_val : F_tau xStar = 0 := by
    rw [hF_eval xStar]; simp [xStar]
  have hs_notsum : ¬ Summable sSeq := by
    intro hsum
    have ht0 := hsum.tendsto_atTop_zero
    have h12 : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht0
    norm_num at h12
  have hxTilde_mem : xTilde ∈ sparseSet 2 1 := by
    rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm]
    have hsub : supportSet xTilde ⊆ {(0 : Fin 2)} := by
      intro i hi
      rw [mem_supportSet_iff] at hi
      fin_cases i
      · exact Finset.mem_singleton_self 0
      · exfalso; apply hi; simp [xTilde]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hx_tendsto : Tendsto x atTop (𝓝 xTilde) := by
    have hrew : x = fun k ↦ xTilde + (1 / 2 : ℝ) ^ (k - 1) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext k i
      fin_cases i <;> simp [x, xTilde, EuclideanSpace.single]
    rw [hrew]
    have hsub_top : Tendsto (fun k : ℕ ↦ k - 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun a ha ↦ by omega⟩
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hsub_top
    have ht : Tendsto (fun k : ℕ ↦
        xTilde + (1 / 2 : ℝ) ^ (k - 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        atTop (𝓝 (xTilde + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) :=
      tendsto_const_nhds.add (hpow.smul tendsto_const_nhds)
    simpa using ht
  have hxTilde_eq : F_tau xTilde = rho := by
    rw [hF_eval xTilde]; norm_num [xTilde, rho]
  have hFx_tendsto : Tendsto (fun k ↦ F_tau (x k)) atTop (𝓝 rho) :=
    hxTilde_eq ▸ (hF_lip.continuous.tendsto xTilde).comp hx_tendsto
  refine ⟨Nat.zero_lt_one, by omega, hF_conv, hF_lip, hxStar_mem, hxStar_min, hd_sub,
    fun k _ ↦ (hd_norm k).le, fun k _ ↦ hx_sparse k, hproj, ?_, fun k _ ↦ ?_,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩, by norm_num, hs_notsum, hxTilde_mem, hx_tendsto,
    hFx_tendsto, hxTilde_eq, ?_⟩
  · rw [hxStar_val, hxStar_norm]; norm_num [L_tau, rho]
  · rw [hF_xk k]; dsimp only [rho]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k - 1)]
  · rw [hxTilde_eq, hxStar_norm]; norm_num [L_tau, rho]

end Erratum5

/-! ### Erratum 6: Printed $\|x^*\|^2$ vs Proved $\|x^*\|$ in Theorem 4.3 (`\eqref{3-41}`) -/

section Erratum6

/-- For any $0 < \|x^*\| < 1$, $\alpha_i > 0$, and $L_\tau > 0$, the printed term
$2 \alpha_i L_\tau \|x^*\|^2$ in `\eqref{3-41}` (`main.tex:1030`) is strictly smaller than the
proved term $2 \alpha_i L_\tau \|x^*\|$. -/
theorem erratum6_printed_rhs_lt_proved_rhs {n : ℕ}
    {xStar : EuclideanSpace ℝ (Fin n)} {alpha_i L_tau : ℝ}
    (hx0 : 0 < ‖xStar‖) (hx1 : ‖xStar‖ < 1)
    (halpha : 0 < alpha_i) (hL : 0 < L_tau) :
    2 * alpha_i * L_tau * ‖xStar‖ ^ 2 < 2 * alpha_i * L_tau * ‖xStar‖ := by
  have hsq : ‖xStar‖ ^ 2 < ‖xStar‖ := by nlinarith
  have hc : 0 < 2 * alpha_i * L_tau := by positivity
  exact mul_lt_mul_of_pos_left hsq hc

/-- Explicit counterexample on $\mathbb{R}^2$ ($s = 1 < 2 = n$, $k = 5$) refuting the printed
bound `\eqref{3-41}` (`main.tex:1030`) carrying $\|x^*\|^2$ while satisfying all hypotheses of
Theorem 4.3: for $F_\tau(y) = \frac{1}{2}((y_0 - \frac{1}{8})^2 + (y_1 - \frac{1}{32})^2)$
($1$-strongly convex, unique minimizer on $S(2, 1)$ at $x^* = (\frac{1}{8}, 0)$), constant
trajectory $x^i = (0, \frac{1}{32})$, $d^i = \nabla F_\tau(x^i) = (-\frac{1}{8}, 0)$,
$L_\tau = \frac{1}{8}$, and $\alpha_i = \frac{1}{4} < 1$, the printed RHS of `\eqref{3-41}` is
$\frac{10379}{1599488} < \frac{11715}{1599488} = \frac{15}{2048} = \underline{F}^5_\tau -
F_\tau(x^*)$, whereas the repaired bound `psm_strongly_convex_best_obj_bound` holds. -/
theorem erratum6_printed_bound_counterexample :
    let F_tau : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ (1 / 2 : ℝ) * ((y 0 - 1 / 8) ^ 2 + (y 1 - 1 / 32) ^ 2)
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 8 : ℝ), 0]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(0 : ℝ), 1 / 32]
    let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(-1 / 8 : ℝ), 0]
    let sigma : ℝ := 1
    let L_tau : ℝ := 1 / 8
    let alpha : ℕ → ℝ := fun _ ↦ 1 / 4
    let eps : ℝ := ‖x 1 - xStar‖
    let denom5 : ℝ :=
      2 * ∑ i ∈ Finset.Icc 1 5, alpha i * ∏ j ∈ Finset.Icc (i + 1) 5, (1 - sigma * alpha j)
    0 < (1 : ℕ) ∧ (1 : ℕ) < 2 ∧
      0 < sigma ∧
      StrongConvexOn Set.univ sigma F_tau ∧
      xStar ∈ sparseSet 2 1 ∧
      IsMinOn F_tau (sparseSet 2 1) xStar ∧
      (∀ i ≥ 1, d i ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x i)) ∧
      (∀ i ≥ 1, ‖d i‖ ≤ L_tau) ∧
      (∃ dStar ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) xStar,
        ‖dStar‖ ≤ L_tau) ∧
      (∀ i ≥ 1, 0 < alpha i ∧ alpha i < 1 / sigma) ∧
      (∀ i ≥ 1, x i ∈ sparseSet 2 1) ∧
      (∀ i ≥ 1, IsSparseProj 1 (x i - alpha i • d i) (x (i + 1))) ∧
      0 < eps ∧ ‖x 1 - xStar‖ ≤ eps ∧
      ((∏ i ∈ Finset.Icc 1 5, (1 - sigma * alpha i)) * eps ^ 2) / denom5 +
        (∑ i ∈ Finset.Icc 1 5, (L_tau ^ 2 * alpha i ^ 2 + 2 * alpha i * L_tau * ‖xStar‖ ^ 2) *
          (∏ j ∈ Finset.Icc (i + 1) 5, (1 - sigma * alpha j))) / denom5 <
        bestPenaltyObj F_tau x 5 - F_tau xStar ∧
      bestPenaltyObj F_tau x 5 - F_tau xStar ≤
        ((∏ i ∈ Finset.Icc 1 5, (1 - sigma * alpha i)) * eps ^ 2) / denom5 +
        (∑ i ∈ Finset.Icc 1 5, (L_tau ^ 2 * alpha i ^ 2 + 2 * alpha i * L_tau * ‖xStar‖) *
          (∏ j ∈ Finset.Icc (i + 1) 5, (1 - sigma * alpha j))) / denom5 := by
  intro F_tau xStar x d sigma L_tau alpha eps denom5
  have hF_sc : StrongConvexOn Set.univ sigma F_tau := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [F_tau, sigma, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have ha_eq : a = 1 - b := by linarith
    have hid :
        a * ((1 / 2 : ℝ) * ((u 0 - 1 / 8) ^ 2 + (u 1 - 1 / 32) ^ 2)) +
          b * ((1 / 2 : ℝ) * ((v 0 - 1 / 8) ^ 2 + (v 1 - 1 / 32) ^ 2)) -
          (1 / 2 : ℝ) * (a * b * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2)) -
          (1 / 2 : ℝ) * ((a * u 0 + b * v 0 - 1 / 8) ^ 2 +
            (a * u 1 + b * v 1 - 1 / 32) ^ 2) = 0 := by
      rw [ha_eq]; ring
    linarith
  have hF_conv : ConvexOn ℝ Set.univ F_tau := StrongConvexOn.convexOn hF_sc (by positivity)
  have hzero_coord : ∀ w ∈ sparseSet 2 1, w 0 = 0 ∨ w 1 = 0 := fun w hw ↦ by
    have hcard : (supportSet w).card ≤ 1 := by
      simpa [card_supportSet_eq_l0Norm] using mem_sparseSet_iff.mp hw
    by_contra hboth
    push Not at hboth
    have hsub : (Finset.univ : Finset (Fin 2)) ⊆ supportSet w := fun i _ ↦ by
      rw [mem_supportSet_iff]; fin_cases i <;> [exact hboth.1; exact hboth.2]
    have htwo : (2 : ℕ) ≤ (supportSet w).card := by simpa using Finset.card_le_card hsub
    omega
  have hxStar_mem : xStar ∈ sparseSet 2 1 := by
    rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm]
    have hsub : supportSet xStar ⊆ {(0 : Fin 2)} := fun i hi ↦ by
      rw [mem_supportSet_iff] at hi
      fin_cases i
      · exact Finset.mem_singleton_self 0
      · exfalso; apply hi; simp [xStar]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hxStar_val : F_tau xStar = 1 / 2048 := by
    dsimp only [F_tau, xStar]; norm_num
  have hxStar_min : IsMinOn F_tau (sparseSet 2 1) xStar := fun w hw ↦ by
    change F_tau xStar ≤ F_tau w
    rw [hxStar_val]
    dsimp only [F_tau]
    rcases hzero_coord w hw with hw0 | hw1
    · rw [hw0]; nlinarith [sq_nonneg (w 1 - 1 / 32)]
    · rw [hw1]; nlinarith [sq_nonneg (w 0 - 1 / 8)]
  have hd_sub : ∀ i ≥ 1,
      d i ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) (x i) := fun i _ ↦ by
    rw [mem_erealSubdifferential_coe_iff]
    intro y
    dsimp only [F_tau, x, d]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 - 1 / 32)]
  have hd_norm : ∀ i ≥ 1, ‖d i‖ ≤ L_tau := fun i _ ↦ by
    have hsq : ‖d i‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, d]; norm_num
    dsimp only [L_tau]
    nlinarith [norm_nonneg (d i)]
  have hdStar_ex : ∃ dStar ∈ Optimization.erealSubdifferential (fun y ↦ (F_tau y : EReal)) xStar,
      ‖dStar‖ ≤ L_tau := by
    refine ⟨WithLp.toLp 2 ![(0 : ℝ), -1 / 32], ?_, ?_⟩
    · rw [mem_erealSubdifferential_coe_iff]
      intro y
      dsimp only [F_tau, xStar]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (y 0 - 1 / 8), sq_nonneg (y 1)]
    · have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), (-1 / 32 : ℝ)]‖ ^ 2 = (1 / 32 : ℝ) ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
      dsimp only [L_tau]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), (-1 / 32 : ℝ)])]
  have hx_mem : ∀ i : ℕ, x i ∈ sparseSet 2 1 := fun i ↦ by
    rw [mem_sparseSet_iff, ← card_supportSet_eq_l0Norm]
    have hsub : supportSet (x i) ⊆ {(1 : Fin 2)} := fun j hj ↦ by
      rw [mem_supportSet_iff] at hj
      fin_cases j
      · exfalso; apply hj; simp [x]
      · exact Finset.mem_singleton_self 1
    exact (Finset.card_le_card hsub).trans (by simp)
  have hproj : ∀ i ≥ 1, IsSparseProj 1 (x i - alpha i • d i) (x (i + 1)) := fun i _ ↦ by
    rw [isSparseProj_iff]
    refine ⟨hx_mem (i + 1), fun w hw ↦ ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, x, d, alpha,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    rcases hzero_coord w hw with hw0 | hw1
    · rw [hw0]; nlinarith [sq_nonneg (w 1 - 1 / 32)]
    · rw [hw1]; nlinarith [sq_nonneg (w 0 - 1 / 32)]
  have hxStar_norm_sq : ‖xStar‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, xStar]
  have hxStar_norm : ‖xStar‖ = 1 / 8 := by
    nlinarith [norm_nonneg xStar, hxStar_norm_sq]
  have heps_sq : eps ^ 2 = 17 / 1024 := by
    dsimp only [eps]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, x, xStar]
    norm_num
  have heps_pos : 0 < eps := by nlinarith [norm_nonneg (x 1 - xStar), heps_sq]
  have hbest_eq : bestPenaltyObj F_tau x 5 = 1 / 128 := by
    apply le_antisymm
    · exact (bestPenaltyObj_le F_tau x (by omega)
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).trans_eq (by dsimp only [F_tau, x]; norm_num)
    · obtain ⟨i, _, hi_eq⟩ := exists_eq_bestPenaltyObj F_tau x (by omega : 1 ≤ 5)
      rw [hi_eq]; dsimp only [F_tau, x]; norm_num
  have hIcc5 : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  have hprinted :
      ((∏ i ∈ Finset.Icc 1 5, (1 - sigma * alpha i)) * eps ^ 2) / denom5 +
        (∑ i ∈ Finset.Icc 1 5, (L_tau ^ 2 * alpha i ^ 2 + 2 * alpha i * L_tau * ‖xStar‖ ^ 2) *
          (∏ j ∈ Finset.Icc (i + 1) 5, (1 - sigma * alpha j))) / denom5 =
        10379 / 1599488 := by
    dsimp only [denom5]
    rw [hIcc5, heps_sq, hxStar_norm_sq]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
      Finset.sum_insert, Finset.sum_singleton, sigma, alpha, L_tau]
    norm_num [show Finset.Icc 2 5 = {2, 3, 4, 5} by decide,
      show Finset.Icc 3 5 = {3, 4, 5} by decide,
      show Finset.Icc 4 5 = {4, 5} by decide,
      show Finset.Icc 5 5 = {5} by decide,
      show Finset.Icc 6 5 = ∅ by decide]
  have hrepaired :
      bestPenaltyObj F_tau x 5 - F_tau xStar ≤
        ((∏ i ∈ Finset.Icc 1 5, (1 - sigma * alpha i)) * eps ^ 2) / denom5 +
        (∑ i ∈ Finset.Icc 1 5, (L_tau ^ 2 * alpha i ^ 2 + 2 * alpha i * L_tau * ‖xStar‖) *
          (∏ j ∈ Finset.Icc (i + 1) 5, (1 - sigma * alpha j))) / denom5 :=
    psm_strongly_convex_best_obj_bound hF_sc (by norm_num) hd_sub hd_norm
      (fun _ _ ↦ by norm_num [alpha]) (fun _ _ ↦ by norm_num [alpha, sigma])
      (fun i _ ↦ hx_mem i) hproj le_rfl (by omega)
  refine ⟨Nat.zero_lt_one, by omega, by norm_num, hF_sc, hxStar_mem, hxStar_min, hd_sub,
    hd_norm, hdStar_ex, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun i _ ↦ hx_mem i, hproj,
    heps_pos, le_rfl, ?_, hrepaired⟩
  rw [hprinted, hbest_eq, hxStar_val]
  norm_num

end Erratum6

end Papers.arxiv_2605_16687
