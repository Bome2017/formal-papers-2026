module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishabh Iyer, "Complement Submodular
   Information Measures for Balanced and Robust Data Selection", arXiv:2605.24779 (v1),
   https://arxiv.org/abs/2605.24779. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SubmodularityRatio.Constrained
public import PaperLib.Optimization.SubmodularityRatio.Curvature
public import Papers.arxiv_2605_24779.Framework

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximate Monotonicity and Greedy Approximation Guarantees for CSI Objectives

Formalization of Section 5 and Appendix A.2--A.4 of Rishabh Iyer,
*Complement Submodular Information Measures for Balanced and Robust Data Selection*
(`arXiv:2605.24779v1`):

1. **$\epsilon$-Approximate Monotonicity (Section 5.2 Definition 1)**:
   `IsApproxMonotone g k ε` requiring $g(e \mid A) \ge -\epsilon$ for all $|A| < k$ and
   $e \notin A$.
2. **Curvature Bounds on Approximate Monotonicity (Appendix A.2 Proposition & Section 5.2
   Theorem 1)**:
   $g(A) = I_f(A; V \setminus A)$ is $\epsilon$-approximately monotone with
   $\epsilon = \kappa_k(f) \max_{e \in V} f(\{e\})$ (and with $\kappa_f \max_{e \in V} f(\{e\})$
   for all cardinalities).
3. **Greedy Shift Invariance and Approximation Guarantee (Section 5.2 Theorem 2 &
   Appendix A.4)**:
   Invariance of greedy trajectories under the modular shift $h(A) = g(A) + \epsilon |A|$,
   the exact shift-adjusted bound
   $g(A_g) \ge (1 - e^{-1}) g(A^\star) + (1 - e^{-1})\epsilon |A^\star| - \epsilon |A_g|$,
   the cardinality-tight bound
   $g(A_g) \ge (1 - e^{-1}) g(A^\star) - \frac{k\epsilon}{e}$ when $|A^\star| = k$,
   and the combined curvature guarantee.

## Main declarations

* `Papers.arxiv_2605_24779.IsApproxMonotone`: $\epsilon$-approximate monotonicity under
  cardinality constraint $k$ (Definition 1).
* `Papers.arxiv_2605_24779.appendixA_prop_csi_approxMonotone_totalCurvature`: approximate
  monotonicity via total curvature $\kappa_f$ (Appendix A.2).
* `Papers.arxiv_2605_24779.thm1_csi_approxMonotone_restrictedCurvature`,
  `Papers.arxiv_2605_24779.thm1_csi_approxMonotone_of_ge`: Theorem 1 via restricted
  curvature $\kappa_k(f)$.
* `Papers.arxiv_2605_24779.shiftedObjective`,
  `Papers.arxiv_2605_24779.isGreedyFamilyRun_shiftedObjective_iff`: greedy shift invariance.
* `Papers.arxiv_2605_24779.thm2_greedy_approx_shift_adjusted`,
  `Papers.arxiv_2605_24779.thm2_greedy_approx_of_card_eq`,
  `Papers.arxiv_2605_24779.thm2_greedy_approx_general`: Theorem 2 greedy approximation
  guarantees.
* `Papers.arxiv_2605_24779.thm_combined_curvature_greedy_bound`: combined curvature-based
  greedy approximation bound (Section 5.2).
* `Papers.arxiv_2605_24779.exists_nontrivial_csi_greedy_guarantee_witness`: concrete `Fin 2`
  non-vacuity witness.
-/

public section

namespace Papers.arxiv_2605_24779

/-! ### Definition 1: Approximate monotonicity (Section 5.2) -/

section ApproxMonotone

variable {E : Type*} [DecidableEq E]

/-- **Definition 1 (Section 5.2)**: a set function `g : Finset E → ℝ` is
`ε`-approximately monotone under cardinality constraint `k` if for all `A` with `A.card < k`
and all `e ∉ A`, $g(e \mid A) \ge -\epsilon$. -/
@[expose] def IsApproxMonotone (g : Finset E → ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ (A : Finset E) (e : E), A.card < k → e ∉ A → -ε ≤ marginalReturn g e A

theorem isApproxMonotone_def (g : Finset E → ℝ) (k : ℕ) (ε : ℝ) :
    IsApproxMonotone g k ε =
      (∀ (A : Finset E) (e : E), A.card < k → e ∉ A → -ε ≤ marginalReturn g e A) := rfl

theorem IsApproxMonotone.mono_eps {g : Finset E → ℝ} {k : ℕ} {ε₁ ε₂ : ℝ}
    (h : IsApproxMonotone g k ε₁) (hε : ε₁ ≤ ε₂) :
    IsApproxMonotone g k ε₂ := by
  intro A e hAk he
  linarith [h A e hAk he]

theorem IsApproxMonotone.mono_card {g : Finset E → ℝ} {k₁ k₂ : ℕ} {ε : ℝ}
    (h : IsApproxMonotone g k₂ ε) (hk : k₁ ≤ k₂) :
    IsApproxMonotone g k₁ ε := by
  intro A e hAk he
  exact h A e (lt_of_lt_of_le hAk hk) he

end ApproxMonotone

/-! ### Curvature bounds on approximate monotonicity (Appendix A.2 & Theorem 1) -/

section CurvatureBounds

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Pointwise marginal-return lower bound in terms of total curvature $\kappa_f$
(Appendix A.2): $g(e \mid A) \ge -\kappa_f f(\{e\})$ for all $e \notin A$. -/
theorem csi_marginalReturn_ge_neg_totalCurvature_mul {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) {A : Finset E} {e : E} (he : e ∉ A) :
    -Optimization.totalCurvature f * f {e} ≤ marginalReturn (csi f) e A := by
  have h1 : (1 - Optimization.totalCurvature f) * f {e} ≤ marginalReturn f e A :=
    Optimization.one_sub_totalCurvature_mul_le_marginalReturn hf he
  have h2 : marginalReturn f e (Finset.univ \ insert e A) ≤ f {e} := by
    calc
      marginalReturn f e (Finset.univ \ insert e A)
          ≤ marginalReturn f e ∅ := hf.marginalReturn_le_of_subset (Finset.empty_subset _) e
      _ = f {e} := marginalReturn_empty_of_map_empty hf.map_empty e
  rw [csi_marginalReturn f he]
  linarith

/-- **Proposition (Appendix A.2)**: for any normalized monotone submodular function `f` with
total curvature $\kappa_f$, the CSI objective $g(A) = I_f(A; V \setminus A)$ is
$\epsilon$-approximately monotone for every cardinality bound `k` with
$\epsilon = \kappa_f \max_{e \in V} f(\{e\})$. -/
theorem appendixA_prop_csi_approxMonotone_totalCurvature {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) (k : ℕ) :
    IsApproxMonotone (csi f) k (Optimization.totalCurvature f * Optimization.maxSingleton f) := by
  intro A e _ he
  have hcurv : 0 ≤ Optimization.totalCurvature f := Optimization.totalCurvature_nonneg hf
  have hmax : f {e} ≤ Optimization.maxSingleton f := Optimization.le_maxSingleton f e
  have hmul : Optimization.totalCurvature f * f {e} ≤
      Optimization.totalCurvature f * Optimization.maxSingleton f :=
    mul_le_mul_of_nonneg_left hmax hcurv
  linarith [csi_marginalReturn_ge_neg_totalCurvature_mul hf (A := A) he]

/-- Pointwise marginal-return lower bound in terms of restricted curvature $\kappa_k(f)$
(Appendix A.3): $g(e \mid A) \ge -\kappa_k(f) f(\{e\})$ for $|A| < k$ and $e \notin A$. -/
theorem csi_marginalReturn_ge_neg_restrictedCurvature_mul {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) {k : ℕ} {A : Finset E} (hAk : A.card < k) {e : E} (he : e ∉ A) :
    -Optimization.restrictedCurvature f k * f {e} ≤ marginalReturn (csi f) e A := by
  have h1 : (1 - Optimization.restrictedCurvature f k) * f {e} ≤ marginalReturn f e A :=
    Optimization.one_sub_restrictedCurvature_mul_le_marginalReturn hf hAk he
  have h2 : marginalReturn f e (Finset.univ \ insert e A) ≤ f {e} := by
    calc
      marginalReturn f e (Finset.univ \ insert e A)
          ≤ marginalReturn f e ∅ := hf.marginalReturn_le_of_subset (Finset.empty_subset _) e
      _ = f {e} := marginalReturn_empty_of_map_empty hf.map_empty e
  rw [csi_marginalReturn f he]
  linarith

/-- **Theorem 1 (Section 5.2 & Appendix A.3)**: let `f` be normalized, monotone, and
submodular with restricted curvature $\kappa_k(f)$. Then $g(A) = I_f(A; V \setminus A)$ is
$\epsilon$-approximately monotone under cardinality constraint `k` with
$\epsilon = \kappa_k(f) \max_{e \in V} f(\{e\})$. -/
theorem thm1_csi_approxMonotone_restrictedCurvature {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) (k : ℕ) :
    IsApproxMonotone (csi f) k
      (Optimization.restrictedCurvature f k * Optimization.maxSingleton f) := by
  intro A e hAk he
  have hcurv : 0 ≤ Optimization.restrictedCurvature f k :=
    Optimization.restrictedCurvature_nonneg hf k
  have hmax : f {e} ≤ Optimization.maxSingleton f := Optimization.le_maxSingleton f e
  have hmul : Optimization.restrictedCurvature f k * f {e} ≤
      Optimization.restrictedCurvature f k * Optimization.maxSingleton f :=
    mul_le_mul_of_nonneg_left hmax hcurv
  linarith [csi_marginalReturn_ge_neg_restrictedCurvature_mul hf hAk he]

/-- Corollary of Theorem 1 for any threshold
$\epsilon \ge \kappa_k(f) \max_{e \in V} f(\{e\})$. -/
theorem thm1_csi_approxMonotone_of_ge {f : Finset E → ℝ} (hf : IsPolymatroidFn f) (k : ℕ)
    {ε : ℝ} (hε : Optimization.restrictedCurvature f k * Optimization.maxSingleton f ≤ ε) :
    IsApproxMonotone (csi f) k ε :=
  (thm1_csi_approxMonotone_restrictedCurvature hf k).mono_eps hε

end CurvatureBounds

/-! ### Shifted objective and greedy shift invariance (Section 5.2 & Appendix A.4) -/

section ShiftedObjectiveDefs

variable {E : Type*}

/-- Shifted objective $h(A) = g(A) + \epsilon |A|$ used in the proof of Theorem 2
(Appendix A.4). -/
@[expose] def shiftedObjective (g : Finset E → ℝ) (ε : ℝ) (A : Finset E) : ℝ :=
  g A + ε * (A.card : ℝ)

theorem shiftedObjective_def (g : Finset E → ℝ) (ε : ℝ) (A : Finset E) :
    shiftedObjective g ε A = g A + ε * (A.card : ℝ) := rfl

@[simp]
theorem shiftedObjective_empty {g : Finset E → ℝ} (hg0 : g ∅ = 0) (ε : ℝ) :
    shiftedObjective g ε ∅ = 0 := by
  simp [shiftedObjective_def, hg0]

end ShiftedObjectiveDefs

section ShiftedGreedy

variable {E : Type*} [DecidableEq E]

theorem shiftedObjective_marginalReturn (g : Finset E → ℝ) (ε : ℝ) {A : Finset E} {e : E}
    (he : e ∉ A) :
    marginalReturn (shiftedObjective g ε) e A = marginalReturn g e A + ε := by
  rw [marginalReturn_def, shiftedObjective_def, shiftedObjective_def, marginalReturn_def,
    Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
  ring

theorem shiftedObjective_isSubmodular {g : Finset E → ℝ} (hg : TauCeti.IsSubmodular g) (ε : ℝ) :
    TauCeti.IsSubmodular (shiftedObjective g ε) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  have hsub := hg.apply A B
  have hcard : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  rw [shiftedObjective_def, shiftedObjective_def, shiftedObjective_def, shiftedObjective_def]
  have hmul : ε * ((A ∪ B).card : ℝ) + ε * ((A ∩ B).card : ℝ) =
      ε * (A.card : ℝ) + ε * (B.card : ℝ) := by
    linarith [show ε * (((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ)) =
      ε * ((A.card : ℝ) + (B.card : ℝ)) by rw [hcard]]
  linarith

theorem shiftedObjective_isMonotoneOver {g : Finset E → ℝ} {m : ℕ} {ε : ℝ}
    (happrox : IsApproxMonotone g m ε) :
    IsMonotoneOver (shiftedObjective g ε) {S : Finset E | S.card ≤ m} := by
  intro A B hAm hBm hAB
  have hdiff : ∀ D : Finset E, Disjoint A D → (A ∪ D).card ≤ m →
      shiftedObjective g ε A ≤ shiftedObjective g ε (A ∪ D) := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert x D' hxD ih =>
      intro hdisj hcard
      rw [Finset.disjoint_insert_right] at hdisj
      have hx_not : x ∉ A ∪ D' := by simp [hdisj.1, hxD]
      have hcard_lt : (A ∪ D').card < m := by
        have hins : (insert x (A ∪ D')).card = (A ∪ D').card + 1 :=
          Finset.card_insert_of_notMem hx_not
        rw [← Finset.union_insert] at hins
        omega
      have hstep : 0 ≤ marginalReturn (shiftedObjective g ε) x (A ∪ D') := by
        rw [shiftedObjective_marginalReturn g ε hx_not]
        linarith [happrox (A ∪ D') x hcard_lt hx_not]
      have hsub_le : (A ∪ D').card ≤ m := Nat.le_of_lt hcard_lt
      rw [Finset.union_insert]
      have hadd := add_marginalReturn (shiftedObjective g ε) x (A ∪ D')
      linarith [ih hdisj.2 hsub_le]
  simpa only [Finset.union_sdiff_of_subset hAB] using
    hdiff (B \ A) Finset.disjoint_sdiff (by simpa [Finset.union_sdiff_of_subset hAB] using hBm)

/-- **Greedy Shift Invariance (Appendix A.4)**: for any candidate pool `U`, feasible family
`ℱ`, and constant shift `ε`, a trajectory `(seq, out)` is a valid greedy run for
$h(A) = g(A) + \epsilon |A|$ if and only if it is a valid greedy run for `g`. -/
theorem isGreedyFamilyRun_shiftedObjective_iff (g : Finset E → ℝ) (ε : ℝ) (U : Finset E)
    (ℱ : Set (Finset E)) (seq : ℕ → Finset E) (out : Finset E) :
    IsGreedyFamilyRun (shiftedObjective g ε) U ℱ seq out ↔
      IsGreedyFamilyRun g U ℱ seq out := by
  have hstep : ∀ S S' : Finset E,
      IsGreedyFamilyStep (shiftedObjective g ε) U ℱ S S' ↔ IsGreedyFamilyStep g U ℱ S S' := by
    intro S S'
    simp only [isGreedyFamilyStep_iff]
    refine or_congr Iff.rfl (exists_congr fun m ↦ ?_)
    refine ⟨fun ⟨hm, heq, hmax⟩ ↦ ⟨hm, heq, fun y hy ↦ ?_⟩,
      fun ⟨hm, heq, hmax⟩ ↦ ⟨hm, heq, fun y hy ↦ ?_⟩⟩
    · have hmS : m ∉ S := (mem_greedyCandidates_iff.mp hm).2.1
      have hyS : y ∉ S := (mem_greedyCandidates_iff.mp hy).2.1
      have h := hmax y hy
      rw [shiftedObjective_marginalReturn g ε hyS, shiftedObjective_marginalReturn g ε hmS] at h
      linarith
    · have hmS : m ∉ S := (mem_greedyCandidates_iff.mp hm).2.1
      have hyS : y ∉ S := (mem_greedyCandidates_iff.mp hy).2.1
      rw [shiftedObjective_marginalReturn g ε hyS, shiftedObjective_marginalReturn g ε hmS]
      linarith [hmax y hy]
  simp only [isGreedyFamilyRun_iff, hstep]

end ShiftedGreedy

/-! ### Theorem 2 & Combined Curvature Greedy Guarantee (Section 5.2 & Appendix A.4) -/

section GreedyGuarantees

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **Theorem 2 (Exact Shift-Adjusted Form, Section 5.2 & Appendix A.4)**: for any normalized
submodular function `g` that is `ε`-approximately monotone up to cardinality `2 * k`, any
cardinality-`k` greedy output `out` and any feasible set `A_star` (`A_star.card ≤ k`) satisfy
$$g(A_g) \ge \left(1 - \frac{1}{e}\right) g(A^\star) +
\left(1 - \frac{1}{e}\right)\epsilon |A^\star| - \epsilon |A_g|.$$ -/
theorem thm2_greedy_approx_shift_adjusted {g : Finset E → ℝ} {k : ℕ} {ε : ℝ}
    (hk : 1 ≤ k) (hg0 : g ∅ = 0) (hg_sub : TauCeti.IsSubmodular g)
    (happrox : IsApproxMonotone g (2 * k) ε)
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun g Finset.univ {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} seq out)
    {A_star : Finset E} (hA_star : A_star.card ≤ k) :
    (1 - Real.exp (-1)) * g A_star +
        (1 - Real.exp (-1)) * ε * (A_star.card : ℝ) - ε * (out.card : ℝ) ≤ g out := by
  have hrun_h : IsGreedyFamilyRun (shiftedObjective g ε) Finset.univ
      {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} seq out :=
    (isGreedyFamilyRun_shiftedObjective_iff g ε Finset.univ _ seq out).mpr hrun
  have hmono_h : IsMonotoneOver (shiftedObjective g ε)
      {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ 2 * k} :=
    (shiftedObjective_isMonotoneOver happrox).mono fun _ hS ↦ hS.2
  have hsub_h : IsSubmodularOver (shiftedObjective g ε)
      {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ 2 * k} :=
    (shiftedObjective_isSubmodular hg_sub ε).isSubmodularOver _
  have hT : A_star ∈ {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} :=
    ⟨Finset.subset_univ A_star, hA_star⟩
  have hbound := (hrun_h.approx_of_isSubmodularOver hk hmono_h hsub_h hT).2
  rw [shiftedObjective_empty hg0 ε, sub_zero, sub_zero,
    shiftedObjective_def, shiftedObjective_def] at hbound
  linarith [show (1 - Real.exp (-1)) * (g A_star + ε * (A_star.card : ℝ)) =
    (1 - Real.exp (-1)) * g A_star + (1 - Real.exp (-1)) * ε * (A_star.card : ℝ) by ring]

/-- **Theorem 2 (Section 5.2 Eq. at line 73--79)**: when $|A^\star| = k$ and $\epsilon \ge 0$,
$$g(A_g) \ge \left(1 - \frac{1}{e}\right) g(A^\star) - \frac{k\epsilon}{e}.$$ -/
theorem thm2_greedy_approx_of_card_eq {g : Finset E → ℝ} {k : ℕ} {ε : ℝ}
    (hk : 1 ≤ k) (hε : 0 ≤ ε) (hg0 : g ∅ = 0) (hg_sub : TauCeti.IsSubmodular g)
    (happrox : IsApproxMonotone g (2 * k) ε)
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun g Finset.univ {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} seq out)
    {A_star : Finset E} (hA_star : A_star.card = k) :
    (1 - 1 / Real.exp 1) * g A_star - (k : ℝ) * ε / Real.exp 1 ≤ g out := by
  have hbase := thm2_greedy_approx_shift_adjusted hk hg0 hg_sub happrox hrun hA_star.le
  have hout_card : out.card ≤ k := by
    rw [hrun.card_eq_min]
    exact min_le_left k (Finset.univ : Finset E).card
  have hout_le : ε * (out.card : ℝ) ≤ ε * (k : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hout_card) hε
  have hexp_eq : Real.exp (-1) = 1 / Real.exp 1 := by
    rw [Real.exp_neg, inv_eq_one_div]
  rw [hA_star, hexp_eq] at hbase
  have hdiv : (k : ℝ) * ε / Real.exp 1 = (k : ℝ) * ε * (1 / Real.exp 1) := by ring
  rw [hdiv]
  linarith

/-- **Theorem 2 (Unconditional Cardinality-`≤ k` Form)**: for arbitrary $A^\star$ with
$|A^\star| \le k$ and $\epsilon \ge 0$,
$$g(A_g) \ge \left(1 - \frac{1}{e}\right) g(A^\star) - k\epsilon.$$ -/
theorem thm2_greedy_approx_general {g : Finset E → ℝ} {k : ℕ} {ε : ℝ}
    (hk : 1 ≤ k) (hε : 0 ≤ ε) (hg0 : g ∅ = 0) (hg_sub : TauCeti.IsSubmodular g)
    (happrox : IsApproxMonotone g (2 * k) ε)
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun g Finset.univ {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} seq out)
    {A_star : Finset E} (hA_star : A_star.card ≤ k) :
    (1 - 1 / Real.exp 1) * g A_star - (k : ℝ) * ε ≤ g out := by
  have hbase := thm2_greedy_approx_shift_adjusted hk hg0 hg_sub happrox hrun hA_star
  have hout_card : out.card ≤ k := by
    rw [hrun.card_eq_min]
    exact min_le_left k (Finset.univ : Finset E).card
  have hout_le : ε * (out.card : ℝ) ≤ ε * (k : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hout_card) hε
  have hexp_pos : 0 ≤ 1 - Real.exp (-1) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have hstar_nonneg : 0 ≤ (1 - Real.exp (-1)) * ε * (A_star.card : ℝ) :=
    mul_nonneg (mul_nonneg hexp_pos hε) (Nat.cast_nonneg _)
  have hexp_eq : Real.exp (-1) = 1 / Real.exp 1 := by
    rw [Real.exp_neg, inv_eq_one_div]
  rw [hexp_eq] at hbase hstar_nonneg
  linarith

/-- **Combined Curvature Greedy Guarantee (Section 5.2 display equation)**: for any normalized
monotone submodular function `f` with restricted curvature $\kappa_{2k}(f)$, any greedy run
`out` under cardinality constraint `k ≥ 1` and any $|A^\star| = k$ satisfy
$$I_f(A_g; V \setminus A_g) \ge \left(1 - \frac{1}{e}\right) I_f(A^\star; V \setminus A^\star) -
\frac{k}{e}\kappa_{2k}(f)\max_{e \in V} f(\{e\}).$$ -/
theorem thm_combined_curvature_greedy_bound {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {k : ℕ} (hk : 1 ≤ k)
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun (csi f) Finset.univ
      {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} seq out)
    {A_star : Finset E} (hA_star : A_star.card = k) :
    (1 - 1 / Real.exp 1) * csi f A_star -
        (k : ℝ) * (Optimization.restrictedCurvature f (2 * k) * Optimization.maxSingleton f) /
          Real.exp 1 ≤
      csi f out := by
  have hε : 0 ≤ Optimization.restrictedCurvature f (2 * k) * Optimization.maxSingleton f :=
    mul_nonneg (Optimization.restrictedCurvature_nonneg hf (2 * k))
      (Optimization.maxSingleton_nonneg hf)
  exact thm2_greedy_approx_of_card_eq hk hε (csi_empty hf.map_empty)
    (csi_isSubmodular hf.submodular)
    (thm1_csi_approxMonotone_restrictedCurvature hf (2 * k)) hrun hA_star

/-- General cardinality-`≤ k` combined curvature greedy guarantee (using restricted
curvature $\kappa_{2k}(f)$). -/
theorem thm_combined_curvature_greedy_bound_general {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {k : ℕ} (hk : 1 ≤ k)
    {seq : ℕ → Finset E} {out : Finset E}
    (hrun : IsGreedyFamilyRun (csi f) Finset.univ
      {S : Finset E | S ⊆ Finset.univ ∧ S.card ≤ k} seq out)
    {A_star : Finset E} (hA_star : A_star.card ≤ k) :
    (1 - 1 / Real.exp 1) * csi f A_star -
        (k : ℝ) * (Optimization.restrictedCurvature f (2 * k) * Optimization.maxSingleton f) ≤
      csi f out := by
  have hε : 0 ≤ Optimization.restrictedCurvature f (2 * k) * Optimization.maxSingleton f :=
    mul_nonneg (Optimization.restrictedCurvature_nonneg hf (2 * k))
      (Optimization.maxSingleton_nonneg hf)
  exact thm2_greedy_approx_general hk hε (csi_empty hf.map_empty)
    (csi_isSubmodular hf.submodular)
    (thm1_csi_approxMonotone_restrictedCurvature hf (2 * k)) hrun hA_star

end GreedyGuarantees

/-! ### Non-vacuity witness on a nontrivial intended-domain CSI instance -/

/-- **Non-vacuity witness**: there exists a normalized monotone submodular function
`f : Finset (Fin 2) → ℝ` with nontrivial curvature `κ_f = 1 / 2`, a cardinality budget `k = 1`,
an optimal set `A_star = {0}` with `csi f A_star = 1 / 2 > 0`, and a canonical greedy output
`out = greedyFamilyOut (csi f) Finset.univ {S | S ⊆ Finset.univ ∧ S.card ≤ 1}` satisfying
every hypothesis and conclusion of `thm_combined_curvature_greedy_bound`. -/
theorem exists_nontrivial_csi_greedy_guarantee_witness :
    ∃ (f : Finset (Fin 2) → ℝ) (A_star : Finset (Fin 2)),
      IsPolymatroidFn f ∧
      Optimization.totalCurvature f = 1 / 2 ∧
      A_star.card = 1 ∧
      0 < csi f A_star ∧
      (1 - 1 / Real.exp 1) * csi f A_star -
          (1 : ℝ) * (Optimization.restrictedCurvature f 2 * Optimization.maxSingleton f) /
            Real.exp 1 ≤
        csi f (greedyFamilyOut (csi f) Finset.univ
          {S : Finset (Fin 2) | S ⊆ Finset.univ ∧ S.card ≤ 1}) := by
  obtain ⟨f, hf, hcurv⟩ := Optimization.exists_nontrivial_polymatroid_curvature_eq_half
  let A_star : Finset (Fin 2) := {(0 : Fin 2)}
  have hcard : A_star.card = 1 := by decide
  have hcsi_nonneg : 0 ≤ csi f A_star := csi_nonneg hf.map_empty hf.submodular A_star
  have hcsi_pos : 0 < csi f A_star := by
    refine lt_of_le_of_ne hcsi_nonneg ?_
    intro hzero
    have hcomp0 : (Finset.univ \ {(0 : Fin 2)} : Finset (Fin 2)) = ({1} : Finset (Fin 2)) := by
      decide
    have hcomp1 : (Finset.univ \ {(1 : Fin 2)} : Finset (Fin 2)) = ({0} : Finset (Fin 2)) := by
      decide
    have hins0 : insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by decide
    have hins1 : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ := by decide
    have hsum_eq : f {(0 : Fin 2)} + f ({1} : Finset (Fin 2)) = f Finset.univ := by
      have h1 := hzero.symm
      rw [csi_eq_sub_univ] at h1
      dsimp only [A_star] at h1
      rw [hcomp0] at h1
      linarith
    have htot0 : Optimization.totalCurvature f = 0 := by
      rw [Optimization.totalCurvature_def]
      split_ifs with hact
      · rw [sub_eq_zero]
        apply le_antisymm
        · rw [Finset.le_inf'_iff]
          intro e he
          have he_pos : 0 < f {e} := (Finset.mem_filter.mp he).2
          fin_cases e
          · simp only [Fin.zero_eta, Fin.isValue] at he_pos ⊢
            rw [hcomp0, marginalReturn_def, hins0, ← hsum_eq]
            have hnum : f {(0 : Fin 2)} + f ({1} : Finset (Fin 2)) -
                f ({1} : Finset (Fin 2)) = f {(0 : Fin 2)} := by ring
            rw [hnum, div_self he_pos.ne']
          · simp only [Fin.mk_one, Fin.isValue] at he_pos ⊢
            rw [hcomp1, marginalReturn_def, hins1, ← hsum_eq]
            have hnum : f {(0 : Fin 2)} + f ({1} : Finset (Fin 2)) -
                f {(0 : Fin 2)} = f ({1} : Finset (Fin 2)) := by ring
            rw [hnum, div_self he_pos.ne']
        · have ⟨e, he⟩ := hact
          have he_pos : 0 < f {e} := (Finset.mem_filter.mp he).2
          calc
            (Finset.univ.filter (fun x : Fin 2 ↦ 0 < f {x})).inf' hact
                (fun x ↦ marginalReturn f x (Finset.univ \ {x}) / f {x})
                ≤ marginalReturn f e (Finset.univ \ {e}) / f {e} :=
              Finset.inf'_le _ he
            _ ≤ 1 := by
              rw [div_le_one he_pos]
              calc
                marginalReturn f e (Finset.univ \ {e})
                    ≤ marginalReturn f e ∅ :=
                  hf.marginalReturn_le_of_subset (Finset.empty_subset _) e
                _ = f {e} := marginalReturn_empty_of_map_empty hf.map_empty e
      · rfl
    linarith
  have hbound := thm_combined_curvature_greedy_bound hf (k := 1) le_rfl
    (greedyFamilyOut_isGreedyFamilyRun (csi f) Finset.univ
      {S : Finset (Fin 2) | S ⊆ Finset.univ ∧ S.card ≤ 1}) hcard
  exact ⟨f, A_star, hf, hcurv, hcard, hcsi_pos, by simpa using hbound⟩

end Papers.arxiv_2605_24779
