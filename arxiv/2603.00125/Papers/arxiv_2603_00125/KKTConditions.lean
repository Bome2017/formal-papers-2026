module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Rinne, Yury Nikulin, Marko M. Mäkelä,
   "KKT conditions for optimization with generalized invex fuzzy functions", arXiv:2603.00125v1,
   https://arxiv.org/abs/2603.00125v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00125.FuzzyOptimization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonsmooth KKT Sufficient Conditions for Fuzzy Optimization (`arXiv:2603.00125v1`, Section 6)

Nonsmooth Clarke Karush–Kuhn–Tucker (KKT) sufficient optimality theorems for fuzzy-valued
optimization problems (FOP) under invexity, `V`-pseudoinvexity / `V`-quasiinvexity, componentwise
pseudoinvexity / quasiinvexity, and `V`-invexity / quasiinvexity for `arXiv:2603.00125v1`.

## Main declarations

- **Clarke KKT subgradient decomposition & scaling**:
  `FuzzyOptProblem.satisfiesKKTAt_iff_exists_subgradients`, `smul_mem_clarkeGradSubdiff_mul`.
- **KKT under invexity**: `kkt_invex_isMinOn_and_isEfficient`, `antczak_weaklyFNondominated`,
  `antczak_weaklyFNondominated_noEq`, `antczak_fNondominated`, `antczak_fNondominated_noEq`.
- **KKT under `V`-pseudoinvexity and `V`-quasiinvexity**:
  `kkt_vpseudoinvex_vquasiinvex_isEfficient`,
  `kkt_vpseudoinvex_vquasiinvex_weaklyFNondominated`,
  `kkt_vpseudoinvex_vquasiinvex_fNondominated`,
  `kkt_vpseudoinvex_const_weights_isGeoffrionProperlyEfficient`.
- **KKT under pseudoinvexity and quasiinvexity**: `kkt_pseudoinvex_quasiinvex_isWeaklyEfficient`.
- **KKT under `V`-invexity and quasiinvexity**: `kkt_vinvex_quasiinvex_isEfficient`,
  `kkt_vinvex_quasiinvex_isWeaklyEfficient`, `kkt_vinvex_quasiinvex_weaklyFNondominated`,
  `kkt_vinvex_quasiinvex_fNondominated`.

## Source correspondence

Anchored to `paper1__1___1_.tex` (`arXiv:2603.00125v1`):

- KKT subgradient decomposition (L1043–1052, L1188–1191):
  `FuzzyOptProblem.satisfiesKKTAt_iff_exists_subgradients`, `smul_mem_clarkeGradSubdiff_mul`.
- `\label{thm:Ant37}` (L1035–1058): `kkt_invex_isMinOn_and_isEfficient`,
  `antczak_weaklyFNondominated`, `antczak_weaklyFNondominated_noEq`.
- `\label{thm:Ant38}` (L1059–1083): `antczak_fNondominated`, `antczak_fNondominated_noEq`.
- `\label{4.3.1}` (L1177–1207): `kkt_vpseudoinvex_vquasiinvex_isEfficient`,
  `kkt_vpseudoinvex_vquasiinvex_weaklyFNondominated`.
- `\label{4.3.3}` (L1211–1219): `kkt_vpseudoinvex_vquasiinvex_fNondominated`,
  `kkt_vpseudoinvex_const_weights_isGeoffrionProperlyEfficient`.
- `\label{pseudoquasi}` (L1238–1261): `kkt_pseudoinvex_quasiinvex_isWeaklyEfficient`.
- `\label{Vinvquas}` (L1266–1290): `kkt_vinvex_quasiinvex_isEfficient`,
  `kkt_vinvex_quasiinvex_isWeaklyEfficient`, `kkt_vinvex_quasiinvex_weaklyFNondominated`,
  `kkt_vinvex_quasiinvex_fNondominated`.

## Formalization Notes

- `\label{thm:Ant37}` (L1035–1058), `\label{thm:Ant38}` (L1059–1083), `\label{pseudoquasi}`
  (L1238–1243), and `\label{Vinvquas}` (L1266–1273): Because equality multipliers `ϑ_k(α) ∈ ℝ` are
  unrestricted in sign, invexity / quasiinvexity is required on the multiplier-weighted equality
  functions `x ↦ ϑ_k(α) h_k(x)` (matching `\label{4.3.1}`, proof lines L1254 and
  L1284, and Antczak 2023; see `README.md#formalization-notes`). Unconstrained-in-equalities
  (`r = 0`) specializations
  requiring no `ϑ` hypothesis are also provided.
-/

public section

namespace Papers.arxiv_2603_00125

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology Pointwise InnerProductSpace BigOperators

/-! ### 1. Clarke KKT Subgradient Decomposition and Multiplier Scaling -/

private lemma isLocallyLipschitzAt_const_mul {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {u : E} (hf : IsLocallyLipschitzAt f u) (c : ℝ) :
    IsLocallyLipschitzAt (fun x ↦ c * f x) u := by
  obtain ⟨K, hK0, U, hU, hlip⟩ := hf
  refine ⟨|c| * K, mul_nonneg (abs_nonneg c) hK0, U, hU, fun y hy z hz ↦ ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg c)

/-- If `x ↦ c * g x` is locally Lipschitz at `u` and `ξ ∈ ∂_C g(u)`, then
`c • ξ ∈ ∂_C (c · g)(u)` (without requiring a separate Lipschitz hypothesis on `g` when `c = 0`). -/
theorem smul_mem_clarkeGradSubdiff_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {u ξ : H} (c : ℝ)
    (hlip : IsLocallyLipschitzAt (fun x ↦ c * g x) u) (hξ : ξ ∈ clarkeGradSubdiff g u) :
    c • ξ ∈ clarkeGradSubdiff (fun x ↦ c * g x) u := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [clarkeGradSubdiff_const]
  · have hg : IsLocallyLipschitzAt g u := by
      have hinv := isLocallyLipschitzAt_const_mul hlip c⁻¹
      have heq : (fun x ↦ c⁻¹ * (c * g x)) = g := funext fun x ↦ inv_mul_cancel_left₀ hc (g x)
      rwa [heq] at hinv
    have hsmul : (fun x ↦ c * g x) = c • g := rfl
    rw [hsmul, clarkeGradSubdiff_smul hg c]
    exact Set.smul_mem_smul_set hξ

private lemma mem_finset_sum_smul_set_iff {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (c : ι → ℝ) (S : ι → Set E) (v : E) :
    v ∈ (∑ i ∈ s, c i • S i) ↔
      ∃ f : ι → E, (∀ i ∈ s, f i ∈ S i) ∧ (∑ i ∈ s, c i • f i) = v := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simp only [Finset.sum_empty, Set.mem_zero, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and]
    exact ⟨fun hv ↦ ⟨fun _ ↦ 0, hv.symm⟩, fun ⟨_, hf⟩ ↦ hf.symm⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Set.mem_add]
    constructor
    · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      obtain ⟨xa, hxa, rfl⟩ := Set.mem_smul_set.mp hw₁
      obtain ⟨f₀, hf₀, rfl⟩ := (ih w₂).mp hw₂
      refine ⟨fun i ↦ if i = a then xa else f₀ i, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · simp [hxa]
        · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
          simpa [hne] using hf₀ i his
      · simp only [Finset.sum_insert ha, ↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
        simp [hne]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨c a • f a, Set.smul_mem_smul_set (hf a (Finset.mem_insert_self a s)),
        ∑ i ∈ s, c i • f i,
        (ih _).mpr ⟨f, fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), rfl⟩, ?_⟩
      rw [Finset.sum_insert ha]

/-- Explicit subgradient-witness characterization of `P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ`. -/
theorem FuzzyOptProblem.satisfiesKKTAt_iff_exists_subgradients {n m r : ℕ}
    {P : FuzzyOptProblem n m r} {u : EuclideanSpace ℝ (Fin n)} {α lam₁ lam₂ : ℝ}
    {μ : Fin m → ℝ} {ϑ : Fin r → ℝ} :
    P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ ↔
      0 < lam₁ ∧ 0 < lam₂ ∧ (∀ j : Fin m, 0 ≤ μ j) ∧
        (∀ j : Fin m, μ j * P.ineqCon j u = 0) ∧
        ∃ ξL ∈ clarkeGradSubdiff (fun x ↦ fuzzyLeft P.obj x α) u,
        ∃ ξR ∈ clarkeGradSubdiff (fun x ↦ fuzzyRight P.obj x α) u,
        ∃ ς : Fin m → EuclideanSpace ℝ (Fin n),
          (∀ j ∈ P.activeFinset u, ς j ∈ clarkeGradSubdiff (P.ineqCon j) u) ∧
        ∃ ζ : Fin r → EuclideanSpace ℝ (Fin n),
          (∀ k : Fin r, ζ k ∈ clarkeGradSubdiff (P.eqCon k) u) ∧
          lam₁ • ξL + lam₂ • ξR + (∑ j ∈ P.activeFinset u, μ j • ς j) +
            (∑ k : Fin r, ϑ k • ζ k) = 0 := by
  rw [FuzzyOptProblem.satisfiesKKTAt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [and_comm]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h0
    obtain ⟨v₁, hv₁, w₄, hw₄, hsum₄⟩ := Set.mem_add.mp h0
    obtain ⟨v₂, hv₂, w₃, hw₃, hsum₃⟩ := Set.mem_add.mp hv₁
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum₂⟩ := Set.mem_add.mp hv₂
    obtain ⟨ξL, hξL, rfl⟩ := Set.mem_smul_set.mp hw₁
    obtain ⟨ξR, hξR, rfl⟩ := Set.mem_smul_set.mp hw₂
    obtain ⟨ς, hς, rfl⟩ := (mem_finset_sum_smul_set_iff _ _ _ w₃).mp hw₃
    obtain ⟨ζ, hζ, rfl⟩ := (mem_finset_sum_smul_set_iff _ _ _ w₄).mp hw₄
    refine ⟨ξL, hξL, ξR, hξR, ς, hς, ζ, fun k ↦ hζ k (Finset.mem_univ k), ?_⟩
    rw [hsum₂, hsum₃, hsum₄]
  · rintro ⟨ξL, hξL, ξR, hξR, ς, hς, ζ, hζ, hsum⟩
    rw [← hsum]
    refine Set.add_mem_add (Set.add_mem_add (Set.add_mem_add
      (Set.smul_mem_smul_set hξL) (Set.smul_mem_smul_set hξR)) ?_) ?_
    · exact (mem_finset_sum_smul_set_iff _ _ _ _).mpr ⟨ς, hς, rfl⟩
    · exact (mem_finset_sum_smul_set_iff _ _ _ _).mpr ⟨ζ, fun k _ ↦ hζ k, rfl⟩

private lemma inner_kkt_sum_eq_zero {n m r : ℕ} {s : Finset (Fin m)}
    {lam₁ lam₂ : ℝ} {μ : Fin m → ℝ} {ϑ : Fin r → ℝ}
    {ξL ξR : EuclideanSpace ℝ (Fin n)} {ς : Fin m → EuclideanSpace ℝ (Fin n)}
    {ζ : Fin r → EuclideanSpace ℝ (Fin n)}
    (hsum : lam₁ • ξL + lam₂ • ξR + (∑ j ∈ s, μ j • ς j) + (∑ k : Fin r, ϑ k • ζ k) = 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    lam₁ * ⟪ξL, v⟫_ℝ + lam₂ * ⟪ξR, v⟫_ℝ +
      (∑ j ∈ s, μ j * ⟪ς j, v⟫_ℝ) + (∑ k : Fin r, ϑ k * ⟪ζ k, v⟫_ℝ) = 0 := by
  have h0 : ⟪lam₁ • ξL + lam₂ • ξR + (∑ j ∈ s, μ j • ς j) + (∑ k : Fin r, ϑ k • ζ k), v⟫_ℝ = 0 := by
    rw [hsum, inner_zero_left]
  simpa only [inner_add_left, sum_inner, real_inner_smul_left] using h0

/-! ### 2. KKT Conditions under Invexity -/

/-- Under Clarke KKT at `(u, α)` and pointwise invexity of `f^L(·, α)`, `f^R(·, α)`, active `g_j`,
and weighted equalities `ϑ_k h_k` with respect to a common `η`, `u` minimizes the scalarized
objective `P_α(λ)` on `P.feasibleSet` and is Pareto efficient for `VMP_α`. -/
theorem kkt_invex_isMinOn_and_isEfficient {n m r : ℕ} {P : FuzzyOptProblem n m r}
    {u : EuclideanSpace ℝ (Fin n)} {α lam₁ lam₂ : ℝ} {μ : Fin m → ℝ} {ϑ : Fin r → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet) (hkkt : P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ)
    (hfL : IsInvexAtWRT P.feasibleSet (fun x ↦ fuzzyLeft P.obj x α) u η)
    (hfR : IsInvexAtWRT P.feasibleSet (fun x ↦ fuzzyRight P.obj x α) u η)
    (hg : ∀ j ∈ P.activeSet u, IsInvexAtWRT P.feasibleSet (P.ineqCon j) u η)
    (hh : ∀ k : Fin r, IsInvexAtWRT P.feasibleSet (fun x ↦ ϑ k * P.eqCon k x) u η) :
    IsMinOn (scalarizedFuzzyObj P.obj α ![lam₁, lam₂]) P.feasibleSet u ∧
      IsEfficient P.feasibleSet (vmpAlphaObj P.obj α) u := by
  obtain ⟨hlam₁, hlam₂, hμ, _, ξL, hξL, ξR, hξR, ς, hς, ζ, hζ, hsum⟩ :=
    FuzzyOptProblem.satisfiesKKTAt_iff_exists_subgradients.mp hkkt
  rw [isInvexAtWRT_iff] at hfL hfR
  have hmin : IsMinOn (scalarizedFuzzyObj P.obj α ![lam₁, lam₂]) P.feasibleSet u := by
    intro x hx
    obtain ⟨_, hfeasu⟩ :=
      FuzzyOptProblem.isFeasible_iff.mp (FuzzyOptProblem.mem_feasibleSet_iff.mp hu)
    obtain ⟨hfeasx_in, hfeasx_eq⟩ :=
      FuzzyOptProblem.isFeasible_iff.mp (FuzzyOptProblem.mem_feasibleSet_iff.mp hx)
    have hL := mul_le_mul_of_nonneg_left (hfL.2 x hx ξL hξL) hlam₁.le
    have hR := mul_le_mul_of_nonneg_left (hfR.2 x hx ξR hξR) hlam₂.le
    have hg_le : ∑ j ∈ P.activeFinset u, μ j * ⟪ς j, η x u⟫_ℝ ≤ 0 := by
      refine Finset.sum_nonpos fun j hj ↦ ?_
      have hj0 : P.ineqCon j u = 0 := FuzzyOptProblem.mem_activeFinset_iff.mp hj
      have hj_act : j ∈ P.activeSet u := FuzzyOptProblem.mem_activeSet_iff.mpr hj0
      have hinv := (isInvexAtWRT_iff.mp (hg j hj_act)).2 x hx (ς j) (hς j hj)
      exact mul_nonpos_of_nonneg_of_nonpos (hμ j) (by linarith [hfeasx_in j])
    have hh_le : ∑ k : Fin r, ϑ k * ⟪ζ k, η x u⟫_ℝ ≤ 0 := by
      refine Finset.sum_nonpos fun k _ ↦ ?_
      have hk := isInvexAtWRT_iff.mp (hh k)
      have hmem := smul_mem_clarkeGradSubdiff_mul (ϑ k) hk.1 (hζ k)
      have hinv := hk.2 x hx (ϑ k • ζ k) hmem
      rw [real_inner_smul_left, hfeasx_eq k, hfeasu k, mul_zero, sub_zero] at hinv
      exact hinv
    have hkkt0 := inner_kkt_sum_eq_zero hsum (η x u)
    change scalarizedFuzzyObj P.obj α ![lam₁, lam₂] u ≤
      scalarizedFuzzyObj P.obj α ![lam₁, lam₂] x
    simp only [scalarizedFuzzyObj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  refine ⟨hmin, ?_⟩
  have hmin_w : IsMinOn (weightedObj ![lam₁, lam₂] (vmpAlphaObj P.obj α)) P.feasibleSet u := by
    rwa [← scalarizedFuzzyObj_eq_weightedObj]
  exact isEfficient_of_isMinOn_weightedObj hu (Fin.forall_fin_two.mpr ⟨hlam₁, hlam₂⟩) hmin_w

/-- Sufficiency of Clarke KKT at a single level `α ∈ [0, 1]` under invexity for weak
`f̃`-nondominance. -/
theorem antczak_weaklyFNondominated {n m r : ℕ} {P : FuzzyOptProblem n m r}
    {u : EuclideanSpace ℝ (Fin n)} {α lam₁ lam₂ : ℝ} {μ : Fin m → ℝ} {ϑ : Fin r → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hkkt : P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ)
    (hfL : IsInvexAtWRT P.feasibleSet (fun x ↦ fuzzyLeft P.obj x α) u η)
    (hfR : IsInvexAtWRT P.feasibleSet (fun x ↦ fuzzyRight P.obj x α) u η)
    (hg : ∀ j ∈ P.activeSet u, IsInvexAtWRT P.feasibleSet (P.ineqCon j) u η)
    (hh : ∀ k : Fin r, IsInvexAtWRT P.feasibleSet (fun x ↦ ϑ k * P.eqCon k x) u η) :
    P.IsWeaklyFNondominated u :=
  isWeaklyFNondominated_of_exists_isEfficient_vmpAlpha
    ⟨α, hα, (kkt_invex_isMinOn_and_isEfficient hu hkkt hfL hfR hg hh).2⟩

/-- Specialization of `antczak_weaklyFNondominated` to inequality-constrained FOPs (`r = 0`). -/
theorem antczak_weaklyFNondominated_noEq {n m : ℕ} {P : FuzzyOptProblem n m 0}
    {u : EuclideanSpace ℝ (Fin n)} {α lam₁ lam₂ : ℝ} {μ : Fin m → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hkkt : P.SatisfiesKKTAt u α lam₁ lam₂ μ Fin.elim0)
    (hfL : IsInvexAtWRT P.feasibleSet (fun x ↦ fuzzyLeft P.obj x α) u η)
    (hfR : IsInvexAtWRT P.feasibleSet (fun x ↦ fuzzyRight P.obj x α) u η)
    (hg : ∀ j ∈ P.activeSet u, IsInvexAtWRT P.feasibleSet (P.ineqCon j) u η) :
    P.IsWeaklyFNondominated u :=
  antczak_weaklyFNondominated hu hα hkkt hfL hfR hg fun k ↦ Fin.elim0 k

/-- Sufficiency of Clarke KKT across all levels `α ∈ [0, 1]` under invexity for
`f̃`-nondominance. -/
theorem antczak_fNondominated {n m r : ℕ} {P : FuzzyOptProblem n m r}
    {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet)
    (hf : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      IsInvexAtWRT P.feasibleSet (fun x ↦ fuzzyLeft P.obj x α) u η ∧
      IsInvexAtWRT P.feasibleSet (fun x ↦ fuzzyRight P.obj x α) u η)
    (hg : ∀ j ∈ P.activeSet u, IsInvexAtWRT P.feasibleSet (P.ineqCon j) u η)
    (hkkt : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ∃ (lam₁ lam₂ : ℝ) (μ : Fin m → ℝ) (ϑ : Fin r → ℝ),
        P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ ∧
          ∀ k : Fin r, IsInvexAtWRT P.feasibleSet (fun x ↦ ϑ k * P.eqCon k x) u η) :
    P.IsFNondominated u := by
  refine isFNondominated_of_forall_isEfficient_vmpAlpha fun α hα ↦ ?_
  obtain ⟨lam₁, lam₂, μ, ϑ, hK, hh⟩ := hkkt α hα
  exact (kkt_invex_isMinOn_and_isEfficient hu hK (hf α hα).1 (hf α hα).2 hg hh).2

/-- Specialization of `antczak_fNondominated` to inequality-constrained FOPs (`r = 0`). -/
theorem antczak_fNondominated_noEq {n m : ℕ} {P : FuzzyOptProblem n m 0}
    {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet)
    (hf : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      IsInvexAtWRT P.feasibleSet (fun x ↦ fuzzyLeft P.obj x α) u η ∧
      IsInvexAtWRT P.feasibleSet (fun x ↦ fuzzyRight P.obj x α) u η)
    (hg : ∀ j ∈ P.activeSet u, IsInvexAtWRT P.feasibleSet (P.ineqCon j) u η)
    (hkkt : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ∃ (lam₁ lam₂ : ℝ) (μ : Fin m → ℝ), P.SatisfiesKKTAt u α lam₁ lam₂ μ Fin.elim0) :
    P.IsFNondominated u :=
  antczak_fNondominated hu hf hg fun α hα ↦
    let ⟨lam₁, lam₂, μ, hK⟩ := hkkt α hα
    ⟨lam₁, lam₂, μ, Fin.elim0, hK, fun k ↦ Fin.elim0 k⟩

/-! ### 3. KKT Conditions under `V`-Pseudoinvexity and `V`-Quasiinvexity -/

/-- Under Clarke KKT at `(u, α)`, `V`-pseudoinvexity of `(λ₁ f^L(·, α), λ₂ f^R(·, α))`, and
`V`-quasiinvexity of `(μ_j g_j)_{j ∈ J(u)}` and `(ϑ_k h_k)_k` at `u` on `P.feasibleSet` w.r.t.
`η`, `u` is Pareto efficient for `VMP_α`. -/
theorem kkt_vpseudoinvex_vquasiinvex_isEfficient {n m r : ℕ} {P : FuzzyOptProblem n m r}
    {u : EuclideanSpace ℝ (Fin n)} {α lam₁ lam₂ : ℝ} {μ : Fin m → ℝ} {ϑ : Fin r → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet) (hkkt : P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ)
    (hf : IsVPseudoinvexAtWRT P.feasibleSet
      (fun x ↦ ![lam₁ * fuzzyLeft P.obj x α, lam₂ * fuzzyRight P.obj x α]) u η)
    (hg : IsVQuasiinvexAtWRT P.feasibleSet
      (fun x (j : ↥(P.activeFinset u)) ↦ μ j.1 * P.ineqCon j.1 x) u η)
    (hh : IsVQuasiinvexAtWRT P.feasibleSet
      (fun x (k : Fin r) ↦ ϑ k * P.eqCon k x) u η) :
    IsEfficient P.feasibleSet (vmpAlphaObj P.obj α) u := by
  obtain ⟨hlam₁, hlam₂, hμ, _, ξL, hξL, ξR, hξR, ς, hς, ζ, hζ, hsum⟩ :=
    FuzzyOptProblem.satisfiesKKTAt_iff_exists_subgradients.mp hkkt
  obtain ⟨hf_lip, βf, hβf_pos, hβf⟩ := isVPseudoinvexAtWRT_iff.mp hf
  obtain ⟨hg_lip, βg, hβg_pos, hβg⟩ := isVQuasiinvexAtWRT_iff.mp hg
  obtain ⟨hh_lip, βh, hβh_pos, hβh⟩ := isVQuasiinvexAtWRT_iff.mp hh
  refine ⟨hu, fun x hx hlt ↦ ?_⟩
  obtain ⟨_, hfeasu⟩ :=
    FuzzyOptProblem.isFeasible_iff.mp (FuzzyOptProblem.mem_feasibleSet_iff.mp hu)
  obtain ⟨hfeasx_in, hfeasx_eq⟩ :=
    FuzzyOptProblem.isFeasible_iff.mp (FuzzyOptProblem.mem_feasibleSet_iff.mp hx)
  have hg_inner : ∑ j ∈ P.activeFinset u, μ j * ⟪ς j, η x u⟫_ℝ ≤ 0 := by
    have hval_le : ∑ j : ↥(P.activeFinset u),
        βg x u j * (μ j.1 * P.ineqCon j.1 x - μ j.1 * P.ineqCon j.1 u) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ ↦ ?_
      have hj0 : P.ineqCon j.1 u = 0 := FuzzyOptProblem.mem_activeFinset_iff.mp j.2
      rw [hj0, mul_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hβg_pos x hx j).le
        (mul_nonpos_of_nonneg_of_nonpos (hμ j.1) (hfeasx_in j.1))
    have hq := hβg x hx (fun j ↦ μ j.1 • ς j.1)
      (fun j ↦ smul_mem_clarkeGradSubdiff_mul (μ j.1) (hg_lip j) (hς j.1 j.2)) hval_le
    have hsum_eq : (∑ j : ↥(P.activeFinset u), ⟪μ j.1 • ς j.1, η x u⟫_ℝ) =
        ∑ j ∈ P.activeFinset u, μ j * ⟪ς j, η x u⟫_ℝ := by
      simp only [real_inner_smul_left, Finset.univ_eq_attach]
      exact Finset.sum_attach (P.activeFinset u) fun j ↦ μ j * ⟪ς j, η x u⟫_ℝ
    rwa [← hsum_eq]
  have hh_inner : ∑ k : Fin r, ϑ k * ⟪ζ k, η x u⟫_ℝ ≤ 0 := by
    have hval_le : ∑ k : Fin r, βh x u k * (ϑ k * P.eqCon k x - ϑ k * P.eqCon k u) ≤ 0 := by
      simp [hfeasx_eq, hfeasu]
    have hq := hβh x hx (fun k ↦ ϑ k • ζ k)
      (fun k ↦ smul_mem_clarkeGradSubdiff_mul (ϑ k) (hh_lip k) (hζ k)) hval_le
    simpa only [real_inner_smul_left] using hq
  have hf_inner : 0 ≤ ∑ i : Fin 2, ⟪(![lam₁ • ξL, lam₂ • ξR] : Fin 2 → _) i, η x u⟫_ℝ := by
    have hkkt0 := inner_kkt_sum_eq_zero hsum (η x u)
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_smul_left]
    linarith
  have hf_sub : ∀ i : Fin 2, (![lam₁ • ξL, lam₂ • ξR] : Fin 2 → _) i ∈
      clarkeGradSubdiff (fun y ↦ (![lam₁ * fuzzyLeft P.obj y α, lam₂ * fuzzyRight P.obj y α] :
        Fin 2 → ℝ) i) u := by
    rw [Fin.forall_fin_two]
    exact ⟨smul_mem_clarkeGradSubdiff_mul lam₁ (hf_lip 0) hξL,
      smul_mem_clarkeGradSubdiff_mul lam₂ (hf_lip 1) hξR⟩
  have hf_ge := hβf x hx _ hf_sub hf_inner
  rw [Fin.sum_univ_two] at hf_ge
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hf_ge
  have hb0 : 0 < βf x u 0 * lam₁ := mul_pos (hβf_pos x hx 0) hlam₁
  have hb1 : 0 < βf x u 1 * lam₂ := mul_pos (hβf_pos x hx 1) hlam₂
  rcases vmpAlphaObj_lt_iff.mp hlt with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> nlinarith

/-- Weak `f̃`-nondominance under Clarke KKT at a single level `α ∈ [0, 1]` with `V`-pseudoinvex
weighted objective and `V`-quasiinvex active/equality constraints. -/
theorem kkt_vpseudoinvex_vquasiinvex_weaklyFNondominated {n m r : ℕ} {P : FuzzyOptProblem n m r}
    {u : EuclideanSpace ℝ (Fin n)} {α lam₁ lam₂ : ℝ} {μ : Fin m → ℝ} {ϑ : Fin r → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hkkt : P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ)
    (hf : IsVPseudoinvexAtWRT P.feasibleSet
      (fun x ↦ ![lam₁ * fuzzyLeft P.obj x α, lam₂ * fuzzyRight P.obj x α]) u η)
    (hg : IsVQuasiinvexAtWRT P.feasibleSet
      (fun x (j : ↥(P.activeFinset u)) ↦ μ j.1 * P.ineqCon j.1 x) u η)
    (hh : IsVQuasiinvexAtWRT P.feasibleSet
      (fun x (k : Fin r) ↦ ϑ k * P.eqCon k x) u η) :
    P.IsWeaklyFNondominated u :=
  isWeaklyFNondominated_of_exists_isEfficient_vmpAlpha
    ⟨α, hα, kkt_vpseudoinvex_vquasiinvex_isEfficient hu hkkt hf hg hh⟩

/-- `f̃`-nondominance under Clarke KKT at every level `α ∈ [0, 1]` with `V`-pseudoinvex weighted
objectives and `V`-quasiinvex active/equality constraints. -/
theorem kkt_vpseudoinvex_vquasiinvex_fNondominated {n m r : ℕ} {P : FuzzyOptProblem n m r}
    {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet)
    (h : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ∃ (lam₁ lam₂ : ℝ) (μ : Fin m → ℝ) (ϑ : Fin r → ℝ)
        (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ ∧
          IsVPseudoinvexAtWRT P.feasibleSet
            (fun x ↦ ![lam₁ * fuzzyLeft P.obj x α, lam₂ * fuzzyRight P.obj x α]) u η ∧
          IsVQuasiinvexAtWRT P.feasibleSet
            (fun x (j : ↥(P.activeFinset u)) ↦ μ j.1 * P.ineqCon j.1 x) u η ∧
          IsVQuasiinvexAtWRT P.feasibleSet
            (fun x (k : Fin r) ↦ ϑ k * P.eqCon k x) u η) :
    P.IsFNondominated u := by
  refine isFNondominated_of_forall_isEfficient_vmpAlpha fun α hα ↦ ?_
  obtain ⟨lam₁, lam₂, μ, ϑ, η, hkkt, hf, hg, hh⟩ := h α hα
  exact kkt_vpseudoinvex_vquasiinvex_isEfficient hu hkkt hf hg hh

/-- When the `V`-pseudoinvex positive weights `b : Fin 2 → ℝ` are independent of `x`, the KKT and
`V`-quasiinvexity hypotheses yield Geoffrion proper efficiency of `u` for `VMP_α`. -/
theorem kkt_vpseudoinvex_const_weights_isGeoffrionProperlyEfficient {n m r : ℕ}
    {P : FuzzyOptProblem n m r} {u : EuclideanSpace ℝ (Fin n)} {α lam₁ lam₂ : ℝ}
    {μ : Fin m → ℝ} {ϑ : Fin r → ℝ} {b : Fin 2 → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet) (hkkt : P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ)
    (hf_lip : ∀ i : Fin 2, IsLocallyLipschitzAt
      (fun y ↦ (![lam₁ * fuzzyLeft P.obj y α, lam₂ * fuzzyRight P.obj y α] : Fin 2 → ℝ) i) u)
    (hb_pos : ∀ i : Fin 2, 0 < b i)
    (hbf : ∀ x ∈ P.feasibleSet, ∀ ξ : Fin 2 → EuclideanSpace ℝ (Fin n),
      (∀ i : Fin 2, ξ i ∈ clarkeGradSubdiff
        (fun y ↦ (![lam₁ * fuzzyLeft P.obj y α, lam₂ * fuzzyRight P.obj y α] : Fin 2 → ℝ) i) u) →
        0 ≤ (∑ i : Fin 2, ⟪ξ i, η x u⟫_ℝ) →
        0 ≤ ∑ i : Fin 2, b i *
          ((![lam₁ * fuzzyLeft P.obj x α, lam₂ * fuzzyRight P.obj x α] : Fin 2 → ℝ) i -
            (![lam₁ * fuzzyLeft P.obj u α, lam₂ * fuzzyRight P.obj u α] : Fin 2 → ℝ) i))
    (hg : IsVQuasiinvexAtWRT P.feasibleSet
      (fun x (j : ↥(P.activeFinset u)) ↦ μ j.1 * P.ineqCon j.1 x) u η)
    (hh : IsVQuasiinvexAtWRT P.feasibleSet
      (fun x (k : Fin r) ↦ ϑ k * P.eqCon k x) u η) :
    IsGeoffrionProperlyEfficient P.feasibleSet (vmpAlphaObj P.obj α) u := by
  obtain ⟨hlam₁, hlam₂, hμ, _, ξL, hξL, ξR, hξR, ς, hς, ζ, hζ, hsum⟩ :=
    FuzzyOptProblem.satisfiesKKTAt_iff_exists_subgradients.mp hkkt
  obtain ⟨hg_lip, βg, hβg_pos, hβg⟩ := isVQuasiinvexAtWRT_iff.mp hg
  obtain ⟨hh_lip, βh, _, hβh⟩ := isVQuasiinvexAtWRT_iff.mp hh
  refine isGeoffrionProperlyEfficient_of_isMinOn_weightedObj (w := ![b 0 * lam₁, b 1 * lam₂]) hu
    (Fin.forall_fin_two.mpr ⟨mul_pos (hb_pos 0) hlam₁, mul_pos (hb_pos 1) hlam₂⟩) fun x hx ↦ ?_
  obtain ⟨_, hfeasu⟩ :=
    FuzzyOptProblem.isFeasible_iff.mp (FuzzyOptProblem.mem_feasibleSet_iff.mp hu)
  obtain ⟨hfeasx_in, hfeasx_eq⟩ :=
    FuzzyOptProblem.isFeasible_iff.mp (FuzzyOptProblem.mem_feasibleSet_iff.mp hx)
  have hg_inner : ∑ j ∈ P.activeFinset u, μ j * ⟪ς j, η x u⟫_ℝ ≤ 0 := by
    have hval_le : ∑ j : ↥(P.activeFinset u),
        βg x u j * (μ j.1 * P.ineqCon j.1 x - μ j.1 * P.ineqCon j.1 u) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ ↦ ?_
      have hj0 : P.ineqCon j.1 u = 0 := FuzzyOptProblem.mem_activeFinset_iff.mp j.2
      rw [hj0, mul_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hβg_pos x hx j).le
        (mul_nonpos_of_nonneg_of_nonpos (hμ j.1) (hfeasx_in j.1))
    have hq := hβg x hx (fun j ↦ μ j.1 • ς j.1)
      (fun j ↦ smul_mem_clarkeGradSubdiff_mul (μ j.1) (hg_lip j) (hς j.1 j.2)) hval_le
    have hsum_eq : (∑ j : ↥(P.activeFinset u), ⟪μ j.1 • ς j.1, η x u⟫_ℝ) =
        ∑ j ∈ P.activeFinset u, μ j * ⟪ς j, η x u⟫_ℝ := by
      simp only [real_inner_smul_left, Finset.univ_eq_attach]
      exact Finset.sum_attach (P.activeFinset u) fun j ↦ μ j * ⟪ς j, η x u⟫_ℝ
    rwa [← hsum_eq]
  have hh_inner : ∑ k : Fin r, ϑ k * ⟪ζ k, η x u⟫_ℝ ≤ 0 := by
    have hval_le : ∑ k : Fin r, βh x u k * (ϑ k * P.eqCon k x - ϑ k * P.eqCon k u) ≤ 0 := by
      simp [hfeasx_eq, hfeasu]
    have hq := hβh x hx (fun k ↦ ϑ k • ζ k)
      (fun k ↦ smul_mem_clarkeGradSubdiff_mul (ϑ k) (hh_lip k) (hζ k)) hval_le
    simpa only [real_inner_smul_left] using hq
  have hf_inner : 0 ≤ ∑ i : Fin 2, ⟪(![lam₁ • ξL, lam₂ • ξR] : Fin 2 → _) i, η x u⟫_ℝ := by
    have hkkt0 := inner_kkt_sum_eq_zero hsum (η x u)
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_smul_left]
    linarith
  have hf_sub : ∀ i : Fin 2, (![lam₁ • ξL, lam₂ • ξR] : Fin 2 → _) i ∈
      clarkeGradSubdiff (fun y ↦ (![lam₁ * fuzzyLeft P.obj y α, lam₂ * fuzzyRight P.obj y α] :
        Fin 2 → ℝ) i) u := by
    rw [Fin.forall_fin_two]
    exact ⟨smul_mem_clarkeGradSubdiff_mul lam₁ (hf_lip 0) hξL,
      smul_mem_clarkeGradSubdiff_mul lam₂ (hf_lip 1) hξR⟩
  have hf_ge := hbf x hx _ hf_sub hf_inner
  rw [Fin.sum_univ_two] at hf_ge
  change weightedObj ![b 0 * lam₁, b 1 * lam₂] (vmpAlphaObj P.obj α) u ≤
    weightedObj ![b 0 * lam₁, b 1 * lam₂] (vmpAlphaObj P.obj α) x
  simp only [weightedObj_fin_two, vmpAlphaObj_zero, vmpAlphaObj_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hf_ge ⊢
  linarith

/-! ### 4. KKT Conditions under Pseudoinvexity, `V`-Invexity, and Quasiinvexity -/

private lemma inner_obj_nonneg_of_kkt_quasiinvex {n m r : ℕ} {P : FuzzyOptProblem n m r}
    {u x : EuclideanSpace ℝ (Fin n)} {lam₁ lam₂ : ℝ} {μ : Fin m → ℝ} {ϑ : Fin r → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ξL ξR : EuclideanSpace ℝ (Fin n)} {ς : Fin m → EuclideanSpace ℝ (Fin n)}
    {ζ : Fin r → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet) (hx : x ∈ P.feasibleSet) (hμ : ∀ j : Fin m, 0 ≤ μ j)
    (hς : ∀ j ∈ P.activeFinset u, ς j ∈ clarkeGradSubdiff (P.ineqCon j) u)
    (hζ : ∀ k : Fin r, ζ k ∈ clarkeGradSubdiff (P.eqCon k) u)
    (hsum : lam₁ • ξL + lam₂ • ξR + (∑ j ∈ P.activeFinset u, μ j • ς j) +
      (∑ k : Fin r, ϑ k • ζ k) = 0)
    (hg : ∀ j ∈ P.activeSet u, IsQuasiinvexAtWRT P.feasibleSet (P.ineqCon j) u η)
    (hh : ∀ k : Fin r, IsQuasiinvexAtWRT P.feasibleSet (fun y ↦ ϑ k * P.eqCon k y) u η) :
    0 ≤ lam₁ * ⟪ξL, η x u⟫_ℝ + lam₂ * ⟪ξR, η x u⟫_ℝ := by
  obtain ⟨_, hfeasu⟩ :=
    FuzzyOptProblem.isFeasible_iff.mp (FuzzyOptProblem.mem_feasibleSet_iff.mp hu)
  obtain ⟨hfeasx_in, hfeasx_eq⟩ :=
    FuzzyOptProblem.isFeasible_iff.mp (FuzzyOptProblem.mem_feasibleSet_iff.mp hx)
  have hg_le : ∑ j ∈ P.activeFinset u, μ j * ⟪ς j, η x u⟫_ℝ ≤ 0 := by
    refine Finset.sum_nonpos fun j hj ↦ ?_
    have hj0 : P.ineqCon j u = 0 := FuzzyOptProblem.mem_activeFinset_iff.mp hj
    have hj_act : j ∈ P.activeSet u := FuzzyOptProblem.mem_activeSet_iff.mpr hj0
    have hq := (isQuasiinvexAtWRT_iff.mp (hg j hj_act)).2 x hx (ς j) (hς j hj)
      (hj0 ▸ hfeasx_in j)
    exact mul_nonpos_of_nonneg_of_nonpos (hμ j) hq
  have hh_le : ∑ k : Fin r, ϑ k * ⟪ζ k, η x u⟫_ℝ ≤ 0 := by
    refine Finset.sum_nonpos fun k _ ↦ ?_
    have hk := isQuasiinvexAtWRT_iff.mp (hh k)
    have hq := hk.2 x hx (ϑ k • ζ k) (smul_mem_clarkeGradSubdiff_mul (ϑ k) hk.1 (hζ k))
      (by simp [hfeasx_eq k, hfeasu k])
    simpa only [real_inner_smul_left] using hq
  have hkkt0 := inner_kkt_sum_eq_zero hsum (η x u)
  linarith

/-- Under Clarke KKT at `(u, α)`, componentwise pseudoinvexity of `(f^L(·, α), f^R(·, α))`, and
quasiinvexity of active `g_j` and weighted equalities `ϑ_k h_k` w.r.t. `η`, `u` is weakly Pareto
efficient for `VMP_α`. -/
theorem kkt_pseudoinvex_quasiinvex_isWeaklyEfficient {n m r : ℕ} {P : FuzzyOptProblem n m r}
    {u : EuclideanSpace ℝ (Fin n)} {α lam₁ lam₂ : ℝ} {μ : Fin m → ℝ} {ϑ : Fin r → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet) (hkkt : P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ)
    (hf : IsVectorPseudoinvexAtWRT P.feasibleSet (vmpAlphaObj P.obj α) u η)
    (hg : ∀ j ∈ P.activeSet u, IsQuasiinvexAtWRT P.feasibleSet (P.ineqCon j) u η)
    (hh : ∀ k : Fin r, IsQuasiinvexAtWRT P.feasibleSet (fun x ↦ ϑ k * P.eqCon k x) u η) :
    IsWeaklyEfficient P.feasibleSet (vmpAlphaObj P.obj α) u := by
  obtain ⟨hlam₁, hlam₂, hμ, _, ξL, hξL, ξR, hξR, ς, hς, ζ, hζ, hsum⟩ :=
    FuzzyOptProblem.satisfiesKKTAt_iff_exists_subgradients.mp hkkt
  rw [isVectorPseudoinvexAtWRT_iff, Fin.forall_fin_two] at hf
  obtain ⟨hfL, hfR⟩ := hf
  rw [isPseudoinvexAtWRT_iff] at hfL hfR
  simp only [vmpAlphaObj_zero, vmpAlphaObj_one] at hfL hfR
  refine ⟨hu, fun x hx hdom ↦ ?_⟩
  rw [stronglyDominates_vmpAlphaObj_iff] at hdom
  have hobj := inner_obj_nonneg_of_kkt_quasiinvex hu hx hμ hς hζ hsum hg hh
  by_cases hL0 : 0 ≤ ⟪ξL, η x u⟫_ℝ
  · exact not_lt_of_ge (hfL.2 x hx ξL hξL hL0) hdom.1
  · have hR0 : 0 ≤ ⟪ξR, η x u⟫_ℝ := by nlinarith
    exact not_lt_of_ge (hfR.2 x hx ξR hξR hR0) hdom.2

/-- Under Clarke KKT at `(u, α)`, `V`-invexity of `(f^L(·, α), f^R(·, α))`, and quasiinvexity of
active `g_j` and weighted equalities `ϑ_k h_k` w.r.t. `η`, `u` is Pareto efficient for `VMP_α`. -/
theorem kkt_vinvex_quasiinvex_isEfficient {n m r : ℕ} {P : FuzzyOptProblem n m r}
    {u : EuclideanSpace ℝ (Fin n)} {α lam₁ lam₂ : ℝ} {μ : Fin m → ℝ} {ϑ : Fin r → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet) (hkkt : P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ)
    (hf : IsVInvexAtWRT P.feasibleSet (vmpAlphaObj P.obj α) u η)
    (hg : ∀ j ∈ P.activeSet u, IsQuasiinvexAtWRT P.feasibleSet (P.ineqCon j) u η)
    (hh : ∀ k : Fin r, IsQuasiinvexAtWRT P.feasibleSet (fun x ↦ ϑ k * P.eqCon k x) u η) :
    IsEfficient P.feasibleSet (vmpAlphaObj P.obj α) u := by
  obtain ⟨hlam₁, hlam₂, hμ, _, ξL, hξL, ξR, hξR, ς, hς, ζ, hζ, hsum⟩ :=
    FuzzyOptProblem.satisfiesKKTAt_iff_exists_subgradients.mp hkkt
  obtain ⟨_, β, hβ_pos, hβ⟩ := isVInvexAtWRT_iff.mp hf
  refine ⟨hu, fun x hx hlt ↦ ?_⟩
  have hobj := inner_obj_nonneg_of_kkt_quasiinvex hu hx hμ hς hζ hsum hg hh
  have hβ0_pos : 0 < β x u 0 := hβ_pos x hx 0
  have hβ1_pos : 0 < β x u 1 := hβ_pos x hx 1
  have hvL : β x u 0 * ⟪ξL, η x u⟫_ℝ ≤ fuzzyLeft P.obj x α - fuzzyLeft P.obj u α := by
    have h := hβ x hx 0 ξL (by simpa only [vmpAlphaObj_zero] using hξL)
    simpa only [vmpAlphaObj_zero] using h
  have hvR : β x u 1 * ⟪ξR, η x u⟫_ℝ ≤ fuzzyRight P.obj x α - fuzzyRight P.obj u α := by
    have h := hβ x hx 1 ξR (by simpa only [vmpAlphaObj_one] using hξR)
    simpa only [vmpAlphaObj_one] using h
  have hwL := mul_le_mul_of_nonneg_left hvL (mul_pos hlam₁ hβ1_pos).le
  have hwR := mul_le_mul_of_nonneg_left hvR (mul_pos hlam₂ hβ0_pos).le
  have hprod_pos : 0 < β x u 0 * β x u 1 := mul_pos hβ0_pos hβ1_pos
  have hcomb : 0 ≤ (lam₁ * β x u 1) * (fuzzyLeft P.obj x α - fuzzyLeft P.obj u α) +
      (lam₂ * β x u 0) * (fuzzyRight P.obj x α - fuzzyRight P.obj u α) := by
    nlinarith
  have hc0 : 0 < lam₁ * β x u 1 := mul_pos hlam₁ hβ1_pos
  have hc1 : 0 < lam₂ * β x u 0 := mul_pos hlam₂ hβ0_pos
  rcases vmpAlphaObj_lt_iff.mp hlt with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> nlinarith

/-- Weak Pareto efficiency consequence of `kkt_vinvex_quasiinvex_isEfficient` for `VMP_α`. -/
theorem kkt_vinvex_quasiinvex_isWeaklyEfficient {n m r : ℕ} {P : FuzzyOptProblem n m r}
    {u : EuclideanSpace ℝ (Fin n)} {α lam₁ lam₂ : ℝ} {μ : Fin m → ℝ} {ϑ : Fin r → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet) (hkkt : P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ)
    (hf : IsVInvexAtWRT P.feasibleSet (vmpAlphaObj P.obj α) u η)
    (hg : ∀ j ∈ P.activeSet u, IsQuasiinvexAtWRT P.feasibleSet (P.ineqCon j) u η)
    (hh : ∀ k : Fin r, IsQuasiinvexAtWRT P.feasibleSet (fun x ↦ ϑ k * P.eqCon k x) u η) :
    IsWeaklyEfficient P.feasibleSet (vmpAlphaObj P.obj α) u :=
  (kkt_vinvex_quasiinvex_isEfficient hu hkkt hf hg hh).isWeaklyEfficient

/-- Weak `f̃`-nondominance consequence of `kkt_vinvex_quasiinvex_isEfficient` at `α ∈ [0, 1]`. -/
theorem kkt_vinvex_quasiinvex_weaklyFNondominated {n m r : ℕ} {P : FuzzyOptProblem n m r}
    {u : EuclideanSpace ℝ (Fin n)} {α lam₁ lam₂ : ℝ} {μ : Fin m → ℝ} {ϑ : Fin r → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hkkt : P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ)
    (hf : IsVInvexAtWRT P.feasibleSet (vmpAlphaObj P.obj α) u η)
    (hg : ∀ j ∈ P.activeSet u, IsQuasiinvexAtWRT P.feasibleSet (P.ineqCon j) u η)
    (hh : ∀ k : Fin r, IsQuasiinvexAtWRT P.feasibleSet (fun x ↦ ϑ k * P.eqCon k x) u η) :
    P.IsWeaklyFNondominated u :=
  isWeaklyFNondominated_of_exists_isEfficient_vmpAlpha
    ⟨α, hα, kkt_vinvex_quasiinvex_isEfficient hu hkkt hf hg hh⟩

/-- `f̃`-nondominance consequence when the `V`-invex / quasiinvex KKT hypotheses hold across all
levels `α ∈ [0, 1]`. -/
theorem kkt_vinvex_quasiinvex_fNondominated {n m r : ℕ} {P : FuzzyOptProblem n m r}
    {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ P.feasibleSet)
    (hf : ∀ α ∈ Set.Icc (0 : ℝ) 1, IsVInvexAtWRT P.feasibleSet (vmpAlphaObj P.obj α) u η)
    (hg : ∀ j ∈ P.activeSet u, IsQuasiinvexAtWRT P.feasibleSet (P.ineqCon j) u η)
    (hkkt : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ∃ (lam₁ lam₂ : ℝ) (μ : Fin m → ℝ) (ϑ : Fin r → ℝ),
        P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ ∧
          ∀ k : Fin r, IsQuasiinvexAtWRT P.feasibleSet (fun x ↦ ϑ k * P.eqCon k x) u η) :
    P.IsFNondominated u := by
  refine isFNondominated_of_forall_isEfficient_vmpAlpha fun α hα ↦ ?_
  obtain ⟨lam₁, lam₂, μ, ϑ, hK, hh⟩ := hkkt α hα
  exact kkt_vinvex_quasiinvex_isEfficient hu hK (hf α hα) hg hh

end Papers.arxiv_2603_00125
