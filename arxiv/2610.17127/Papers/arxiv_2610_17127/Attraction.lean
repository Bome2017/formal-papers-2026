module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "Last-Iterate Convergence of
   Frank--Wolfe for Nonlinear Variational Inequalities on Polytopes", arXiv:2610.17127,
   https://arxiv.org/abs/2610.17127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2610_17127.DiffInclusion
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Uniform Attraction and Exposed-Face Vertex Identification

This module formalizes uniform trajectory attraction to the variational inequality solution set and
uniform exposed-face vertex identification for exact and vanishing-tolerance approximate
Frank--Wolfe iterations (`arXiv:2610.17127`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_17127.IsGeneralApproxFWTrajectory`: general approximate-oracle Frank--Wolfe
  trajectories $\mathfrak{X}_e$ with $s_k \in \mathcal{B}_{e_k}(\Phi(x_k))$.
- `Papers.arxiv_2610_17127.exists_common_index_infDist_lt_approxFWTrajectory`,
  `Papers.arxiv_2610_17127.tendsto_sup_infDist_approxFWTrajectory`: uniform attraction of
  $\mathfrak{X}_e$ to $\mathcal{S}$ when $e_k \to 0$.
- `Papers.arxiv_2610_17127.exists_common_index_norm_sub_lt_approxFWTrajectory_of_unique`,
  `Papers.arxiv_2610_17127.tendsto_sup_norm_sub_approxFWTrajectory_of_unique`: uniform iterate
  convergence to $x^*$ when $\mathcal{S} = \{x^*\}$.
- `Papers.arxiv_2610_17127.exists_common_index_inexact_vertex_face_identification`: common finite
  horizon index $k_0$ after which inexact vertex selections lie in $\mathrm{vert}(F_*)$.
- `Papers.arxiv_2610_17127.tendsto_sup_infDist_generalFWTrajectory`,
  `Papers.arxiv_2610_17127.tendsto_sup_norm_sub_generalFWTrajectory_of_unique`,
  `Papers.arxiv_2610_17127.exists_common_index_vertex_face_identification`: exact-oracle uniform
  attraction and exposed-face vertex identification.

## Source correspondence

- `fw_nonlinear_polytopes.tex`, `sec:attraction` (`lem:uniform-fw`, L564–714) and
  `app:inexact-proof` (L1758–1799).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_17127

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal Pointwise

/-! ### General Approximate-Oracle Frank--Wolfe Trajectories -/

section ApproxTrajectories

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- General approximate-oracle Frank--Wolfe trajectory ($\mathfrak{X}_e$), allowing arbitrary
approximate minimizers $s_k \in \mathcal{B}_{e_k}(\Phi(x_k))$ at step $k$. -/
def IsGeneralApproxFWTrajectory (K : Set E) (Φ : E → E) (γ e : ℕ → ℝ) (x s : ℕ → E) : Prop :=
  x 0 ∈ K ∧ (∀ k, s k ∈ approxLmoSet K (e k) (Φ (x k))) ∧
    ∀ k, x (k + 1) = x k + γ k • (s k - x k)

/-- Definitional equality for `IsGeneralApproxFWTrajectory`. -/
theorem isGeneralApproxFWTrajectory_def (K : Set E) (Φ : E → E) (γ e : ℕ → ℝ) (x s : ℕ → E) :
    IsGeneralApproxFWTrajectory K Φ γ e x s =
      (x 0 ∈ K ∧ (∀ k, s k ∈ approxLmoSet K (e k) (Φ (x k))) ∧
        ∀ k, x (k + 1) = x k + γ k • (s k - x k)) := by rfl

/-- Unfolding characterization of `IsGeneralApproxFWTrajectory`. -/
@[simp, grind =]
theorem isGeneralApproxFWTrajectory_iff {K : Set E} {Φ : E → E} {γ e : ℕ → ℝ} {x s : ℕ → E} :
    IsGeneralApproxFWTrajectory K Φ γ e x s ↔
      x 0 ∈ K ∧ (∀ k, s k ∈ approxLmoSet K (e k) (Φ (x k))) ∧
        ∀ k, x (k + 1) = x k + γ k • (s k - x k) := by rfl

/-- Monotonicity of `IsGeneralApproxFWTrajectory` in the oracle error envelope. -/
theorem IsGeneralApproxFWTrajectory.mono_err {K : Set E} {Φ : E → E} {γ e₁ e₂ : ℕ → ℝ}
    {x s : ℕ → E} (h : IsGeneralApproxFWTrajectory K Φ γ e₁ x s) (hle : ∀ k, e₁ k ≤ e₂ k) :
    IsGeneralApproxFWTrajectory K Φ γ e₂ x s :=
  ⟨h.1, fun k ↦ approxLmoSet_mono (hle k) (Φ (x k)) (h.2.1 k), h.2.2⟩

/-- Every exact-oracle Frank--Wolfe trajectory is an approximate-oracle trajectory with zero error
envelope. -/
theorem IsGeneralFWTrajectory.isGeneralApproxFWTrajectory_zero {K : Set E} {Φ : E → E}
    {γ : ℕ → ℝ} {x s : ℕ → E} (h : IsGeneralFWTrajectory K Φ γ x s) :
    IsGeneralApproxFWTrajectory K Φ γ (fun _ ↦ 0) x s := by
  rw [isGeneralFWTrajectory_iff] at h
  refine ⟨h.1, fun k ↦ ?_, h.2.2⟩
  simpa using h.2.1 k

/-- Every inexact vertex-returning Frank--Wolfe trajectory with tolerance `e` belongs to
`IsGeneralApproxFWTrajectory K Φ γ e`. -/
theorem IsInexactVertexFWTrajectory.isGeneralApproxFWTrajectory {K : Set E} {Φ : E → E}
    {γ e : ℕ → ℝ} {x s : ℕ → E} (h : IsInexactVertexFWTrajectory K Φ γ e x s) :
    IsGeneralApproxFWTrajectory K Φ γ e x s := by
  rw [isInexactVertexFWTrajectory_iff] at h
  exact ⟨h.1, fun k ↦ (h.2.1 k).2, h.2.2⟩

/-- Every inexact vertex-returning Frank--Wolfe trajectory whose tolerances `δ k` are majorized by
`e k` belongs to `IsGeneralApproxFWTrajectory K Φ γ e`. -/
theorem IsInexactVertexFWTrajectory.isGeneralApproxFWTrajectory_of_le {K : Set E} {Φ : E → E}
    {γ δ e : ℕ → ℝ} {x s : ℕ → E} (h : IsInexactVertexFWTrajectory K Φ γ δ x s)
    (hle : ∀ k, δ k ≤ e k) : IsGeneralApproxFWTrajectory K Φ γ e x s :=
  h.isGeneralApproxFWTrajectory.mono_err hle

/-- Every iterate of a general approximate-oracle Frank--Wolfe trajectory on a convex set `K` with
step sizes in `[0, 1]` remains in `K`. -/
theorem IsGeneralApproxFWTrajectory.mem {K : Set E} (hconv : Convex ℝ K) {Φ : E → E}
    {γ e : ℕ → ℝ} (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1) {x s : ℕ → E}
    (h : IsGeneralApproxFWTrajectory K Φ γ e x s) : ∀ k, x k ∈ K :=
  mem_of_convex_step hconv hγ h.1 (fun k ↦ approxLmoSet_subset K (e k) (Φ (x k)) (h.2.1 k)) h.2.2

/-- Existence of a general approximate-oracle Frank--Wolfe trajectory starting at any `x₀ ∈ K` when
`K` is compact and `e k ≥ 0` for all `k`. -/
theorem exists_isGeneralApproxFWTrajectory {K : Set E} (hK : IsCompact K) (Φ : E → E)
    (γ : ℕ → ℝ) {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k) {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ x s : ℕ → E, x 0 = x₀ ∧ IsGeneralApproxFWTrajectory K Φ γ e x s := by
  classical
  have hne : K.Nonempty := ⟨x₀, hx₀⟩
  choose v hv using fun (k : ℕ) (p : E) ↦ approxLmoSet_nonempty hK hne (he k) p
  let x : ℕ → E := Nat.rec x₀ fun k xk ↦ xk + γ k • (v k (Φ xk) - xk)
  let s : ℕ → E := fun k ↦ v k (Φ (x k))
  exact ⟨x, s, rfl, hx₀, fun k ↦ hv k (Φ (x k)), fun _ ↦ rfl⟩

end ApproxTrajectories

/-! ### Piecewise-Affine Trajectory Interpolation and Augmented Inclusion -/

section UniformAttraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def stepTime (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, γ i

private lemma stepTime_zero (γ : ℕ → ℝ) : stepTime γ 0 = 0 := by
  simp [stepTime]

private lemma stepTime_succ (γ : ℕ → ℝ) (k : ℕ) :
    stepTime γ (k + 1) = stepTime γ k + γ k :=
  Finset.sum_range_succ γ k

private lemma strictMono_stepTime {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) :
    StrictMono (stepTime γ) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [stepTime_succ]
    linarith [hγ.pos k]

private noncomputable def stepIdx (γ : ℕ → ℝ) (t : ℝ) : ℕ :=
  sInf {k : ℕ | t < stepTime γ (k + 1)}

private lemma stepIdx_set_nonempty {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) (t : ℝ) :
    {k : ℕ | t < stepTime γ (k + 1)}.Nonempty := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hγ.tendsto_sum_atTop (t + 1)).exists
  refine ⟨N, ?_⟩
  have hle : stepTime γ N ≤ stepTime γ (N + 1) := by
    rw [stepTime_succ]
    linarith [hγ.pos N]
  change t < stepTime γ (N + 1)
  have hN' : t + 1 ≤ stepTime γ N := hN
  linarith

private lemma lt_stepTime_stepIdx_succ {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) (t : ℝ) :
    t < stepTime γ (stepIdx γ t + 1) :=
  Nat.sInf_mem (stepIdx_set_nonempty hγ t)

private lemma stepTime_stepIdx_le {γ : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    stepTime γ (stepIdx γ t) ≤ t := by
  cases h : stepIdx γ t with
  | zero => simp [stepTime_zero, ht]
  | succ m =>
    have hm_lt : m < stepIdx γ t := by omega
    have hnot : ¬ t < stepTime γ (m + 1) := fun hmem ↦ hm_lt.not_ge (Nat.sInf_le hmem)
    exact not_lt.mp hnot

private lemma stepIdx_eq_of_mem_Ico {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) {m : ℕ} {t : ℝ}
    (ht : stepTime γ m ≤ t ∧ t < stepTime γ (m + 1)) : stepIdx γ t = m := by
  refine le_antisymm (Nat.sInf_le ht.2) (le_csInf (stepIdx_set_nonempty hγ t) fun n hn ↦ ?_)
  by_contra hlt; push Not at hlt
  linarith [(strictMono_stepTime hγ).monotone (Nat.succ_le_of_lt hlt),
    show t < stepTime γ (n + 1) from hn]

private lemma stepIdx_stepTime {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) (m : ℕ) :
    stepIdx γ (stepTime γ m) = m :=
  stepIdx_eq_of_mem_Ico hγ ⟨le_rfl, by rw [stepTime_succ]; linarith [hγ.pos m]⟩

private noncomputable def interpRaw (γ : ℕ → ℝ) (x s : ℕ → E) (τ : ℝ) : E :=
  let k := stepIdx γ τ
  x k + (τ - stepTime γ k) • (s k - x k)

private noncomputable def interpPath (γ : ℕ → ℝ) (x s : ℕ → E) (t : ℝ) : E :=
  interpRaw γ x s (max t 0)

private lemma interpRaw_eq_on_Icc {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) {x s : ℕ → E}
    (hstep : ∀ k, x (k + 1) = x k + γ k • (s k - x k)) (k : ℕ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (stepTime γ k) (stepTime γ (k + 1))) :
    interpRaw γ x s τ = x k + (τ - stepTime γ k) • (s k - x k) := by
  rcases hτ.2.eq_or_lt with rfl | hlt
  · dsimp [interpRaw]
    rw [stepIdx_stepTime hγ (k + 1), sub_self, zero_smul, add_zero, stepTime_succ,
      add_sub_cancel_left, hstep k]
  · dsimp [interpRaw]; rw [stepIdx_eq_of_mem_Ico hγ ⟨hτ.1, hlt⟩]

private lemma interpRaw_mem {K : Set E} (hconv : Convex ℝ K) {γ : ℕ → ℝ}
    (hγ : IsAdmissibleSchedule γ) {x s : ℕ → E} (hx : ∀ k, x k ∈ K) (hs : ∀ k, s k ∈ K)
    {τ : ℝ} (hτ : 0 ≤ τ) : interpRaw γ x s τ ∈ K := by
  let k := stepIdx γ τ
  have hk_lo : stepTime γ k ≤ τ := stepTime_stepIdx_le hτ
  have hk_hi : τ < stepTime γ (k + 1) := lt_stepTime_stepIdx_succ hγ τ
  have hdt_nn : 0 ≤ τ - stepTime γ k := sub_nonneg.mpr hk_lo
  have hdt_le : τ - stepTime γ k ≤ 1 := by
    have h1 : τ - stepTime γ k ≤ γ k := by rw [stepTime_succ] at hk_hi; linarith
    exact h1.trans (hγ.le_one k)
  change x k + (τ - stepTime γ k) • (s k - x k) ∈ K
  have hcomb : ∀ a : ℝ, x k + a • (s k - x k) = (1 - a) • x k + a • s k := fun a ↦ by
    rw [sub_smul, smul_sub, one_smul]; abel
  rw [hcomb (τ - stepTime γ k)]
  exact hconv (hx k) (hs k) (sub_nonneg.mpr hdt_le) hdt_nn (sub_add_cancel 1 _)

private lemma interpPath_mem {K : Set E} (hconv : Convex ℝ K) {γ : ℕ → ℝ}
    (hγ : IsAdmissibleSchedule γ) {x s : ℕ → E} (hx : ∀ k, x k ∈ K) (hs : ∀ k, s k ∈ K)
    (t : ℝ) : interpPath γ x s t ∈ K :=
  interpRaw_mem hconv hγ hx hs (le_max_right t 0)

private lemma norm_interpRaw_sub_le_of_le {K : Set E} (hK : IsCompact K) {γ : ℕ → ℝ}
    (hγ : IsAdmissibleSchedule γ) {x s : ℕ → E} (hx : ∀ k, x k ∈ K) (hs : ∀ k, s k ∈ K)
    (hstep : ∀ k, x (k + 1) = x k + γ k • (s k - x k)) :
    ∀ (d k₁ : ℕ) {τ₁ τ₂ : ℝ},
      τ₁ ∈ Set.Icc (stepTime γ k₁) (stepTime γ (k₁ + 1)) →
      τ₂ ∈ Set.Icc (stepTime γ (k₁ + d)) (stepTime γ (k₁ + d + 1)) →
      τ₁ ≤ τ₂ →
      ‖interpRaw γ x s τ₂ - interpRaw γ x s τ₁‖ ≤ Metric.diam K * (τ₂ - τ₁) := by
  intro d; induction d with
  | zero =>
    intro k₁ τ₁ τ₂ hτ₁ hτ₂ h12
    simp only [Nat.add_zero] at hτ₂
    rw [interpRaw_eq_on_Icc hγ hstep k₁ hτ₁, interpRaw_eq_on_Icc hγ hstep k₁ hτ₂]
    have hdiff : (x k₁ + (τ₂ - stepTime γ k₁) • (s k₁ - x k₁)) -
        (x k₁ + (τ₁ - stepTime γ k₁) • (s k₁ - x k₁)) = (τ₂ - τ₁) • (s k₁ - x k₁) := by
      rw [sub_smul, sub_smul, sub_smul]; abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h12), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr h12)
    simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hK.isBounded (hs k₁) (hx k₁)
  | succ d ih =>
    intro k₁ τ₁ τ₂ hτ₁ hτ₂ h12
    let μ : ℝ := stepTime γ (k₁ + d + 1)
    have hμ_left : μ ∈ Set.Icc (stepTime γ (k₁ + d)) (stepTime γ (k₁ + d + 1)) :=
      ⟨(strictMono_stepTime hγ).monotone (Nat.le_succ _), le_rfl⟩
    have hμ_right : μ ∈ Set.Icc (stepTime γ (k₁ + d + 1)) (stepTime γ (k₁ + d + 1 + 1)) :=
      ⟨le_rfl, (strictMono_stepTime hγ).monotone (Nat.le_succ _)⟩
    have hτ₁_μ : τ₁ ≤ μ := hτ₁.2.trans ((strictMono_stepTime hγ).monotone (by omega))
    have hb1 := ih k₁ hτ₁ hμ_left hτ₁_μ
    have hseg2 : ‖interpRaw γ x s τ₂ - interpRaw γ x s μ‖ ≤ Metric.diam K * (τ₂ - μ) := by
      have hμ_le : μ ≤ τ₂ := hτ₂.1
      rw [interpRaw_eq_on_Icc hγ hstep (k₁ + d + 1) hτ₂,
        interpRaw_eq_on_Icc hγ hstep (k₁ + d + 1) hμ_right]
      change ‖(x (k₁ + d + 1) + (τ₂ - μ) • (s (k₁ + d + 1) - x (k₁ + d + 1))) -
        (x (k₁ + d + 1) + (μ - μ) • (s (k₁ + d + 1) - x (k₁ + d + 1)))‖ ≤ _
      rw [sub_self, zero_smul, add_zero, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hμ_le), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hμ_le)
      simpa [dist_eq_norm] using
        Metric.dist_le_diam_of_mem hK.isBounded (hs (k₁ + d + 1)) (hx (k₁ + d + 1))
    calc ‖interpRaw γ x s τ₂ - interpRaw γ x s τ₁‖
        ≤ ‖interpRaw γ x s τ₂ - interpRaw γ x s μ‖ + ‖interpRaw γ x s μ - interpRaw γ x s τ₁‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Metric.diam K * (τ₂ - μ) + Metric.diam K * (μ - τ₁) := add_le_add hseg2 hb1
      _ = Metric.diam K * (τ₂ - τ₁) := by ring

private lemma lipschitzWith_interpPath {K : Set E} (hK : IsCompact K) {γ : ℕ → ℝ}
    (hγ : IsAdmissibleSchedule γ) {x s : ℕ → E} (hx : ∀ k, x k ∈ K) (hs : ∀ k, s k ∈ K)
    (hstep : ∀ k, x (k + 1) = x k + γ k • (s k - x k)) :
    LipschitzWith (Real.toNNReal (Metric.diam K)) (interpPath γ x s) := by
  have hraw : ∀ {τ₁ τ₂ : ℝ}, 0 ≤ τ₁ → τ₁ ≤ τ₂ →
      dist (interpRaw γ x s τ₁) (interpRaw γ x s τ₂) ≤ Metric.diam K * (τ₂ - τ₁) := by
    intro τ₁ τ₂ h0 h12
    let k₁ := stepIdx γ τ₁; let k₂ := stepIdx γ τ₂
    have hk₁ : τ₁ ∈ Set.Icc (stepTime γ k₁) (stepTime γ (k₁ + 1)) :=
      ⟨stepTime_stepIdx_le h0, (lt_stepTime_stepIdx_succ hγ τ₁).le⟩
    have hk₂ : τ₂ ∈ Set.Icc (stepTime γ k₂) (stepTime γ (k₂ + 1)) :=
      ⟨stepTime_stepIdx_le (h0.trans h12), (lt_stepTime_stepIdx_succ hγ τ₂).le⟩
    have hk12 : k₁ ≤ k₂ := by
      by_contra hgt; push Not at hgt
      linarith [(strictMono_stepTime hγ).monotone (Nat.succ_le_of_lt hgt),
        lt_stepTime_stepIdx_succ hγ τ₂, hk₁.1]
    rw [show k₂ = k₁ + (k₂ - k₁) from (Nat.add_sub_of_le hk12).symm] at hk₂
    rw [dist_comm, dist_eq_norm]
    exact norm_interpRaw_sub_le_of_le hK hγ hx hs hstep (k₂ - k₁) k₁ hk₁ hk₂ h12
  refine lipschitzWith_iff_dist_le_mul.mpr fun t₁ t₂ ↦ ?_
  rw [Real.coe_toNNReal _ Metric.diam_nonneg]
  let u₁ := max t₁ 0; let u₂ := max t₂ 0
  have hmax_le : ∀ a b : ℝ, max a 0 - max b 0 ≤ |a - b| := fun a b ↦ by
    have h1 : max a 0 ≤ max b 0 + |a - b| :=
      max_le (by linarith [le_abs_self (a - b), le_max_left b 0])
        (by linarith [abs_nonneg (a - b), le_max_right b 0])
    linarith
  have hu_dist : |u₁ - u₂| ≤ dist t₁ t₂ := by
    rw [Real.dist_eq, abs_le]
    have h21 := hmax_le t₂ t₁; rw [abs_sub_comm] at h21
    exact ⟨by dsimp [u₁, u₂]; linarith, hmax_le t₁ t₂⟩
  rcases le_total u₁ u₂ with hle | hle
  · calc dist (interpPath γ x s t₁) (interpPath γ x s t₂)
        ≤ Metric.diam K * (u₂ - u₁) := hraw (le_max_right t₁ 0) hle
      _ = Metric.diam K * |u₁ - u₂| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      _ ≤ Metric.diam K * dist t₁ t₂ := mul_le_mul_of_nonneg_left hu_dist Metric.diam_nonneg
  · calc dist (interpPath γ x s t₁) (interpPath γ x s t₂)
        = dist (interpPath γ x s t₂) (interpPath γ x s t₁) := dist_comm _ _
      _ ≤ Metric.diam K * (u₁ - u₂) := hraw (le_max_right t₂ 0) hle
      _ = Metric.diam K * |u₁ - u₂| := by rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      _ ≤ Metric.diam K * dist t₁ t₂ := mul_le_mul_of_nonneg_left hu_dist Metric.diam_nonneg

private lemma hasDerivAt_shifted_interpPath {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    (x s : ℕ → E) {σ₀ t : ℝ} (hpos : 0 < t + σ₀) (hnot : ∀ m : ℕ, t + σ₀ ≠ stepTime γ m) :
    HasDerivAt (fun u ↦ interpPath γ x s (u + σ₀))
      (s (stepIdx γ (t + σ₀)) - x (stepIdx γ (t + σ₀))) t := by
  let k := stepIdx γ (t + σ₀)
  have hk_lo : stepTime γ k < t + σ₀ :=
    (stepTime_stepIdx_le hpos.le).lt_of_ne (hnot k).symm
  have hk_hi : t + σ₀ < stepTime γ (k + 1) := lt_stepTime_stepIdx_succ hγ (t + σ₀)
  let U : Set ℝ := {u : ℝ | 0 < u + σ₀ ∧ stepTime γ k < u + σ₀ ∧ u + σ₀ < stepTime γ (k + 1)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_id.add continuous_const)).inter <|
      (isOpen_lt continuous_const (continuous_id.add continuous_const)).inter
        (isOpen_lt (continuous_id.add continuous_const) continuous_const)
  have htU : t ∈ U := ⟨hpos, hk_lo, hk_hi⟩
  have heq : (fun u ↦ interpPath γ x s (u + σ₀)) =ᶠ[𝓝 t]
      fun u ↦ x k + ((u + σ₀) - stepTime γ k) • (s k - x k) := by
    filter_upwards [hU_open.mem_nhds htU] with u ⟨hu0, hulo, huhi⟩
    dsimp [interpPath, interpRaw]
    rw [max_eq_left hu0.le, stepIdx_eq_of_mem_Ico hγ ⟨hulo.le, huhi⟩]
  have hlin : HasDerivAt (fun u ↦ x k + ((u + σ₀) - stepTime γ k) • (s k - x k))
      (s k - x k) t := by
    have hd1 : HasDerivAt (fun u : ℝ ↦ (u + σ₀) - stepTime γ k) 1 t :=
      ((hasDerivAt_id t).add_const σ₀).sub_const (stepTime γ k)
    simpa [one_smul, zero_add] using (hd1.smul_const (s k - x k)).const_add (x k)
  exact hlin.congr_of_eventuallyEq heq

private lemma norm_withLp_prod_sq (p : WithLp 2 (E × ℝ)) :
    ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := by
  have h1 := @real_inner_self_eq_norm_sq (WithLp 2 (E × ℝ)) _ _ p
  have h2 := @real_inner_self_eq_norm_sq E _ _ p.fst
  have h3 := @real_inner_self_eq_norm_sq ℝ _ _ p.snd
  have hp := WithLp.prod_inner_apply (𝕜 := ℝ) p p
  rw [WithLp.ofLp_fst, WithLp.ofLp_snd] at hp
  linarith

private lemma norm_toLp_zero_snd (u : E) :
    ‖(WithLp.toLp 2 (u, (0 : ℝ)) : WithLp 2 (E × ℝ))‖ = ‖u‖ := by
  let p : WithLp 2 (E × ℝ) := WithLp.toLp 2 (u, (0 : ℝ))
  have hsq : ‖p‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_withLp_prod_sq, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero]; ring
  nlinarith [norm_nonneg p, norm_nonneg u]

private lemma norm_toLp_le_add (u : E) (r : ℝ) :
    ‖(WithLp.toLp 2 (u, r) : WithLp 2 (E × ℝ))‖ ≤ ‖u‖ + ‖r‖ := by
  let p : WithLp 2 (E × ℝ) := WithLp.toLp 2 (u, r)
  have hsq : ‖p‖ ^ 2 ≤ (‖u‖ + ‖r‖) ^ 2 := by
    rw [norm_withLp_prod_sq, WithLp.toLp_fst, WithLp.toLp_snd]
    nlinarith [norm_nonneg u, norm_nonneg r]
  nlinarith [norm_nonneg p, norm_nonneg u, norm_nonneg r]

private noncomputable def augInclusionMap (K : Set E) (Φ : E → E)
    (p : WithLp 2 (E × ℝ)) : Set (WithLp 2 (E × ℝ)) :=
  (fun s : E ↦ WithLp.toLp 2 (s - p.fst, (0 : ℝ))) '' approxLmoSet K p.snd (Φ p.fst)

private lemma augInclusionMap_values {K : Set E} (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : Convex ℝ K) (Φ : E → E) {eBar : ℝ} {p : WithLp 2 (E × ℝ)}
    (hp : p ∈ (WithLp.toLp 2 '' (K ×ˢ Set.Icc (0 : ℝ) eBar) : Set (WithLp 2 (E × ℝ)))) :
    (augInclusionMap K Φ p).Nonempty ∧ IsCompact (augInclusionMap K Φ p) ∧
      Convex ℝ (augInclusionMap K Φ p) := by
  rcases hp with ⟨⟨x, r⟩, ⟨hxK, hr0, _⟩, rfl⟩
  let p₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x, r)
  have hp2 : 0 ≤ p₀.snd := by simpa [p₀, WithLp.toLp_snd] using hr0
  have hcont : Continuous (fun s : E ↦ (WithLp.toLp 2 (s - p₀.fst, (0 : ℝ)) : WithLp 2 (E × ℝ))) :=
    (WithLp.prod_continuous_toLp 2 E ℝ).comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)
  refine ⟨(approxLmoSet_nonempty hK hne hp2 (Φ p₀.fst)).image _,
    (isCompact_approxLmoSet hK p₀.snd (Φ p₀.fst)).image hcont, ?_⟩
  rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ a b ha hb hab
  refine ⟨a • s₁ + b • s₂, convex_approxLmoSet hconv p₀.snd (Φ p₀.fst) hs₁ hs₂ ha hb hab, ?_⟩
  apply WithLp.equiv 2 (E × ℝ) |>.injective
  ext
  · change (a • s₁ + b • s₂) - p₀.fst = a • (s₁ - p₀.fst) + b • (s₂ - p₀.fst)
    calc (a • s₁ + b • s₂) - p₀.fst
        = (a • s₁ + b • s₂) - (a + b) • p₀.fst := by rw [hab, one_smul]
      _ = a • (s₁ - p₀.fst) + b • (s₂ - p₀.fst) := by rw [add_smul, smul_sub, smul_sub]; abel
  · simp

private lemma isUpperSemicontinuousSetValued_augInclusionMap {K : Set E} (hK : IsCompact K)
    {Φ : E → E} (hΦ : ContinuousOn Φ K) (eBar : ℝ) :
    IsUpperSemicontinuousSetValued
      (WithLp.toLp 2 '' (K ×ˢ Set.Icc (0 : ℝ) eBar) : Set (WithLp 2 (E × ℝ)))
      (augInclusionMap K Φ) := by
  let F := WithLp 2 (E × ℝ)
  let K₀ : Set F := (fun q : E × E ↦ WithLp.toLp 2 (q.1 - q.2, (0 : ℝ))) '' (K ×ˢ K)
  have hK₀ : IsCompact K₀ :=
    (hK.prod hK).image <| (WithLp.prod_continuous_toLp 2 E ℝ).comp
      ((continuous_fst.sub continuous_snd).prodMk continuous_const)
  refine isUpperSemicontinuousSetValued_of_closedGraph_compact hK₀ ?_ ?_
  · rintro p ⟨⟨x, r⟩, ⟨hxK, _⟩, rfl⟩ _ ⟨s, hs, rfl⟩
    exact ⟨(s, x), ⟨approxLmoSet_subset K _ _ hs, hxK⟩, by simp [WithLp.toLp_fst]⟩
  · intro ps vs p v hpsX hpX hps_lim hvs hvs_lim
    have hpK : p.fst ∈ K := by
      rcases hpX with ⟨⟨x, r⟩, ⟨hxK, _⟩, rfl⟩; simpa [WithLp.toLp_fst] using hxK
    have hpsK : ∀ n, (ps n).fst ∈ K := fun n ↦ by
      rcases hpsX n with ⟨⟨x, r⟩, ⟨hxK, _⟩, heq⟩
      rw [← heq]; simpa [WithLp.toLp_fst] using hxK
    choose ss hss hss_eq using hvs
    obtain ⟨s, hsK, φ, hφ_mono, hs_lim⟩ :=
      hK.tendsto_subseq fun n ↦ approxLmoSet_subset K _ _ (hss n)
    have hfst_lim : Tendsto (fun m ↦ (ps (φ m)).fst) atTop (𝓝 p.fst) :=
      ((WithLp.continuous_fst 2 E ℝ).tendsto p).comp (hps_lim.comp hφ_mono.tendsto_atTop)
    have hsnd_lim : Tendsto (fun m ↦ (ps (φ m)).snd) atTop (𝓝 p.snd) :=
      ((WithLp.continuous_snd 2 E ℝ).tendsto p).comp (hps_lim.comp hφ_mono.tendsto_atTop)
    have hΦ_lim : Tendsto (fun m ↦ Φ (ps (φ m)).fst) atTop (𝓝 (Φ p.fst)) :=
      (hΦ.continuousWithinAt hpK).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hfst_lim, Filter.Eventually.of_forall fun m ↦ hpsK (φ m)⟩)
    have hs_approx : s ∈ approxLmoSet K p.snd (Φ p.fst) :=
      mem_approxLmoSet_iff.mpr ⟨hsK, fun u hu ↦
        le_of_tendsto_of_tendsto (hΦ_lim.inner (𝕜 := ℝ) hs_lim)
          ((hΦ_lim.inner (𝕜 := ℝ) tendsto_const_nhds).add hsnd_lim)
          (Filter.Eventually.of_forall fun m ↦ (mem_approxLmoSet_iff.mp (hss (φ m))).2 u hu)⟩
    have hv_lim' : Tendsto (fun m ↦ vs (φ m)) atTop
        (𝓝 (WithLp.toLp 2 (s - p.fst, (0 : ℝ)) : F)) := by
      rw [show (fun m ↦ vs (φ m)) =
          fun m ↦ (WithLp.toLp 2 (ss (φ m) - (ps (φ m)).fst, (0 : ℝ)) : F) from
        funext fun m ↦ (hss_eq (φ m)).symm]
      exact (WithLp.prod_continuous_toLp 2 E ℝ).continuousAt.tendsto.comp
        ((hs_lim.sub hfst_lim).prodMk_nhds tendsto_const_nhds)
    exact ⟨s, hs_approx, (tendsto_nhds_unique (hvs_lim.comp hφ_mono.tendsto_atTop) hv_lim').symm⟩

/-- Uniform attraction of general approximate-oracle Frank--Wolfe trajectories: for every `ε > 0`,
there is a common horizon index `k₀` (independent of the starting point and oracle choices) after
which every trajectory in $\mathfrak{X}_e$ lies within distance `ε` of the variational inequality
solution set $\mathcal{S}$. -/
theorem exists_common_index_infDist_lt_approxFWTrajectory [FiniteDimensional ℝ E]
    {K : Set E} (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {e : ℕ → ℝ} (he_nonneg : ∀ k, 0 ≤ e k) (he_zero : Tendsto e atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ x s : ℕ → E, IsGeneralApproxFWTrajectory K Φ γ e x s →
      ∀ k ≥ k₀, Metric.infDist (x k) (viSolutionSet K Φ) < ε := by
  by_contra hnot; push Not at hnot
  choose xs ss htraj ks hks_ge hdist_ge using hnot
  have hσks_top : Tendsto (fun j ↦ stepTime γ (ks j)) atTop atTop :=
    hγ.tendsto_sum_atTop.comp (tendsto_atTop_mono hks_ge tendsto_id)
  have hxsK : ∀ j k, xs j k ∈ K := fun j ↦
    (htraj j).mem hconv (fun k ↦ ⟨(hγ.pos k).le, hγ.le_one k⟩)
  have hssK : ∀ j k, ss j k ∈ K := fun j k ↦
    approxLmoSet_subset K (e k) (Φ (xs j k)) ((htraj j).2.1 k)
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp he_zero).2 1 zero_lt_one)
  let eBar : ℝ := 1 + ∑ i ∈ Finset.range Ne, e i
  have he_le : ∀ k, e k ≤ eBar := fun k ↦ by
    by_cases hk : k < Ne
    · have hsum := Finset.single_le_sum (fun i _ ↦ he_nonneg i) (Finset.mem_range.mpr hk)
      dsimp [eBar]; linarith
    · have h1 := hNe k (not_lt.mp hk)
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range Ne, e i := Finset.sum_nonneg fun i _ ↦ he_nonneg i
      dsimp [eBar]; linarith
  have heBar_nn : 0 ≤ eBar := (he_nonneg 0).trans (he_le 0)
  let F := WithLp 2 (E × ℝ)
  have : FiniteDimensional ℝ F := (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.finiteDimensional
  let X : Set F := WithLp.toLp 2 '' (K ×ˢ Set.Icc (0 : ℝ) eBar)
  have hX_comp : IsCompact X := (hK.prod isCompact_Icc).image (WithLp.prod_continuous_toLp 2 E ℝ)
  let Wseq : ℕ → ℝ → E := fun j t ↦ interpPath γ (xs j) (ss j) (t + stepTime γ (ks j))
  let ell : ℕ → ℝ → ℕ := fun j t ↦ stepIdx γ (t + stepTime γ (ks j))
  let WHat : ℕ → ℝ → E := fun j t ↦ xs j (ell j t)
  let inlL : E →L[ℝ] F :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E ℝ)
  have hinlL_apply : ∀ u : E, inlL u = WithLp.toLp 2 (u, (0 : ℝ)) := fun _ ↦ rfl
  let f : ℕ → ℝ → F := fun j t ↦ inlL (Wseq j t)
  let fHat : ℕ → ℝ → F := fun j t ↦ WithLp.toLp 2 (WHat j t, e (ell j t))
  have hf_mem : ∀ j, MapsTo (f j) Set.univ X := fun j t _ ↦
    ⟨(Wseq j t, 0), ⟨interpPath_mem hconv hγ (hxsK j) (hssK j) _, le_rfl, heBar_nn⟩, rfl⟩
  have hfHat_mem : ∀ j, MapsTo (fHat j) Set.univ X := fun j t _ ↦
    ⟨(WHat j t, e (ell j t)), ⟨hxsK j _, he_nonneg _, he_le _⟩, rfl⟩
  let L : ℝ≥0 := Real.toNNReal (Metric.diam K)
  have hf_lip : ∀ a b : ℝ, a ≤ b → ∃ L₀ : ℝ≥0, ∀ᶠ j in atTop,
      LipschitzOnWith L₀ (f j) (Set.Icc a b) := fun a b _ ↦ by
    refine ⟨L, Filter.Eventually.of_forall fun j ↦ lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
    intro t₁ _ t₂ _
    have hd : dist (f j t₁) (f j t₂) = dist (Wseq j t₁) (Wseq j t₂) := by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖inlL (Wseq j t₁) - inlL (Wseq j t₂)‖ = _
      rw [← map_sub, hinlL_apply, norm_toLp_zero_snd]
    rw [hd]
    simpa [Wseq, L] using (lipschitzWith_interpPath hK hγ (hxsK j) (hssK j)
      (htraj j).2.2).dist_le_mul (t₁ + stepTime γ (ks j)) (t₂ + stepTime γ (ks j))
  have hell_unif : ∀ (a b : ℝ) (M : ℕ),
      ∀ᶠ j in atTop, ∀ t ∈ Set.Icc a b, 0 < t + stepTime γ (ks j) ∧ M ≤ ell j t :=
    fun a b M ↦ by
      filter_upwards [(tendsto_atTop.mp hσks_top (max (stepTime γ M - a + 1) (1 - a)))] with j hj
        t ht
      have h1 : stepTime γ M - a + 1 ≤ stepTime γ (ks j) := (le_max_left _ _).trans hj
      have h2 : 1 - a ≤ stepTime γ (ks j) := (le_max_right _ _).trans hj
      refine ⟨by linarith [ht.1], ?_⟩
      have hlt : stepTime γ M < stepTime γ (ell j t + 1) := by
        have hstep := lt_stepTime_stepIdx_succ hγ (t + stepTime γ (ks j))
        dsimp [ell] at *; linarith [ht.1]
      exact Nat.lt_succ_iff.mp ((strictMono_stepTime hγ).lt_iff_lt.mp hlt)
  have herr : ∀ a b : ℝ, a ≤ b →
      Tendsto (fun j ↦ sSup ((fun t ↦ ‖f j t - fHat j t‖) '' Set.Icc a b)) atTop (𝓝 0) :=
    fun a b hab ↦ by
      rw [tendsto_sSup_norm_sub_zero_iff_forall (Set.nonempty_Icc.mpr hab) hX_comp.isBounded
        (Filter.Eventually.of_forall fun j ↦ (hf_mem j).mono_left (Set.subset_univ _))
        (Filter.Eventually.of_forall fun j ↦ (hfHat_mem j).mono_left (Set.subset_univ _))]
      intro η hη
      have hγ_ev : ∀ᶠ k in atTop, γ k * (Metric.diam K + 1) < η / 2 := by
        have hlim : Tendsto (fun k ↦ γ k * (Metric.diam K + 1)) atTop (𝓝 0) := by
          simpa using hγ.tendsto_zero.mul_const (Metric.diam K + 1)
        exact (tendsto_order.mp hlim).2 (η / 2) (half_pos hη)
      have he_ev : ∀ᶠ k in atTop, e k < η / 2 :=
        (tendsto_order.mp he_zero).2 (η / 2) (half_pos hη)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hγ_ev.and he_ev)
      filter_upwards [hell_unif a b M] with j hj t ht
      obtain ⟨hpos, hM_le⟩ := hj t ht
      obtain ⟨hγ_lt, he_lt⟩ := hM (ell j t) hM_le
      rw [dist_eq_norm]
      have hdiff_eq : f j t - fHat j t =
          WithLp.toLp 2 (Wseq j t - WHat j t, -e (ell j t)) := by
        apply (WithLp.equiv 2 (E × ℝ)).injective
        ext
        · dsimp [f, fHat]; rw [hinlL_apply]; rfl
        · dsimp [f, fHat]; rw [hinlL_apply]; exact zero_sub _
      have hW_diff : ‖Wseq j t - WHat j t‖ ≤ γ (ell j t) * Metric.diam K := by
        dsimp [Wseq, WHat, ell, interpPath, interpRaw]
        rw [max_eq_left hpos.le, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        let k := stepIdx γ (t + stepTime γ (ks j))
        have hk_lo := stepTime_stepIdx_le (γ := γ) hpos.le
        have hk_hi := lt_stepTime_stepIdx_succ hγ (t + stepTime γ (ks j))
        rw [abs_of_nonneg (sub_nonneg.mpr hk_lo)]
        have hdt : (t + stepTime γ (ks j)) - stepTime γ k ≤ γ k := by
          rw [stepTime_succ] at hk_hi; linarith
        refine mul_le_mul hdt ?_ (norm_nonneg _) (hγ.pos k).le
        simpa [dist_eq_norm] using
          Metric.dist_le_diam_of_mem hK.isBounded (hssK j k) (hxsK j k)
      have hW_lt : ‖Wseq j t - WHat j t‖ < η / 2 :=
        hW_diff.trans_lt ((mul_le_mul_of_nonneg_left (by linarith) (hγ.pos _).le).trans_lt hγ_lt)
      calc ‖f j t - fHat j t‖
          = ‖(WithLp.toLp 2 (Wseq j t - WHat j t, -e (ell j t)) : F)‖ := by rw [hdiff_eq]
        _ ≤ ‖Wseq j t - WHat j t‖ + ‖-e (ell j t)‖ := norm_toLp_le_add _ _
        _ = ‖Wseq j t - WHat j t‖ + e (ell j t) := by
            rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (he_nonneg _)]
        _ < η / 2 + η / 2 := add_lt_add hW_lt he_lt
        _ = η := add_halves η
  have hincl : ∀ a b : ℝ, a ≤ b → ∀ᶠ j in atTop,
      ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
        deriv (f j) t ∈ augInclusionMap K Φ (fHat j t) := fun a b _ ↦ by
    filter_upwards [hell_unif a b 0] with j hj
    let nodes : Set ℝ := Set.range (fun m : ℕ ↦ stepTime γ m - stepTime γ (ks j))
    have hnodes_null : volume nodes = 0 := (Set.countable_range _).measure_zero volume
    have hae_not_node : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), t ∉ nodes :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hnodes_null)
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_not_node] with t ht ht_node
    have hnot : ∀ m : ℕ, t + stepTime γ (ks j) ≠ stepTime γ m := fun m hm ↦
      ht_node ⟨m, by linarith⟩
    have hdW := hasDerivAt_shifted_interpPath hγ (xs j) (ss j) (hj t ht).1 hnot
    have hdf : HasDerivAt (f j) (inlL (ss j (ell j t) - xs j (ell j t))) t :=
      inlL.hasFDerivAt.comp_hasDerivAt t hdW
    rw [hdf.deriv, hinlL_apply]
    exact ⟨ss j (ell j t),
      by simpa [fHat, WHat, WithLp.toLp_fst, WithLp.toLp_snd] using (htraj j).2.1 (ell j t),
      by simp [fHat, WHat, WithLp.toLp_fst]⟩
  obtain ⟨φ, fLim, hφ_mono, hfLim_mem, hfLim_ac, hfLim_ssup, hfLim_incl⟩ :=
    exists_subseq_tendsto_approx_diffInclusion_exhausting hX_comp
      (isUpperSemicontinuousSetValued_augInclusionMap hK hΦ.continuousOn eBar)
      (fun p hp ↦ augInclusionMap_values hne hK hconv Φ hp)
      (I := fun _ ↦ Set.univ) (fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.subset_univ _)
      hf_mem hf_lip hfHat_mem herr hincl
  let fstL : F →L[ℝ] E := WithLp.fstL 2 ℝ E ℝ
  let W : ℝ → E := fun t ↦ (fLim t).fst
  have hW_mem : ∀ t : ℝ, W t ∈ K := fun t ↦ by
    rcases hfLim_mem t with ⟨⟨x, r⟩, ⟨hxK, _⟩, h_eq⟩
    have : W t = (WithLp.toLp 2 (x, r) : F).fst := congrArg WithLp.fst h_eq.symm
    simpa [WithLp.toLp_fst] using this ▸ hxK
  have hfLim_pt : ∀ t : ℝ, Tendsto (fun m ↦ f (φ m) t) atTop (𝓝 (fLim t)) := fun t ↦ by
    have hunif := (tendsto_sSup_norm_sub_iff_tendstoUniformlyOn (Set.nonempty_Icc.mpr (le_refl t))
      hX_comp.isBounded
      (Filter.Eventually.of_forall fun m ↦ (hf_mem (φ m)).mono_left (Set.subset_univ _))
      (fun u _ ↦ hfLim_mem u)).mp (hfLim_ssup t t le_rfl)
    exact hunif.tendsto_at (left_mem_Icc.mpr le_rfl)
  have hfLim_snd_zero : ∀ t : ℝ, (fLim t).snd = 0 := fun t ↦ by
    have hsnd := ((WithLp.continuous_snd 2 E ℝ).tendsto (fLim t)).comp (hfLim_pt t)
    have hzero : (WithLp.snd ∘ fun m ↦ f (φ m) t) = fun _ ↦ (0 : ℝ) :=
      funext fun m ↦ by simp [f, hinlL_apply, WithLp.toLp_snd]
    rw [hzero] at hsnd
    exact tendsto_nhds_unique hsnd tendsto_const_nhds
  have hW_ac : ∀ r t : ℝ, r ≤ t → ODE.IsAbsolutelyContinuousOn W r t := fun r t hrt ↦ by
    obtain ⟨v, hv_int, hv_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp (hfLim_ac r t hrt)
    refine ODE.isAbsolutelyContinuousOn_iff.mpr
      ⟨fun s ↦ fstL (v s), ⟨fstL.integrable_comp hv_int.1, fstL.integrable_comp hv_int.2⟩,
        fun u hu ↦ ?_⟩
    have hu_sub : Set.uIcc r u ⊆ Set.uIcc r t :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hrt])
    change fstL (fLim u) = fstL (fLim r) + ∫ s in r..u, fstL (v s)
    rw [hv_rep u hu, map_add, fstL.intervalIntegral_comp_comm (hv_int.mono_set hu_sub)]
  have hW_incl : ∀ r t : ℝ, r ≤ t →
      ∀ᵐ τ ∂(volume.restrict (Set.Icc r t)), deriv W τ + W τ ∈ lmoSet K (Φ (W τ)) :=
    fun r t hrt ↦ by
      obtain ⟨v, hv_int, hv_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp (hfLim_ac r t hrt)
      have hv_ae := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hrt hv_int hv_rep
      filter_upwards [hv_ae, ae_restrict_of_ae hfLim_incl] with τ hdf hincl_τ
      have hdW : HasDerivAt W (fstL (v τ)) τ := fstL.hasFDerivAt.comp_hasDerivAt τ hdf
      rw [hdf.deriv] at hincl_τ
      rcases hincl_τ with ⟨s, hs_approx, hs_eq⟩
      rw [hfLim_snd_zero τ, approxLmoSet_zero] at hs_approx
      have hderivW : deriv W τ = s - W τ := by rw [hdW.deriv, ← hs_eq]; rfl
      rwa [hderivW, sub_add_cancel]
  let M : ℝ := sSup (fwGap K Φ '' K)
  have hM_bdd : BddAbove (fwGap K Φ '' K) :=
    (hK.image_of_continuousOn (continuousOn_fwGap hK hne hΦ.continuousOn)).bddAbove
  have hV_decay : ∀ T : ℝ, 0 < T → fwGap K Φ (W 0) ≤ Real.exp (-T) * M := fun T hT ↦ by
    have hle : (-T : ℝ) ≤ 0 := by linarith
    have hdec := fwGap_continuous_decay hK hconv hΦ hmono hle (fun τ _ ↦ hW_mem τ)
      (hW_ac (-T) 0 hle) (hW_incl (-T) 0 hle)
    have hWT : fwGap K Φ (W (-T)) ≤ M := le_csSup hM_bdd (mem_image_of_mem _ (hW_mem (-T)))
    rw [zero_sub, neg_neg] at hdec
    exact hdec.trans (mul_le_mul_of_nonneg_left hWT (Real.exp_pos _).le)
  have hVW0_le : fwGap K Φ (W 0) ≤ 0 := by
    have hexp_lim : Tendsto (fun T : ℝ ↦ Real.exp (-T) * M) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const M
    exact ge_of_tendsto hexp_lim
      (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ hV_decay T (by linarith)⟩)
  have hVW0_eq : fwGap K Φ (W 0) = 0 :=
    le_antisymm hVW0_le (fwGap_nonneg hK Φ (hW_mem 0))
  have hW0_sol : W 0 ∈ viSolutionSet K Φ :=
    mem_viSolutionSet_iff.mpr ((fwGap_eq_zero_iff hK (hW_mem 0)).mp hVW0_eq)
  have hx_lim : Tendsto (fun m ↦ xs (φ m) (ks (φ m))) atTop (𝓝 (W 0)) := by
    have hfst := ((WithLp.continuous_fst 2 E ℝ).tendsto (fLim 0)).comp (hfLim_pt 0)
    refine hfst.congr fun m ↦ ?_
    dsimp [Function.comp_def, f, Wseq, interpPath, interpRaw]
    have hσ_nn : 0 ≤ stepTime γ (ks (φ m)) := Finset.sum_nonneg fun i _ ↦ (hγ.pos i).le
    rw [hinlL_apply, WithLp.toLp_fst, zero_add, max_eq_left hσ_nn, stepIdx_stepTime hγ, sub_self,
      zero_smul, add_zero]
  have hdist_lim : Tendsto (fun m ↦ Metric.infDist (xs (φ m) (ks (φ m))) (viSolutionSet K Φ))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Metric.infDist_zero_of_mem hW0_sol] using
      (Metric.continuous_infDist_pt (s := viSolutionSet K Φ)).continuousAt.tendsto.comp hx_lim
  have hε_le : ε ≤ 0 :=
    ge_of_tendsto hdist_lim (Filter.Eventually.of_forall fun m ↦ hdist_ge (φ m))
  linarith

/-- Supremum form of uniform attraction for general approximate-oracle Frank--Wolfe trajectories
($\mathfrak{X}_e$): as $k \to \infty$, $\sup_{(x, s) \in \mathfrak{X}_e} \mathrm{dist}(x_k,
\mathcal{S}) \to 0$. -/
theorem tendsto_sup_infDist_approxFWTrajectory [FiniteDimensional ℝ E]
    {K : Set E} (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {e : ℕ → ℝ} (he_nonneg : ∀ k, 0 ≤ e k) (he_zero : Tendsto e atTop (𝓝 0)) :
    Tendsto
      (fun k ↦ sSup {d : ℝ | ∃ x s, IsGeneralApproxFWTrajectory K Φ γ e x s ∧
        d = Metric.infDist (x k) (viSolutionSet K Φ)})
      atTop (𝓝 0) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨xRef, sRef, _, href⟩ := exists_isGeneralApproxFWTrajectory hK Φ γ he_nonneg hx₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := exists_common_index_infDist_lt_approxFWTrajectory ⟨x₀, hx₀⟩ hK hconv hΦ
    hmono hγ he_nonneg he_zero (half_pos hε)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  let D : Set ℝ := {d : ℝ | ∃ x s, IsGeneralApproxFWTrajectory K Φ γ e x s ∧
    d = Metric.infDist (x k) (viSolutionSet K Φ)}
  have href_mem : Metric.infDist (xRef k) (viSolutionSet K Φ) ∈ D := ⟨xRef, sRef, href, rfl⟩
  have hbdd : BddAbove D := ⟨ε / 2, by rintro _ ⟨x, s, hxs, rfl⟩; exact (hk₀ x s hxs k hk).le⟩
  have hnn : 0 ≤ sSup D := Metric.infDist_nonneg.trans (le_csSup hbdd href_mem)
  have hle : sSup D ≤ ε / 2 :=
    csSup_le ⟨_, href_mem⟩ (by rintro _ ⟨x, s, hxs, rfl⟩; exact (hk₀ x s hxs k hk).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hle.trans_lt (half_lt_self hε)

/-- Explicit `ε`-`k₀` uniform iterate convergence to `xStar` for general approximate-oracle
Frank--Wolfe trajectories when `viSolutionSet K Φ = {xStar}`. -/
theorem exists_common_index_norm_sub_lt_approxFWTrajectory_of_unique [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {e : ℕ → ℝ} (he_nonneg : ∀ k, 0 ≤ e k) (he_zero : Tendsto e atTop (𝓝 0))
    {xStar : E} (hS : viSolutionSet K Φ = {xStar}) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ x s : ℕ → E, IsGeneralApproxFWTrajectory K Φ γ e x s →
      ∀ k ≥ k₀, ‖x k - xStar‖ < ε := by
  have hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar :=
    mem_viSolutionSet_iff.mp (hS ▸ Set.mem_singleton xStar)
  obtain ⟨k₀, hk₀⟩ := exists_common_index_infDist_lt_approxFWTrajectory ⟨xStar, hxStar.mem⟩ hK
    hconv hΦ hmono hγ he_nonneg he_zero hε
  refine ⟨k₀, fun x s hxs k hk ↦ ?_⟩
  have hd := hk₀ x s hxs k hk
  rwa [hS, Metric.infDist_singleton, dist_eq_norm] at hd

/-- Supremum form of uniform iterate convergence to `xStar` for general approximate-oracle
Frank--Wolfe trajectories when `viSolutionSet K Φ = {xStar}`. -/
theorem tendsto_sup_norm_sub_approxFWTrajectory_of_unique [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {e : ℕ → ℝ} (he_nonneg : ∀ k, 0 ≤ e k) (he_zero : Tendsto e atTop (𝓝 0))
    {xStar : E} (hS : viSolutionSet K Φ = {xStar}) :
    Tendsto
      (fun k ↦ sSup {d : ℝ | ∃ x s, IsGeneralApproxFWTrajectory K Φ γ e x s ∧
        d = ‖x k - xStar‖})
      atTop (𝓝 0) := by
  have hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar :=
    mem_viSolutionSet_iff.mp (hS ▸ Set.mem_singleton xStar)
  have hlim := tendsto_sup_infDist_approxFWTrajectory ⟨xStar, hxStar.mem⟩ hK hconv hΦ hmono hγ
    he_nonneg he_zero
  refine hlim.congr fun k ↦ ?_
  congr 1; ext d
  simp [hS, Metric.infDist_singleton, dist_eq_norm]

end UniformAttraction

/-! ### Uniform Vertex-Face Identification and Exact-Oracle Specializations -/

section VertexFaceIdentification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Uniform exposed-face vertex identification for inexact vertex-returning Frank--Wolfe
trajectories: on a convex polytope `K` with unique solution `xStar`, for any vanishing nonnegative
error envelope `e k → 0`, there is a common index `k₀` after which every inexact vertex trajectory
with `0 ≤ δ k ≤ e k` selects only vertices of $F_* = \arg\min_{s \in K} \langle \Phi(x^*), s
\rangle$. -/
theorem exists_common_index_inexact_vertex_face_identification [FiniteDimensional ℝ E]
    {K : Set E} (hK_poly : Convex.IsPolytope K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {e : ℕ → ℝ} (he_nonneg : ∀ k, 0 ≤ e k) (he_zero : Tendsto e atTop (𝓝 0))
    {xStar : E} (hS : viSolutionSet K Φ = {xStar}) :
    ∃ k₀ : ℕ, ∀ (δ : ℕ → ℝ) (x s : ℕ → E), (∀ k, 0 ≤ δ k ∧ δ k ≤ e k) →
      IsInexactVertexFWTrajectory K Φ γ δ x s →
      ∀ k ≥ k₀, s k ∈ (exposedSolFace K Φ xStar).extremePoints ℝ := by
  have hxStar : GameTheory.IsVariationalInequalitySol K Φ xStar :=
    mem_viSolutionSet_iff.mp (hS ▸ Set.mem_singleton xStar)
  have hK : IsCompact K := isCompact_of_isPolytope hK_poly
  have hconv : Convex ℝ K := hK_poly.convex
  let FStar : Set E := exposedSolFace K Φ xStar
  have hF_ext : FStar.extremePoints ℝ = K.extremePoints ℝ ∩ FStar := by
    dsimp [FStar]; rw [exposedSolFace_def]
    exact (isFace_lmoSet K (Φ xStar)).extremePoints_eq
  let Vbad : Set E := K.extremePoints ℝ \ FStar
  have hbad_fin : Vbad.Finite := hK_poly.extremePoints_finite.sdiff
  rcases Vbad.eq_empty_or_nonempty with hemp | hbad_ne
  · refine ⟨0, fun δ x s _ hxs k _ ↦ ?_⟩
    rw [isInexactVertexFWTrajectory_iff] at hxs
    have hsk_ext : s k ∈ K.extremePoints ℝ := (hxs.2.1 k).1
    have hsk_F : s k ∈ FStar := by
      by_contra hnot
      have hmem : s k ∈ Vbad := ⟨hsk_ext, hnot⟩
      rwa [hemp] at hmem
    rw [hF_ext]; exact ⟨hsk_ext, hsk_F⟩
  · have hpos_on_bad : ∀ v ∈ Vbad, 0 < ⟪Φ xStar, v - xStar⟫_ℝ := fun v ⟨hv_ext, hv_notF⟩ ↦ by
      have hvK : v ∈ K := extremePoints_subset hv_ext
      refine (hxStar.inner_nonneg hvK).lt_of_ne' fun hzero ↦ hv_notF ?_
      refine mem_exposedSolFace_iff.mpr ⟨hvK, fun w hw ↦ ?_⟩
      have hw0 := hxStar.inner_nonneg hw
      rw [inner_sub_right] at hzero hw0; linarith
    let B : Finset E := hbad_fin.toFinset
    have hB_ne : B.Nonempty := hbad_fin.toFinset_nonempty.mpr hbad_ne
    let gStar : ℝ := B.inf' hB_ne (fun v ↦ ⟪Φ xStar, v - xStar⟫_ℝ)
    have hgStar_pos : 0 < gStar :=
      (Finset.lt_inf'_iff hB_ne).mpr fun v hv ↦ hpos_on_bad v (hbad_fin.mem_toFinset.mp hv)
    let D : ℝ := Metric.diam K + 1
    have hD_pos : 0 < D := by dsimp [D]; linarith [Metric.diam_nonneg (s := K)]
    obtain ⟨η, hη_pos, hΦ_cont⟩ := Metric.continuousOn_iff.mp hΦ.continuousOn xStar hxStar.mem
      (gStar / (2 * D)) (div_pos hgStar_pos (by positivity))
    obtain ⟨k₁, hk₁⟩ := exists_common_index_norm_sub_lt_approxFWTrajectory_of_unique hK hconv
      hΦ hmono hγ he_nonneg he_zero hS hη_pos
    obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp he_zero).2 (gStar / 2) (half_pos hgStar_pos))
    refine ⟨max k₁ k₂, fun δ x s hδ hxs k hk ↦ ?_⟩
    have happrox : IsGeneralApproxFWTrajectory K Φ γ e x s :=
      hxs.isGeneralApproxFWTrajectory_of_le fun j ↦ (hδ j).2
    have hxk_K : x k ∈ K :=
      happrox.mem hconv (fun j ↦ ⟨(hγ.pos j).le, hγ.le_one j⟩) k
    have hxk_close : dist (x k) xStar < η := by
      rw [dist_eq_norm]; exact hk₁ x s happrox k ((le_max_left k₁ k₂).trans hk)
    have hek_lt : e k < gStar / 2 := hk₂ k ((le_max_right k₁ k₂).trans hk)
    rw [isInexactVertexFWTrajectory_iff] at hxs
    have hsk_ext : s k ∈ K.extremePoints ℝ := (hxs.2.1 k).1
    have hsk_F : s k ∈ FStar := by
      by_contra hnot
      have hsk_bad : s k ∈ B := hbad_fin.mem_toFinset.mpr ⟨hsk_ext, hnot⟩
      have hg_le : gStar ≤ ⟪Φ xStar, s k - xStar⟫_ℝ :=
        Finset.inf'_le (fun v ↦ ⟪Φ xStar, v - xStar⟫_ℝ) hsk_bad
      have hΦ_diff : ‖Φ (x k) - Φ xStar‖ < gStar / (2 * D) := by
        simpa [dist_eq_norm] using hΦ_cont (x k) hxk_K hxk_close
      have hsk_dist : ‖s k - xStar‖ ≤ D := by
        have hd : ‖s k - xStar‖ ≤ Metric.diam K := by
          simpa [dist_eq_norm] using
            Metric.dist_le_diam_of_mem hK.isBounded (extremePoints_subset hsk_ext) hxStar.mem
        dsimp [D]; linarith
      have hinner_diff : ⟪Φ xStar, s k - xStar⟫_ℝ - ⟪Φ (x k), s k - xStar⟫_ℝ ≤ gStar / 2 := by
        calc ⟪Φ xStar, s k - xStar⟫_ℝ - ⟪Φ (x k), s k - xStar⟫_ℝ
            = ⟪Φ xStar - Φ (x k), s k - xStar⟫_ℝ := by rw [inner_sub_left]
          _ ≤ ‖Φ xStar - Φ (x k)‖ * ‖s k - xStar‖ := real_inner_le_norm _ _
          _ = ‖Φ (x k) - Φ xStar‖ * ‖s k - xStar‖ := by rw [norm_sub_rev]
          _ ≤ (gStar / (2 * D)) * D :=
              mul_le_mul hΦ_diff.le hsk_dist (norm_nonneg _) (by positivity)
          _ = gStar / 2 := by field_simp [hD_pos.ne']
      have hupper_oracle := (mem_approxLmoSet_iff.mp (hxs.2.1 k).2).2 xStar hxStar.mem
      have hup : ⟪Φ (x k), s k - xStar⟫_ℝ ≤ δ k := by
        rw [inner_sub_right]; linarith
      linarith [(hδ k).2]
    rw [hF_ext]; exact ⟨hsk_ext, hsk_F⟩

/-- Explicit `ε`-`k₀` uniform attraction for exact-oracle Frank--Wolfe trajectories
($\mathfrak{X}$). -/
theorem exists_common_index_infDist_lt_generalFWTrajectory [FiniteDimensional ℝ E]
    {K : Set E} (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ x s : ℕ → E, IsGeneralFWTrajectory K Φ γ x s →
      ∀ k ≥ k₀, Metric.infDist (x k) (viSolutionSet K Φ) < ε := by
  obtain ⟨k₀, hk₀⟩ := exists_common_index_infDist_lt_approxFWTrajectory hne hK hconv hΦ hmono hγ
    (e := fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds hε
  exact ⟨k₀, fun x s hxs ↦ hk₀ x s hxs.isGeneralApproxFWTrajectory_zero⟩

/-- Supremum form of uniform attraction for exact-oracle Frank--Wolfe trajectories:
$\sup_{(x, s) \in \mathfrak{X}} \mathrm{dist}(x_k, \mathcal{S}) \to 0$ as $k \to \infty$. -/
theorem tendsto_sup_infDist_generalFWTrajectory [FiniteDimensional ℝ E]
    {K : Set E} (hne : K.Nonempty) (hK : IsCompact K) (hconv : Convex ℝ K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ) :
    Tendsto
      (fun k ↦ sSup {d : ℝ | ∃ x s, IsGeneralFWTrajectory K Φ γ x s ∧
        d = Metric.infDist (x k) (viSolutionSet K Φ)})
      atTop (𝓝 0) := by
  have hlim := tendsto_sup_infDist_approxFWTrajectory hne hK hconv hΦ hmono hγ
    (e := fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds
  refine hlim.congr fun k ↦ ?_
  congr 1; ext d
  simp [isGeneralFWTrajectory_iff, isGeneralApproxFWTrajectory_iff]

/-- Explicit `ε`-`k₀` uniform iterate convergence to `xStar` for exact-oracle Frank--Wolfe
trajectories when `viSolutionSet K Φ = {xStar}`. -/
theorem exists_common_index_norm_sub_lt_generalFWTrajectory_of_unique [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {xStar : E} (hS : viSolutionSet K Φ = {xStar}) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ x s : ℕ → E, IsGeneralFWTrajectory K Φ γ x s →
      ∀ k ≥ k₀, ‖x k - xStar‖ < ε := by
  obtain ⟨k₀, hk₀⟩ := exists_common_index_norm_sub_lt_approxFWTrajectory_of_unique hK hconv hΦ
    hmono hγ (e := fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds hS hε
  exact ⟨k₀, fun x s hxs ↦ hk₀ x s hxs.isGeneralApproxFWTrajectory_zero⟩

/-- Supremum form of uniform iterate convergence to `xStar` for exact-oracle Frank--Wolfe
trajectories when `viSolutionSet K Φ = {xStar}`. -/
theorem tendsto_sup_norm_sub_generalFWTrajectory_of_unique [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {xStar : E} (hS : viSolutionSet K Φ = {xStar}) :
    Tendsto
      (fun k ↦ sSup {d : ℝ | ∃ x s, IsGeneralFWTrajectory K Φ γ x s ∧ d = ‖x k - xStar‖})
      atTop (𝓝 0) := by
  have hlim := tendsto_sup_norm_sub_approxFWTrajectory_of_unique hK hconv hΦ hmono hγ
    (e := fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds hS
  refine hlim.congr fun k ↦ ?_
  congr 1; ext d
  simp [isGeneralFWTrajectory_iff, isGeneralApproxFWTrajectory_iff]

/-- Uniform exposed-face vertex identification for exact vertex-returning Frank--Wolfe trajectories
on a convex polytope `K` with unique variational inequality solution `xStar`. -/
theorem exists_common_index_vertex_face_identification [FiniteDimensional ℝ E]
    {K : Set E} (hK_poly : Convex.IsPolytope K)
    {Φ : E → E} (hΦ : IsContDiffNear K Φ) (hmono : GameTheory.IsMonotoneOperatorOn K Φ)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleSchedule γ)
    {xStar : E} (hS : viSolutionSet K Φ = {xStar}) :
    ∃ k₀ : ℕ, ∀ x s : ℕ → E, IsVertexFWTrajectory K Φ γ x s →
      ∀ k ≥ k₀, s k ∈ (exposedSolFace K Φ xStar).extremePoints ℝ := by
  obtain ⟨k₀, hk₀⟩ := exists_common_index_inexact_vertex_face_identification hK_poly hΦ hmono hγ
    (e := fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds hS
  exact ⟨k₀, fun x s hxs ↦ hk₀ (fun _ ↦ 0) x s (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    hxs.isInexactVertexFWTrajectory_zero⟩

end VertexFaceIdentification

end Papers.arxiv_2610_17127
