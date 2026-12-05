module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Zong, Yige Wang, Jiashuo Jiang,
   "Cross-Epoch Adaptive Rollout Optimization for RL Post-Training", arXiv:2606.05606 (v1),
   https://arxiv.org/abs/2606.05606v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import Papers.arxiv_2606_05606.FenchelDuality

import TauCeti.Order.Interval.Set.ProjIcc

/-!
# Projected Online Gradient Ascent and Dual Regret Bounds

Formalizes Lemma 1 (`\label{lem:oco-dual-regret}`, Appendix A, lines 1107--1162) and its proof
(Appendix B, lines 1190--1308) of `arXiv:2606.05606v1`:

- 1-based projected online concave gradient ascent `projAscentStep` and `IsProjAscentTraj` on
  closed convex subsets of complete real inner product spaces via `Optimization.metricProj` and
  `Optimization.hilbertSubdiff`, together with the `O(√K)` online regret bound
  `sum_sub_le_sqrt_of_isProjAscentTraj`.
- Compact CERO dual domains `ceroThetaDomain ε c = ∏_i [ε, c_i]` inside
  `EuclideanSpace ℝ (Fin M)` (`Optimization.productSet`) and `ceroMuDomain μBar = [0, μBar]`,
  coordinatewise interval projection (`Set.projIcc`), and exact diameter identities.
- Prompt-level and budget-level dual reward functions `promptDualReward` (`ψ_k`) and
  `budgetDualReward` (`q_k`), their concavity, explicit supergradients, and uniform norm bounds.
- Lemma 1 (`lem_oco_dual_regret`): `D_θ G_θ √K` and `D_μ G_μ √K` regret guarantees for projected
  online dual ascent on `Θ_ε` and `[0, \bar{μ}]`.

## Main declarations

- `Papers.arxiv_2606_05606.projAscentStep`, `Papers.arxiv_2606_05606.IsProjAscentTraj`,
  `Papers.arxiv_2606_05606.sum_sub_le_of_isProjAscentTraj`,
  `Papers.arxiv_2606_05606.sum_sub_le_sqrt_of_isProjAscentTraj`.
- `Papers.arxiv_2606_05606.ceroThetaDomain`, `Papers.arxiv_2606_05606.ceroMuDomain`,
  `Papers.arxiv_2606_05606.thetaDomainDiam`, `Papers.arxiv_2606_05606.muDomainDiam`,
  `Papers.arxiv_2606_05606.metricProj_ceroThetaDomain_apply`,
  `Papers.arxiv_2606_05606.metricProj_ceroMuDomain`.
- `Papers.arxiv_2606_05606.promptDualReward`, `Papers.arxiv_2606_05606.budgetDualReward`,
  `Papers.arxiv_2606_05606.promptDualSupergrad`, `Papers.arxiv_2606_05606.budgetDualSupergrad`,
  `Papers.arxiv_2606_05606.lem_oco_dual_regret`.

## Source correspondence

- `paper.tex`: `\label{lem:oco-dual-regret}` (Appendix A,
  lines 1107--1162) and proof (Appendix B, lines 1190--1308).

## Formalization Notes

- In Lemma 1 (`\label{lem:oco-dual-regret}`, line 1115), `0 < ε ≤ c_i` is required so that
  `Θ_ε = ∏_{i=1}^M [ε, c_i]` is nonempty and the supremum over `Θ_ε` is finite; likewise,
  when `D_θ = 0` or `G_θ = 0` (e.g., when `ε = c_i`), the step size `η_θ = D_θ / (G_θ √K)`
  is guarded against `0 / 0`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2606_05606

open Set BigOperators Filter
open scoped Topology InnerProductSpace

/-! ### Hilbert-space projected online concave gradient ascent -/

section HilbertAscent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single projected gradient ascent step `P_Ω(x + η • g)` on a Hilbert space `H`. -/
noncomputable def projAscentStep (Ω : Set H) (η : ℝ) (g x : H) : H :=
  Optimization.metricProj Ω (x + η • g)

/-- Definitional unfolding of `projAscentStep`. -/
theorem projAscentStep_def (Ω : Set H) (η : ℝ) (g x : H) :
    projAscentStep Ω η g x = Optimization.metricProj Ω (x + η • g) := rfl

/-- Identification of `projAscentStep` with `Optimization.projSubgradStep` on `-g`. -/
theorem projAscentStep_eq_projSubgradStep (Ω : Set H) (η : ℝ) (g x : H) :
    projAscentStep Ω η g x = Optimization.projSubgradStep Ω η (-g) x := by
  rw [projAscentStep_def, Optimization.projSubgradStep_def, smul_neg, sub_neg_eq_add]

/-- On a nonempty closed convex set `Ω`, `projAscentStep Ω η g x ∈ Ω`. -/
theorem projAscentStep_mem {Ω : Set H} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) (η : ℝ) (g x : H) : projAscentStep Ω η g x ∈ Ω := by
  rw [projAscentStep_def]; exact Optimization.metricProj_mem hne hclosed hconv (x + η • g)

/-- Non-expansiveness of `projAscentStep` relative to any feasible comparator `y ∈ Ω`. -/
theorem norm_projAscentStep_sub_le {Ω : Set H} (η : ℝ) (g x : H) {y : H} (hy : y ∈ Ω) :
    ‖projAscentStep Ω η g x - y‖ ≤ ‖x + η • g - y‖ := by
  rw [projAscentStep_eq_projSubgradStep]
  simpa [smul_neg, sub_neg_eq_add] using
    Optimization.norm_projSubgradStep_sub_le η (-g) x hy

/-- 1-based projected online concave gradient ascent trajectory `(x, g)` of horizon `K` on `Ω`
for concave reward sequence `ψ : ℕ → H → ℝ` with step sizes `η : ℕ → ℝ`. -/
def IsProjAscentTraj (Ω : Set H) (ψ : ℕ → H → ℝ) (K : ℕ) (η : ℕ → ℝ) (x g : ℕ → H) : Prop :=
  x 1 ∈ Ω ∧
    (∀ k ∈ Finset.Icc 1 K, ∀ y ∈ Ω, ψ k y ≤ ψ k (x k) + ⟪g k, y - x k⟫_ℝ) ∧
    ∀ k ∈ Finset.Icc 1 K, x (k + 1) = projAscentStep Ω (η k) (g k) (x k)

/-- Definitional unfolding of `IsProjAscentTraj`. -/
theorem isProjAscentTraj_def (Ω : Set H) (ψ : ℕ → H → ℝ) (K : ℕ) (η : ℕ → ℝ) (x g : ℕ → H) :
    IsProjAscentTraj Ω ψ K η x g = (x 1 ∈ Ω ∧
      (∀ k ∈ Finset.Icc 1 K, ∀ y ∈ Ω, ψ k y ≤ ψ k (x k) + ⟪g k, y - x k⟫_ℝ) ∧
      ∀ k ∈ Finset.Icc 1 K, x (k + 1) = projAscentStep Ω (η k) (g k) (x k)) := rfl

/-- Construct an `IsProjAscentTraj` from `Optimization.hilbertSubdiff` membership. -/
theorem IsProjAscentTraj.of_hilbertSubdiff {Ω : Set H} {ψ : ℕ → H → ℝ} {K : ℕ} {η : ℕ → ℝ}
    {x g : ℕ → H} (hx1 : x 1 ∈ Ω)
    (hsub : ∀ k ∈ Finset.Icc 1 K, -g k ∈ Optimization.hilbertSubdiff (fun y ↦ -ψ k y) (x k))
    (hstep : ∀ k ∈ Finset.Icc 1 K, x (k + 1) = projAscentStep Ω (η k) (g k) (x k)) :
    IsProjAscentTraj Ω ψ K η x g := by
  refine ⟨hx1, fun k hk y _ ↦ ?_, hstep⟩
  have h := Optimization.mem_hilbertSubdiff_iff.mp (hsub k hk) y
  rw [inner_neg_left] at h
  linarith

private lemma finset_Icc_one_succ (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Every iterate `x k` (`1 ≤ k ≤ K + 1`) of a projected ascent trajectory on a closed convex set
`Ω` stays in `Ω`. -/
theorem IsProjAscentTraj.mem_of_le {Ω : Set H} (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {ψ : ℕ → H → ℝ} {K : ℕ} {η : ℕ → ℝ} {x g : ℕ → H}
    (htraj : IsProjAscentTraj Ω ψ K η x g) {k : ℕ} (hk : k ∈ Finset.Icc 1 (K + 1)) :
    x k ∈ Ω := by
  obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
  rcases eq_or_lt_of_le hk1 with rfl | hgt
  · exact htraj.1
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [htraj.2.2 m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    exact projAscentStep_mem ⟨x 1, htraj.1⟩ hclosed hconv (η m) (g m) (x m)

/-- Supergradient inequality along a projected online ascent trajectory for `y ∈ Ω`:
`ψ k y - ψ k (x k) ≤ ⟪g k, y - x k⟫_ℝ`. -/
theorem IsProjAscentTraj.supergrad_ineq {Ω : Set H} {ψ : ℕ → H → ℝ} {K : ℕ} {η : ℕ → ℝ}
    {x g : ℕ → H} (htraj : IsProjAscentTraj Ω ψ K η x g) {k : ℕ} (hk : k ∈ Finset.Icc 1 K)
    {y : H} (hy : y ∈ Ω) : ψ k y - ψ k (x k) ≤ ⟪g k, y - x k⟫_ℝ := by
  linarith [htraj.2.1 k hk y hy]

/-- Constant-step projected online concave gradient ascent regret bound:
`∑_{k=1}^K (ψ_k(y) - ψ_k(x_k)) ≤ D^2 / (2 η_0) + η_0 G^2 K / 2`. -/
theorem sum_sub_le_of_isProjAscentTraj {Ω : Set H} {ψ : ℕ → H → ℝ} {K : ℕ} {η₀ : ℝ}
    (hη : 0 < η₀) {x g : ℕ → H} (htraj : IsProjAscentTraj Ω ψ K (fun _ ↦ η₀) x g)
    {y : H} (hy : y ∈ Ω) {D G : ℝ} (hD : ‖x 1 - y‖ ≤ D)
    (hG : ∀ k ∈ Finset.Icc 1 K, ‖g k‖ ≤ G) :
    ∑ k ∈ Finset.Icc 1 K, (ψ k y - ψ k (x k)) ≤
      D ^ 2 / (2 * η₀) + η₀ * G ^ 2 * (K : ℝ) / 2 := by
  have hstep : ∀ k ∈ Finset.Icc 1 K,
      ψ k y - ψ k (x k) ≤
        (‖x k - y‖ ^ 2 - ‖x (k + 1) - y‖ ^ 2) / (2 * η₀) + η₀ * G ^ 2 / 2 := fun k hk ↦ by
    have hproj : ‖x (k + 1) - y‖ ^ 2 ≤ ‖x k + η₀ • g k - y‖ ^ 2 := by
      rw [htraj.2.2 k hk]
      dsimp only
      have hn1 : 0 ≤ ‖projAscentStep Ω η₀ (g k) (x k) - y‖ := norm_nonneg _
      have hn2 : 0 ≤ ‖x k + η₀ • g k - y‖ := norm_nonneg _
      exact sq_le_sq' (by linarith) (norm_projAscentStep_sub_le η₀ (g k) (x k) hy)
    have hexp : ‖x k + η₀ • g k - y‖ ^ 2 =
        ‖x k - y‖ ^ 2 + 2 * η₀ * ⟪g k, x k - y⟫_ℝ + η₀ ^ 2 * ‖g k‖ ^ 2 := by
      rw [show x k + η₀ • g k - y = (x k - y) + η₀ • g k by module,
        norm_add_sq_real, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
        real_inner_smul_right, real_inner_comm (x k - y) (g k)]
      ring
    have hinner_comm : ⟪g k, x k - y⟫_ℝ = -⟪g k, y - x k⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hsg := htraj.supergrad_ineq hk hy
    have hgk_sq : ‖g k‖ ^ 2 ≤ G ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (g k), hG k hk]) (hG k hk)
    have h2η : 0 < 2 * η₀ := by positivity
    rw [show (‖x k - y‖ ^ 2 - ‖x (k + 1) - y‖ ^ 2) / (2 * η₀) + η₀ * G ^ 2 / 2 =
        (‖x k - y‖ ^ 2 - ‖x (k + 1) - y‖ ^ 2 + η₀ ^ 2 * G ^ 2) / (2 * η₀) by
          field_simp [hη.ne']]
    rw [le_div_iff₀ h2η]
    have h1 : 2 * η₀ * ⟪g k, y - x k⟫_ℝ ≤
        ‖x k - y‖ ^ 2 - ‖x (k + 1) - y‖ ^ 2 + η₀ ^ 2 * G ^ 2 := by
      nlinarith [sq_nonneg η₀]
    have h2 : 2 * η₀ * (ψ k y - ψ k (x k)) ≤ 2 * η₀ * ⟪g k, y - x k⟫_ℝ :=
      mul_le_mul_of_nonneg_left hsg h2η.le
    linarith
  have htel : ∀ m : ℕ,
      ∑ k ∈ Finset.Icc 1 m, (‖x k - y‖ ^ 2 - ‖x (k + 1) - y‖ ^ 2) =
        ‖x 1 - y‖ ^ 2 - ‖x (m + 1) - y‖ ^ 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ r ih => rw [finset_Icc_one_succ r, Finset.sum_insert (by simp), ih]; ring
  calc ∑ k ∈ Finset.Icc 1 K, (ψ k y - ψ k (x k))
      ≤ ∑ k ∈ Finset.Icc 1 K,
          ((‖x k - y‖ ^ 2 - ‖x (k + 1) - y‖ ^ 2) / (2 * η₀) + η₀ * G ^ 2 / 2) :=
        Finset.sum_le_sum hstep
    _ = (∑ k ∈ Finset.Icc 1 K, (‖x k - y‖ ^ 2 - ‖x (k + 1) - y‖ ^ 2)) / (2 * η₀) +
          ∑ _k ∈ Finset.Icc 1 K, (η₀ * G ^ 2 / 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div]
    _ = (‖x 1 - y‖ ^ 2 - ‖x (K + 1) - y‖ ^ 2) / (2 * η₀) +
          (K : ℝ) * (η₀ * G ^ 2 / 2) := by
        rw [htel K, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ D ^ 2 / (2 * η₀) + η₀ * G ^ 2 * (K : ℝ) / 2 := by
        have hDsq : ‖x 1 - y‖ ^ 2 ≤ D ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (x 1 - y), hD]) hD
        have hdiv : (‖x 1 - y‖ ^ 2 - ‖x (K + 1) - y‖ ^ 2) / (2 * η₀) ≤ D ^ 2 / (2 * η₀) :=
          div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖x (K + 1) - y‖]) (by positivity)
        linarith [show (K : ℝ) * (η₀ * G ^ 2 / 2) = η₀ * G ^ 2 * (K : ℝ) / 2 by ring]

/-- Tuned step-size `η₀ = D / (G * √K)` regret bound `D * G * √K` for `0 < K`, `0 < D`, `0 < G`. -/
theorem sum_sub_le_sqrt_of_isProjAscentTraj {Ω : Set H} {ψ : ℕ → H → ℝ} {K : ℕ} (hK : 0 < K)
    {D G : ℝ} (hD_pos : 0 < D) (hG_pos : 0 < G) {x g : ℕ → H}
    (htraj : IsProjAscentTraj Ω ψ K (fun _ ↦ D / (G * Real.sqrt K)) x g)
    {y : H} (hy : y ∈ Ω) (hD : ‖x 1 - y‖ ≤ D)
    (hG : ∀ k ∈ Finset.Icc 1 K, ‖g k‖ ≤ G) :
    ∑ k ∈ Finset.Icc 1 K, (ψ k y - ψ k (x k)) ≤ D * G * Real.sqrt K := by
  have hsqK : 0 < Real.sqrt K := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hK)
  have hη : 0 < D / (G * Real.sqrt K) := by positivity
  have hbase := sum_sub_le_of_isProjAscentTraj hη htraj hy hD hG
  have hK_sq : (K : ℝ) = Real.sqrt K ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg K)).symm
  have hid : D ^ 2 / (2 * (D / (G * Real.sqrt K))) +
      (D / (G * Real.sqrt K)) * G ^ 2 * (K : ℝ) / 2 = D * G * Real.sqrt K := by
    have h1 : D ^ 2 / (2 * (D / (G * Real.sqrt K))) = D * G * Real.sqrt K / 2 := by
      field_simp [hD_pos.ne', hG_pos.ne', hsqK.ne']
    have h2 : (D / (G * Real.sqrt K)) * G ^ 2 * (K : ℝ) / 2 = D * G * Real.sqrt K / 2 := by
      calc (D / (G * Real.sqrt K)) * G ^ 2 * (K : ℝ) / 2
          = (D / (G * Real.sqrt K)) * G ^ 2 * (Real.sqrt K ^ 2) / 2 := by rw [← hK_sq]
        _ = D * G * Real.sqrt K / 2 := by field_simp [hD_pos.ne', hG_pos.ne', hsqK.ne']
    linarith
  linarith

/-- Degenerate-safe `O(√K)` projected ascent bound with step size `D / (G * √K)` covering
`D = 0`, `G = 0`, and `K = 0`. -/
theorem sum_sub_le_sqrt_of_isProjAscentTraj_div {Ω : Set H} {ψ : ℕ → H → ℝ} {K : ℕ}
    {D G : ℝ} (hD_nn : 0 ≤ D) (hG_nn : 0 ≤ G) {x g : ℕ → H}
    (htraj : IsProjAscentTraj Ω ψ K (fun _ ↦ D / (G * Real.sqrt K)) x g)
    {y : H} (hy : y ∈ Ω) (hD : ‖x 1 - y‖ ≤ D)
    (hG : ∀ k ∈ Finset.Icc 1 K, ‖g k‖ ≤ G) :
    ∑ k ∈ Finset.Icc 1 K, (ψ k y - ψ k (x k)) ≤ D * G * Real.sqrt K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · rcases eq_or_lt_of_le hD_nn with rfl | hD_pos
    · have hx1 : x 1 = y := sub_eq_zero.mp (norm_le_zero_iff.mp hD)
      have hx_const : ∀ k, 1 ≤ k → k ≤ K → x k = y := by
        intro k hk1 hkK
        induction k, hk1 using Nat.le_induction with
        | base => exact hx1
        | succ m hm1 ih =>
            have hmK : m ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hm1, Nat.le_of_succ_le hkK⟩
            rw [htraj.2.2 m hmK, ih (Nat.le_of_succ_le hkK)]
            simp [projAscentStep_def, Optimization.metricProj_eq_self hy]
      have hsum0 : ∑ k ∈ Finset.Icc 1 K, (ψ k y - ψ k (x k)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk' := Finset.mem_Icc.mp hk
          rw [hx_const k hk'.1 hk'.2, sub_self]
      simp [hsum0]
    · rcases eq_or_lt_of_le hG_nn with rfl | hG_pos
      · have hle0 : ∑ k ∈ Finset.Icc 1 K, (ψ k y - ψ k (x k)) ≤ 0 := by
          refine Finset.sum_nonpos fun k hk ↦ ?_
          have hg0 : g k = 0 := norm_le_zero_iff.mp (hG k hk)
          have hsub := htraj.2.1 k hk y hy
          rw [hg0, inner_zero_left] at hsub
          linarith
        simpa using hle0
      · exact sum_sub_le_sqrt_of_isProjAscentTraj hK hD_pos hG_pos htraj hy hD hG

end HilbertAscent

/-! ### Compact CERO dual domains, box projection, and diameters -/

/-- Truncated prompt-level Fenchel dual box `Θ_ε = ∏_{i=1}^M [ε, c_i]` in
`EuclideanSpace ℝ (Fin M)`. -/
def ceroThetaDomain {M : ℕ} (ε : ℝ) (c : Fin M → ℝ) : Set (EuclideanSpace ℝ (Fin M)) :=
  Optimization.productSet (fun i : Fin M ↦ Set.Icc ε (c i))

/-- Definitional unfolding of `ceroThetaDomain`. -/
theorem ceroThetaDomain_def {M : ℕ} (ε : ℝ) (c : Fin M → ℝ) :
    ceroThetaDomain ε c = Optimization.productSet (fun i : Fin M ↦ Set.Icc ε (c i)) := rfl

@[simp, grind =]
theorem mem_ceroThetaDomain_iff {M : ℕ} {ε : ℝ} {c : Fin M → ℝ}
    {θ : EuclideanSpace ℝ (Fin M)} :
    θ ∈ ceroThetaDomain ε c ↔ ∀ i : Fin M, ε ≤ θ i ∧ θ i ≤ c i := Iff.rfl

/-- Compact global budget dual interval `ℳ = [0, μBar]`. -/
def ceroMuDomain (μBar : ℝ) : Set ℝ := Set.Icc 0 μBar

/-- Definitional unfolding of `ceroMuDomain`. -/
theorem ceroMuDomain_def (μBar : ℝ) : ceroMuDomain μBar = Set.Icc 0 μBar := rfl

@[simp, grind =]
theorem mem_ceroMuDomain_iff {μBar μ : ℝ} : μ ∈ ceroMuDomain μBar ↔ 0 ≤ μ ∧ μ ≤ μBar := Iff.rfl

/-- `ceroThetaDomain ε c` is nonempty whenever `ε ≤ c i` for all `i`. -/
theorem nonempty_ceroThetaDomain {M : ℕ} {ε : ℝ} {c : Fin M → ℝ} (hεc : ∀ i, ε ≤ c i) :
    (ceroThetaDomain ε c).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ ε), fun i ↦ ⟨le_rfl, hεc i⟩⟩

/-- `ceroThetaDomain ε c` is closed in `EuclideanSpace ℝ (Fin M)`. -/
theorem isClosed_ceroThetaDomain {M : ℕ} (ε : ℝ) (c : Fin M → ℝ) :
    IsClosed (ceroThetaDomain ε c) :=
  Optimization.isClosed_productSet fun _ ↦ isClosed_Icc

/-- `ceroThetaDomain ε c` is convex in `EuclideanSpace ℝ (Fin M)`. -/
theorem convex_ceroThetaDomain {M : ℕ} (ε : ℝ) (c : Fin M → ℝ) :
    Convex ℝ (ceroThetaDomain ε c) :=
  Optimization.convex_productSet fun _ ↦ convex_Icc _ _

/-- 1D Hilbert metric projection onto `[a, b]` coincides with `Set.projIcc a b hab`. -/
theorem metricProj_Icc_eq {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    Optimization.metricProj (Set.Icc a b) x = (Set.projIcc a b hab x : ℝ) := by
  symm
  rw [Optimization.eq_metricProj_iff (Set.nonempty_Icc.mpr hab) isClosed_Icc (convex_Icc a b)]
  refine ⟨(Set.projIcc a b hab x).2, fun y hy ↦ ?_⟩
  rw [RCLike.inner_apply, conj_trivial]
  by_cases hxa : x ≤ a
  · have ha : (Set.projIcc a b hab x : ℝ) = a :=
      congrArg Subtype.val (Set.projIcc_of_le_left hab hxa)
    have h1 : x - a ≤ 0 := sub_nonpos.mpr hxa
    have h2 : 0 ≤ y - a := sub_nonneg.mpr hy.1
    rw [ha]
    exact mul_nonpos_of_nonneg_of_nonpos h2 h1
  · by_cases hbx : b ≤ x
    · have hb : (Set.projIcc a b hab x : ℝ) = b :=
        congrArg Subtype.val (Set.projIcc_of_right_le hab hbx)
      have h1 : 0 ≤ x - b := sub_nonneg.mpr hbx
      have h2 : y - b ≤ 0 := sub_nonpos.mpr hy.2
      rw [hb]
      exact mul_nonpos_of_nonpos_of_nonneg h2 h1
    · have hmem : x ∈ Set.Icc a b := ⟨le_of_not_ge hxa, le_of_not_ge hbx⟩
      rw [Set.projIcc_of_mem hab hmem, sub_self, mul_zero]

/-- Coordinatewise identification of `Optimization.metricProj (ceroThetaDomain ε c)` with
`Set.projIcc`. -/
theorem metricProj_ceroThetaDomain_apply {M : ℕ} {ε : ℝ} {c : Fin M → ℝ}
    (hεc : ∀ i, ε ≤ c i) (θ : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    Optimization.metricProj (ceroThetaDomain ε c) θ i =
      (Set.projIcc ε (c i) (hεc i) (θ i) : ℝ) := by
  rw [ceroThetaDomain_def,
    Optimization.metricProj_productSet (fun j ↦ Set.nonempty_Icc.mpr (hεc j))
      (fun _ ↦ isClosed_Icc) (fun _ ↦ convex_Icc _ _) θ i,
    metricProj_Icc_eq (hεc i)]

/-- Identification of `Optimization.metricProj (ceroMuDomain μBar)` with `Set.projIcc`. -/
theorem metricProj_ceroMuDomain {μBar : ℝ} (hμBar : 0 ≤ μBar) (μ : ℝ) :
    Optimization.metricProj (ceroMuDomain μBar) μ = (Set.projIcc 0 μBar hμBar μ : ℝ) :=
  metricProj_Icc_eq hμBar μ

/-- Euclidean diameter `D_θ = √(∑_{i=1}^M (c_i - ε)^2)` of `Θ_ε`. -/
noncomputable def thetaDomainDiam {M : ℕ} (ε : ℝ) (c : Fin M → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin M, (c i - ε) ^ 2)

/-- Definitional unfolding of `thetaDomainDiam`. -/
theorem thetaDomainDiam_def {M : ℕ} (ε : ℝ) (c : Fin M → ℝ) :
    thetaDomainDiam ε c = Real.sqrt (∑ i : Fin M, (c i - ε) ^ 2) := rfl

/-- Nonnegativity of `thetaDomainDiam`. -/
theorem thetaDomainDiam_nonneg {M : ℕ} (ε : ℝ) (c : Fin M → ℝ) : 0 ≤ thetaDomainDiam ε c :=
  Real.sqrt_nonneg _

/-- Any two points in `ceroThetaDomain ε c` are at Euclidean distance at most
`thetaDomainDiam ε c`. -/
theorem norm_sub_le_thetaDomainDiam {M : ℕ} {ε : ℝ} {c : Fin M → ℝ}
    {θ θ' : EuclideanSpace ℝ (Fin M)} (hθ : θ ∈ ceroThetaDomain ε c)
    (hθ' : θ' ∈ ceroThetaDomain ε c) :
    ‖θ - θ'‖ ≤ thetaDomainDiam ε c := by
  rw [mem_ceroThetaDomain_iff] at hθ hθ'
  rw [thetaDomainDiam_def]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := hθ i
  have h2 := hθ' i
  have habs : |θ.ofLp i - θ'.ofLp i| ≤ c i - ε := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : |θ.ofLp i - θ'.ofLp i| ^ 2 ≤ (c i - ε) ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg (θ.ofLp i - θ'.ofLp i)]) habs
  simpa [sq_abs] using hsq

/-- Exact supremum-distance identity `sup_{θ, θ' ∈ Θ_ε} ‖θ - θ'‖ = thetaDomainDiam ε c`. -/
theorem sSup_dist_ceroThetaDomain_eq {M : ℕ} {ε : ℝ} {c : Fin M → ℝ} (hεc : ∀ i, ε ≤ c i) :
    sSup {d : ℝ | ∃ θ ∈ ceroThetaDomain ε c, ∃ θ' ∈ ceroThetaDomain ε c, d = ‖θ - θ'‖} =
      thetaDomainDiam ε c := by
  let lo : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun _ ↦ ε)
  let hi : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 c
  have hlo : lo ∈ ceroThetaDomain ε c := fun i ↦ ⟨le_rfl, hεc i⟩
  have hhi : hi ∈ ceroThetaDomain ε c := fun i ↦ ⟨hεc i, le_rfl⟩
  have hdist : ‖hi - lo‖ = thetaDomainDiam ε c := by
    rw [thetaDomainDiam_def]
    refine le_antisymm ?_ ?_
    · exact norm_sub_le_thetaDomainDiam hhi hlo
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        EuclideanSpace.real_norm_sq_eq]
      rfl
  have hbdd : BddAbove
      {d : ℝ | ∃ θ ∈ ceroThetaDomain ε c, ∃ θ' ∈ ceroThetaDomain ε c, d = ‖θ - θ'‖} := by
    refine ⟨thetaDomainDiam ε c, ?_⟩
    rintro _ ⟨θ, hθ, θ', hθ', rfl⟩
    exact norm_sub_le_thetaDomainDiam hθ hθ'
  refine le_antisymm (csSup_le ⟨0, lo, hlo, lo, hlo, by simp⟩ ?_) ?_
  · rintro _ ⟨θ, hθ, θ', hθ', rfl⟩
    exact norm_sub_le_thetaDomainDiam hθ hθ'
  · exact le_csSup hbdd ⟨hi, hhi, lo, hlo, hdist.symm⟩

/-- Diameter `D_μ = μBar` of `ℳ = [0, μBar]`. -/
def muDomainDiam (μBar : ℝ) : ℝ := μBar

/-- Definitional unfolding of `muDomainDiam`. -/
theorem muDomainDiam_def (μBar : ℝ) : muDomainDiam μBar = μBar := rfl

/-- Any two points in `ceroMuDomain μBar` are at distance at most `muDomainDiam μBar`. -/
theorem norm_sub_le_muDomainDiam {μBar μ μ' : ℝ} (hμ : μ ∈ ceroMuDomain μBar)
    (hμ' : μ' ∈ ceroMuDomain μBar) :
    ‖μ - μ'‖ ≤ muDomainDiam μBar := by
  rw [mem_ceroMuDomain_iff] at hμ hμ'
  rw [Real.norm_eq_abs, muDomainDiam_def, abs_le]
  exact ⟨by linarith [hμ.2, hμ'.1], by linarith [hμ.1, hμ'.2]⟩

/-- Exact supremum-distance identity `sup_{μ, μ' ∈ ℳ} |μ - μ'| = μBar`. -/
theorem sSup_dist_ceroMuDomain_eq {μBar : ℝ} (hμBar : 0 ≤ μBar) :
    sSup {d : ℝ | ∃ μ ∈ ceroMuDomain μBar, ∃ μ' ∈ ceroMuDomain μBar, d = ‖μ - μ'‖} =
      muDomainDiam μBar := by
  have h0 : (0 : ℝ) ∈ ceroMuDomain μBar := ⟨le_rfl, hμBar⟩
  have h1 : μBar ∈ ceroMuDomain μBar := ⟨hμBar, le_rfl⟩
  have hdist : ‖μBar - 0‖ = muDomainDiam μBar := by
    rw [sub_zero, Real.norm_of_nonneg hμBar, muDomainDiam_def]
  have hbdd : BddAbove
      {d : ℝ | ∃ μ ∈ ceroMuDomain μBar, ∃ μ' ∈ ceroMuDomain μBar, d = ‖μ - μ'‖} := by
    refine ⟨muDomainDiam μBar, ?_⟩
    rintro _ ⟨μ, hμ, μ', hμ', rfl⟩
    exact norm_sub_le_muDomainDiam hμ hμ'
  refine le_antisymm (csSup_le ⟨0, 0, h0, 0, h0, by simp⟩ ?_) ?_
  · rintro _ ⟨μ, hμ, μ', hμ', rfl⟩
    exact norm_sub_le_muDomainDiam hμ hμ'
  · exact le_csSup hbdd ⟨μBar, h1, 0, h0, hdist.symm⟩

/-! ### CERO dual reward functions, supergradients, and Lemma 1 -/

/-- Prompt-level dual reward function `ψ_k(θ) = ∑_{i=1}^M (U_i^*(θ_i) / K - θ_i N_{i,k})`. -/
noncomputable def promptDualReward {M : ℕ} (K : ℕ) (c : Fin M → ℝ) (N : Fin M → ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ∑ i : Fin M, ((1 / (K : ℝ)) * ceroConj (c i) (θ i) - θ i * N i)

/-- Definitional unfolding of `promptDualReward`. -/
theorem promptDualReward_def {M : ℕ} (K : ℕ) (c : Fin M → ℝ) (N : Fin M → ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    promptDualReward K c N θ =
      ∑ i : Fin M, ((1 / (K : ℝ)) * ceroConj (c i) (θ i) - θ i * N i) := rfl

/-- Budget-level dual reward function `q_k(μ) = μ * (∑_{i=1}^M N_{i,k} - b)`. -/
def budgetDualReward {M : ℕ} (b : ℝ) (N : Fin M → ℝ) (μ : ℝ) : ℝ :=
  μ * ((∑ i : Fin M, N i) - b)

/-- Definitional unfolding of `budgetDualReward`. -/
theorem budgetDualReward_def {M : ℕ} (b : ℝ) (N : Fin M → ℝ) (μ : ℝ) :
    budgetDualReward b N μ = μ * ((∑ i : Fin M, N i) - b) := rfl

/-- Explicit supergradient `∇ψ_k(θ)` with coordinates `(log(c_i / θ_i) / c_i) / K - N_{i,k}`. -/
noncomputable def promptDualSupergrad {M : ℕ} (K : ℕ) (c : Fin M → ℝ) (N : Fin M → ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun i ↦ (1 / (K : ℝ)) * (Real.log (c i / θ i) / c i) - N i

/-- Definitional unfolding of `promptDualSupergrad`. -/
theorem promptDualSupergrad_def {M : ℕ} (K : ℕ) (c : Fin M → ℝ) (N : Fin M → ℝ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    promptDualSupergrad K c N θ =
      WithLp.toLp 2 fun i ↦ (1 / (K : ℝ)) * (Real.log (c i / θ i) / c i) - N i := rfl

/-- Explicit supergradient `∇q_k(μ) = ∑_{i=1}^M N_{i,k} - b`. -/
def budgetDualSupergrad {M : ℕ} (b : ℝ) (N : Fin M → ℝ) : ℝ :=
  (∑ i : Fin M, N i) - b

/-- Definitional unfolding of `budgetDualSupergrad`. -/
theorem budgetDualSupergrad_def {M : ℕ} (b : ℝ) (N : Fin M → ℝ) :
    budgetDualSupergrad b N = (∑ i : Fin M, N i) - b := rfl

/-- Concavity of `promptDualReward K c N` on `{θ | ∀ i, 0 ≤ θ i}` when `0 < c i`. -/
theorem concaveOn_promptDualReward {M : ℕ} (K : ℕ) {c : Fin M → ℝ} (hc : ∀ i, 0 < c i)
    (N : Fin M → ℝ) :
    ConcaveOn ℝ {θ : EuclideanSpace ℝ (Fin M) | ∀ i, 0 ≤ θ i} (promptDualReward K c N) := by
  refine ⟨fun θ₁ h₁ θ₂ h₂ a b ha hb hab i ↦ ?_, fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₁ i)) (mul_nonneg hb (h₂ i))
  · simp only [smul_eq_mul, promptDualReward_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcc := (concaveOn_ceroConj (hc i)).2 (h₁ i) (h₂ i) ha hb hab
    simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at hcc ⊢
    have hk_nn : 0 ≤ (1 / (K : ℝ)) := by positivity
    have h1 : (1 / (K : ℝ)) * (a * ceroConj (c i) (θ₁ i) + b * ceroConj (c i) (θ₂ i)) ≤
        (1 / (K : ℝ)) * ceroConj (c i) (a * θ₁ i + b * θ₂ i) :=
      mul_le_mul_of_nonneg_left hcc hk_nn
    linarith [show a * ((1 / (K : ℝ)) * ceroConj (c i) (θ₁ i) - θ₁ i * N i) +
        b * ((1 / (K : ℝ)) * ceroConj (c i) (θ₂ i) - θ₂ i * N i) =
      (1 / (K : ℝ)) * (a * ceroConj (c i) (θ₁ i) + b * ceroConj (c i) (θ₂ i)) -
        (a * θ₁ i + b * θ₂ i) * N i by ring]

/-- Concavity of `budgetDualReward b N` on `ℝ` (it is linear in `μ`). -/
theorem concaveOn_budgetDualReward {M : ℕ} (b : ℝ) (N : Fin M → ℝ) :
    ConcaveOn ℝ univ (budgetDualReward b N) := by
  refine ⟨convex_univ, fun μ₁ _ μ₂ _ a b' ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, budgetDualReward_def]
  linarith [show (a * μ₁ + b' * μ₂) * ((∑ i : Fin M, N i) - b) =
    a * (μ₁ * ((∑ i : Fin M, N i) - b)) + b' * (μ₂ * ((∑ i : Fin M, N i) - b)) by ring]

/-- Supergradient inequality for `promptDualReward K c N` on `{y | ∀ i, 0 ≤ y i}` at any
interior dual vector `θ` with `0 < θ i ≤ c i`. -/
theorem promptDualReward_supergrad_on_nonneg {M : ℕ} (K : ℕ) {c : Fin M → ℝ}
    (hc : ∀ i, 0 < c i) (N : Fin M → ℝ) {θ : EuclideanSpace ℝ (Fin M)}
    (h0 : ∀ i, 0 < θ i) (hθc : ∀ i, θ i ≤ c i)
    {y : EuclideanSpace ℝ (Fin M)} (hy : ∀ i, 0 ≤ y i) :
    promptDualReward K c N y ≤
      promptDualReward K c N θ + ⟪promptDualSupergrad K c N θ, y - θ⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [promptDualReward_def, promptDualSupergrad_def, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial]
  have hsum : ∑ i : Fin M,
      ((1 / (K : ℝ)) * ceroConj (c i) (y i) - y i * N i) ≤
      ∑ i : Fin M,
        (((1 / (K : ℝ)) * ceroConj (c i) (θ i) - θ i * N i) +
          (y i - θ i) * ((1 / (K : ℝ)) * (Real.log (c i / θ i) / c i) - N i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsup := ceroConj_le_add_log_mul (hc i) (h0 i) (hθc i) (hy i)
    have hk_nn : 0 ≤ (1 / (K : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsup hk_nn
    have hlin : (1 / (K : ℝ)) * (ceroConj (c i) (θ i) +
        (Real.log (c i / θ i) / c i) * (y i - θ i)) - y i * N i =
      ((1 / (K : ℝ)) * ceroConj (c i) (θ i) - θ i * N i) +
        (y i - θ i) * ((1 / (K : ℝ)) * (Real.log (c i / θ i) / c i) - N i) := by ring
    linarith
  rw [Finset.sum_add_distrib] at hsum
  linarith

/-- `-budgetDualSupergrad b N` belongs to `Optimization.hilbertSubdiff (-budgetDualReward b N) μ`.
-/
theorem neg_budgetDualSupergrad_mem_hilbertSubdiff {M : ℕ} (b : ℝ) (N : Fin M → ℝ) (μ : ℝ) :
    -budgetDualSupergrad b N ∈
      Optimization.hilbertSubdiff (fun y ↦ -budgetDualReward b N y) μ := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  rw [inner_neg_left, RCLike.inner_apply, conj_trivial]
  simp only [budgetDualReward_def, budgetDualSupergrad_def]
  linarith [show y * ((∑ i : Fin M, N i) - b) =
    μ * ((∑ i : Fin M, N i) - b) + (y - μ) * ((∑ i : Fin M, N i) - b) by ring]

/-- Uniform Euclidean norm bound on `promptDualSupergrad K c N θ` over `θ ∈ ceroThetaDomain ε c`
when `0 < ε`, `0 ≤ N i ≤ Nmax`. -/
theorem norm_promptDualSupergrad_le {M : ℕ} (K Nmax : ℕ) {ε : ℝ} (hε : 0 < ε)
    {c N : Fin M → ℝ} {θ : EuclideanSpace ℝ (Fin M)} (hθ : θ ∈ ceroThetaDomain ε c)
    (hN0 : ∀ i, 0 ≤ N i) (hNmax : ∀ i, N i ≤ (Nmax : ℝ)) :
    ‖promptDualSupergrad K c N θ‖ ≤
      Real.sqrt
        (∑ i : Fin M, ((1 / (K : ℝ)) * (Real.log (c i / ε) / c i) + (Nmax : ℝ)) ^ 2) := by
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hθi := hθ i
  have hθ_pos : 0 < θ i := hε.trans_le hθi.1
  have hc_pos : 0 < c i := hθ_pos.trans_le hθi.2
  have hlog_nn : 0 ≤ Real.log (c i / θ i) / c i :=
    div_nonneg (Real.log_nonneg ((one_le_div hθ_pos).mpr hθi.2)) hc_pos.le
  have hlog_le : Real.log (c i / θ i) / c i ≤ Real.log (c i / ε) / c i :=
    div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos hc_pos hθ_pos) (div_le_div_of_nonneg_left hc_pos.le hε hθi.1))
      hc_pos.le
  have hk_nn : 0 ≤ (1 / (K : ℝ)) := by positivity
  have hterm_nn : 0 ≤ (1 / (K : ℝ)) * (Real.log (c i / θ i) / c i) :=
    mul_nonneg hk_nn hlog_nn
  have hterm_le : (1 / (K : ℝ)) * (Real.log (c i / θ i) / c i) ≤
      (1 / (K : ℝ)) * (Real.log (c i / ε) / c i) :=
    mul_le_mul_of_nonneg_left hlog_le hk_nn
  have habs : |(1 / (K : ℝ)) * (Real.log (c i / θ i) / c i) - N i| ≤
      (1 / (K : ℝ)) * (Real.log (c i / ε) / c i) + (Nmax : ℝ) :=
    abs_le.mpr ⟨by linarith [hNmax i], by linarith [hN0 i]⟩
  have hn_ab : 0 ≤ |(1 / (K : ℝ)) * (Real.log (c i / θ i) / c i) - N i| := abs_nonneg _
  have hsq : |(1 / (K : ℝ)) * (Real.log (c i / θ i) / c i) - N i| ^ 2 ≤
      ((1 / (K : ℝ)) * (Real.log (c i / ε) / c i) + (Nmax : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith) habs
  simpa [promptDualSupergrad_def, sq_abs] using hsq

/-- Uniform norm bound on `budgetDualSupergrad b N` when `0 ≤ b` and `0 ≤ N i ≤ Nmax`. -/
theorem norm_budgetDualSupergrad_le {M : ℕ} (Nmax : ℕ) {b : ℝ} (hb : 0 ≤ b)
    {N : Fin M → ℝ} (hN0 : ∀ i, 0 ≤ N i) (hNmax : ∀ i, N i ≤ (Nmax : ℝ)) :
    ‖budgetDualSupergrad b N‖ ≤ max b ((M : ℝ) * (Nmax : ℝ)) := by
  rw [budgetDualSupergrad_def, Real.norm_eq_abs, abs_le]
  have hsum_nn : 0 ≤ ∑ i : Fin M, N i := Finset.sum_nonneg fun i _ ↦ hN0 i
  have hsum_le : ∑ i : Fin M, N i ≤ (M : ℝ) * (Nmax : ℝ) := by
    calc ∑ i : Fin M, N i ≤ ∑ _i : Fin M, (Nmax : ℝ) := Finset.sum_le_sum fun i _ ↦ hNmax i
      _ = (M : ℝ) * (Nmax : ℝ) := by simp
  exact ⟨by linarith [le_max_left b ((M : ℝ) * (Nmax : ℝ))],
    by linarith [le_max_right b ((M : ℝ) * (Nmax : ℝ))]⟩

/-- **Lemma 1**: For projected online concave gradient ascent
on `Θ_ε = ceroThetaDomain ε c` (`0 < ε ≤ c_i`) and `ℳ = ceroMuDomain μBar` (`0 ≤ μBar`) with
uniformly bounded supergradients (`‖g_θ^k‖ ≤ G_θ`, `|g_μ^k| ≤ G_μ`) and tuned step sizes
`η_θ = D_θ / (G_θ √K)` and `η_μ = D_μ / (G_μ √K)`, the prompt-level and budget-level OCO regrets
are bounded by `D_θ G_θ √K` and `D_μ G_μ √K`. -/
theorem lem_oco_dual_regret {M K : ℕ} {ε μBar G_θ G_μ : ℝ} {c : Fin M → ℝ}
    (hεc : ∀ i, ε ≤ c i) (hμBar : 0 ≤ μBar) (hG_θ : 0 ≤ G_θ) (hG_μ : 0 ≤ G_μ)
    {ψ : ℕ → EuclideanSpace ℝ (Fin M) → ℝ} {q : ℕ → ℝ → ℝ}
    {θ g_θ : ℕ → EuclideanSpace ℝ (Fin M)} {μ g_μ : ℕ → ℝ}
    (htraj_θ : IsProjAscentTraj (ceroThetaDomain ε c) ψ K
      (fun _ ↦ thetaDomainDiam ε c / (G_θ * Real.sqrt K)) θ g_θ)
    (htraj_μ : IsProjAscentTraj (ceroMuDomain μBar) q K
      (fun _ ↦ muDomainDiam μBar / (G_μ * Real.sqrt K)) μ g_μ)
    (hg_θ_norm : ∀ k ∈ Finset.Icc 1 K, ‖g_θ k‖ ≤ G_θ)
    (hg_μ_norm : ∀ k ∈ Finset.Icc 1 K, ‖g_μ k‖ ≤ G_μ) :
    (sSup ((fun y ↦ ∑ k ∈ Finset.Icc 1 K, ψ k y) '' ceroThetaDomain ε c) -
        ∑ k ∈ Finset.Icc 1 K, ψ k (θ k) ≤ thetaDomainDiam ε c * G_θ * Real.sqrt K) ∧
      (sSup ((fun v ↦ ∑ k ∈ Finset.Icc 1 K, q k v) '' ceroMuDomain μBar) -
        ∑ k ∈ Finset.Icc 1 K, q k (μ k) ≤ muDomainDiam μBar * G_μ * Real.sqrt K) := by
  have hθ_ne : (ceroThetaDomain ε c).Nonempty := nonempty_ceroThetaDomain hεc
  have hμ_ne : (ceroMuDomain μBar).Nonempty := ⟨0, le_rfl, hμBar⟩
  have hθ_le : ∀ y ∈ ceroThetaDomain ε c,
      ∑ k ∈ Finset.Icc 1 K, ψ k y ≤
        ∑ k ∈ Finset.Icc 1 K, ψ k (θ k) + thetaDomainDiam ε c * G_θ * Real.sqrt K := by
    intro y hy
    have hreg := sum_sub_le_sqrt_of_isProjAscentTraj_div
      (thetaDomainDiam_nonneg ε c) hG_θ htraj_θ hy
      (norm_sub_le_thetaDomainDiam htraj_θ.1 hy) hg_θ_norm
    rw [Finset.sum_sub_distrib] at hreg
    linarith
  have hμ_le : ∀ v ∈ ceroMuDomain μBar,
      ∑ k ∈ Finset.Icc 1 K, q k v ≤
        ∑ k ∈ Finset.Icc 1 K, q k (μ k) + muDomainDiam μBar * G_μ * Real.sqrt K := by
    intro v hv
    have hreg := sum_sub_le_sqrt_of_isProjAscentTraj_div
      hμBar hG_μ htraj_μ hv
      (norm_sub_le_muDomainDiam htraj_μ.1 hv) hg_μ_norm
    rw [Finset.sum_sub_distrib] at hreg
    rw [muDomainDiam_def]
    linarith
  refine ⟨?_, ?_⟩
  · have hsup_le : sSup ((fun y ↦ ∑ k ∈ Finset.Icc 1 K, ψ k y) '' ceroThetaDomain ε c) ≤
        ∑ k ∈ Finset.Icc 1 K, ψ k (θ k) + thetaDomainDiam ε c * G_θ * Real.sqrt K :=
      csSup_le (hθ_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hθ_le y hy)
    linarith
  · have hsup_le : sSup ((fun v ↦ ∑ k ∈ Finset.Icc 1 K, q k v) '' ceroMuDomain μBar) ≤
        ∑ k ∈ Finset.Icc 1 K, q k (μ k) + muDomainDiam μBar * G_μ * Real.sqrt K :=
      csSup_le (hμ_ne.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hμ_le v hv)
    linarith

end Papers.arxiv_2606_05606
