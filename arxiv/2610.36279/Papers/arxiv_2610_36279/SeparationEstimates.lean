module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Kewarth, "Boundary and Interior of
   Root Sets of Power Series", arXiv:2610.36279v1, https://arxiv.org/abs/2610.36279v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36279.InteriorCriterion
public import Papers.arxiv_2610_36279.Annulus

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Separation Estimates on the Relative Boundary and the Interior Theorem

This module formalizes the uniform derivative lower bound on compact nonreal subsets of
$\mathcal{M}_M \cap \{ \|z\| \le (M + 1)^{-1/2} \}$, the polynomial separation estimates on
$\partial \mathcal{M}_M \setminus \mathbb{R}$ (both when $\mathrm{int}\, A_{\lambda, M} =
\emptyset$ and unconditionally via positive planar Lebesgue measure of the attractor), and the
first main theorem of the paper (`mem_interior_rootSet_of_poly_root`): every nonreal root in
$\mathcal{M}_M$ of a polynomial $P(z) = 1 + \sum_{j=1}^N p_j z^j$ with $p_j \in E_M$ lies in
$\mathrm{int}\, \mathcal{M}_M$.

## Main declarations

- `exists_derivSeries_ge_of_norm_evalSeries_le`: uniform lower bound on $\|P'(\lambda)\|$ when
  $\|P(\lambda)\| \le \tau$ on a compact nonreal subset of
  $\mathcal{M}_M \cap \{ \|z\| \le (M + 1)^{-1/2} \}$.
- `exists_poly_lower_bound_of_interior_empty`: uniform polynomial separation bound
  $\|P(\lambda)\| \ge c_K \|\lambda\|^{N+1}$ on compact nonreal boundary subsets with
  $\mathrm{int}\, A_{\lambda, M} = \emptyset$.
- `exists_poly_lower_bound_of_mem_boundaryM`: polynomial separation bound
  $\|P(\lambda)\| \ge c_\lambda \|\lambda\|^{N+1}$ at every nonreal boundary parameter
  $\lambda \in \partial \mathcal{M}_M \setminus \mathbb{R}$.
- `mem_interior_rootSet_of_poly_root`: every nonreal polynomial root in $\mathcal{M}_M$ is an
  interior point of $\mathcal{M}_M$.

## Source correspondence

- `Interiorpts.tex` (Section 4, Lemma `\label{ktlemma}`):
  `exists_derivSeries_ge_of_norm_evalSeries_le`.
- `Interiorpts.tex` (Section 4, Proposition `\label{boundryprop}`):
  `exists_poly_lower_bound_of_interior_empty`.
- `Interiorpts.tex` (Section 4, Theorem `\label{separationthm}`):
  `exists_poly_lower_bound_of_mem_boundaryM`.
- `Interiorpts.tex` (Section 1 & Section 4, Theorem `\label{intthm}`):
  `mem_interior_rootSet_of_poly_root`.
-/

public section

namespace Papers.arxiv_2610_36279

section UniformDerivativeLowerBound

open Filter Metric Set
open scoped Topology

/-- Uniform derivative lower bound on compact nonreal subsets of
$\mathcal{M}_M \cap \{ \|z\| \le (M + 1)^{-1/2} \}$: there exist $\kappa, \tau > 0$ such that
every power series $P(z) = 1 + \sum_{j=1}^\infty p_j z^j$ with $p_j \in E_M$ and every
$\lambda \in K$ satisfying $\|P(\lambda)\| \le \tau$ has $\|P'(\lambda)\| \ge \kappa$. -/
theorem exists_derivSeries_ge_of_norm_evalSeries_le {M : ℕ} (hM : 1 ≤ M) {K : Set ℂ}
    (hK_ne : K.Nonempty) (hKc : IsCompact K)
    (hK_sub : K ⊆ {z ∈ rootSet M | z.im ≠ 0})
    (hK_le : ∀ lam ∈ K, ‖lam‖ ≤ 1 / Real.sqrt ((M : ℝ) + 1)) :
    ∃ κ > 0, ∃ τ > 0, ∀ p : ℕ → ℤ, p 0 = 1 → (∀ j, 1 ≤ j → p j ∈ coeffE M) →
      ∀ lam ∈ K, ‖evalSeries p lam‖ ≤ τ → κ ≤ ‖derivSeries p lam‖ := by
  obtain ⟨lam_max, hmax_K, hmax⟩ := hKc.exists_isMaxOn hK_ne continuous_norm.continuousOn
  by_contra! hnot
  have hex : ∀ n : ℕ, ∃ p : ℕ → ℤ, ∃ lam : ℂ,
      p 0 = 1 ∧ (∀ j, 1 ≤ j → p j ∈ coeffE M) ∧ lam ∈ K ∧
      ‖evalSeries p lam‖ ≤ 1 / ((n : ℝ) + 1) ∧ ‖derivSeries p lam‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨p, hp0, hp, lam, hlamK, heval, hderiv⟩ := hnot (1 / ((n : ℝ) + 1)) hpos
      (1 / ((n : ℝ) + 1)) hpos
    exact ⟨p, lam, hp0, hp, hlamK, heval, hderiv⟩
  choose p lam hp0 hp hlamK heval_le hderiv_lt using hex
  obtain ⟨lam₀, hlam₀_K, ψ, hψ_mono, hψ_tend⟩ := hKc.tendsto_subseq hlamK
  obtain ⟨q, hq0, hq, φ, hφ_mono, hφ_ev⟩ := exists_subseq_eq_of_one_le_mem_coeffE
    (fun n ↦ hp0 (ψ n)) (fun n j hj ↦ hp (ψ n) j hj)
  let θ : ℕ → ℕ := ψ ∘ φ
  have hθ_mono : StrictMono θ := hψ_mono.comp hφ_mono
  have hθ_tend : Tendsto (fun n ↦ lam (θ n)) atTop (𝓝 lam₀) :=
    hψ_tend.comp hφ_mono.tendsto_atTop
  have hlam₀_ball : lam₀ ∈ Metric.ball (0 : ℂ) 1 := by
    have hmax1 : ‖lam_max‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using rootSet_subset_ball M (hK_sub hmax_K).1
    simpa [Metric.mem_ball, dist_zero_right] using (hmax hlam₀_K).trans_lt hmax1
  have hlam₀_im : lam₀.im ≠ 0 := (hK_sub hlam₀_K).2
  have hlam₀_le : ‖lam₀‖ ≤ 1 / Real.sqrt ((M : ℝ) + 1) := hK_le lam₀ hlam₀_K
  have htend_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hinv_le : ∀ n : ℕ, (1 : ℝ) / ((θ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hle : (n : ℝ) ≤ (θ n : ℝ) := by exact_mod_cast hθ_mono.id_le n
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have heval_zero : evalSeries q lam₀ = 0 := by
    have h1 := tendsto_evalSeries_of_tendsto_coeff (fun n j hj ↦ hp (θ n) j hj) hq hφ_ev
      hlam₀_ball hθ_tend
    have h2 : Tendsto (fun n ↦ evalSeries (p (θ n)) (lam (θ n))) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htend_inv
      simpa using (heval_le (θ n)).trans (hinv_le n)
    exact tendsto_nhds_unique h1 h2
  have hderiv_zero : derivSeries q lam₀ = 0 := by
    have h1 := tendsto_derivSeries_of_tendsto_coeff (fun n j hj ↦ hp (θ n) j hj) hq hφ_ev
      hlam₀_ball hθ_tend
    have h2 : Tendsto (fun n ↦ derivSeries (p (θ n)) (lam (θ n))) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htend_inv
      simpa using ((hderiv_lt (θ n)).le).trans (hinv_le n)
    exact tendsto_nhds_unique h1 h2
  exact derivSeries_ne_zero_of_evalSeries_eq_zero hM hq0 hq hlam₀_ball hlam₀_im hlam₀_le
    heval_zero hderiv_zero

end UniformDerivativeLowerBound

section BoundarySeparationEmptyInterior

open Filter Metric Set
open scoped Topology

private def zeroExtendCoeff (N : ℕ) (p : ℕ → ℤ) (j : ℕ) : ℤ :=
  if j ≤ N then p j else 0

private lemma zeroExtendCoeff_zero (N : ℕ) (p : ℕ → ℤ) : zeroExtendCoeff N p 0 = p 0 := by
  simp [zeroExtendCoeff]

private lemma zeroExtendCoeff_mem_coeffE {M N : ℕ} {p : ℕ → ℤ}
    (hp : ∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) :
    ∀ j, 1 ≤ j → zeroExtendCoeff N p j ∈ coeffE M := fun j hj ↦ by
  dsimp [zeroExtendCoeff]
  split_ifs with hle
  · exact hp j hj hle
  · exact zero_mem_coeffE M

private lemma evalSeries_zeroExtendCoeff (N : ℕ) (p : ℕ → ℤ) (z : ℂ) :
    evalSeries (zeroExtendCoeff N p) z = Polynomial.eval z (coeffPoly N p) := by
  rw [evalSeries_def, eval_coeffPoly_eq, tsum_eq_sum (s := Finset.range (N + 1))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [zeroExtendCoeff, hjN]
  · intro j hj
    have hjN : ¬ (j ≤ N) := fun h ↦ hj (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [zeroExtendCoeff, hjN]

private lemma derivSeries_zeroExtendCoeff (N : ℕ) (p : ℕ → ℤ) (z : ℂ) :
    derivSeries (zeroExtendCoeff N p) z =
      Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) := by
  rw [derivSeries_def, eval_derivative_coeffPoly, tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    simp [zeroExtendCoeff, hjN]
  · intro j hj
    have hjN : ¬ (j + 1 ≤ N) := fun h ↦ hj (Finset.mem_range.mpr (Nat.lt_of_succ_le h))
    simp [zeroExtendCoeff, hjN]

private lemma eval_coeffPoly_zeroExtendCoeff_of_le {N L : ℕ} (hNL : N ≤ L) (p : ℕ → ℤ) (z : ℂ) :
    Polynomial.eval z (coeffPoly L (zeroExtendCoeff N p)) =
      Polynomial.eval z (coeffPoly N p) := by
  rw [eval_coeffPoly_eq, eval_coeffPoly_eq]
  have hcongr : ∑ j ∈ Finset.range (N + 1), (p j : ℂ) * z ^ j =
      ∑ j ∈ Finset.range (N + 1), (zeroExtendCoeff N p j : ℂ) * z ^ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [zeroExtendCoeff, hjN]
  rw [hcongr, Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNL))]
  intro j _ hj_not
  have hjN : ¬ (j ≤ N) := fun h ↦ hj_not (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  simp [zeroExtendCoeff, hjN]

private lemma exists_compact_boundary_norm_bounds {M : ℕ} {K : Set ℂ}
    (hK_ne : K.Nonempty) (hKc : IsCompact K)
    (hK_sub : K ⊆ {z ∈ boundaryM M | z.im ≠ 0}) :
    ∃ R_min R_max : ℝ,
      0 < R_min ∧ R_min ≤ R_max ∧ R_max < 1 ∧
      ∀ lam ∈ K, R_min ≤ ‖lam‖ ∧ ‖lam‖ ≤ R_max := by
  obtain ⟨lam_max, hmax_K, hmax⟩ := hKc.exists_isMaxOn hK_ne continuous_norm.continuousOn
  obtain ⟨lam_min, hmin_K, hmin⟩ := hKc.exists_isMinOn hK_ne continuous_norm.continuousOn
  refine ⟨‖lam_min‖, ‖lam_max‖, ?_, hmax hmin_K, ?_, fun lam hlamK ↦ ⟨hmin hlamK, hmax hlamK⟩⟩
  · have him : lam_min.im ≠ 0 := (hK_sub hmin_K).2
    have hne : lam_min ≠ 0 := fun h0 ↦ him (by simp [h0])
    exact norm_pos_iff.mpr hne
  · simpa [Metric.mem_ball, dist_zero_right] using
      boundaryM_subset_ball M (hK_sub hmax_K).1

/-- Polynomial separation bound on compact nonreal boundary sets with empty attractor interior:
there exists $c_K > 0$ such that $\|P(\lambda)\| \ge c_K \|\lambda\|^{N+1}$ for every
$\lambda \in K$, $N \ge 0$, and polynomial $P(z) = 1 + \sum_{j=1}^N p_j z^j$ with
$p_j \in E_M$. -/
theorem exists_poly_lower_bound_of_interior_empty {M : ℕ} (hM : 1 ≤ M) {K : Set ℂ}
    (hK_ne : K.Nonempty) (hKc : IsCompact K)
    (hK_sub : K ⊆ {z ∈ boundaryM M | z.im ≠ 0})
    (hK_int : ∀ lam ∈ K, interior (attractorSet M lam) = ∅) :
    ∃ c > 0, ∀ lam ∈ K, ∀ N : ℕ, ∀ p : ℕ → ℤ,
      p 0 = 1 → (∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) →
      c * ‖lam‖ ^ (N + 1) ≤ ‖Polynomial.eval lam (coeffPoly N p)‖ := by
  have hK_root : K ⊆ {z ∈ rootSet M | z.im ≠ 0} := fun z hz ↦
    ⟨boundaryM_subset_rootSet M (hK_sub hz).1, (hK_sub hz).2⟩
  have hK_le : ∀ lam ∈ K, ‖lam‖ ≤ 1 / Real.sqrt ((M : ℝ) + 1) := fun lam hlam ↦
    norm_le_inv_sqrt_of_mem_boundaryM hM (hK_sub hlam).1
  obtain ⟨κ, hκ, τ, hτ, hkt⟩ :=
    exists_derivSeries_ge_of_norm_evalSeries_le hM hK_ne hKc hK_root hK_le
  obtain ⟨ε, hε, ρ, hρ, N₀, hint⟩ :=
    exists_mem_interior_rootSet_of_near_compact hM hK_ne hKc hK_root hK_int (half_pos hκ)
  obtain ⟨R_min, R_max, hR_min, hR_le, hR_max1, hK_bnd⟩ :=
    exists_compact_boundary_norm_bounds hK_ne hKc hK_sub
  have hR_max0 : 0 ≤ R_max := hR_min.le.trans hR_le
  have htend_R : Tendsto (fun N : ℕ ↦ ε * R_max ^ (N + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hR_max0 hR_max1).comp
        (tendsto_add_atTop_nat 1)).const_mul ε
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htend_R τ hτ)
  let N₁ : ℕ := max N₀ N₂
  have hlarge : ∀ lam ∈ K, ∀ N > N₁, ∀ p : ℕ → ℤ,
      p 0 = 1 → (∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) →
      ε * ‖lam‖ ^ (N + 1) ≤ ‖Polynomial.eval lam (coeffPoly N p)‖ := by
    intro lam hlamK N hN p hp0 hp
    by_contra! hlt
    have hlam_max : ‖lam‖ ≤ R_max := (hK_bnd lam hlamK).2
    have hτ_N : ε * R_max ^ (N + 1) ≤ τ := by
      have h := hN₂ N ((le_max_right N₀ N₂).trans hN.le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h.le
    have heval_le : ‖evalSeries (zeroExtendCoeff N p) lam‖ ≤ τ := by
      rw [evalSeries_zeroExtendCoeff]
      calc ‖Polynomial.eval lam (coeffPoly N p)‖
          ≤ ε * ‖lam‖ ^ (N + 1) := hlt.le
        _ ≤ ε * R_max ^ (N + 1) := by gcongr
        _ ≤ τ := hτ_N
    have hderiv_ge : κ ≤ ‖Polynomial.eval lam (Polynomial.derivative (coeffPoly N p))‖ := by
      rw [← derivSeries_zeroExtendCoeff]
      exact hkt (zeroExtendCoeff N p) (zeroExtendCoeff_zero N p ▸ hp0)
        (zeroExtendCoeff_mem_coeffE hp) lam hlamK heval_le
    have hderiv_gt : κ / 2 < ‖Polynomial.eval lam (Polynomial.derivative (coeffPoly N p))‖ := by
      linarith
    have hinf_lt : Metric.infDist lam K < ρ := by
      rwa [Metric.infDist_zero_of_mem hlamK]
    have hint_mem := hint N (lt_of_le_of_lt (le_max_left N₀ N₂) hN) p hp0 hp lam hinf_lt
      hderiv_gt hlt
    exact (mem_boundaryM_iff.mp (hK_sub hlamK).1).2 hint_mem
  have hR_min1 : R_min ≤ 1 := hR_le.trans hR_max1.le
  refine ⟨ε * R_min ^ (N₁ + 1), by positivity, fun lam hlamK N p hp0 hp ↦ ?_⟩
  by_cases hN : N₁ < N
  · have hpow1 : R_min ^ (N₁ + 1) ≤ 1 := pow_le_one₀ hR_min.le hR_min1
    have hc_le : ε * R_min ^ (N₁ + 1) * ‖lam‖ ^ (N + 1) ≤ ε * ‖lam‖ ^ (N + 1) := by
      calc ε * R_min ^ (N₁ + 1) * ‖lam‖ ^ (N + 1)
          = (ε * R_min ^ (N₁ + 1)) * ‖lam‖ ^ (N + 1) := rfl
        _ ≤ (ε * 1) * ‖lam‖ ^ (N + 1) := by gcongr
        _ = ε * ‖lam‖ ^ (N + 1) := by ring
    exact hc_le.trans (hlarge lam hlamK N hN p hp0 hp)
  · have hNle : N ≤ N₁ := Nat.not_lt.mp hN
    let p' : ℕ → ℤ := zeroExtendCoeff N p
    have hbig := hlarge lam hlamK (N₁ + 1) (Nat.lt_succ_self N₁) p'
      (by simpa [p', zeroExtendCoeff] using hp0)
      (fun j hj _ ↦ zeroExtendCoeff_mem_coeffE hp j hj)
    rw [eval_coeffPoly_zeroExtendCoeff_of_le (Nat.le_succ_of_le hNle)] at hbig
    have hlam_ge : R_min ≤ ‖lam‖ := (hK_bnd lam hlamK).1
    have hpow_min : R_min ^ (N₁ + 1) ≤ R_min ^ (N₁ + 1 - N) :=
      pow_le_pow_of_le_one hR_min.le hR_min1 (Nat.sub_le (N₁ + 1) N)
    have hpow_lam : R_min ^ (N₁ + 1 - N) ≤ ‖lam‖ ^ (N₁ + 1 - N) :=
      pow_le_pow_left₀ hR_min.le hlam_ge (N₁ + 1 - N)
    have hsplit : ‖lam‖ ^ (N₁ + 1 + 1) = ‖lam‖ ^ (N₁ + 1 - N) * ‖lam‖ ^ (N + 1) := by
      rw [← pow_add, show N₁ + 1 - N + (N + 1) = (N₁ + 1 - N + N) + 1 by ring,
        Nat.sub_add_cancel (Nat.le_succ_of_le hNle)]
    calc ε * R_min ^ (N₁ + 1) * ‖lam‖ ^ (N + 1)
        ≤ ε * R_min ^ (N₁ + 1 - N) * ‖lam‖ ^ (N + 1) := by gcongr
      _ ≤ ε * ‖lam‖ ^ (N₁ + 1 - N) * ‖lam‖ ^ (N + 1) := by gcongr
      _ = ε * ‖lam‖ ^ (N₁ + 1 + 1) := by rw [hsplit]; ring
      _ ≤ ‖Polynomial.eval lam (coeffPoly N p)‖ := hbig

end BoundarySeparationEmptyInterior

section BoundarySeparationAndInteriorTheorem

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

private noncomputable def wordSum {M : ℕ} (lam : ℂ) (n : ℕ)
    (w : Fin n → Fin (M + 1)) : ℂ :=
  ∑ j : Fin n, ((w j : ℕ) : ℂ) * lam ^ (j : ℕ)

private noncomputable def cylMap {M : ℕ} (lam : ℂ) (n : ℕ)
    (w : Fin n → Fin (M + 1)) (z : ℂ) : ℂ :=
  lam ^ n * z + wordSum lam n w

private lemma cylMap_zero {M : ℕ} (lam : ℂ) (w : Fin 0 → Fin (M + 1)) (z : ℂ) :
    cylMap lam 0 w z = z := by
  simp [cylMap, wordSum]

private lemma ifsMap_comp_cylMap {M : ℕ} (lam : ℂ) (n : ℕ)
    (s : Fin (M + 1)) (u : Fin n → Fin (M + 1)) (z : ℂ) :
    ifsMap lam s (cylMap lam n u z) = cylMap lam (n + 1) (Fin.cons s u) z := by
  simp only [ifsMap_apply, cylMap, wordSum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ]
  rw [mul_add, Finset.mul_sum]
  have hsum : ∑ i : Fin n, lam * (((u i : ℕ) : ℂ) * lam ^ (i : ℕ)) =
      ∑ i : Fin n, ((u i : ℕ) : ℂ) * (lam ^ (i : ℕ) * lam) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

private lemma attractorSet_eq_iUnion_cylMap {M : ℕ} {lam : ℂ} (hlam : ‖lam‖ < 1) :
    ∀ n : ℕ, (⋃ w : Fin n → Fin (M + 1), cylMap lam n w '' attractorSet M lam) =
      attractorSet M lam
  | 0 => by
      ext z
      simp only [Set.mem_iUnion, Set.mem_image, cylMap_zero, exists_eq_right]
      exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨fun i ↦ Fin.elim0 i, hz⟩⟩
  | n + 1 => by
      ext z
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨w, a, ha, rfl⟩
        rw [← Fin.cons_self_tail w, ← ifsMap_comp_cylMap]
        refine (attractorSet_eq_iUnion hlam).subset (Set.mem_iUnion.mpr ⟨w 0, ?_⟩)
        refine Set.mem_image_of_mem _ ?_
        rw [← attractorSet_eq_iUnion_cylMap hlam n]
        exact Set.mem_iUnion.mpr ⟨Fin.tail w, a, ha, rfl⟩
      · intro hz
        obtain ⟨s, w', hw', rfl⟩ := Set.mem_iUnion.mp ((attractorSet_eq_iUnion hlam).symm ▸ hz)
        obtain ⟨u, a, ha, rfl⟩ := Set.mem_iUnion.mp
          ((attractorSet_eq_iUnion_cylMap hlam n).symm ▸ hw')
        exact ⟨Fin.cons s u, a, ha, (ifsMap_comp_cylMap lam n s u a).symm⟩

private lemma volume_cylMap_image {M : ℕ} (lam : ℂ) (n : ℕ)
    (w : Fin n → Fin (M + 1)) (S : Set ℂ) :
    MeasureTheory.volume (cylMap lam n w '' S) =
      ENNReal.ofReal (‖lam‖ ^ (2 * n)) * MeasureTheory.volume S := by
  have heq : cylMap lam n w = fun z ↦ lam ^ n * z + wordSum lam n w := rfl
  rw [heq, volume_smul_compl_add, norm_pow, ← pow_mul, mul_comm n 2]

private lemma measure_inter_eq_zero_of_sum_le_iUnion {ι : Type*} [Fintype ι]
    {S : ι → Set ℂ} (hmeas : ∀ i, MeasurableSet (S i))
    (hfin : MeasureTheory.volume (⋃ i, S i) ≠ ⊤)
    (hsum : ∑ i : ι, MeasureTheory.volume (S i) ≤ MeasureTheory.volume (⋃ i, S i))
    {i j : ι} (hij : i ≠ j) :
    MeasureTheory.volume (S i ∩ S j) = 0 := by
  classical
  let U : Set ℂ := ⋃ k ∈ Finset.univ.erase i, S k
  have hU_meas : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun k _ ↦ hmeas k
  have hunion : S i ∪ U = ⋃ k : ι, S k := by
    ext z
    simp only [U, Set.mem_union, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (hi | ⟨k, _, hk⟩)
      · exact ⟨i, hi⟩
      · exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      by_cases hki : k = i
      · subst hki; exact Or.inl hk
      · exact Or.inr ⟨k, hki, hk⟩
  have hjU : S j ⊆ U := by
    intro z hz
    simp only [U, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨j, hij.symm, hz⟩
  have hadd : MeasureTheory.volume (S i ∪ U) + MeasureTheory.volume (S i ∩ U) =
      MeasureTheory.volume (S i) + MeasureTheory.volume U :=
    measure_union_add_inter (S i) hU_meas
  have hU_le : MeasureTheory.volume U ≤ ∑ k ∈ Finset.univ.erase i, MeasureTheory.volume (S k) :=
    measure_biUnion_finset_le (Finset.univ.erase i) S
  have hsum_split : MeasureTheory.volume (S i) +
      ∑ k ∈ Finset.univ.erase i, MeasureTheory.volume (S k) =
      ∑ k : ι, MeasureTheory.volume (S k) :=
    Finset.add_sum_erase Finset.univ (fun k ↦ MeasureTheory.volume (S k)) (Finset.mem_univ i)
  have hle_union : MeasureTheory.volume (S i) + MeasureTheory.volume U ≤
      MeasureTheory.volume (S i ∪ U) := by
    calc MeasureTheory.volume (S i) + MeasureTheory.volume U
        ≤ MeasureTheory.volume (S i) +
            ∑ k ∈ Finset.univ.erase i, MeasureTheory.volume (S k) :=
          add_le_add_right hU_le _
      _ = ∑ k : ι, MeasureTheory.volume (S k) := hsum_split
      _ ≤ MeasureTheory.volume (⋃ k : ι, S k) := hsum
      _ = MeasureTheory.volume (S i ∪ U) := congrArg MeasureTheory.volume hunion.symm
  have hfin_union : MeasureTheory.volume (S i ∪ U) ≠ ⊤ := hunion ▸ hfin
  have hinter_le : MeasureTheory.volume (S i ∪ U) + MeasureTheory.volume (S i ∩ U) ≤
      MeasureTheory.volume (S i ∪ U) + 0 := by
    rw [add_zero, hadd]
    exact hle_union
  have hinter0 : MeasureTheory.volume (S i ∩ U) = 0 :=
    le_antisymm ((ENNReal.add_le_add_iff_left hfin_union).mp hinter_le) zero_le
  exact measure_mono_null (Set.inter_subset_inter_right (S i) hjU) hinter0

private lemma exists_thickening_volume_lt_two_mul {A : Set ℂ}
    (hAc : IsCompact A) (hA_pos : 0 < MeasureTheory.volume A) :
    ∃ ε > 0, MeasureTheory.volume (Metric.thickening ε A) < 2 * MeasureTheory.volume A := by
  let B : ℕ → Set ℂ := fun n ↦ Metric.thickening (1 / ((n : ℝ) + 1)) A
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun _ ↦ Metric.isOpen_thickening.measurableSet
  have hB_anti : Antitone B := fun m n hmn ↦ by
    refine Metric.thickening_mono ?_ A
    have hle : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hB0_fin : MeasureTheory.volume (B 0) ≠ ⊤ := by
    obtain ⟨R, hR⟩ := hAc.isBounded.subset_closedBall (0 : ℂ)
    have hsub : B 0 ⊆ Metric.closedBall (0 : ℂ) (|R| + 2) := by
      intro z hz
      obtain ⟨a, haA, hza⟩ := Metric.mem_thickening_iff.mp hz
      have hza1 : dist z a ≤ 1 := by simpa using hza.le
      have haR : dist a 0 ≤ R := Metric.mem_closedBall.mp (hR haA)
      rw [Metric.mem_closedBall]
      calc dist z 0 ≤ dist z a + dist a 0 := dist_triangle z a 0
        _ ≤ 1 + R := add_le_add hza1 haR
        _ ≤ |R| + 2 := by linarith [le_abs_self R]
    exact ((measure_mono hsub).trans_lt
      (isCompact_closedBall (0 : ℂ) (|R| + 2)).measure_lt_top).ne
  have hB_inter : (⋂ n : ℕ, B n) = A := by
    ext z
    simp only [Set.mem_iInter]
    constructor
    · intro hz
      have hex : ∀ n : ℕ, ∃ a ∈ A, dist z a < 1 / ((n : ℝ) + 1) := fun n ↦
        Metric.mem_thickening_iff.mp (hz n)
      choose a ha hdist using hex
      obtain ⟨a₀, ha₀, φ, hφ_mono, hφ_tend⟩ := hAc.tendsto_subseq ha
      have htend_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hdist_tend : Tendsto (fun n : ℕ ↦ dist z (a (φ n))) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) htend_inv
        have hle : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ_mono.id_le n
        exact (hdist (φ n)).le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
      have hz_tend : Tendsto (fun n : ℕ ↦ a (φ n)) atTop (𝓝 z) :=
        tendsto_iff_dist_tendsto_zero.mpr (by simpa [dist_comm] using hdist_tend)
      rw [tendsto_nhds_unique hz_tend hφ_tend]
      exact ha₀
    · intro hz n
      exact Metric.self_subset_thickening (by positivity) A hz
  have htend := tendsto_measure_iInter_atTop (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti
    ⟨0, hB0_fin⟩
  rw [hB_inter] at htend
  have hlt_two : MeasureTheory.volume A < 2 * MeasureTheory.volume A := by
    rw [two_mul]
    exact ENNReal.lt_add_right hAc.measure_lt_top.ne hA_pos.ne'
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hlt_two)).exists
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

private lemma volume_inter_add_pos_of_norm_lt {A : Set ℂ}
    (hAc : IsCompact A) {ε : ℝ} (hε : 0 < ε)
    (hthick : MeasureTheory.volume (Metric.thickening ε A) < 2 * MeasureTheory.volume A)
    {v : ℂ} (hv : ‖v‖ < ε) :
    0 < MeasureTheory.volume (A ∩ ((· + v) '' A)) := by
  have hAv_meas : MeasurableSet ((· + v) '' A) :=
    (hAc.image (continuous_id.add continuous_const)).measurableSet
  have hA_sub : A ⊆ Metric.thickening ε A := Metric.self_subset_thickening hε A
  have hAv_sub : (· + v) '' A ⊆ Metric.thickening ε A := by
    rintro _ ⟨a, ha, rfl⟩
    refine Metric.mem_thickening_iff.mpr ⟨a, ha, ?_⟩
    simpa [Complex.dist_eq] using hv
  have hunion_le : MeasureTheory.volume (A ∪ ((· + v) '' A)) ≤
      MeasureTheory.volume (Metric.thickening ε A) :=
    measure_mono (Set.union_subset hA_sub hAv_sub)
  have hvol_Av : MeasureTheory.volume ((· + v) '' A) = MeasureTheory.volume A := by
    rw [Set.image_add_right, MeasureTheory.measure_preimage_add_right]
  have hadd := MeasureTheory.measure_union_add_inter (μ := MeasureTheory.volume) A hAv_meas
  rw [hvol_Av, ← two_mul] at hadd
  by_contra! hzero
  have h0 : MeasureTheory.volume (A ∩ ((· + v) '' A)) = 0 := le_antisymm hzero zero_le
  rw [h0, add_zero] at hadd
  exact not_lt_of_ge (hadd ▸ hunion_le) hthick

private noncomputable def posDigitWord {M : ℕ} (hM : 1 ≤ M) (N : ℕ) (p : ℕ → ℤ)
    (hp : ∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) : Fin (N + 1) → Fin (M + 1) :=
  Fin.cons ⟨1, by omega⟩ fun k ↦
    have hk := mem_coeffE_iff.mp (hp (k + 1) (by omega) (Nat.succ_le_of_lt k.isLt))
    ⟨(max (p (k + 1)) 0).toNat, Nat.lt_succ_of_le (by omega)⟩

private noncomputable def negDigitWord {M : ℕ} (N : ℕ) (p : ℕ → ℤ)
    (hp : ∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) : Fin (N + 1) → Fin (M + 1) :=
  Fin.cons ⟨0, Nat.succ_pos M⟩ fun k ↦
    have hk := mem_coeffE_iff.mp (hp (k + 1) (by omega) (Nat.succ_le_of_lt k.isLt))
    ⟨(max (-p (k + 1)) 0).toNat, Nat.lt_succ_of_le (by omega)⟩

private lemma posDigitWord_ne_negDigitWord {M : ℕ} (hM : 1 ≤ M) (N : ℕ) (p : ℕ → ℤ)
    (hp : ∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) :
    posDigitWord hM N p hp ≠ negDigitWord (M := M) N p hp := by
  intro heq
  have h0 := congrArg (fun w : Fin (N + 1) → Fin (M + 1) ↦ (w 0 : ℕ)) heq
  simp [posDigitWord, negDigitWord] at h0

private lemma wordSum_sub_eq_eval_coeffPoly {M : ℕ} (hM : 1 ≤ M) {N : ℕ} {p : ℕ → ℤ}
    (hp0 : p 0 = 1) (hp : ∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) (lam : ℂ) :
    wordSum lam (N + 1) (posDigitWord hM N p hp) -
      wordSum lam (N + 1) (negDigitWord (M := M) N p hp) =
        Polynomial.eval lam (coeffPoly N p) := by
  rw [eval_coeffPoly_eq, ← Fin.sum_univ_eq_sum_range]
  dsimp [wordSum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases j using Fin.cases with
  | zero =>
      simp [posDigitWord, negDigitWord, hp0]
  | succ k =>
      have hb : ((posDigitWord hM N p hp k.succ : ℕ) : ℤ) = max (p (k + 1)) 0 := by
        simp only [posDigitWord, Fin.cons_succ]
        exact Int.toNat_of_nonneg (le_max_right _ _)
      have hc : ((negDigitWord (M := M) N p hp k.succ : ℕ) : ℤ) = max (-p (k + 1)) 0 := by
        simp only [negDigitWord, Fin.cons_succ]
        exact Int.toNat_of_nonneg (le_max_right _ _)
      have hdiff : ((posDigitWord hM N p hp k.succ : ℕ) : ℤ) -
          ((negDigitWord (M := M) N p hp k.succ : ℕ) : ℤ) = p (k + 1) := by
        rw [hb, hc]
        omega
      have hdiffC : (((posDigitWord hM N p hp k.succ : ℕ) : ℂ) -
          ((negDigitWord (M := M) N p hp k.succ : ℕ) : ℂ)) = (p (k + 1) : ℂ) := by
        exact_mod_cast hdiff
      calc ((posDigitWord hM N p hp k.succ : ℕ) : ℂ) * lam ^ (k.succ : ℕ) -
            ((negDigitWord (M := M) N p hp k.succ : ℕ) : ℂ) * lam ^ (k.succ : ℕ)
          = (((posDigitWord hM N p hp k.succ : ℕ) : ℂ) -
              ((negDigitWord (M := M) N p hp k.succ : ℕ) : ℂ)) * lam ^ (k.succ : ℕ) := by ring
        _ = (p (k + 1) : ℂ) * lam ^ (k.succ : ℕ) := by rw [hdiffC]

/-- **Polynomial Separation Bound on the Relative Boundary** (`\label{separationthm}`):
for every integer $M \ge 1$ and every nonreal boundary parameter
$\lambda \in \partial \mathcal{M}_M \setminus \mathbb{R}$, there exists $c_\lambda > 0$ such
that for every $N \ge 0$ and every polynomial $P(z) = 1 + \sum_{j=1}^N p_j z^j$ with
$p_j \in E_M$, we have $\|P(\lambda)\| \ge c_\lambda \|\lambda\|^{N+1}$. -/
theorem exists_poly_lower_bound_of_mem_boundaryM {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlam : lam ∈ boundaryM M) (hlam_im : lam.im ≠ 0) :
    ∃ c > 0, ∀ N : ℕ, ∀ p : ℕ → ℤ,
      p 0 = 1 → (∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) →
      c * ‖lam‖ ^ (N + 1) ≤ ‖Polynomial.eval lam (coeffPoly N p)‖ := by
  by_cases hvol : MeasureTheory.volume (attractorSet M lam) = 0
  · obtain ⟨c, hc, hbound⟩ := exists_poly_lower_bound_of_interior_empty hM
      (Set.singleton_nonempty lam) isCompact_singleton
      (Set.singleton_subset_iff.mpr ⟨hlam, hlam_im⟩)
      (fun z hz ↦ (Set.mem_singleton_iff.mp hz) ▸
        interior_attractorSet_eq_empty_of_volume_eq_zero hvol)
    exact ⟨c, hc, fun N p hp0 hp ↦ hbound lam (Set.mem_singleton lam) N p hp0 hp⟩
  · have hlam_le : ‖lam‖ ≤ 1 / Real.sqrt ((M : ℝ) + 1) :=
      norm_le_inv_sqrt_of_mem_boundaryM hM hlam
    have hlam_ge : 1 / Real.sqrt ((M : ℝ) + 1) ≤ ‖lam‖ := by
      by_contra! hlt
      exact hvol (volume_attractorSet_eq_zero hlt)
    have hlam_eq : ‖lam‖ = 1 / Real.sqrt ((M : ℝ) + 1) := le_antisymm hlam_le hlam_ge
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hlam_sq : ‖lam‖ ^ 2 = ((M : ℝ) + 1)⁻¹ := by
      rw [hlam_eq, div_pow, one_pow, Real.sq_sqrt hM1.le, one_div]
    have hlam0 : lam ≠ 0 := fun h0 ↦ hlam_im (by simp [h0])
    have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
    have hlam1 : ‖lam‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using boundaryM_subset_ball M hlam
    let A : Set ℂ := attractorSet M lam
    have hAc : IsCompact A := isCompact_attractorSet hlam1
    have hA_pos : 0 < MeasureTheory.volume A := pos_iff_ne_zero.mpr hvol
    obtain ⟨ε, hε, hthick⟩ := exists_thickening_volume_lt_two_mul hAc hA_pos
    refine ⟨ε, hε, fun N p hp0 hp ↦ ?_⟩
    let S : (Fin (N + 1) → Fin (M + 1)) → Set ℂ := fun w ↦ cylMap lam (N + 1) w '' A
    have hS_meas : ∀ w, MeasurableSet (S w) := fun w ↦
      (hAc.image (continuous_const.mul continuous_id |>.add continuous_const)).measurableSet
    have hunion_eq : (⋃ w, S w) = A := attractorSet_eq_iUnion_cylMap hlam1 (N + 1)
    have hsum_eq : ∑ w : Fin (N + 1) → Fin (M + 1), MeasureTheory.volume (S w) =
        MeasureTheory.volume A := by
      have hterm : ∀ w : Fin (N + 1) → Fin (M + 1),
          MeasureTheory.volume (S w) =
            ENNReal.ofReal ((((M : ℝ) + 1)⁻¹) ^ (N + 1)) * MeasureTheory.volume A := by
        intro w
        rw [volume_cylMap_image, pow_mul, hlam_sq]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hprod : (((M + 1) ^ (N + 1) : ℕ) : ℝ) * (((M : ℝ) + 1)⁻¹) ^ (N + 1) = 1 := by
        push_cast
        rw [← mul_pow, mul_inv_cancel₀ hM1.ne', one_pow]
      rw [hprod, ENNReal.ofReal_one, one_mul]
    have hinter_zero : MeasureTheory.volume
        (S (posDigitWord hM N p hp) ∩ S (negDigitWord (M := M) N p hp)) = 0 :=
      measure_inter_eq_zero_of_sum_le_iUnion hS_meas (hunion_eq ▸ hAc.measure_lt_top.ne)
        (hunion_eq ▸ hsum_eq.le) (posDigitWord_ne_negDigitWord hM N p hp)
    let v : ℂ := Polynomial.eval lam (coeffPoly N p) / lam ^ (N + 1)
    have hpownz : lam ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hlam0
    let T : ℂ → ℂ := fun z ↦
      lam ^ (N + 1) * z + wordSum lam (N + 1) (negDigitWord (M := M) N p hp)
    have hT_inj : Function.Injective T := fun x y hxy ↦ by
      dsimp [T] at hxy
      exact mul_left_cancel₀ hpownz (add_right_cancel hxy)
    have hT_A : T '' A = S (negDigitWord (M := M) N p hp) := rfl
    have hT_Av : T '' ((· + v) '' A) = S (posDigitWord hM N p hp) := by
      ext z
      simp only [S, cylMap, T, Set.mem_image, exists_exists_and_eq_and]
      refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
      have hv_mul : lam ^ (N + 1) * v =
          wordSum lam (N + 1) (posDigitWord hM N p hp) -
            wordSum lam (N + 1) (negDigitWord (M := M) N p hp) := by
        change lam ^ (N + 1) * (Polynomial.eval lam (coeffPoly N p) / lam ^ (N + 1)) = _
        rw [mul_div_cancel₀ _ hpownz, wordSum_sub_eq_eval_coeffPoly hM hp0 hp]
      constructor <;> intro h
      · calc lam ^ (N + 1) * a + wordSum lam (N + 1) (posDigitWord hM N p hp)
            = lam ^ (N + 1) * (a + v) + wordSum lam (N + 1) (negDigitWord (M := M) N p hp) := by
              rw [mul_add, hv_mul]; ring
          _ = z := h
      · calc lam ^ (N + 1) * (a + v) + wordSum lam (N + 1) (negDigitWord (M := M) N p hp)
            = lam ^ (N + 1) * a + wordSum lam (N + 1) (posDigitWord hM N p hp) := by
              rw [mul_add, hv_mul]; ring
          _ = z := h
    have hT_inter : T '' (A ∩ ((· + v) '' A)) =
        S (negDigitWord (M := M) N p hp) ∩ S (posDigitWord hM N p hp) := by
      rw [Set.image_inter hT_inj, hT_A, hT_Av]
    have hvol_T : MeasureTheory.volume (T '' (A ∩ ((· + v) '' A))) = 0 := by
      rw [hT_inter, Set.inter_comm]
      exact hinter_zero
    rw [volume_smul_compl_add] at hvol_T
    have hscale_ne : ENNReal.ofReal (‖lam ^ (N + 1)‖ ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le, norm_pow]
      exact sq_pos_of_pos (pow_pos hlam_pos (N + 1))
    have hvol_v0 : MeasureTheory.volume (A ∩ ((· + v) '' A)) = 0 :=
      (mul_eq_zero.mp hvol_T).resolve_left hscale_ne
    have hv_ge : ε ≤ ‖v‖ := by
      by_contra! hv_lt
      exact (volume_inter_add_pos_of_norm_lt hAc hε hthick hv_lt).ne' hvol_v0
    dsimp [v] at hv_ge
    rw [norm_div, norm_pow, le_div_iff₀ (pow_pos hlam_pos (N + 1))] at hv_ge
    exact hv_ge

/-- **Theorem 1.1** (`\label{intthm}`): for every integer $M \ge 1$, every nonreal parameter
$\lambda \in \mathcal{M}_M \setminus \mathbb{R}$ that is a root of a polynomial
$P(z) = 1 + \sum_{j=1}^N p_j z^j$ with $p_j \in E_M$ is an interior point of $\mathcal{M}_M$. -/
theorem mem_interior_rootSet_of_poly_root {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlam : lam ∈ rootSet M) (hlam_im : lam.im ≠ 0) {N : ℕ} {p : ℕ → ℤ}
    (hp0 : p 0 = 1) (hp : ∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M)
    (hroot : Polynomial.eval lam (coeffPoly N p) = 0) :
    lam ∈ interior (rootSet M) := by
  by_contra hnot
  have hbd : lam ∈ boundaryM M := mem_boundaryM_iff.mpr ⟨hlam, hnot⟩
  obtain ⟨c, hc, hbound⟩ := exists_poly_lower_bound_of_mem_boundaryM hM hbd hlam_im
  have hle := hbound N p hp0 hp
  rw [hroot, norm_zero] at hle
  have hlam0 : lam ≠ 0 := fun h0 ↦ hlam_im (by simp [h0])
  have hpos : 0 < c * ‖lam‖ ^ (N + 1) := mul_pos hc (pow_pos (norm_pos_iff.mpr hlam0) (N + 1))
  linarith

end BoundarySeparationAndInteriorTheorem

end Papers.arxiv_2610_36279

end
