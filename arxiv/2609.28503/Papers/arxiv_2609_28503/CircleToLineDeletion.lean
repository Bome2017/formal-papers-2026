module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMeasure.CountingMeasure
public import Papers.arxiv_2609_28503.CanonicalKernels
public import Papers.arxiv_2609_28503.CircleToLineCountStability
public import Papers.arxiv_2609_28503.NumberFluctuations
public import Papers.arxiv_2609_28503.PeriodicEnsemble

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Symmetric Cell Wrapping, Inside-Particle Deletion, and Exterior Potential Convergence

Formalization of the remaining ingredients of Section 6.1 ("Deleting the actual inside particles")
of Yan Ru Pei, "Uniform displacement bounds and Gibbs limits for periodic one-dimensional Riesz
gases" (`arXiv:2609.28503v1`), under standard Lean axioms.

## Main declarations

- `symmCell`, `wrapSymm`: symmetric fundamental cell $C_N = [-N/2, N/2)$ and wrapping map.
- `insidePeriodicLabels`, `insideLineLabels`: inside label sets $B_N$ and $B$.
- `setIntegral_matchingMeasure_symmCell`,
  `countNat_matchingMeasure_Ioo_eq_card_insidePeriodicLabels`:
  exact bijection between periodic atoms in $C_N$ and centered labels $I_N$.
- `integral_card_insidePeriodicLabels_filter_le`, `integral_card_insideLineLabels_filter_le`:
  uniform expected remote-label deletion bounds.
- `deletedPeriodicPotential`, `deletedLinePotential`, `finiteExteriorPotential`,
  `finiteExteriorPotential_eq_deletedPeriodicPotential`: exterior relative potentials.
- `tendsto_inProb_rectSupNorm_deletedPotential`: uniform convergence in probability of the
  deleted periodic potential $\Phi_{N_k}^{\mathrm{out}}$ to $\Phi^{\mathrm{out}}$.
- `isGoodPVConfig_of_log_envelope`, `ae_isGoodPVConfig_of_exp_tail`,
  `deletedLinePotential_eq_canonicalExteriorPotential_of_log_envelope`,
  `ae_deletedLinePotential_eq_canonicalExteriorPotential`: identification with
  `canonicalExteriorPotential` (`W_\eta`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28503

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Interval

/-! ### 1. Symmetric Fundamental Cell $C_N = [-N/2, N/2)$ and Wrapping -/

/-- Symmetric fundamental cell $C_N = [-N/2, N/2) \subset \mathbb{R}$. -/
def symmCell (N : ℕ) : Set ℝ := Ico (-((N : ℝ) / 2)) ((N : ℝ) / 2)
theorem symmCell_def (N : ℕ) : symmCell N = Ico (-((N : ℝ) / 2)) ((N : ℝ) / 2) := by rfl
@[simp] theorem mem_symmCell {N : ℕ} {r : ℝ} :
    r ∈ symmCell N ↔ -((N : ℝ) / 2) ≤ r ∧ r < (N : ℝ) / 2 := mem_Ico
theorem measurableSet_symmCell (N : ℕ) : MeasurableSet (symmCell N) := measurableSet_Ico
theorem isBounded_symmCell (N : ℕ) : Bornology.IsBounded (symmCell N) := Metric.isBounded_Ico _ _
theorem Icc_subset_symmCell {N : ℕ} {R : ℝ} (hRN : 2 * R < (N : ℝ)) :
    Icc (-R) R ⊆ symmCell N := fun _ hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
theorem Ioo_subset_symmCell {N : ℕ} {b c R : ℝ} (hsub : Ioo b c ⊆ Icc (-R) R)
    (hRN : 2 * R < (N : ℝ)) : Ioo b c ⊆ symmCell N := hsub.trans (Icc_subset_symmCell hRN)
/-- Representative of $r \in \mathbb{R}$ in the symmetric cell $C_N = [-N/2, N/2)$ modulo $N$. -/
def wrapSymm (N : ℕ) (r : ℝ) : ℝ := wrapN N (r + (N : ℝ) / 2) - (N : ℝ) / 2
theorem wrapSymm_def (N : ℕ) (r : ℝ) :
    wrapSymm N r = wrapN N (r + (N : ℝ) / 2) - (N : ℝ) / 2 := by rfl
theorem wrapSymm_mem_symmCell {N : ℕ} (hN : 1 ≤ N) (r : ℝ) : wrapSymm N r ∈ symmCell N := by
  have h := wrapN_mem_Ico hN (r + (N : ℝ) / 2)
  rw [wrapSymm_def, mem_symmCell]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
theorem wrapSymm_eq_self {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : r ∈ symmCell N) :
    wrapSymm N r = r := by
  rw [mem_symmCell] at hr
  rw [wrapSymm_def, wrapN_eq_self hN ⟨by linarith [hr.1], by linarith [hr.2]⟩]; ring
theorem wrapSymm_add_intCast {N : ℕ} (hN : 1 ≤ N) (r : ℝ) (m : ℤ) :
    wrapSymm N (r + (m : ℝ) * (N : ℝ)) = wrapSymm N r := by
  rw [wrapSymm_def, wrapSymm_def,
    show r + (m : ℝ) * (N : ℝ) + (N : ℝ) / 2 = r + (N : ℝ) / 2 + (m : ℝ) * (N : ℝ) by ring,
    wrapN_add_intCast hN]
theorem exists_int_sub_wrapSymm {N : ℕ} (_hN : 1 ≤ N) (r : ℝ) :
    ∃ m : ℤ, wrapSymm N r = r + (m : ℝ) * (N : ℝ) := by
  refine ⟨-⌊(r + (N : ℝ) / 2) / (N : ℝ)⌋, ?_⟩; rw [wrapSymm_def, wrapN_def, Int.cast_neg]; ring
theorem eq_wrapSymm_of_add_intCast_mem {N : ℕ} (hN : 1 ≤ N) {r : ℝ} {m : ℤ}
    (hm : r + (m : ℝ) * (N : ℝ) ∈ symmCell N) :
    r + (m : ℝ) * (N : ℝ) = wrapSymm N r := by
  rw [← wrapSymm_eq_self hN hm, wrapSymm_add_intCast hN]
theorem unique_int_add_mem_symmCell {N : ℕ} (hN : 1 ≤ N) {r : ℝ} {m₁ m₂ : ℤ}
    (h1 : r + (m₁ : ℝ) * (N : ℝ) ∈ symmCell N)
    (h2 : r + (m₂ : ℝ) * (N : ℝ) ∈ symmCell N) : m₁ = m₂ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [mem_symmCell] at h1 h2
  have hdiff : |((m₁ - m₂ : ℤ) : ℝ)| * (N : ℝ) < (N : ℝ) := by
    have habs : |(r + (m₁ : ℝ) * (N : ℝ)) - (r + (m₂ : ℝ) * (N : ℝ))| < (N : ℝ) :=
      abs_lt.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    rwa [show (r + (m₁ : ℝ) * (N : ℝ)) - (r + (m₂ : ℝ) * (N : ℝ)) =
        ((m₁ - m₂ : ℤ) : ℝ) * (N : ℝ) by push_cast; ring,
      abs_mul, abs_of_pos hNpos] at habs
  have hlt : |((m₁ - m₂ : ℤ) : ℝ)| < 1 := by nlinarith [abs_nonneg ((m₁ - m₂ : ℤ) : ℝ)]
  have hltZ : |m₁ - m₂| < 1 := by exact_mod_cast hlt
  rw [Int.abs_lt_one_iff] at hltZ; omega
@[fun_prop]
theorem measurable_wrapSymm (N : ℕ) : Measurable (wrapSymm N) := by
  have heq : wrapSymm N = fun r : ℝ ↦ wrapN N (r + (N : ℝ) / 2) - (N : ℝ) / 2 :=
    funext (wrapSymm_def N)
  rw [heq]
  exact ((measurable_wrapN N).comp (measurable_id.add measurable_const)).sub measurable_const
theorem deltaPeriodic_wrapSymm {a : ℝ} {N : ℕ} (hN : 1 ≤ N) (x x' y : ℝ) :
    deltaPeriodic a N x x' (wrapSymm N y) = deltaPeriodic a N x x' y := by
  obtain ⟨m, hm⟩ := exists_int_sub_wrapSymm hN y
  rw [hm, deltaPeriodic_def, deltaPeriodic_def,
    show x - (y + (m : ℝ) * (N : ℝ)) = (x - y) + ((-m : ℤ) : ℝ) * (N : ℝ) by push_cast; ring,
    show x' - (y + (m : ℝ) * (N : ℝ)) = (x' - y) + ((-m : ℤ) : ℝ) * (N : ℝ) by push_cast; ring,
    periodicKernel_add_intCast, periodicKernel_add_intCast]
/-- Centered labels $B_N = \{j \in I_N : \widehat{y}_j^{(N)} \in (b, c)\}$ whose symmetric
cell representatives lie in $(b, c)$. -/
def insidePeriodicLabels (N : ℕ) (y : ℤ → ℝ) (b c : ℝ) : Finset ℤ :=
  (centeredBlock N).filter (fun j ↦ wrapSymm N (y j) ∈ Ioo b c)
theorem insidePeriodicLabels_def (N : ℕ) (y : ℤ → ℝ) (b c : ℝ) :
    insidePeriodicLabels N y b c =
      (centeredBlock N).filter (fun j ↦ wrapSymm N (y j) ∈ Ioo b c) := by rfl
@[simp]
theorem mem_insidePeriodicLabels {N : ℕ} {y : ℤ → ℝ} {b c : ℝ} {j : ℤ} :
    j ∈ insidePeriodicLabels N y b c ↔ j ∈ centeredBlock N ∧ wrapSymm N (y j) ∈ Ioo b c := by
  rw [insidePeriodicLabels_def, Finset.mem_filter]
/-- Full-line inside labels $B = \{j \in \mathbb{Z} : y_j \in (b, c)\}$. -/
def insideLineLabels (y : ℤ → ℝ) (b c : ℝ) : Finset ℤ := labelCutoffFinset y (Ioo b c)
theorem insideLineLabels_def (y : ℤ → ℝ) (b c : ℝ) :
    insideLineLabels y b c = labelCutoffFinset y (Ioo b c) := by rfl

theorem mem_insideLineLabels {y : ℤ → ℝ} {b c : ℝ}
    (hfin : {j : ℤ | y j ∈ Ioo b c}.Finite) {j : ℤ} :
    j ∈ insideLineLabels y b c ↔ y j ∈ Ioo b c := by
  rw [insideLineLabels_def, mem_labelCutoffFinset hfin]

theorem mem_of_mem_insideLineLabels {y : ℤ → ℝ} {b c : ℝ} {j : ℤ}
    (hj : j ∈ insideLineLabels y b c) : y j ∈ Ioo b c := by
  rw [insideLineLabels_def, labelCutoffFinset_def] at hj
  split_ifs at hj with hfin
  · exact hfin.mem_toFinset.mp hj
  · simp at hj

private def centeredBlockEquiv (N : ℕ) (hN : 1 ≤ N) : ℤ ≃ centeredBlock N × ℤ where
  toFun k :=
    let a₀ : ℤ := -((N : ℤ) / 2)
    ⟨⟨a₀ + (k - a₀) % (N : ℤ), mem_centeredBlock.mpr
      ⟨by linarith [Int.emod_nonneg (k - a₀) (by omega : (N : ℤ) ≠ 0)],
        by linarith [Int.emod_lt_of_pos (k - a₀) (by omega : (0 : ℤ) < N)]⟩⟩,
      (k - a₀) / (N : ℤ)⟩
  invFun p := p.1.1 + p.2 * (N : ℤ)
  left_inv k := by
    dsimp only
    have h := Int.emod_add_mul_ediv (k - -((N : ℤ) / 2)) (N : ℤ)
    linarith [mul_comm (N : ℤ) ((k - -((N : ℤ) / 2)) / (N : ℤ))]
  right_inv p := by
    rcases p with ⟨⟨j, hj⟩, m⟩
    rw [mem_centeredBlock] at hj
    have hlo : 0 ≤ j - -((N : ℤ) / 2) := by linarith [hj.1]
    have hhi : j - -((N : ℤ) / 2) < (N : ℤ) := by linarith [hj.2]
    have heq : j + m * (N : ℤ) - -((N : ℤ) / 2) = (j - -((N : ℤ) / 2)) + m * (N : ℤ) := by
      ring
    ext
    · dsimp only
      rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hlo hhi]
      ring
    · dsimp only
      rw [heq, Int.add_mul_ediv_right _ _ (by omega : (N : ℤ) ≠ 0),
        Int.ediv_eq_zero_of_lt hlo hhi, zero_add]

private lemma periodic_add_mul {N : ℕ} {y : ℤ → ℝ}
    (hy_per : ∀ j : ℤ, y (j + (N : ℤ)) = y j + (N : ℝ)) (j m : ℤ) :
    y (j + m * (N : ℤ)) = y j + (m : ℝ) * (N : ℝ) := by
  have hnat : ∀ (n : ℕ) (k : ℤ), y (k + (n : ℤ) * (N : ℤ)) = y k + (n : ℝ) * (N : ℝ) := by
    intro n
    induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      rw [show k + ((n + 1 : ℕ) : ℤ) * (N : ℤ) = (k + (n : ℤ) * (N : ℤ)) + (N : ℤ) by
        push_cast; ring, hy_per, ih]
      push_cast; ring
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact hnat n j
  · have h := hnat n (j - (n : ℤ) * (N : ℤ))
    rw [show j - (n : ℤ) * (N : ℤ) + (n : ℤ) * (N : ℤ) = j by ring] at h
    rw [show j + (-((n : ℕ) : ℤ)) * (N : ℤ) = j - (n : ℤ) * (N : ℤ) by ring, Int.cast_neg]
    push_cast at h ⊢
    linarith

theorem tendsto_abs_atTop_of_periodic {N : ℕ} (hN : 1 ≤ N) {y : ℤ → ℝ}
    (hy_per : ∀ j : ℤ, y (j + (N : ℤ)) = y j + (N : ℝ)) :
    Tendsto (fun j : ℤ ↦ |y j|) cofinite atTop := by
  refine tendsto_atTop.mpr fun R ↦ ?_
  let M₀ : ℝ := ∑ j ∈ centeredBlock N, |y j|
  have hM₀ : ∀ j ∈ centeredBlock N, |y j| ≤ M₀ := fun j hj ↦
    Finset.single_le_sum (f := fun i ↦ |y i|) (fun _ _ ↦ abs_nonneg _) hj
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((R + M₀) / (N : ℝ))
  have hm₀_mul : R + M₀ < (m₀ : ℝ) * (N : ℝ) := (div_lt_iff₀ hNpos).mp hm₀
  let B : ℤ := ((m₀ : ℤ) + 1) * (N : ℤ) + (N : ℤ)
  refine Filter.eventually_cofinite.mpr ((Finset.finite_toSet (Finset.Icc (-B) B)).subset ?_)
  intro k hk
  rw [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  set p := centeredBlockEquiv N hN k
  have hk_eq : k = p.1.1 + p.2 * (N : ℤ) := ((centeredBlockEquiv N hN).left_inv k).symm
  have hj_abs : |p.1.1| ≤ (N : ℤ) / 2 := mem_centeredBlock_abs_le p.1.2
  have hm_ge : (m₀ : ℤ) < |p.2| := by
    by_contra hm_le
    have h1 : |p.2| ≤ (m₀ : ℤ) := not_lt.mp hm_le
    have hk_le : |k| ≤ B := by
      rw [hk_eq]
      calc |p.1.1 + p.2 * (N : ℤ)| ≤ |p.1.1| + |p.2 * (N : ℤ)| := abs_add_le _ _
        _ = |p.1.1| + |p.2| * (N : ℤ) := by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
        _ ≤ (N : ℤ) + (m₀ : ℤ) * (N : ℤ) := by
            have h1N : |p.1.1| ≤ (N : ℤ) := by omega
            have h2N : |p.2| * (N : ℤ) ≤ (m₀ : ℤ) * (N : ℤ) :=
              Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg N)
            linarith
        _ ≤ B := by dsimp [B]; nlinarith
    exact hnot (abs_le.mp hk_le)
  have hm_real : (m₀ : ℝ) + 1 ≤ |(p.2 : ℝ)| := by
    have : (m₀ : ℤ) + 1 ≤ |p.2| := by omega
    exact_mod_cast this
  have hy_eq : y k = y p.1.1 + (p.2 : ℝ) * (N : ℝ) := by
    conv_lhs => rw [hk_eq, periodic_add_mul hy_per]
  have hlow : |(p.2 : ℝ) * (N : ℝ)| ≤ |y k| + |y p.1.1| := by
    have h := abs_sub_abs_le_abs_sub ((p.2 : ℝ) * (N : ℝ)) (-y p.1.1)
    rw [abs_neg, sub_neg_eq_add, add_comm, ← hy_eq] at h
    linarith
  have hprod : ((m₀ : ℝ) + 1) * (N : ℝ) ≤ |(p.2 : ℝ) * (N : ℝ)| := by
    rw [abs_mul, abs_of_pos hNpos]
    exact mul_le_mul_of_nonneg_right hm_real hNpos.le
  have := hM₀ p.1.1 p.1.2
  exact hk (by nlinarith)

theorem setIntegral_matchingMeasure_symmCell {N : ℕ} (hN : 1 ≤ N) {y : ℤ → ℝ}
    (hy_per : ∀ j : ℤ, y (j + (N : ℤ)) = y j + (N : ℝ)) {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ symmCell N)
    [DecidablePred fun j ↦ wrapSymm N (y j) ∈ S] (f : ℝ → ℝ) :
    ∫ z in S, f z ∂(matchingMeasure y : Measure ℝ) =
      ∑ j ∈ (centeredBlock N).filter (fun j ↦ wrapSymm N (y j) ∈ S),
        f (wrapSymm N (y j)) := by
  have hy_abs := tendsto_abs_atTop_of_periodic hN hy_per
  have hS_bdd : Bornology.IsBounded S := (isBounded_symmCell N).subset hS_sub
  have hfin := finite_labelSet_of_tendsto_abs hy_abs hS_bdd
  rw [setIntegral_matchingMeasure_eq_sum hy_abs hS_meas hS_bdd f]
  refine Finset.sum_bij (fun k _ ↦ (centeredBlockEquiv N hN k).1.1) ?_ ?_ ?_ ?_
  · intro k hk
    have hyk : y k ∈ S := (mem_labelCutoffFinset hfin).mp hk
    set p := centeredBlockEquiv N hN k
    have hk_eq : k = p.1.1 + p.2 * (N : ℤ) := ((centeredBlockEquiv N hN).left_inv k).symm
    have hwrap : y k = wrapSymm N (y p.1.1) := by
      conv_lhs => rw [hk_eq, periodic_add_mul hy_per]
      exact eq_wrapSymm_of_add_intCast_mem hN (hS_sub (by
        rw [← periodic_add_mul hy_per, ← hk_eq]; exact hyk))
    refine Finset.mem_filter.mpr ⟨p.1.2, ?_⟩
    rw [← hwrap]
    exact hyk
  · intro k₁ hk₁ k₂ hk₂ hjeq
    have hy1 : y k₁ ∈ S := (mem_labelCutoffFinset hfin).mp hk₁
    have hy2 : y k₂ ∈ S := (mem_labelCutoffFinset hfin).mp hk₂
    set p₁ := centeredBlockEquiv N hN k₁
    set p₂ := centeredBlockEquiv N hN k₂
    change p₁.1.1 = p₂.1.1 at hjeq
    have hk₁_eq : k₁ = p₁.1.1 + p₁.2 * (N : ℤ) := ((centeredBlockEquiv N hN).left_inv k₁).symm
    have hk₂_eq : k₂ = p₂.1.1 + p₂.2 * (N : ℤ) := ((centeredBlockEquiv N hN).left_inv k₂).symm
    have hmem1 : y p₁.1.1 + (p₁.2 : ℝ) * (N : ℝ) ∈ symmCell N := hS_sub (by
      rw [← periodic_add_mul hy_per, ← hk₁_eq]; exact hy1)
    have hmem2 : y p₁.1.1 + (p₂.2 : ℝ) * (N : ℝ) ∈ symmCell N := hS_sub (by
      rw [hjeq, ← periodic_add_mul hy_per, ← hk₂_eq]; exact hy2)
    have hmeq := unique_int_add_mem_symmCell hN hmem1 hmem2
    rw [hk₁_eq, hk₂_eq, hjeq, hmeq]
  · intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨m, hm⟩ := exists_int_sub_wrapSymm hN (y j)
    refine ⟨j + m * (N : ℤ), (mem_labelCutoffFinset hfin).mpr ?_, ?_⟩
    · rw [periodic_add_mul hy_per, ← hm]; exact hj.2
    · exact congrArg (fun p : centeredBlock N × ℤ ↦ p.1.1)
        ((centeredBlockEquiv N hN).right_inv (⟨⟨j, hj.1⟩, m⟩))
  · intro k hk
    have hyk : y k ∈ S := (mem_labelCutoffFinset hfin).mp hk
    set p := centeredBlockEquiv N hN k
    have hk_eq : k = p.1.1 + p.2 * (N : ℤ) := ((centeredBlockEquiv N hN).left_inv k).symm
    have hwrap : y k = wrapSymm N (y p.1.1) := by
      conv_lhs => rw [hk_eq, periodic_add_mul hy_per]
      exact eq_wrapSymm_of_add_intCast_mem hN (hS_sub (by
        rw [← periodic_add_mul hy_per, ← hk_eq]; exact hyk))
    rw [hwrap]

theorem countNat_matchingMeasure_Ioo_eq_card_insidePeriodicLabels {N : ℕ} (hN : 1 ≤ N)
    {y : ℤ → ℝ} (hy_per : ∀ j : ℤ, y (j + (N : ℤ)) = y j + (N : ℝ)) {b c R : ℝ}
    (hsub : Ioo b c ⊆ Icc (-R) R) (hRN : 2 * R < (N : ℝ)) :
    (matchingMeasure y).countNat (Ioo b c) = (insidePeriodicLabels N y b c).card := by
  have hreal : ((matchingMeasure y).countNat (Ioo b c) : ℝ) =
      (matchingMeasure y : Measure ℝ).real (Ioo b c) :=
    CountingMeasure.natCast_countNat_eq_measureReal_of_isCompact_closure measurableSet_Ioo
      isCompact_closure_Ioo
  have hint := setIntegral_matchingMeasure_symmCell hN hy_per measurableSet_Ioo
    (Ioo_subset_symmCell hsub hRN) (fun _ ↦ (1 : ℝ))
  rw [setIntegral_const, smul_eq_mul, mul_one, ← hreal, Finset.sum_const, nsmul_eq_mul,
    mul_one, ← insidePeriodicLabels_def] at hint
  exact Nat.cast_injective hint

/-! ### 3. Remote Inside Deletion Bound -/

private lemma abs_q_ge_half_of_mem_Ioo {b c R U q : ℝ} {j : ℤ}
    (hsub : Ioo b c ⊆ Icc (-R) R) (hU : U ∈ Icc 0 1) (hy : (j : ℝ) + U + q ∈ Ioo b c)
    (hfar : 2 * (R + 2) ≤ |(j : ℝ)|) :
    (1 / 2 : ℝ) * |(j : ℝ)| ≤ |q| := by
  have hy_bd : |(j : ℝ) + U + q| ≤ R := abs_le.mpr (hsub hy)
  have hU_bd : |U| ≤ 1 := abs_le.mpr ⟨by linarith [hU.1], hU.2⟩
  have htri : |(j : ℝ)| ≤ |(j : ℝ) + U + q| + |U| + |q| := by
    have h1 := abs_sub ((j : ℝ) + U + q) (U + q)
    rw [show (j : ℝ) + U + q - (U + q) = (j : ℝ) by ring] at h1
    linarith [abs_add_le U q]
  linarith

theorem insidePeriodicLabels_abs_gt_imp {N : ℕ} (hN : 1 ≤ N) {b c R U : ℝ}
    (hsub : Ioo b c ⊆ Icc (-R) R) (hU : U ∈ Icc 0 1) {q : ℤ → ℝ} {j : ℤ}
    (hj : j ∈ insidePeriodicLabels N (fun k ↦ (k : ℝ) + U + q k) b c)
    (hfar : 2 * (R + 2) ≤ |(j : ℝ)|) :
    (1 / 2 : ℝ) * |(j : ℝ)| ≤ |q j| := by
  rw [mem_insidePeriodicLabels] at hj
  have hjN : 2 * |(j : ℝ)| ≤ (N : ℝ) := by
    have h1 := mem_centeredBlock_abs_le hj.1
    exact_mod_cast (by omega : 2 * |j| ≤ (N : ℤ))
  obtain ⟨m, hm⟩ := exists_int_sub_wrapSymm hN ((j : ℝ) + U + q j)
  have hwrap_bd : |(j : ℝ) + U + q j + (m : ℝ) * (N : ℝ)| ≤ R := by
    rw [← hm]; exact abs_le.mpr (hsub hj.2)
  have hU_bd : |U| ≤ 1 := abs_le.mpr ⟨by linarith [hU.1], hU.2⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Int.cast_zero, zero_mul, add_zero] at hwrap_bd
    have htri : |(j : ℝ)| ≤ |(j : ℝ) + U + q j| + |U| + |q j| := by
      have h1 := abs_sub ((j : ℝ) + U + q j) (U + q j)
      rw [show (j : ℝ) + U + q j - (U + q j) = (j : ℝ) by ring] at h1
      linarith [abs_add_le U (q j)]
    linarith
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hmN : 2 * |(j : ℝ)| ≤ |(m : ℝ) * (N : ℝ)| := by
      rw [abs_mul, abs_of_pos hNpos]; nlinarith
    have htri : |(m : ℝ) * (N : ℝ)| ≤
        |(j : ℝ) + U + q j + (m : ℝ) * (N : ℝ)| + |(j : ℝ)| + |U| + |q j| := by
      have h1 := abs_sub ((j : ℝ) + U + q j + (m : ℝ) * (N : ℝ)) ((j : ℝ) + U + q j)
      rw [show (j : ℝ) + U + q j + (m : ℝ) * (N : ℝ) - ((j : ℝ) + U + q j) =
        (m : ℝ) * (N : ℝ) by ring] at h1
      linarith [abs_add_le ((j : ℝ) + U) (q j), abs_add_le (j : ℝ) U]
    linarith

theorem insideLineLabels_abs_gt_imp {b c R U : ℝ} (hsub : Ioo b c ⊆ Icc (-R) R)
    (hU : U ∈ Icc 0 1) {q : ℤ → ℝ} {j : ℤ}
    (hj : j ∈ insideLineLabels (fun k ↦ (k : ℝ) + U + q k) b c)
    (hfar : 2 * (R + 2) ≤ |(j : ℝ)|) :
    (1 / 2 : ℝ) * |(j : ℝ)| ≤ |q j| :=
  abs_q_ge_half_of_mem_Ioo hsub hU (mem_of_mem_insideLineLabels hj) hfar

private lemma measureReal_half_abs_le_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℝ} (_hK : 0 ≤ K) {g : Ω → ℝ}
    (hg_sq : Integrable (fun ω ↦ (g ω) ^ 2) P) (hg_bd : ∫ ω, (g ω) ^ 2 ∂P ≤ K) {j : ℤ}
    (hj : j ≠ 0) :
    P.real {ω | (1 / 2 : ℝ) * |(j : ℝ)| ≤ |g ω|} ≤ 4 * K * |(j : ℝ)| ^ (-2 : ℝ) := by
  have hj_pos : (0 : ℝ) < |(j : ℝ)| := by exact_mod_cast abs_pos.mpr hj
  have hsub : {ω | (1 / 2 : ℝ) * |(j : ℝ)| ≤ |g ω|} ⊆
      {ω | |(j : ℝ)| ^ 2 / 4 ≤ (g ω) ^ 2} := fun ω hω ↦ by
    change (1 / 2 : ℝ) * |(j : ℝ)| ≤ |g ω| at hω
    change |(j : ℝ)| ^ 2 / 4 ≤ (g ω) ^ 2
    have hsq : ((1 / 2 : ℝ) * |(j : ℝ)|) ^ 2 ≤ (|g ω|) ^ 2 := by nlinarith [abs_nonneg (g ω)]
    rw [sq_abs] at hsq
    linarith
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (g ω))
    hg_sq (|(j : ℝ)| ^ 2 / 4)
  have hm_le : P.real {ω | |(j : ℝ)| ^ 2 / 4 ≤ (g ω) ^ 2} ≤ 4 * K / |(j : ℝ)| ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine (measureReal_mono hsub).trans (hm_le.trans_eq ?_)
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hj_pos.le, Real.rpow_natCast]
  ring

theorem integral_card_insidePeriodicLabels_filter_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {b c R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hsub : Ioo b c ⊆ Icc (-R) R) {N : ℕ} (hN : 1 ≤ N) {M : ℕ}
    (hM_far : 2 * (R + 2) ≤ (M : ℝ)) {U : Ω → ℝ} (hU : Measurable U)
    (hU_mem : ∀ ω, U ω ∈ Icc 0 1) {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) P)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂P ≤ K) :
    ∫ ω, (((insidePeriodicLabels N (fun k ↦ (k : ℝ) + U ω + q k ω) b c).filter
      (fun j ↦ (M : ℤ) < |j|)).card : ℝ) ∂P ≤ 8 * K / (M : ℝ) ∧
    P.real {ω | ∃ j ∈ insidePeriodicLabels N (fun k ↦ (k : ℝ) + U ω + q k ω) b c,
      (M : ℤ) < |j|} ≤ 8 * K / (M : ℝ) := by
  have hM1 : 1 ≤ M := by
    by_contra hlt
    have hM0 : M = 0 := by omega
    subst hM0; simp at hM_far; linarith [hR]
  let S_far : Finset ℤ := (centeredBlock N).filter (fun j : ℤ ↦ (M : ℤ) < |j|)
  let E : ℤ → Set Ω := fun j ↦ {ω | wrapSymm N ((j : ℝ) + U ω + q j ω) ∈ Ioo b c}
  have hEm : ∀ j : ℤ, MeasurableSet (E j) := fun j ↦
    measurableSet_Ioo.preimage ((measurable_wrapSymm N).comp
      ((measurable_const.add hU).add (hq j)))
  let F : Ω → ℝ := fun ω ↦
    (((insidePeriodicLabels N (fun k ↦ (k : ℝ) + U ω + q k ω) b c).filter
      (fun j ↦ (M : ℤ) < |j|)).card : ℝ)
  have hF_eq : ∀ ω : Ω, F ω = ∑ j ∈ S_far, (E j).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    dsimp [F, S_far]
    have hfilt : (insidePeriodicLabels N (fun k ↦ (k : ℝ) + U ω + q k ω) b c).filter
        (fun j : ℤ ↦ (M : ℤ) < |j|) =
        ((centeredBlock N).filter (fun j : ℤ ↦ (M : ℤ) < |j|)).filter
          (fun j : ℤ ↦ wrapSymm N ((j : ℝ) + U ω + q j ω) ∈ Ioo b c) := by
      ext j; simp [mem_insidePeriodicLabels, and_assoc, and_comm]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    by_cases hj : wrapSymm N ((j : ℝ) + U ω + q j ω) ∈ Ioo b c
    · rw [indicator_of_mem (show ω ∈ E j from hj), ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    · rw [indicator_of_notMem (show ω ∉ E j from hj), ite_eq_right_iff.mpr fun h ↦ absurd h hj]
  have hInd_int : ∀ j ∈ S_far, Integrable ((E j).indicator (fun _ ↦ (1 : ℝ))) P := fun j _ ↦
    (integrable_indicator_iff (hEm j)).mpr integrableOn_const
  have hF_int : Integrable F P := by
    rw [show F = fun ω ↦ ∑ j ∈ S_far, (E j).indicator (fun _ ↦ (1 : ℝ)) ω from funext hF_eq]
    exact integrable_finsetSum _ hInd_int
  have hF_int_eq : ∫ ω, F ω ∂P = ∑ j ∈ S_far, P.real (E j) := by
    simp_rw [hF_eq]
    rw [integral_finsetSum S_far hInd_int]
    exact Finset.sum_congr rfl fun j _ ↦ integral_indicator_one (hEm j)
  have hE_bd : ∀ j ∈ S_far, P.real (E j) ≤ 4 * K * |(j : ℝ)| ^ (-2 : ℝ) := fun j hj ↦ by
    have hj_cen : j ∈ centeredBlock N := (Finset.mem_filter.mp hj).1
    have hj_far : (M : ℤ) < |j| := (Finset.mem_filter.mp hj).2
    have hj_ne : j ≠ 0 := fun h0 ↦ by subst h0; simp at hj_far; omega
    have hj_farR : 2 * (R + 2) ≤ |(j : ℝ)| := by
      have : (M : ℝ) < |(j : ℝ)| := by exact_mod_cast hj_far
      linarith
    have hE_sub : E j ⊆ {ω | (1 / 2 : ℝ) * |(j : ℝ)| ≤ |q j ω|} := fun ω hω ↦
      insidePeriodicLabels_abs_gt_imp hN hsub (hU_mem ω) (q := fun k ↦ q k ω)
        (mem_insidePeriodicLabels.mpr ⟨hj_cen, hω⟩) hj_farR
    exact (measureReal_mono hE_sub).trans (measureReal_half_abs_le_sq hK (hq_sq j) (hq_bd j) hj_ne)
  have htail_sum : Summable fun j : ℤ ↦
      if (M : ℤ) < |j| then 4 * K * |(j : ℝ)| ^ (-2 : ℝ) else 0 := by
    simpa [mul_ite, mul_zero] using (summable_int_tail_rpow_neg one_lt_two M).mul_left (4 * K)
  have hint_le : ∫ ω, F ω ∂P ≤ 8 * K / (M : ℝ) := by
    rw [hF_int_eq]
    calc ∑ j ∈ S_far, P.real (E j)
        ≤ ∑ j ∈ S_far, if (M : ℤ) < |j| then 4 * K * |(j : ℝ)| ^ (-2 : ℝ) else 0 :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hj).2 h]
            exact hE_bd j hj
      _ ≤ ∑' j : ℤ, if (M : ℤ) < |j| then 4 * K * |(j : ℝ)| ^ (-2 : ℝ) else 0 :=
          htail_sum.sum_le_tsum S_far fun j _ ↦ by split_ifs <;> positivity
      _ = 4 * K * ∑' j : ℤ, (if (M : ℤ) < |j| then |(j : ℝ)| ^ (-2 : ℝ) else 0) := by
          rw [← tsum_mul_left]; congr 1; ext j; split_ifs <;> ring
      _ ≤ 4 * K * ((2 / (2 - 1 : ℝ)) * (M : ℝ) ^ (1 - (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (tsum_int_tail_rpow_neg_le one_lt_two hM1) (by positivity)
      _ = 8 * K / (M : ℝ) := by
          have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
          rw [show (1 - (2 : ℝ)) = -(1 : ℝ) by norm_num, Real.rpow_neg hMpos.le, Real.rpow_one]
          ring
  refine ⟨hint_le, ?_⟩
  have hsub_ev : {ω | ∃ j ∈ insidePeriodicLabels N (fun k ↦ (k : ℝ) + U ω + q k ω) b c,
      (M : ℤ) < |j|} ⊆ {ω | (1 : ℝ) ≤ F ω} := fun ω ⟨j, hj1, hj2⟩ ↦ by
    have hpos : 0 < ((insidePeriodicLabels N (fun k ↦ (k : ℝ) + U ω + q k ω) b c).filter
        (fun j ↦ (M : ℤ) < |j|)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj1, hj2⟩⟩
    change (1 : ℝ) ≤ F ω
    dsimp [F]
    exact_mod_cast Nat.succ_le_of_lt hpos
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ by
    dsimp [F]; positivity) hF_int 1
  rw [one_mul] at hmark
  exact (measureReal_mono hsub_ev).trans (hmark.trans hint_le)

theorem ae_tendsto_abs_atTop_of_sq_bd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℝ} (hK : 0 ≤ K) {U : Ω → ℝ}
    (hU_mem : ∀ ω, U ω ∈ Icc 0 1) {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) P)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂P ≤ K) :
    ∀ᵐ ω ∂P, Tendsto (fun j : ℤ ↦ |(j : ℝ) + U ω + q j ω|) cofinite atTop := by
  let E : ℕ → Set Ω := fun M ↦
    ⋃ j : ℤ, ⋃ (_ : ((M + 1 : ℕ) : ℤ) < |j|), {ω | (1 / 2 : ℝ) * |(j : ℝ)| ≤ |q j ω|}
  have hEm : ∀ M : ℕ, MeasurableSet (E M) := fun M ↦
    MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_le measurable_const (continuous_abs.measurable.comp (hq j))
  have hE_anti : Antitone E := fun M₁ M₂ hM ω hω ↦ by
    simp only [E, mem_iUnion, exists_prop] at hω ⊢
    obtain ⟨j, hj, hqω⟩ := hω
    exact ⟨j, by omega, hqω⟩
  have hE_le : ∀ M : ℕ, P (E M) ≤ ENNReal.ofReal (8 * K / (M + 1 : ℝ)) := fun M ↦ by
    have hM1 : 1 ≤ M + 1 := Nat.succ_pos M
    refine (measure_iUnion_le _).trans ?_
    have hterm : ∀ j : ℤ, P (⋃ (_ : ((M + 1 : ℕ) : ℤ) < |j|),
        {ω | (1 / 2 : ℝ) * |(j : ℝ)| ≤ |q j ω|}) ≤
        ENNReal.ofReal (if ((M + 1 : ℕ) : ℤ) < |j| then 4 * K * |(j : ℝ)| ^ (-2 : ℝ) else 0) :=
      fun j ↦ by
        by_cases hj : ((M + 1 : ℕ) : ℤ) < |j|
        · have hj_ne : j ≠ 0 := fun h0 ↦ by subst h0; simp at hj; omega
          simp only [iUnion_true, hj, ↓reduceIte]
          rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
          exact ENNReal.ofReal_le_ofReal (measureReal_half_abs_le_sq hK (hq_sq j) (hq_bd j) hj_ne)
        · simp only [hj, iUnion_of_empty, measure_empty, ↓reduceIte, ENNReal.ofReal_zero, le_rfl]
    refine (tsum_le_tsum hterm).trans ?_
    have hsum_maj : Summable fun j : ℤ ↦
        if ((M + 1 : ℕ) : ℤ) < |j| then 4 * K * |(j : ℝ)| ^ (-2 : ℝ) else 0 := by
      simpa [mul_ite, mul_zero] using
        (summable_int_tail_rpow_neg one_lt_two (M + 1)).mul_left (4 * K)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by split_ifs <;> positivity) hsum_maj]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht := mul_le_mul_of_nonneg_left
      (tsum_int_tail_rpow_neg_le one_lt_two hM1) (by positivity : 0 ≤ 4 * K)
    rw [show (∑' j : ℤ, if ((M + 1 : ℕ) : ℤ) < |j| then 4 * K * |(j : ℝ)| ^ (-2 : ℝ) else 0) =
        4 * K * ∑' j : ℤ, if ((M + 1 : ℕ) : ℤ) < |j| then |(j : ℝ)| ^ (-2 : ℝ) else 0 by
      rw [← tsum_mul_left]; congr 1; ext j; split_ifs <;> ring]
    refine ht.trans_eq ?_
    have hMp : (0 : ℝ) < (M + 1 : ℝ) := by positivity
    rw [Nat.cast_add, Nat.cast_one, show (1 - (2 : ℝ)) = -(1 : ℝ) by norm_num,
      Real.rpow_neg hMp.le, Real.rpow_one]
    ring
  have hlim_rhs : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (8 * K / (M + 1 : ℝ))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_const_nhds (x := 8 * K)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hinter_null : P (⋂ M : ℕ, E M) = 0 := by
    have ht := tendsto_measure_iInter_atTop (fun M ↦ (hEm M).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top P _⟩
    exact le_antisymm (le_of_tendsto_of_tendsto' ht hlim_rhs hE_le) bot_le
  have hae_not : ∀ᵐ ω ∂P, ω ∉ ⋂ M : ℕ, E M :=
    ae_iff.mpr (by rw [← hinter_null]; congr 1; ext ω; simp [mem_iInter])
  filter_upwards [hae_not] with ω hω
  simp only [mem_iInter, not_forall] at hω
  obtain ⟨M, hMω⟩ := hω
  have hq_small : ∀ j : ℤ, ((M + 1 : ℕ) : ℤ) < |j| → |q j ω| < (1 / 2 : ℝ) * |(j : ℝ)| := by
    intro j hj
    by_contra hge
    exact hMω (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, not_lt.mp hge⟩⟩)
  refine tendsto_atTop.mpr fun R ↦ ?_
  obtain ⟨J, hJ⟩ := exists_nat_ge (max (M + 1 : ℝ) (2 * (max R 0 + 2)))
  refine Filter.eventually_cofinite.mpr ((Finset.finite_toSet (Finset.Icc (-(J : ℤ)) J)).subset ?_)
  intro j hj
  rw [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  have hj_gt : (J : ℤ) < |j| := not_le.mp fun hle ↦ hnot (abs_le.mp hle)
  have hj_real : (J : ℝ) < |(j : ℝ)| := by exact_mod_cast hj_gt
  have hj_M : ((M + 1 : ℕ) : ℤ) < |j| := by
    have : ((M + 1 : ℕ) : ℝ) ≤ (J : ℝ) := by
      push_cast; exact (le_max_left _ _).trans hJ
    exact_mod_cast this.trans_lt hj_real
  have hqj := hq_small j hj_M
  have hU_bd : |U ω| ≤ 1 := abs_le.mpr ⟨by linarith [(hU_mem ω).1], (hU_mem ω).2⟩
  have htri : |(j : ℝ)| ≤ |(j : ℝ) + U ω + q j ω| + |U ω| + |q j ω| := by
    have h1 := abs_sub ((j : ℝ) + U ω + q j ω) (U ω + q j ω)
    rw [show (j : ℝ) + U ω + q j ω - (U ω + q j ω) = (j : ℝ) by ring] at h1
    linarith [abs_add_le (U ω) (q j ω)]
  have hR_le : R ≤ |(j : ℝ) + U ω + q j ω| := by
    have := (le_max_right (M + 1 : ℝ) (2 * (max R 0 + 2))).trans hJ
    linarith [le_max_left R 0]
  exact hj hR_le

theorem ae_finite_insideLineLabels {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b c K : ℝ} (hK : 0 ≤ K) {U : Ω → ℝ}
    (hU_mem : ∀ ω, U ω ∈ Icc 0 1) {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) P)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂P ≤ K) :
    ∀ᵐ ω ∂P, {j : ℤ | (j : ℝ) + U ω + q j ω ∈ Ioo b c}.Finite := by
  filter_upwards [ae_tendsto_abs_atTop_of_sq_bd hK hU_mem hq hq_sq hq_bd] with ω hω
  exact finite_labelSet_of_tendsto_abs hω (Metric.isBounded_Ioo b c)

theorem integral_card_insideLineLabels_filter_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {b c R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hsub : Ioo b c ⊆ Icc (-R) R) {M : ℕ} (hM_far : 2 * (R + 2) ≤ (M : ℝ)) {U : Ω → ℝ}
    (hU : Measurable U) (hU_mem : ∀ ω, U ω ∈ Icc 0 1) {q : ℤ → Ω → ℝ}
    (hq : ∀ j, Measurable (q j)) (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) P)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂P ≤ K) :
    ∫ ω, (((insideLineLabels (fun k ↦ (k : ℝ) + U ω + q k ω) b c).filter
      (fun j ↦ (M : ℤ) < |j|)).card : ℝ) ∂P ≤ 8 * K / (M : ℝ) ∧
    P.real {ω | ∃ j ∈ insideLineLabels (fun k ↦ (k : ℝ) + U ω + q k ω) b c,
      (M : ℤ) < |j|} ≤ 8 * K / (M : ℝ) := by
  have hM1 : 1 ≤ M := by
    by_contra hlt
    have hM0 : M = 0 := by omega
    subst hM0; simp at hM_far; linarith [hR]
  let E : ℤ → Set Ω := fun j ↦ {ω | (j : ℝ) + U ω + q j ω ∈ Ioo b c}
  have hEm : ∀ j : ℤ, MeasurableSet (E j) := fun j ↦
    measurableSet_Ioo.preimage ((measurable_const.add hU).add (hq j))
  let term : ℤ → Ω → ℝ≥0∞ := fun j ω ↦
    if (M : ℤ) < |j| then (E j).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω else 0
  have htm : ∀ j : ℤ, Measurable (term j) := fun j ↦ by
    by_cases hj : (M : ℤ) < |j|
    · simp only [term, hj, ↓reduceIte]
      exact measurable_const.indicator (hEm j)
    · simp only [term, hj, ↓reduceIte]
      exact measurable_const
  let G : Ω → ℝ := fun ω ↦ (∑' j : ℤ, term j ω).toReal
  have hGm : Measurable G := (Measurable.tsum htm).ennreal_toReal
  let F : Ω → ℝ := fun ω ↦
    (((insideLineLabels (fun k ↦ (k : ℝ) + U ω + q k ω) b c).filter
      (fun j ↦ (M : ℤ) < |j|)).card : ℝ)
  have hae_fin := ae_finite_insideLineLabels (b := b) (c := c) hK hU_mem hq hq_sq hq_bd
  have hF_ofReal : ∀ᵐ ω ∂P, ENNReal.ofReal (F ω) = ∑' j : ℤ, term j ω := by
    filter_upwards [hae_fin] with ω hω
    let S := (insideLineLabels (fun k ↦ (k : ℝ) + U ω + q k ω) b c).filter
      (fun j ↦ (M : ℤ) < |j|)
    have htsum : ∑' j : ℤ, term j ω = ∑ j ∈ S, (1 : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := S) (fun j hj ↦ by
        have hnot : ¬ (ω ∈ E j ∧ (M : ℤ) < |j|) := by
          simpa [S, E, mem_insideLineLabels hω] using hj
        dsimp only [term]
        by_cases hgt : (M : ℤ) < |j|
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
            indicator_of_notMem fun hmem ↦ hnot ⟨hmem, hgt⟩]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h hgt)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : ω ∈ E j ∧ (M : ℤ) < |j| := by
        simpa [S, E, mem_insideLineLabels hω] using hj
      dsimp only [term]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj'.2 h, indicator_of_mem hj'.1]
    rw [htsum, Finset.sum_const, nsmul_eq_mul, mul_one, ← ENNReal.ofReal_natCast]
  have hF_ae_G : F =ᵐ[P] G := hF_ofReal.mono fun ω hω ↦ by
    dsimp [G]
    rw [← hω, ENNReal.toReal_ofReal (by dsimp [F]; positivity)]
  have hsum_maj : Summable fun j : ℤ ↦
      if (M : ℤ) < |j| then 4 * K * |(j : ℝ)| ^ (-2 : ℝ) else 0 := by
    simpa [mul_ite, mul_zero] using (summable_int_tail_rpow_neg one_lt_two M).mul_left (4 * K)
  have htsum_bd : ∑' j : ℤ, (if (M : ℤ) < |j| then 4 * K * |(j : ℝ)| ^ (-2 : ℝ) else 0) ≤
      8 * K / (M : ℝ) := by
    rw [show (∑' j : ℤ, if (M : ℤ) < |j| then 4 * K * |(j : ℝ)| ^ (-2 : ℝ) else 0) =
        4 * K * ∑' j : ℤ, (if (M : ℤ) < |j| then |(j : ℝ)| ^ (-2 : ℝ) else 0) by
      rw [← tsum_mul_left]; congr 1; ext j; split_ifs <;> ring]
    refine (mul_le_mul_of_nonneg_left (tsum_int_tail_rpow_neg_le one_lt_two hM1)
      (by positivity)).trans_eq ?_
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    rw [show (1 - (2 : ℝ)) = -(1 : ℝ) by norm_num, Real.rpow_neg hMpos.le, Real.rpow_one]
    ring
  have hlin_bd : ∫⁻ ω, ENNReal.ofReal (F ω) ∂P ≤ ENNReal.ofReal (8 * K / (M : ℝ)) := by
    rw [lintegral_congr_ae hF_ofReal, lintegral_tsum fun j ↦ (htm j).aemeasurable]
    have hterm_le : ∀ j : ℤ, ∫⁻ ω, term j ω ∂P ≤
        ENNReal.ofReal (if (M : ℤ) < |j| then 4 * K * |(j : ℝ)| ^ (-2 : ℝ) else 0) :=
      fun j ↦ by
        by_cases hj : (M : ℤ) < |j|
        · have hj_ne : j ≠ 0 := fun h0 ↦ by subst h0; simp at hj; omega
          have hj_far : 2 * (R + 2) ≤ |(j : ℝ)| := by
            have : (M : ℝ) < |(j : ℝ)| := by exact_mod_cast hj
            linarith
          have hE_sub : E j ⊆ {ω | (1 / 2 : ℝ) * |(j : ℝ)| ≤ |q j ω|} := fun ω hω ↦
            abs_q_ge_half_of_mem_Ioo hsub (hU_mem ω) hω hj_far
          simp only [term, hj, ↓reduceIte, lintegral_indicator (hEm j), setLIntegral_one]
          rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def]
          exact ENNReal.ofReal_le_ofReal ((measureReal_mono hE_sub).trans
            (measureReal_half_abs_le_sq hK (hq_sq j) (hq_bd j) hj_ne))
        · simp [term, hj]
    refine (tsum_le_tsum hterm_le).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by split_ifs <;> positivity) hsum_maj]
    exact ENNReal.ofReal_le_ofReal htsum_bd
  have hF_meas : AEStronglyMeasurable F P := hGm.aestronglyMeasurable.congr hF_ae_G.symm
  have hF_int : Integrable F P :=
    ⟨hF_meas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ by
      dsimp [F]; positivity)).mpr (hlin_bd.trans_lt ENNReal.ofReal_lt_top)⟩
  have hint_le : ∫ ω, F ω ∂P ≤ 8 * K / (M : ℝ) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ by dsimp [F]; positivity) hF_meas]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin_bd
  refine ⟨hint_le, ?_⟩
  have hsub_ev : {ω | ∃ j ∈ insideLineLabels (fun k ↦ (k : ℝ) + U ω + q k ω) b c,
      (M : ℤ) < |j|} ⊆ {ω | (1 : ℝ) ≤ F ω} := fun ω ⟨j, hj1, hj2⟩ ↦ by
    have hpos : 0 < ((insideLineLabels (fun k ↦ (k : ℝ) + U ω + q k ω) b c).filter
        (fun j ↦ (M : ℤ) < |j|)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj1, hj2⟩⟩
    change (1 : ℝ) ≤ F ω
    dsimp [F]
    exact_mod_cast Nat.succ_le_of_lt hpos
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ by
    dsimp [F]; positivity) hF_int 1
  rw [one_mul] at hmark
  exact (measureReal_mono hsub_ev).trans (hmark.trans hint_le)

/-! ### 4. Exterior Potentials and Convergence in Probability
-/

/-- Periodic exterior relative potential $\Phi_N^{\mathrm{out}}$ obtained by deleting inside
labels $B_N$. -/
def deletedPeriodicPotential (a : ℝ) (N : ℕ) (U : ℝ) (q : ℤ → ℝ) (b c x x' : ℝ) : ℝ :=
  fullPeriodicPotential a N U q x x' -
    ∑ j ∈ insidePeriodicLabels N (fun k ↦ (k : ℝ) + U + q k) b c,
      deltaPeriodic a N x x' ((j : ℝ) + U + q j)

theorem deletedPeriodicPotential_def (a : ℝ) (N : ℕ) (U : ℝ) (q : ℤ → ℝ) (b c x x' : ℝ) :
    deletedPeriodicPotential a N U q b c x x' =
      fullPeriodicPotential a N U q x x' -
        ∑ j ∈ insidePeriodicLabels N (fun k ↦ (k : ℝ) + U + q k) b c,
          deltaPeriodic a N x x' ((j : ℝ) + U + q j) := by rfl

theorem continuous_deletedPeriodicPotential {a : ℝ} (ha0 : 0 < a) (N : ℕ) (U : ℝ)
    (q : ℤ → ℝ) (b c : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ deletedPeriodicPotential a N U q b c p.1 p.2 := by
  simp_rw [deletedPeriodicPotential_def, fullPeriodicPotential_def]
  exact (continuous_finsetSum _ fun j _ ↦ continuous_deltaPeriodic ha0 N _).sub
    (continuous_finsetSum _ fun j _ ↦ continuous_deltaPeriodic ha0 N _)

/-- Full-line exterior relative potential $\Phi^{\mathrm{out}}$ obtained by deleting inside
labels $B$. -/
def deletedLinePotential (a U : ℝ) (q : ℤ → ℝ) (b c x x' : ℝ) : ℝ :=
  fullLinePotential a U q x x' -
    ∑ j ∈ insideLineLabels (fun k ↦ (k : ℝ) + U + q k) b c,
      deltaLine a x x' ((j : ℝ) + U + q j)

theorem deletedLinePotential_def (a U : ℝ) (q : ℤ → ℝ) (b c x x' : ℝ) :
    deletedLinePotential a U q b c x x' =
      fullLinePotential a U q x x' -
        ∑ j ∈ insideLineLabels (fun k ↦ (k : ℝ) + U + q k) b c,
          deltaLine a x x' ((j : ℝ) + U + q j) := by rfl

theorem continuousOn_deletedLinePotential_of_summable {a : ℝ} (ha0 : 0 < a) {R : ℝ}
    (U : ℝ) (q : ℤ → ℝ) (b c : ℝ)
    (hq_sum : Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deletedLinePotential a U q b c p.1 p.2)
      (Icc (-R) R ×ˢ Icc (-R) R) := by
  simp_rw [deletedLinePotential_def]
  exact (continuousOn_fullLinePotential_of_summable ha0 U q hq_sum).sub
    (continuous_finsetSum _ fun j _ ↦ continuous_deltaLine ha0 _).continuousOn

theorem continuous_deletedLinePotential_of_summable {a : ℝ} (ha0 : 0 < a) (U : ℝ) (q : ℤ → ℝ)
    (b c : ℝ)
    (hq_sum : ∀ R : ℝ, 0 ≤ R →
      Summable fun j : ℤ ↦ rectSupNorm R (corrLine a ((j : ℝ) + U) (q j))) :
    Continuous fun p : ℝ × ℝ ↦ deletedLinePotential a U q b c p.1 p.2 := by
  simp_rw [deletedLinePotential_def]
  exact (continuous_fullLinePotential_of_summable ha0 U q hq_sum).sub
    (continuous_finsetSum _ fun j _ ↦ continuous_deltaLine ha0 _)

/-- Finite-volume exterior field $W_{N, \eta_N}(x)$ integrated against $\xi$ on
$C_N \setminus (b, c)$. -/
def finiteExteriorPotential (a : ℝ) (N : ℕ) (b c x₀ : ℝ) (ξ : CountingMeasure ℝ) (x : ℝ) : ℝ :=
  ∫ z in symmCell N \ Ioo b c, deltaPeriodic a N x x₀ z ∂(ξ : Measure ℝ)

theorem finiteExteriorPotential_def (a : ℝ) (N : ℕ) (b c x₀ : ℝ) (ξ : CountingMeasure ℝ)
    (x : ℝ) :
    finiteExteriorPotential a N b c x₀ ξ x =
      ∫ z in symmCell N \ Ioo b c, deltaPeriodic a N x x₀ z ∂(ξ : Measure ℝ) := by rfl

theorem finiteExteriorPotential_eq_setIntegral_restrict_compl (a : ℝ) (N : ℕ) (b c x₀ : ℝ)
    (ξ : CountingMeasure ℝ) (x : ℝ) :
    finiteExteriorPotential a N b c x₀ ξ x =
      ∫ z in symmCell N, deltaPeriodic a N x x₀ z
        ∂((ξ.restrict (Ioo b c)ᶜ : CountingMeasure ℝ) : Measure ℝ) := by
  rw [finiteExteriorPotential_def, CountingMeasure.toMeasure_restrict,
    Measure.restrict_restrict (measurableSet_symmCell N), Set.sdiff_eq]

theorem continuous_finiteExteriorPotential {a : ℝ} (ha0 : 0 < a) (N : ℕ) (b c x₀ : ℝ)
    (ξ : CountingMeasure ℝ) : Continuous (finiteExteriorPotential a N b c x₀ ξ) := by
  rw [continuous_iff_continuousAt]
  intro x
  let μ : Measure ℝ := (ξ : Measure ℝ).restrict (symmCell N \ Ioo b c)
  have hμ_fin : μ Set.univ < ∞ := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    refine (measure_mono (sdiff_subset.trans Ico_subset_Icc_self)).trans_lt ?_
    exact isCompact_Icc.measure_lt_top
  have : IsFiniteMeasure μ := ⟨hμ_fin⟩
  let K : Set (ℝ × ℝ) := Icc (x - 1) (x + 1) ×ˢ Icc (-((N : ℝ) / 2)) ((N : ℝ) / 2)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont_p : Continuous fun p : ℝ × ℝ ↦ deltaPeriodic a N p.1 x₀ p.2 := by
    simp_rw [deltaPeriodic_def]
    exact ((continuous_periodicKernel ha0 N).comp (continuous_fst.sub continuous_snd)).sub
      ((continuous_periodicKernel ha0 N).comp (continuous_const.sub continuous_snd))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont_p.continuousOn
  have hF_meas : ∀ x' : ℝ, AEStronglyMeasurable (fun z ↦ deltaPeriodic a N x' x₀ z) μ := fun x' ↦ by
    simp_rw [deltaPeriodic_def]
    exact (((continuous_periodicKernel ha0 N).comp (continuous_const.sub continuous_id)).sub
      ((continuous_periodicKernel ha0 N).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hbound : ∀ᶠ x' in 𝓝 x, ∀ᵐ z ∂μ, ‖deltaPeriodic a N x' x₀ z‖ ≤ C := by
    filter_upwards [Icc_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)] with x' hx'
    refine ae_restrict_of_forall_mem (measurableSet_symmCell N |>.diff measurableSet_Ioo)
      fun z hz ↦ ?_
    have hz_Icc : z ∈ Icc (-((N : ℝ) / 2)) ((N : ℝ) / 2) := Ico_subset_Icc_self hz.1
    exact hC (x', z) ⟨hx', hz_Icc⟩
  have hcont_z : ∀ᵐ z ∂μ, ContinuousAt (fun x' ↦ deltaPeriodic a N x' x₀ z) x :=
    ae_of_all _ fun z ↦ by
      have hcz : Continuous fun x' ↦ deltaPeriodic a N x' x₀ z := by
        simp_rw [deltaPeriodic_def]
        exact ((continuous_periodicKernel ha0 N).comp
          (continuous_id.sub continuous_const)).sub continuous_const
      exact hcz.continuousAt
  exact (continuousAt_of_dominated (Eventually.of_forall hF_meas) hbound
    (integrable_const C) hcont_z).congr (Eventually.of_forall fun x' ↦
      (finiteExteriorPotential_def a N b c x₀ ξ x').symm)

theorem finiteExteriorPotential_eq_deletedPeriodicPotential (a : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (U : ℝ) {q : ℤ → ℝ} (hq_per : ∀ j : ℤ, q (j + (N : ℤ)) = q j) (b c x₀ x : ℝ) :
    finiteExteriorPotential a N b c x₀ (matchingMeasure (fun k ↦ (k : ℝ) + U + q k)) x =
      deletedPeriodicPotential a N U q b c x x₀ := by
  classical
  let y : ℤ → ℝ := fun k ↦ (k : ℝ) + U + q k
  have hy_per : ∀ j : ℤ, y (j + (N : ℤ)) = y j + (N : ℝ) := fun j ↦ by
    dsimp [y]; rw [hq_per j]; push_cast; ring
  have hfilt : (centeredBlock N).filter (fun j ↦ wrapSymm N (y j) ∈ symmCell N \ Ioo b c) =
      centeredBlock N \ insidePeriodicLabels N y b c := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_insidePeriodicLabels, Set.mem_sdiff]
    constructor
    · rintro ⟨hj, _, hnot⟩; exact ⟨hj, fun hc ↦ hnot hc.2⟩
    · rintro ⟨hj, hnot⟩; exact ⟨hj, wrapSymm_mem_symmCell hN (y j), fun hc ↦ hnot ⟨hj, hc⟩⟩
  rw [finiteExteriorPotential_def,
    setIntegral_matchingMeasure_symmCell hN hy_per
      ((measurableSet_symmCell N).diff measurableSet_Ioo) sdiff_subset
      (deltaPeriodic a N x x₀),
    hfilt]
  have hcongr : ∑ j ∈ centeredBlock N \ insidePeriodicLabels N y b c,
        deltaPeriodic a N x x₀ (wrapSymm N (y j)) =
      ∑ j ∈ centeredBlock N \ insidePeriodicLabels N y b c, deltaPeriodic a N x x₀ (y j) :=
    Finset.sum_congr rfl fun j _ ↦ deltaPeriodic_wrapSymm hN x x₀ (y j)
  have hs := Finset.sum_sdiff (f := fun j ↦ deltaPeriodic a N x x₀ (y j))
    (show insidePeriodicLabels N y b c ⊆ centeredBlock N from
      insidePeriodicLabels_def N y b c ▸ Finset.filter_subset _ (centeredBlock N))
  rw [hcongr, eq_sub_of_add_eq hs, deletedPeriodicPotential_def, fullPeriodicPotential_def]

private lemma tendsto_rectSupNorm_deltaPeriodic_sub_deltaLine {a R : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hR : 0 ≤ R) {N_seq : ℕ → ℕ} (hN_seq : Tendsto N_seq atTop atTop)
    {y_seq : ℕ → ℝ} {y : ℝ} (hy : Tendsto y_seq atTop (𝓝 y)) :
    Tendsto (fun k ↦ rectSupNorm R (fun x x' ↦
      deltaPeriodic a (N_seq k) x x' (y_seq k) - deltaLine a x x' y)) atTop (𝓝 0) := by
  set L₀ : ℝ := R + |y| + 2
  have hL₀ : 0 < L₀ := by positivity
  have hy_bd : ∀ᶠ k in atTop, |y_seq k - y| ≤ 1 :=
    (Metric.tendsto_nhds.mp hy 1 one_pos).mono fun k h ↦ (Real.dist_eq _ _ ▸ h).le
  have hN_large : ∀ᶠ k : ℕ in atTop, 4 * L₀ ≤ (N_seq k : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hN_seq).eventually (eventually_ge_atTop (4 * L₀))
  have h_pt : ∀ᶠ k : ℕ in atTop, rectSupNorm R (fun x x' ↦
      deltaPeriodic a (N_seq k) x x' (y_seq k) - deltaLine a x x' y) ≤
      2 * kernelBoundConst a * L₀ ^ 2 * (N_seq k : ℝ) ^ (a - 2) + 2 * |y_seq k - y| ^ a := by
    filter_upwards [hy_bd, hN_large] with k hyk hLk
    refine rectSupNorm_le (by have := kernelBoundConst_pos (a := a); positivity)
      fun x hx x' hx' ↦ ?_
    have hy_abs : |y_seq k| ≤ |y| + 1 := by
      rw [show y_seq k = y + (y_seq k - y) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have hloc1 := periodicKernel_sub_zero_sub_lineKernel_le ha0 ha1 hL₀ hLk
      ((abs_sub x (y_seq k)).trans (add_le_add (abs_le.mpr hx) hy_abs |>.trans
        (by dsimp [L₀]; linarith)))
    have hloc2 := periodicKernel_sub_zero_sub_lineKernel_le ha0 ha1 hL₀ hLk
      ((abs_sub x' (y_seq k)).trans (add_le_add (abs_le.mpr hx') hy_abs |>.trans
        (by dsimp [L₀]; linarith)))
    have hline1 := lineKernel_sub_le_abs_rpow ha0 ha1 (x - y_seq k) (x - y)
    have hline2 := lineKernel_sub_le_abs_rpow ha0 ha1 (x' - y_seq k) (x' - y)
    rw [show (x - y_seq k) - (x - y) = -(y_seq k - y) by ring, abs_neg] at hline1
    rw [show (x' - y_seq k) - (x' - y) = -(y_seq k - y) by ring, abs_neg] at hline2
    rw [deltaPeriodic_def, deltaLine_def]
    calc |(periodicKernel a (N_seq k) (x - y_seq k) -
            periodicKernel a (N_seq k) (x' - y_seq k)) -
            (lineKernel a (x - y) - lineKernel a (x' - y))|
        = |((periodicKernel a (N_seq k) (x - y_seq k) - periodicKernel a (N_seq k) 0 -
              lineKernel a (x - y_seq k)) -
              (periodicKernel a (N_seq k) (x' - y_seq k) - periodicKernel a (N_seq k) 0 -
                lineKernel a (x' - y_seq k))) +
            ((lineKernel a (x - y_seq k) - lineKernel a (x - y)) -
              (lineKernel a (x' - y_seq k) - lineKernel a (x' - y)))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
      _ ≤ _ := by linarith
  have h1 : Tendsto (fun k : ℕ ↦ 2 * kernelBoundConst a * L₀ ^ 2 * (N_seq k : ℝ) ^ (a - 2))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ (N_seq k : ℝ) ^ (a - 2)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(a - 2))).comp
        (tendsto_natCast_atTop_atTop.comp hN_seq)).congr fun k ↦ by
          dsimp [Function.comp_def]; rw [neg_neg]
    simpa using tendsto_const_nhds.mul ht
  have hcont : Continuous fun r : ℝ ↦ 2 * |r| ^ a :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr ha0.le)
  have h0_rpow : (2 : ℝ) * (0 : ℝ) ^ a = 0 := by rw [Real.zero_rpow ha0.ne', mul_zero]
  have h2_arg : Tendsto (fun k : ℕ ↦ y_seq k - y) atTop (𝓝 0) := by
    simpa [sub_self] using hy.sub (tendsto_const_nhds (x := y))
  have h2 : Tendsto (fun k : ℕ ↦ 2 * |y_seq k - y| ^ a) atTop (𝓝 0) := by
    simpa [Function.comp_def, h0_rpow] using (hcont.continuousAt.tendsto).comp h2_arg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h1.add h2) (Eventually.of_forall fun k ↦ rectSupNorm_nonneg R _) h_pt

private lemma integrable_rectSupNorm_fullPotential_diff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a R K : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hK : 0 ≤ K) {N : ℕ} (hN : 1 ≤ N) {U_N : Ω → ℝ} (hU_N : Measurable U_N)
    {q_N : ℤ → Ω → ℝ} (hq_N : ∀ j, Measurable (q_N j)) {U : Ω → ℝ} (hU : Measurable U)
    (hU_mem : ∀ ω, U ω ∈ Icc 0 1) {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hq_sq : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) P)
    (hq_bd : ∀ j, ∫ ω, (q j ω) ^ 2 ∂P ≤ K) :
    Integrable (fun ω ↦ rectSupNorm R (fun x x' ↦
      fullPeriodicPotential a N (U_N ω) (q_N · ω) x x' -
        fullLinePotential a (U ω) (q · ω) x x')) P := by
  have hae := ae_summable_rectSupNorm_corrLine ha0 ha1 hK hU hU_mem hq hq_sq hq_bd
  let M_lin : ℕ := ⌈16 * (R + 2)⌉₊
  have hM_far : 16 * (R + 2) ≤ (M_lin : ℝ) := Nat.le_ceil _
  have h_tail_int := integrable_lineCorrectionTail ha0 ha1 hR hK hM_far hU hU_mem hq hq_sq hq_bd
  have hm_fin_corr : ∀ (s : Finset ℤ) (x x' : ℝ),
      Measurable fun ω ↦ ∑ j ∈ s, corrLine a ((j : ℝ) + U ω) (q j ω) x x' := fun s x x' ↦ by
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    simp_rw [corrLine_def, deltaLine_def, lineKernel_def]
    have hm : ∀ (c : ℝ) (g : Ω → ℝ), Measurable g → Measurable fun ω ↦ -|c - g ω| ^ a :=
      fun c g hg ↦ ((continuous_neg.comp ((continuous_abs).rpow_const
        (fun _ ↦ Or.inr ha0.le))).measurable).comp (measurable_const.sub hg)
    exact ((hm x _ ((measurable_const.add hU).add (hq j))).sub
      (hm x' _ ((measurable_const.add hU).add (hq j)))).sub
      ((hm x _ (measurable_const.add hU)).sub (hm x' _ (measurable_const.add hU)))
  let D : Ω → ℝ → ℝ → ℝ := fun ω x x' ↦
    fullPeriodicPotential a N (U_N ω) (q_N · ω) x x' - fullLinePotential a (U ω) (q · ω) x x'
  have hD_meas : AEStronglyMeasurable (fun ω ↦ rectSupNorm R (D ω)) P := by
    refine aestronglyMeasurable_rectSupNorm_of_ae_continuous (hae.mono fun ω hω ↦ ?_)
      fun x x' ↦ ?_
    · have hper : ContinuousOn
          (fun p : ℝ × ℝ ↦ fullPeriodicPotential a N (U_N ω) (q_N · ω) p.1 p.2)
          (Icc (-R) R ×ˢ Icc (-R) R) :=
        ((continuous_finsetSum (centeredBlock N) fun j _ ↦
          continuous_deltaPeriodic ha0 N ((j : ℝ) + U_N ω + q_N j ω)).continuousOn).congr
          fun p _ ↦ fullPeriodicPotential_def a N (U_N ω) (q_N · ω) p.1 p.2
      exact hper.sub (continuousOn_fullLinePotential_of_summable ha0 _ _ (hω R hR))
    · have hm_per : Measurable fun ω ↦ fullPeriodicPotential a N (U_N ω) (q_N · ω) x x' := by
        simp_rw [fullPeriodicPotential_def, deltaPeriodic_def]
        refine Finset.measurable_sum _ fun j _ ↦ ?_
        have hc := (continuous_periodicKernel ha0 N).measurable
        exact (hc.comp (measurable_const.sub ((measurable_const.add hU_N).add (hq_N j)))).sub
          (hc.comp (measurable_const.sub ((measurable_const.add hU_N).add (hq_N j))))
      have hm_tsum : AEMeasurable
          (fun ω ↦ ∑' j : ℤ, corrLine a ((j : ℝ) + U ω) (q j ω) x x') P := by
        refine (aestronglyMeasurable_of_tendsto_ae atTop (fun m : ℕ ↦
          (hm_fin_corr (Finset.Icc (-(m : ℤ)) (m : ℤ)) x x').aestronglyMeasurable)
          ?_).aemeasurable
        filter_upwards [hae] with ω hω
        set R' := max |x| |x'|
        have hx : x ∈ Icc (-R') R' :=
          ⟨by linarith [neg_abs_le x, le_max_left |x| |x'|],
            by linarith [le_abs_self x, le_max_left |x| |x'|]⟩
        have hx' : x' ∈ Icc (-R') R' :=
          ⟨by linarith [neg_abs_le x', le_max_right |x| |x'|],
            by linarith [le_abs_self x', le_max_right |x| |x'|]⟩
        exact tendsto_sum_Icc_of_summable
          (summable_corrLine_of_rectSupNorm (hω R' (by positivity)) hx hx' ha0)
      have hm_lin : AEMeasurable (fun ω ↦ fullLinePotential a (U ω) (q · ω) x x') P := by
        simp_rw [fullLinePotential_def]
        have hc := (continuous_periodicKernel ha0 1).measurable
        exact ((hc.comp (measurable_const.sub hU)).sub
          (hc.comp (measurable_const.sub hU))).aemeasurable.add hm_tsum
      exact hm_per.aemeasurable.sub hm_lin
  let s : Finset ℤ := Finset.Icc (-(M_lin : ℤ)) M_lin
  let C₀ : ℝ := (N : ℝ) * (kernelBoundConst a * (2 * R) ^ a) +
    kernelBoundConst a * (2 * R) ^ a + (s.card : ℝ) * (2 * (2 * R) ^ a)
  let Maj : Ω → ℝ := fun ω ↦ C₀ + ∑' j : ℤ,
    if (M_lin : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) else 0
  have hMaj_int : Integrable Maj P := (integrable_const C₀).add h_tail_int
  refine hMaj_int.mono' hD_meas ?_
  filter_upwards [hae] with ω hω
  have hωR := hω R hR
  rw [Real.norm_of_nonneg (rectSupNorm_nonneg R _)]
  refine rectSupNorm_le (by
    have := kernelBoundConst_pos (a := a)
    have htail_nn : 0 ≤ ∑' j : ℤ,
        if (M_lin : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) else 0 :=
      tsum_nonneg fun j ↦ by split_ifs <;> [exact rectSupNorm_nonneg _ _; exact le_rfl]
    have hC0 : 0 ≤ C₀ := by dsimp [C₀]; positivity
    linarith) fun x hx x' hx' ↦ ?_
  have hper_bd : |fullPeriodicPotential a N (U_N ω) (q_N · ω) x x'| ≤
      (N : ℝ) * (kernelBoundConst a * (2 * R) ^ a) := by
    rw [fullPeriodicPotential_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
      (abs_le_rectSupNorm (continuous_deltaPeriodic ha0 N _).continuousOn hx hx').trans
        (rectSupNorm_deltaPeriodic_le ha0 ha1 hN hR _)).trans_eq ?_)
    rw [Finset.sum_const, card_centeredBlock, nsmul_eq_mul]
  have hp1_bd : |periodicKernel a 1 (x - U ω) - periodicKernel a 1 (x' - U ω)| ≤
      kernelBoundConst a * (2 * R) ^ a := by
    refine (periodicKernel_sub_le_abs_rpow ha0 ha1 le_rfl _ _).trans ?_
    rw [show (x - U ω) - (x' - U ω) = x - x' by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hx.1, hx'.2], by linarith [hx.2, hx'.1]⟩) ha0.le)
      kernelBoundConst_pos.le
  have hxs := summable_corrLine_of_rectSupNorm hωR hx hx' ha0
  have hsplit := hxs.sum_add_tsum_compl (s := s)
  have hfin_bd : |∑ j ∈ s, corrLine a ((j : ℝ) + U ω) (q j ω) x x'| ≤
      (s.card : ℝ) * (2 * (2 * R) ^ a) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
      (abs_le_rectSupNorm (continuous_corrLine ha0 _ _).continuousOn hx hx').trans
        (rectSupNorm_corrLine_le ha0 ha1 hR _ _)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hnorm : Summable fun j : ↑(↑s : Set ℤ)ᶜ ↦ ‖corrLine a ((j : ℝ) + U ω) (q j ω) x x'‖ :=
    (hxs.norm.subtype _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ le_rfl)
  have htail_bd : |∑' j : ↑(↑s : Set ℤ)ᶜ, corrLine a ((j : ℝ) + U ω) (q j ω) x x'| ≤
      ∑' j : ℤ, if (M_lin : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω))
        else 0 := by
    have htsum_eq : ∑' j : ℤ,
        (if (M_lin : ℤ) < |j| then rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)) else 0) =
        ∑' j : ↑(↑s : Set ℤ)ᶜ, rectSupNorm R (corrLine a ((j.1 : ℝ) + U ω) (q j.1 ω)) := by
      rw [tsum_subtype (↑s : Set ℤ)ᶜ
        (fun j ↦ rectSupNorm R (corrLine a ((j : ℝ) + U ω) (q j ω)))]
      congr 1; ext j
      simp only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe, s, Finset.mem_Icc]
      by_cases h : (M_lin : ℤ) < |j|
      · have hnot : ¬ (-(M_lin : ℤ) ≤ j ∧ j ≤ (M_lin : ℤ)) := fun hc ↦ (abs_le.mpr hc).not_gt h
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, ite_eq_left_iff.mpr fun hc ↦ absurd hnot hc]
      · have hle : -(M_lin : ℤ) ≤ j ∧ j ≤ (M_lin : ℤ) := abs_le.mp (le_of_not_gt h)
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
          ite_eq_right_iff.mpr fun hc ↦ absurd hle hc]
    rw [htsum_eq, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun j ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le_rectSupNorm (continuous_corrLine ha0 _ _).continuousOn hx hx')
      (hωR.subtype _))
  rw [fullLinePotential_def, ← hsplit]
  have h1 := abs_sub (fullPeriodicPotential a N (U_N ω) (q_N · ω) x x')
    (periodicKernel a 1 (x - U ω) - periodicKernel a 1 (x' - U ω) +
      (∑ j ∈ s, corrLine a ((j : ℝ) + U ω) (q j ω) x x' +
        ∑' j : ↑(↑s : Set ℤ)ᶜ, corrLine a ((j : ℝ) + U ω) (q j ω) x x'))
  have h2 := abs_add_le (periodicKernel a 1 (x - U ω) - periodicKernel a 1 (x' - U ω))
    (∑ j ∈ s, corrLine a ((j : ℝ) + U ω) (q j ω) x x' +
      ∑' j : ↑(↑s : Set ℤ)ᶜ, corrLine a ((j : ℝ) + U ω) (q j ω) x x')
  have h3 := abs_add_le (∑ j ∈ s, corrLine a ((j : ℝ) + U ω) (q j ω) x x')
    (∑' j : ↑(↑s : Set ℤ)ᶜ, corrLine a ((j : ℝ) + U ω) (q j ω) x x')
  dsimp [Maj, C₀]; linarith

/-- Uniform convergence in probability of the deleted periodic exterior potential
$\Phi_{N_k}^{\mathrm{out}}$ to $\Phi^{\mathrm{out}}$ on $[-R, R]^2$. -/
theorem tendsto_inProb_rectSupNorm_deletedPotential {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a R K b c : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hsub : Ioo b c ⊆ Icc (-R) R) {N_seq : ℕ → ℕ}
    (hN_seq : Tendsto N_seq atTop atTop) {U_seq : ℕ → Ω → ℝ}
    (hU_meas : ∀ k, Measurable (U_seq k)) (hU_mem : ∀ k ω, U_seq k ω ∈ Icc 0 1)
    {q_seq : ℕ → ℤ → Ω → ℝ} (hq_meas : ∀ k j, Measurable (q_seq k j))
    (hq_sq : ∀ k j, Integrable (fun ω ↦ (q_seq k j ω) ^ 2) P)
    (hq_bd : ∀ k j, ∫ ω, (q_seq k j ω) ^ 2 ∂P ≤ K) {U : Ω → ℝ} (hU : Measurable U)
    (hU_lim_mem : ∀ ω, U ω ∈ Icc 0 1) {q : ℤ → Ω → ℝ} (hq : ∀ j, Measurable (q j))
    (hU_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k ↦ U_seq k ω) atTop (𝓝 (U ω)))
    (hq_tendsto : ∀ j : ℤ, ∀ᵐ ω ∂P, Tendsto (fun k ↦ q_seq k j ω) atTop (𝓝 (q j ω)))
    (hb_ne : ∀ᵐ ω ∂P,
      (matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω) : Measure ℝ) {b} = 0)
    (hc_ne : ∀ᵐ ω ∂P,
      (matchingMeasure (fun j : ℤ ↦ (j : ℝ) + U ω + q j ω) : Measure ℝ) {c} = 0) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ P.real {ω | ε < rectSupNorm R (fun x x' ↦
        deletedPeriodicPotential a (N_seq k) (U_seq k ω) (q_seq k · ω) b c x x' -
          deletedLinePotential a (U ω) (q · ω) b c x x')}) atTop (𝓝 0) := by
  intro ε hε
  have hq_lim_mom : ∀ j, Integrable (fun ω ↦ (q j ω) ^ 2) P ∧ ∫ ω, (q j ω) ^ 2 ∂P ≤ K :=
    fun j ↦ integrable_sq_and_bound_of_ae_tendsto hK (fun k ↦ hq_meas k j) (fun k ↦ hq_sq k j)
      (fun k ↦ hq_bd k j) (hq j) (hq_tendsto j)
  have hq_lim_sq := fun j ↦ (hq_lim_mom j).1
  have hq_lim_bd := fun j ↦ (hq_lim_mom j).2
  have hae_sum := ae_summable_rectSupNorm_corrLine ha0 ha1 hK hU hU_lim_mem hq hq_lim_sq hq_lim_bd
  have hae_abs := ae_tendsto_abs_atTop_of_sq_bd hK hU_lim_mem hq hq_lim_sq hq_lim_bd
  have hae_ne : ∀ᵐ ω ∂P, ∀ j : ℤ,
      (j : ℝ) + U ω + q j ω ≠ b ∧ (j : ℝ) + U ω + q j ω ≠ c := by
    filter_upwards [hae_abs, hb_ne, hc_ne] with ω hω hb hc
    rw [matchingMeasure_toMeasure hω, Measure.sum_apply _ (measurableSet_singleton b)] at hb
    rw [matchingMeasure_toMeasure hω, Measure.sum_apply _ (measurableSet_singleton c)] at hc
    rw [tsum_eq_zero_iff] at hb hc
    intro j
    have hjb := hb j
    have hjc := hc j
    rw [Measure.dirac_apply' _ (measurableSet_singleton b), indicator_apply_eq_zero] at hjb
    rw [Measure.dirac_apply' _ (measurableSet_singleton c), indicator_apply_eq_zero] at hjc
    exact ⟨fun heq ↦ one_ne_zero (hjb (by simp [heq])),
      fun heq ↦ one_ne_zero (hjc (by simp [heq]))⟩
  have hfull_lim := tendsto_integral_rectSupNorm_fullPotential_subseq ha0 ha1 hR hK hN_seq
    hU_meas hU_mem hq_meas hq_sq hq_bd hU hU_lim_mem hq hU_tendsto hq_tendsto
  rw [Metric.tendsto_nhds]
  intro δ hδ
  simp_rw [Real.dist_eq, sub_zero]
  set M : ℕ := max (⌈2 * (R + 2)⌉₊ + 1) (⌈48 * K / δ⌉₊ + 1)
  have hM_far : 2 * (R + 2) ≤ (M : ℝ) := by
    have h1 : 2 * (R + 2) ≤ (⌈2 * (R + 2)⌉₊ + 1 : ℕ) := by
      exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact h1.trans (by exact_mod_cast le_max_left _ _)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_δ : 8 * K / (M : ℝ) < δ / 6 := by
    have hlt : 48 * K / δ < (M : ℝ) := by
      have h1 : 48 * K / δ < (⌈48 * K / δ⌉₊ + 1 : ℕ) := by
        push_cast; linarith [Nat.le_ceil (48 * K / δ)]
      exact h1.trans_le (by exact_mod_cast le_max_right _ _)
    rw [div_lt_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 6)]
    have h1 := (div_lt_iff₀ hδ).mp hlt
    linarith
  let I_M : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  let y_seq : ℕ → ℤ → Ω → ℝ := fun k j ω ↦ (j : ℝ) + U_seq k ω + q_seq k j ω
  let y : ℤ → Ω → ℝ := fun j ω ↦ (j : ℝ) + U ω + q j ω
  let errTerm : ℕ → ℤ → Ω → ℝ := fun k j ω ↦
    rectSupNorm R (fun x x' ↦
      deltaPeriodic a (N_seq k) x x' (y_seq k j ω) - deltaLine a x x' (y j ω))
  let finErr : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ I_M, errTerm k j ω
  have herr_meas : ∀ k j, Measurable (errTerm k j) := fun k j ↦
    measurable_rectSupNorm_of_continuous (fun ω ↦
      (continuous_deltaPeriodic ha0 (N_seq k) _).sub (continuous_deltaLine ha0 _)|>.continuousOn)
      fun x x' ↦ by
        simp_rw [deltaPeriodic_def, deltaLine_def, lineKernel_def]
        have hcP := (continuous_periodicKernel ha0 (N_seq k)).measurable
        have hmL : ∀ (u : ℝ) (g : Ω → ℝ), Measurable g → Measurable fun ω ↦ -|u - g ω| ^ a :=
          fun u g hg ↦ ((continuous_neg.comp ((continuous_abs).rpow_const
            (fun _ ↦ Or.inr ha0.le))).measurable).comp (measurable_const.sub hg)
        exact ((hcP.comp (measurable_const.sub ((measurable_const.add (hU_meas k)).add
          (hq_meas k j)))).sub (hcP.comp (measurable_const.sub ((measurable_const.add
          (hU_meas k)).add (hq_meas k j))))).sub
          ((hmL x _ ((measurable_const.add hU).add (hq j))).sub
            (hmL x' _ ((measurable_const.add hU).add (hq j))))
  let C_err : ℝ := (I_M.card : ℝ) * (kernelBoundConst a * (2 * R) ^ a + (2 * R) ^ a)
  have hfin_bd : ∀ k, 1 ≤ N_seq k → ∀ ω, ‖finErr k ω‖ ≤ C_err := fun k hNk ω ↦ by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ rectSupNorm_nonneg R _)]
    refine (Finset.sum_le_sum fun j _ ↦ (rectSupNorm_sub_le
      (continuous_deltaPeriodic ha0 (N_seq k) _).continuousOn
      (continuous_deltaLine ha0 _).continuousOn).trans
      (add_le_add (rectSupNorm_deltaPeriodic_le ha0 ha1 hNk hR _)
        (rectSupNorm_deltaLine_le ha0 ha1 hR _))).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hae_y_I_M : ∀ᵐ ω ∂P, ∀ j ∈ I_M, Tendsto (fun k ↦ y_seq k j ω) atTop (𝓝 (y j ω)) := by
    have hae_q_I_M : ∀ᵐ ω ∂P, ∀ j ∈ I_M, Tendsto (fun k ↦ q_seq k j ω) atTop (𝓝 (q j ω)) :=
      (ae_ball_iff I_M.countable_toSet).mpr fun j _ ↦ hq_tendsto j
    filter_upwards [hU_tendsto, hae_q_I_M] with ω hωU hωq j hj
    exact ((tendsto_const_nhds.add hωU).add (hωq j hj))
  have hN_ge1 : ∀ᶠ k in atTop, 1 ≤ N_seq k := hN_seq.eventually (eventually_ge_atTop 1)
  have hfin_int_lim : Tendsto (fun k ↦ ∫ ω, finErr k ω ∂P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ∫ ω, (if 1 ≤ N_seq k then finErr k ω else 0) ∂P) atTop (𝓝 0) := by
      have ht := tendsto_integral_of_dominated_convergence (μ := P)
        (F := fun k ω ↦ if 1 ≤ N_seq k then finErr k ω else 0) (fun _ ↦ C_err)
        (fun k ↦ by
          split_ifs
          · exact (Finset.measurable_sum _ fun j _ ↦ herr_meas k j).aestronglyMeasurable
          · exact aestronglyMeasurable_const)
        (integrable_const _) (fun k ↦ Eventually.of_forall fun ω ↦ by
          split_ifs with hNk
          · exact hfin_bd k hNk ω
          · rw [norm_zero]; have := kernelBoundConst_pos (a := a); positivity)
        (by
          filter_upwards [hae_y_I_M] with ω hωy
          have ht_sum : Tendsto (fun k ↦ finErr k ω) atTop (𝓝 0) := by
            rw [show (0 : ℝ) = ∑ _ ∈ I_M, (0 : ℝ) by simp]
            exact tendsto_finsetSum _ fun j hj ↦
              tendsto_rectSupNorm_deltaPeriodic_sub_deltaLine ha0 ha1 hR hN_seq (hωy j hj)
          exact ht_sum.congr' (hN_ge1.mono fun k hNk ↦
            (ite_eq_left_iff.mpr fun h ↦ absurd hNk h).symm))
      simpa using ht
    exact h1.congr' (hN_ge1.mono fun k hNk ↦ by
      congr 1; ext ω; rw [ite_eq_left_iff.mpr fun h ↦ absurd hNk h])
  let E_mis : ℕ → Set Ω := fun k ↦
    ⋃ j ∈ I_M, {ω | ¬ (wrapSymm (N_seq k) (y_seq k j ω) ∈ Ioo b c ↔ y j ω ∈ Ioo b c)}
  have hae_mis : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ E_mis k := by
    filter_upwards [hae_y_I_M, hae_ne] with ω hωy hωne
    have hpt : ∀ j ∈ I_M, ∀ᶠ k in atTop,
        (wrapSymm (N_seq k) (y_seq k j ω) ∈ Ioo b c ↔ y j ω ∈ Ioo b c) := fun j hj ↦ by
      have hN_j : ∀ᶠ k in atTop, 2 * (|y j ω| + 2) < (N_seq k : ℝ) :=
        (tendsto_natCast_atTop_atTop.comp hN_seq).eventually (eventually_gt_atTop _)
      have hy_j : ∀ᶠ k in atTop, |y_seq k j ω - y j ω| < 1 :=
        (Metric.tendsto_nhds.mp (hωy j hj) 1 one_pos).mono fun k h ↦ Real.dist_eq _ _ ▸ h
      have hwrap_eq : ∀ᶠ k in atTop, wrapSymm (N_seq k) (y_seq k j ω) = y_seq k j ω := by
        filter_upwards [hN_j, hy_j, hN_ge1] with k hNk hyk hNk1
        refine wrapSymm_eq_self hNk1 (mem_symmCell.mpr ?_)
        have := abs_sub (y_seq k j ω) (y j ω)
        have := abs_le.mp (show |y_seq k j ω| ≤ |y j ω| + 1 by
          rw [show y_seq k j ω = y j ω + (y_seq k j ω - y j ω) by ring]
          exact (abs_add_le _ _).trans (by linarith))
        constructor <;> linarith
      by_cases hmem : y j ω ∈ Ioo b c
      · have hev_in : ∀ᶠ k in atTop, y_seq k j ω ∈ Ioo b c :=
          (hωy j hj).eventually (isOpen_Ioo.mem_nhds hmem)
        filter_upwards [hwrap_eq, hev_in] with k hwk hink
        rw [hwk]
        exact iff_of_true hink hmem
      · have hnot_mem : ∀ᶠ k in atTop, y_seq k j ω ∉ Ioo b c := by
          rcases lt_or_gt_of_ne (hωne j).1 with hb | hb
          · exact ((hωy j hj).eventually (isOpen_Iio.mem_nhds hb)).mono fun k hk h ↦
              (hk.not_ge h.1.le)
          · have hc : c < y j ω := by
              by_contra hle
              exact hmem ⟨hb, lt_of_le_of_ne (not_lt.mp hle) (hωne j).2⟩
            exact ((hωy j hj).eventually (isOpen_Ioi.mem_nhds hc)).mono fun k hk h ↦
              (hk.not_ge h.2.le)
        filter_upwards [hwrap_eq, hnot_mem] with k hwk hnk
        rw [hwk]
        exact iff_of_false hnk hmem
    have hfin_ev : ∀ s : Finset ℤ, (∀ j ∈ s, ∀ᶠ k in atTop,
        (wrapSymm (N_seq k) (y_seq k j ω) ∈ Ioo b c ↔ y j ω ∈ Ioo b c)) →
        ∀ᶠ k in atTop, ∀ j ∈ s,
          (wrapSymm (N_seq k) (y_seq k j ω) ∈ Ioo b c ↔ y j ω ∈ Ioo b c) := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; exact Eventually.of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
      | @insert a₀ s _ ih =>
        intro hs
        filter_upwards [hs a₀ (Finset.mem_insert_self a₀ s),
          ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)] with k ha₀ hsk j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        exacts [ha₀, hsk j hj']
    filter_upwards [hfin_ev I_M hpt] with k hk
    simp only [E_mis, mem_iUnion, mem_ofPred_eq, not_exists, not_not]
    exact hk
  have hmis_lim : Tendsto (fun k ↦ P.real (E_mis k)) atTop (𝓝 0) := by
    have hEm_meas : ∀ k, MeasurableSet (E_mis k) := fun k ↦
      MeasurableSet.biUnion I_M.countable_toSet fun j _ ↦ by
        let A : Set Ω := {ω | wrapSymm (N_seq k) (y_seq k j ω) ∈ Ioo b c}
        let B : Set Ω := {ω | y j ω ∈ Ioo b c}
        have hAm : MeasurableSet A := measurableSet_Ioo.preimage
          ((measurable_wrapSymm (N_seq k)).comp ((measurable_const.add (hU_meas k)).add
            (hq_meas k j)))
        have hBm : MeasurableSet B :=
          measurableSet_Ioo.preimage ((measurable_const.add hU).add (hq j))
        have heq : {ω | ¬ (wrapSymm (N_seq k) (y_seq k j ω) ∈ Ioo b c ↔ y j ω ∈ Ioo b c)} =
            (A \ B) ∪ (B \ A) := by
          ext ω; by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B
          · exact iff_of_false (fun h ↦ h (iff_of_true h1 h2)) (by simp [h1, h2])
          · exact iff_of_true (fun h ↦ h2 (h.mp h1)) (by simp [h1, h2])
          · exact iff_of_true (fun h ↦ h1 (h.mpr h2)) (by simp [h1, h2])
          · exact iff_of_false (fun h ↦ h (iff_of_false h1 h2)) (by simp [h1, h2])
        rw [heq]
        exact (hAm.diff hBm).union (hBm.diff hAm)
    have ht := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun k ω ↦ (E_mis k).indicator (fun _ ↦ (1 : ℝ)) ω) (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((integrable_indicator_iff (hEm_meas k)).mpr
        (integrableOn_const (measure_ne_top P _))).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) ω)]
        exact indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) ω)
      (hae_mis.mono fun ω hω ↦ tendsto_const_nhds.congr' (hω.mono fun k hk ↦
        (indicator_of_notMem hk (fun _ ↦ (1 : ℝ))).symm))
    rw [integral_zero] at ht
    exact ht.congr fun k ↦ integral_indicator_one (hEm_meas k)
  have hN_2M2 : ∀ᶠ k in atTop, 2 * M + 2 ≤ N_seq k :=
    hN_seq.eventually (eventually_ge_atTop (2 * M + 2))
  have hev_full : ∀ᶠ k in atTop,
      ∫ ω, rectSupNorm R (fun x x' ↦
        fullPeriodicPotential a (N_seq k) (U_seq k ω) (q_seq k · ω) x x' -
          fullLinePotential a (U ω) (q · ω) x x') ∂P < (ε / 2) * (δ / 6) := by
    have ht := (Metric.tendsto_nhds.mp hfull_lim) ((ε / 2) * (δ / 6)) (by positivity)
    filter_upwards [ht] with k hk
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ rectSupNorm_nonneg R _)] at hk
    exact hk
  have hev_fin : ∀ᶠ k in atTop, ∫ ω, finErr k ω ∂P < (ε / 2) * (δ / 6) := by
    have ht := (Metric.tendsto_nhds.mp hfin_int_lim) ((ε / 2) * (δ / 6)) (by positivity)
    filter_upwards [ht] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ rectSupNorm_nonneg R _)] at hk
    exact hk
  have hev_mis : ∀ᶠ k in atTop, P.real (E_mis k) < δ / 6 := by
    have ht := (Metric.tendsto_nhds.mp hmis_lim) (δ / 6) (by positivity)
    filter_upwards [ht] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hk
    exact hk
  filter_upwards [hN_ge1, hN_2M2, hev_full, hev_fin, hev_mis] with k hNk hN2M2 hk_full hk_fin hk_mis
  let diffFull : Ω → ℝ → ℝ → ℝ := fun ω x x' ↦
    fullPeriodicPotential a (N_seq k) (U_seq k ω) (q_seq k · ω) x x' -
      fullLinePotential a (U ω) (q · ω) x x'
  let diffDel : Ω → ℝ → ℝ → ℝ := fun ω x x' ↦
    deletedPeriodicPotential a (N_seq k) (U_seq k ω) (q_seq k · ω) b c x x' -
      deletedLinePotential a (U ω) (q · ω) b c x x'
  let E_full : Set Ω := {ω | ε / 2 ≤ rectSupNorm R (diffFull ω)}
  let E_fin : Set Ω := {ω | ε / 2 ≤ finErr k ω}
  let E_rem_per : Set Ω :=
    {ω | ∃ j ∈ insidePeriodicLabels (N_seq k) (y_seq k · ω) b c, (M : ℤ) < |j|}
  let E_rem_lin : Set Ω :=
    {ω | ∃ j ∈ insideLineLabels (y · ω) b c, (M : ℤ) < |j|}
  let Ω_good : Set Ω :=
    {ω | (∀ R' : ℝ, 0 ≤ R' →
        Summable fun j : ℤ ↦ rectSupNorm R' (corrLine a ((j : ℝ) + U ω) (q j ω))) ∧
      {j : ℤ | y j ω ∈ Ioo b c}.Finite ∧ ∀ j : ℤ, y j ω ≠ b ∧ y j ω ≠ c}
  have hΩ_good : P Ω_goodᶜ = 0 := by
    have hae_fin := ae_finite_insideLineLabels (b := b) (c := c) hK hU_lim_mem hq hq_lim_sq
      hq_lim_bd
    exact ae_iff.mp (hae_sum.and (hae_fin.and hae_ne))
  have hE_full_lt : P.real E_full < δ / 6 := by
    have hint := integrable_rectSupNorm_fullPotential_diff ha0 ha1 hR hK hNk (hU_meas k)
      (hq_meas k) hU hU_lim_mem hq hq_lim_sq hq_lim_bd
    have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ rectSupNorm_nonneg R _)
      hint (ε / 2)
    have hmul : (ε / 2) * P.real E_full < (ε / 2) * (δ / 6) := hmark.trans_lt hk_full
    exact lt_of_mul_lt_mul_left hmul (half_pos hε).le
  have hE_fin_lt : P.real E_fin < δ / 6 := by
    have hfin_int : Integrable (finErr k) P :=
      (integrable_const C_err).mono'
        (Finset.measurable_sum _ fun j _ ↦ herr_meas k j).aestronglyMeasurable
        (Eventually.of_forall (hfin_bd k hNk))
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ rectSupNorm_nonneg R _) hfin_int (ε / 2)
    have hmul : (ε / 2) * P.real E_fin < (ε / 2) * (δ / 6) := hmark.trans_lt hk_fin
    exact lt_of_mul_lt_mul_left hmul (half_pos hε).le
  have hE_rem_per_lt : P.real E_rem_per < δ / 6 :=
    (integral_card_insidePeriodicLabels_filter_le hR hK hsub hNk hM_far (hU_meas k) (hU_mem k)
      (hq_meas k) (hq_sq k) (hq_bd k)).2.trans_lt hM_δ
  have hE_rem_lin_lt : P.real E_rem_lin < δ / 6 :=
    (integral_card_insideLineLabels_filter_le hR hK hsub hM_far hU hU_lim_mem hq
      hq_lim_sq hq_lim_bd).2.trans_lt hM_δ
  have hsub_bad : {ω | ε < rectSupNorm R (diffDel ω)} ⊆
      E_full ∪ E_fin ∪ E_rem_per ∪ E_rem_lin ∪ E_mis k ∪ Ω_goodᶜ := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    have hω_good : ω ∈ Ω_good := not_not.mp h6
    have hfull_lt : rectSupNorm R (diffFull ω) < ε / 2 := not_le.mp h1
    have hfin_lt : finErr k ω < ε / 2 := not_le.mp h2
    have hB_eq : insidePeriodicLabels (N_seq k) (y_seq k · ω) b c =
        insideLineLabels (y · ω) b c := by
      ext j
      constructor
      · intro hj
        have hj_IM : j ∈ I_M := by
          dsimp only [I_M]; rw [Finset.mem_Icc, ← abs_le]
          by_contra hgt; exact h3 ⟨j, hj, not_le.mp hgt⟩
        rw [mem_insidePeriodicLabels] at hj
        have hmis_j : wrapSymm (N_seq k) (y_seq k j ω) ∈ Ioo b c ↔ y j ω ∈ Ioo b c := by
          by_contra hne; exact h5 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj_IM, hne⟩⟩)
        exact (mem_insideLineLabels hω_good.2.1).mpr (hmis_j.mp hj.2)
      · intro hj
        have hj_IM : j ∈ I_M := by
          dsimp only [I_M]; rw [Finset.mem_Icc, ← abs_le]
          by_contra hgt; exact h4 ⟨j, hj, not_le.mp hgt⟩
        have hyj : y j ω ∈ Ioo b c := (mem_insideLineLabels hω_good.2.1).mp hj
        have hmis_j : wrapSymm (N_seq k) (y_seq k j ω) ∈ Ioo b c ↔ y j ω ∈ Ioo b c := by
          by_contra hne; exact h5 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj_IM, hne⟩⟩)
        exact mem_insidePeriodicLabels.mpr
          ⟨Icc_subset_centeredBlock hN2M2 hj_IM, hmis_j.mpr hyj⟩
    have hB_sub : insideLineLabels (y · ω) b c ⊆ I_M := fun j hj ↦ by
      dsimp only [I_M]; rw [Finset.mem_Icc, ← abs_le]
      by_contra hgt; exact h4 ⟨j, hj, not_le.mp hgt⟩
    have hdiff_eq : diffDel ω = fun x x' ↦
        diffFull ω x x' -
          ∑ j ∈ insideLineLabels (y · ω) b c,
            (deltaPeriodic a (N_seq k) x x' (y_seq k j ω) - deltaLine a x x' (y j ω)) := by
      ext x x'
      dsimp [diffDel, diffFull]
      rw [deletedPeriodicPotential_def, deletedLinePotential_def, hB_eq, Finset.sum_sub_distrib]
      ring
    have hfull_cont : ContinuousOn (fun p : ℝ × ℝ ↦ diffFull ω p.1 p.2)
        (Icc (-R) R ×ˢ Icc (-R) R) := by
      have hper : ContinuousOn
          (fun p : ℝ × ℝ ↦ fullPeriodicPotential a (N_seq k) (U_seq k ω) (q_seq k · ω) p.1 p.2)
          (Icc (-R) R ×ˢ Icc (-R) R) :=
        ((continuous_finsetSum (centeredBlock (N_seq k)) fun j _ ↦
          continuous_deltaPeriodic ha0 (N_seq k) _).continuousOn).congr
          fun p _ ↦ fullPeriodicPotential_def a (N_seq k) (U_seq k ω) (q_seq k · ω) p.1 p.2
      exact hper.sub (continuousOn_fullLinePotential_of_summable ha0 _ _ (hω_good.1 R hR))
    have hdel_cont : ContinuousOn (fun p : ℝ × ℝ ↦
        ∑ j ∈ insideLineLabels (y · ω) b c,
          (deltaPeriodic a (N_seq k) p.1 p.2 (y_seq k j ω) - deltaLine a p.1 p.2 (y j ω)))
        (Icc (-R) R ×ˢ Icc (-R) R) :=
      (continuous_finsetSum _ fun j _ ↦
        (continuous_deltaPeriodic ha0 (N_seq k) _).sub (continuous_deltaLine ha0 _)).continuousOn
    have hnorm_le : rectSupNorm R (diffDel ω) ≤
        rectSupNorm R (diffFull ω) + finErr k ω := by
      rw [hdiff_eq]
      refine (rectSupNorm_sub_le hfull_cont hdel_cont).trans (add_le_add le_rfl ?_)
      refine (rectSupNorm_sum_le (insideLineLabels (y · ω) b c) R
        (fun j x x' ↦ deltaPeriodic a (N_seq k) x x' (y_seq k j ω) - deltaLine a x x' (y j ω))
        fun j _ ↦ ((continuous_deltaPeriodic ha0 (N_seq k) _).sub
          (continuous_deltaLine ha0 _)).continuousOn).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun j _ _ ↦ rectSupNorm_nonneg R _
    exact (hω.trans_le hnorm_le).not_ge (by linarith)
  rw [abs_of_nonneg measureReal_nonneg]
  have hΩ_real : P.real Ω_goodᶜ = 0 := by rw [Measure.real_def, hΩ_good, ENNReal.toReal_zero]
  have u1 := measureReal_union_le (μ := P)
    (E_full ∪ E_fin ∪ E_rem_per ∪ E_rem_lin ∪ E_mis k) Ω_goodᶜ
  have u2 := measureReal_union_le (μ := P)
    (E_full ∪ E_fin ∪ E_rem_per ∪ E_rem_lin) (E_mis k)
  have u3 := measureReal_union_le (μ := P)
    (E_full ∪ E_fin ∪ E_rem_per) E_rem_lin
  have u4 := measureReal_union_le (μ := P) (E_full ∪ E_fin) E_rem_per
  have u5 := measureReal_union_le (μ := P) E_full E_fin
  exact (measureReal_mono hsub_bad).trans_lt (by linarith)

/-! ### 5. `IsGoodPVConfig` and Identification with `canonicalExteriorPotential` -/

theorem isGoodPVConfig_of_log_envelope {a U B b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb : 0 ≤ b) {q : ℤ → ℝ}
    (hq : ∀ j : ℤ, |q j| ≤ B + b * Real.log (2 + |(j : ℝ)|)) :
    IsGoodPVConfig a (matchingMeasure (fun k ↦ (k : ℝ) + U + q k)) := by
  let y : ℤ → ℝ := fun k ↦ (k : ℝ) + U + q k
  have hy_abs := tendsto_abs_atTop_of_log_envelope (U := U) hq
  rw [isGoodPVConfig_def]
  refine ⟨fullLinePotential a U q, fun R Z ε hR hZ hε ↦ ?_⟩
  have hq_sum := summable_rectSupNorm_corrLine_of_log_envelope ha0 ha1 hR hU hB hb hq
  obtain ⟨L₀, hL₀⟩ := spatialPV_tendsto_of_sandwiched ha0 ha1 hR hZ hU hB hb hq (ε / 2)
    (half_pos hε)
  refine ⟨L₀, fun L hL x hx x' hx' z hz ↦ ?_⟩
  have hsp : shiftedPartialExteriorPotential a x' z L (matchingMeasure y) x =
      ∑ j ∈ labelCutoffFinset y (Icc (z - L) (z + L)), deltaLine a x x' (y j) := by
    rw [shiftedPartialExteriorPotential_def,
      setIntegral_matchingMeasure_eq_sum hy_abs measurableSet_Icc (Metric.isBounded_Icc _ _)]
  rw [hsp]
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
      (∑ j ∈ labelCutoffFinset y (Icc (z - L) (z + L)), deltaLine a p.1 p.2 (y j)) -
        fullLinePotential a U q p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R) :=
    (continuous_finsetSum _ fun j _ ↦ continuous_deltaLine ha0 _).continuousOn.sub
      (continuousOn_fullLinePotential_of_summable ha0 U q hq_sum)
  have hrect := hL₀ L hL z hz (Icc (z - L) (z + L)) Ioo_subset_Icc_self Subset.rfl
  exact ((abs_le_rectSupNorm hcont hx hx').trans hrect.le).trans (by linarith)

theorem ae_isGoodPVConfig_of_exp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a c : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hc : 0 < c)
    {U : Ω → ℝ} (hU_mem : ∀ᵐ ω ∂P, U ω ∈ Icc 0 1) {q : ℤ → Ω → ℝ}
    (hq_tail : ∀ j : ℤ, ∀ t ≥ 0, P.real {ω | t < |q j ω|} ≤ 2 * Real.exp (-c * t)) :
    ∀ᵐ ω ∂P, IsGoodPVConfig a (matchingMeasure (fun k ↦ (k : ℝ) + U ω + q k ω)) := by
  filter_upwards [hU_mem, ae_log_envelope_of_exp_tail hc
    (by rw [div_lt_div_iff_of_pos_right hc]; norm_num : 1 / c < 2 / c) hq_tail] with
    ω hUω ⟨B, hB, hqω⟩
  exact isGoodPVConfig_of_log_envelope ha0 ha1 hUω hB (by positivity) hqω

theorem deletedLinePotential_eq_canonicalExteriorPotential_of_log_envelope {a b c x₀ U B b₀ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hbc : b < c) (hU : U ∈ Icc 0 1) (hB : 0 ≤ B) (hb₀ : 0 ≤ b₀)
    {q : ℤ → ℝ} (hq : ∀ j : ℤ, |q j| ≤ B + b₀ * Real.log (2 + |(j : ℝ)|)) :
    ∀ x ∈ Icc b c,
      deletedLinePotential a U q b c x x₀ =
        canonicalExteriorPotential a b c x₀
          ((matchingMeasure (fun k ↦ (k : ℝ) + U + q k)).restrict (Ioo b c)ᶜ) x := by
  let y : ℤ → ℝ := fun k ↦ (k : ℝ) + U + q k
  let η : CountingMeasure ℝ := (matchingMeasure y).restrict (Ioo b c)ᶜ
  let S : Finset ℤ := insideLineLabels y b c
  let R : ℝ := max (max |b| |c|) |x₀|
  have hR : 0 ≤ R := by positivity
  have hy_abs := tendsto_abs_atTop_of_log_envelope (U := U) hq
  have hq_sum := summable_rectSupNorm_corrLine_of_log_envelope ha0 ha1 hR hU hB hb₀ hq
  have hx₀R : x₀ ∈ Icc (-R) R := abs_le.mp (le_max_right _ _)
  have hsubR : Icc b c ⊆ Icc (-R) R := Icc_subset_Icc
    (by linarith [(abs_le.mp ((le_max_left |b| |c|).trans (le_max_left _ |x₀|))).1])
    (by linarith [(abs_le.mp ((le_max_right |b| |c|).trans (le_max_left _ |x₀|))).2])
  have hunif : TendstoUniformlyOn (fun m : ℕ ↦ partialExteriorPotential a x₀ m η)
      (fun x ↦ deletedLinePotential a U q b c x x₀) atTop (Icc b c) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨L₀, hL₀⟩ := spatialPV_tendsto_of_sandwiched (R := R) (Z := 0) ha0 ha1 hR le_rfl
      hU hB hb₀ hq (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := exists_nat_ge (max L₀ (1 + ∑ j ∈ S, |y j|))
    filter_upwards [eventually_ge_atTop M] with m hm x hx
    have hm_L₀ : L₀ ≤ (m : ℝ) := (le_max_left _ _).trans (hM.trans (by exact_mod_cast hm))
    have hm_sum : 1 + ∑ j ∈ S, |y j| ≤ (m : ℝ) :=
      (le_max_right _ _).trans (hM.trans (by exact_mod_cast hm))
    have hS_sub : S ⊆ labelCutoffFinset y (Icc (-(m : ℝ)) (m : ℝ)) := fun j hj ↦
      (mem_labelCutoffFinset (finite_labelSet_of_tendsto_abs hy_abs
        (Metric.isBounded_Icc (-(m : ℝ)) m))).mpr (abs_le.mp ((Finset.single_le_sum
          (f := fun i ↦ |y i|) (fun _ _ ↦ abs_nonneg _) hj).trans (by linarith)))
    have hpe : partialExteriorPotential a x₀ m η x =
        (∑ j ∈ labelCutoffFinset y (Icc (-(m : ℝ)) (m : ℝ)), deltaLine a x x₀ (y j)) -
          ∑ j ∈ S, deltaLine a x x₀ (y j) := by
      rw [partialExteriorPotential_def,
        setIntegral_matchingMeasure_restrict_compl_eq_sum hy_abs measurableSet_Icc
          (Metric.isBounded_Icc (-(m : ℝ)) m) b c (deltaLine a x x₀),
        ← insideLineLabels_def, Finset.sum_sdiff_eq_sub hS_sub]
    rw [Real.dist_eq, hpe, deletedLinePotential_def, sub_sub_sub_cancel_right]
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        (∑ j ∈ labelCutoffFinset y (Icc (-(m : ℝ)) (m : ℝ)), deltaLine a p.1 p.2 (y j)) -
          fullLinePotential a U q p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R) :=
      (continuous_finsetSum _ fun j _ ↦ continuous_deltaLine ha0 _).continuousOn.sub
        (continuousOn_fullLinePotential_of_summable ha0 U q hq_sum)
    have hrect := hL₀ (m : ℝ) hm_L₀ 0 ⟨neg_zero.le, le_rfl⟩ (Icc (0 - (m : ℝ)) (0 + (m : ℝ)))
      Ioo_subset_Icc_self Subset.rfl
    simp only [zero_sub, zero_add] at hrect
    rw [abs_sub_comm]
    exact (abs_le_rectSupNorm hcont (hsubR hx) hx₀R).trans_lt (hrect.trans (half_lt_self hε))
  intro x hx
  exact (canonicalExteriorPotential_eq_of_tendstoUniformlyOn ha0 ha1 hbc hunif hx).symm

theorem ae_deletedLinePotential_eq_canonicalExteriorPotential {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b c x₀ c_tail : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hbc : b < c) (hc : 0 < c_tail) {U : Ω → ℝ} (hU_mem : ∀ᵐ ω ∂P, U ω ∈ Icc 0 1)
    {q : ℤ → Ω → ℝ}
    (hq_tail : ∀ j : ℤ, ∀ t ≥ 0, P.real {ω | t < |q j ω|} ≤ 2 * Real.exp (-c_tail * t)) :
    ∀ᵐ ω ∂P, ∀ x ∈ Icc b c,
      deletedLinePotential a (U ω) (q · ω) b c x x₀ =
        canonicalExteriorPotential a b c x₀
          ((matchingMeasure (fun k ↦ (k : ℝ) + U ω + q k ω)).restrict (Ioo b c)ᶜ) x := by
  filter_upwards [hU_mem, ae_log_envelope_of_exp_tail hc
    (by rw [div_lt_div_iff_of_pos_right hc]; norm_num : 1 / c_tail < 2 / c_tail) hq_tail] with
    ω hUω ⟨B, hB, hqω⟩
  exact deletedLinePotential_eq_canonicalExteriorPotential_of_log_envelope ha0 ha1 hbc hUω hB
    (by positivity) hqω

end Papers.arxiv_2609_28503
