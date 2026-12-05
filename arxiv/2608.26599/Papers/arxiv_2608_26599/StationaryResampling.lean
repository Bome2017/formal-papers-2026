module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Chen, Eric Vigoda, Xiongxin Yang,
   "Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows",
   arXiv:2608.26599 (v1), https://arxiv.org/abs/2608.26599. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import Papers.arxiv_2608_26599.RestrictedPoincare

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Stationary Resampling, Mean Estimation, and Burn-In Contraction

Formalization of Section 3.3 (`thm:restricted-resampling`, `cor:restricted-mean-estimation`) and
Section 3.6 (`sec:proof-restricted-resampling`) of Xiaoyu Chen, Eric Vigoda, and Xiongxin Yang,
*Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows*
(`arXiv:2608.26599v1`), together with initial-state trajectory laws and burn-in total-variation
contraction bounds used in Section 4.3. All results are proved under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2608.26599v1`)

* Theorem 5 (`thm:restricted-resampling`, lines 490–507) & Section 3.6
  (`sec:proof-restricted-resampling`, lines 850–922):
  `l2Inner_pow_mulVec_nonneg_of_spectrum_nonneg`, `tsum_l2Inner_pow_le_restrictedRelaxationTime`,
  `stationaryChainLaw`, `pathMean`, `pathVariance`, `integral_stationaryChainLaw_apply`,
  `integral_stationaryChainLaw_mul_of_le`, `integral_stationaryChainLaw_pathMean`,
  `pathVariance_pathMean_le_restrictedRelaxationTime`,
  `pathVariance_pathMean_le_relaxationTime`.
* Burn-in trajectory shift (Section 4.3, lines 1231–1238): `chainLawFrom`,
  `abs_integral_shift_chainLawFrom_sub_le`, `abs_measureReal_shift_chainLawFrom_sub_le`,
  `measureReal_shift_chainLawFrom_le`, `measureReal_pathMean_shift_chainLawFrom_le`.
* Corollary 6 (`cor:restricted-mean-estimation`, lines 519–558): `sampleMedian`,
  `chebyshev_pathMean_prob_le_eighth`, `median_pathMean_prob_le_delta`,
  `median_pathMean_prob_le_delta_standard`, `restricted_mean_estimation`,
  `standard_mean_estimation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2608_26599

/-! ### 1. Integrated Covariance Bound for Block-Constant Observables -/

section IntegratedCovariance
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Nonnegativity of $\langle g, P^s g \rangle_\pi$ for centered $g$ when $P$ is reversible with
nonnegative real spectrum. -/
theorem l2Inner_pow_mulVec_nonneg_of_spectrum_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r)
    {g : S → ℝ} (hg : stationaryExp π g = 0) (s : ℕ) :
    0 ≤ l2Inner π g (P ^ s *ᵥ g) := by
  rw [l2Inner_pow_mulVec_eq_sum_eigenvalues hP hrev hπ_prob hπ hg s]
  refine sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg ?_ s) (sq_nonneg _)
  exact hspec _ (meanZeroEigenvalues_mem_spectrum_real hP hrev hπ_prob hπ j)

/-- Integrated covariance bound: for every centered block-constant observable
$g \in \mathcal{F}_{\mathcal{S}}$,
$\sum_{s=0}^{\infty} \langle g, P^s g \rangle_\pi \le \tau_{\mathcal{S}} \, \mathrm{Var}_\pi(g)$. -/
theorem tsum_l2Inner_pow_le_restrictedRelaxationTime {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r)
    (𝒮 : Finpartition (univ : Finset S)) {g : S → ℝ}
    (hg_mean : stationaryExp π g = 0) (hg_block : IsBlockConstant 𝒮 g) :
    Summable (fun s : ℕ ↦ l2Inner π g (P ^ s *ᵥ g)) ∧
      (∑' s : ℕ, l2Inner π g (P ^ s *ᵥ g)) ≤
        restrictedRelaxationTime P π 𝒮 * stationaryVar π g := by
  have hπ : ∀ x, 0 < π x :=
    hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  set w := meanZeroVec hπ_prob hg_mean
  set b := meanZeroEigenvectorBasis hP hrev hπ
  let c (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) : ℝ := ⟪b j, w⟫
  let ev (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) : ℝ :=
    meanZeroEigenvalues hP hrev hπ j
  have hev_mem (j) : ev j ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨hspec _ (meanZeroEigenvalues_mem_spectrum_real hP hrev hπ_prob hπ j),
     meanZeroEigenvalues_lt_one hP hIrr hrev hπ_prob hπ j⟩
  have hsum_inner : Summable (fun s : ℕ ↦ l2Inner π g (P ^ s *ᵥ g)) := by
    rw [show (fun s : ℕ ↦ l2Inner π g (P ^ s *ᵥ g)) = fun s : ℕ ↦ ∑ j, ev j ^ s * c j ^ 2 from
      funext fun s ↦ l2Inner_pow_mulVec_eq_sum_eigenvalues hP hrev hπ_prob hπ hg_mean s]
    exact summable_sum fun j _ ↦
      (summable_geometric_of_lt_one (hev_mem j).1 (hev_mem j).2).mul_right (c j ^ 2)
  have hsum_coord (x : S) : Summable (fun s : ℕ ↦ (P ^ s *ᵥ g) x) := by
    simp_rw [mulVec_pow_eq_sum_meanZeroEigenvectorBasis hP hrev hπ_prob hπ hg_mean _ x]
    exact summable_sum fun j _ ↦
      ((summable_geometric_of_lt_one (hev_mem j).1 (hev_mem j).2).mul_right (c j)).mul_right _
  let u : S → ℝ := fun x ↦ ∑' s : ℕ, (P ^ s *ᵥ g) x
  have hu_exp : stationaryExp π u = 0 := by
    rw [stationaryExp_def]
    have hsw : ∑ x : S, π x * ∑' s : ℕ, (P ^ s *ᵥ g) x =
        ∑' s : ℕ, stationaryExp π (P ^ s *ᵥ g) := by
      simp_rw [← (hsum_coord _).tsum_mul_left, stationaryExp_def]
      exact (Summable.tsum_finsetSum fun x _ ↦ (hsum_coord x).mul_left (π x)).symm
    have hterm (s : ℕ) : stationaryExp π (P ^ s *ᵥ g) = 0 := by
      induction s with
      | zero => simpa using hg_mean
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, stationaryExp_mulVec (hrev.isStationaryMeasure hP), ih]
    rw [hsw]; simp [hterm]
  have hu_poisson : u - P *ᵥ u = g := by
    ext x
    change (∑' s : ℕ, (P ^ s *ᵥ g) x) - ∑ y : S, P x y * (∑' s : ℕ, (P ^ s *ᵥ g) y) = g x
    have hPu : ∑ y : S, P x y * (∑' s : ℕ, (P ^ s *ᵥ g) y) =
        ∑' s : ℕ, (P ^ (s + 1) *ᵥ g) x := by
      simp_rw [← (hsum_coord _).tsum_mul_left]
      rw [← Summable.tsum_finsetSum fun y _ ↦ (hsum_coord y).mul_left (P x y)]
      exact tsum_congr fun s ↦ by rw [pow_succ', ← mulVec_mulVec]; rfl
    rw [hPu, (hsum_coord x).tsum_eq_zero_add]; simp [pow_zero, one_mulVec]
  have hinner_gu : l2Inner π g u = ∑' s : ℕ, l2Inner π g (P ^ s *ᵥ g) := by
    simp only [l2Inner_def, u]
    have hterm (x : S) : π x * (g x * ∑' s : ℕ, (P ^ s *ᵥ g) x) =
        ∑' s : ℕ, π x * (g x * (P ^ s *ᵥ g) x) := by
      rw [← (hsum_coord x).tsum_mul_left, ← ((hsum_coord x).mul_left (g x)).tsum_mul_left]
    simp_rw [hterm]
    exact (Summable.tsum_finsetSum fun x _ ↦ ((hsum_coord x).mul_left (g x)).mul_left (π x)).symm
  have hdir_u : dirichletForm P π u = l2Inner π g u := by
    rw [dirichletForm_eq_l2Inner_sub hP hrev u, hu_poisson, l2Inner_comm]
  have hgu_nonneg : 0 ≤ l2Inner π g u := by
    rw [← hdir_u]; exact dirichletForm_nonneg hP.nonneg hπ_prob.nonneg u
  have hgu_eq : l2Inner π g u = l2Inner π g (blockAvg π 𝒮 u) := by
    rw [l2Inner_blockAvg_right π 𝒮 g u, (isBlockConstant_iff_blockAvg_eq hπ 𝒮 g).mp hg_block]
  have hcs : (l2Inner π g u) ^ 2 ≤ stationaryVar π g * restrictedVar π 𝒮 u := by
    rw [hgu_eq]
    have hvg : stationaryVar π g = l2Inner π g g := by
      simp [stationaryVar_def, hg_mean, l2Inner_def, sq]
    have hvu : restrictedVar π 𝒮 u = l2Inner π (blockAvg π 𝒮 u) (blockAvg π 𝒮 u) := by
      rw [restrictedVar_def, stationaryVar_def, stationaryExp_blockAvg hπ 𝒮 u, hu_exp]
      simp [l2Inner_def, sq]
    set vg : EuclideanSpace ℝ S := WithLp.toLp 2 (fun x ↦ √(π x) * g x)
    set vu : EuclideanSpace ℝ S := WithLp.toLp 2 (fun x ↦ √(π x) * blockAvg π 𝒮 u x)
    rw [hvg, hvu, l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg g (blockAvg π 𝒮 u),
      l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg g g,
      l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg (blockAvg π 𝒮 u) (blockAvg π 𝒮 u),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact (sq_le_sq.mpr (by
      rw [abs_of_nonneg (mul_nonneg (norm_nonneg vg) (norm_nonneg vu))]
      exact abs_real_inner_le_norm vg vu)).trans_eq (mul_pow (‖vg‖) (‖vu‖) 2)
  have hpoin := restrictedVar_le_restrictedRelaxationTime_mul hP hIrr hrev hπ_prob 𝒮 u
  rw [hdir_u] at hpoin
  refine ⟨hsum_inner, ?_⟩
  rw [← hinner_gu]
  rcases hgu_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (restrictedRelaxationTime_nonneg hP.nonneg hπ_prob.nonneg 𝒮)
      (stationaryVar_nonneg hπ_prob.nonneg g)
  · have hmul_le : (l2Inner π g u) ^ 2 ≤
        (restrictedRelaxationTime P π 𝒮 * stationaryVar π g) * l2Inner π g u := by
      linarith [hcs.trans (mul_le_mul_of_nonneg_left hpoin (stationaryVar_nonneg hπ_prob.nonneg g))]
    nlinarith

end IntegratedCovariance

/-! ### 2. Trajectory Laws, Stationary Empirical Averages, and Burn-In Contraction -/

section PathLaw

/-- Point-mass probability vector on `S` concentrated at `x₀`. -/
def diracProbVec {S : Type*} [DecidableEq S] (x₀ : S) (x : S) : ℝ := if x = x₀ then 1 else 0
lemma diracProbVec_def {S : Type*} [DecidableEq S] (x₀ : S) :
    diracProbVec x₀ = fun x ↦ if x = x₀ then 1 else 0 := by rfl
@[simp] lemma diracProbVec_apply {S : Type*} [DecidableEq S] (x₀ x : S) :
    diracProbVec x₀ x = if x = x₀ then 1 else 0 := by rfl

/-- The point-mass vector `diracProbVec x₀` is a probability distribution on `S`. -/
lemma diracProbVec_isProbDist {S : Type*} [Fintype S] [DecidableEq S] (x₀ : S) :
    IsProbDist (diracProbVec x₀) :=
  ⟨fun x ↦ by rw [diracProbVec_apply]; split_ifs <;> norm_num, by simp [diracProbVec_apply]⟩

private lemma vecMul_diracProbVec {S : Type*} [Fintype S] [DecidableEq S]
    (x₀ : S) (A : Matrix S S ℝ) :
    diracProbVec x₀ ᵥ* A = A x₀ := by
  ext y; simp [vecMul, dotProduct]

/-- Empirical average $\frac{1}{m} \sum_{t=0}^{m-1} f(\omega_t)$ along a length-$m$ trajectory. -/
def pathMean {S : Type*} (f : S → ℝ) (m : ℕ) (ω : ℕ → S) : ℝ :=
  (1 / (m : ℝ)) * ∑ t : Fin m, f (ω t)
lemma pathMean_def {S : Type*} (f : S → ℝ) (m : ℕ) :
    pathMean f m = fun ω ↦ (1 / (m : ℝ)) * ∑ t : Fin m, f (ω t) := by rfl
@[simp] lemma pathMean_apply {S : Type*} (f : S → ℝ) (m : ℕ) (ω : ℕ → S) :
    pathMean f m ω = (1 / (m : ℝ)) * ∑ t : Fin m, f (ω t) := by rfl

private def snocEquiv {S : Type*} (n : ℕ) : (Fin (n + 1) → S) × S ≃ (Fin (n + 2) → S) where
  toFun qy := Fin.snoc (α := fun _ ↦ S) qy.1 qy.2
  invFun p := (Fin.init p, p (Fin.last (n + 1)))
  left_inv qy := Prod.ext (by simp) (by simp)
  right_inv p := Fin.snoc_init_self p

@[simp] private lemma snocEquiv_apply {S : Type*} (n : ℕ) (qy : (Fin (n + 1) → S) × S) :
    snocEquiv n qy = Fin.snoc (α := fun _ ↦ S) qy.1 qy.2 := rfl

private lemma sum_prefix_last_eq {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (ν : S → ℝ) (t : ℕ) (h : S → ℝ) :
    ∑ p : Fin (t + 1) → S,
      (ν (p 0) * ∏ i : Fin t, P (p i.castSucc) (p i.succ)) * h (p (Fin.last t)) =
      ∑ x : S, (ν ᵥ* P ^ t) x * h x := by
  induction t generalizing h with
  | zero =>
    simp only [Finset.univ_eq_empty, prod_empty, mul_one, Fin.last_zero, pow_zero, vecMul_one]
    exact Fintype.sum_bijective (fun p : Fin 1 → S ↦ p 0)
      ⟨fun p q hpq ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact hpq,
       fun x ↦ ⟨fun _ ↦ x, rfl⟩⟩ _ _ fun _ ↦ rfl
  | succ k ih =>
    rw [← (snocEquiv (S := S) k).sum_comp, Fintype.sum_prod_type]
    have h0 (q : Fin (k + 1) → S) (y : S) : Fin.snoc (α := fun _ ↦ S) q y 0 = q 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ S) y q 0
    simp only [snocEquiv_apply, h0, Fin.prod_univ_castSucc, Fin.succ_castSucc, Fin.succ_last,
      Fin.snoc_castSucc, Fin.snoc_last]
    have hrew : ∑ q : Fin (k + 1) → S, ∑ y : S,
        (ν (q 0) * ((∏ i : Fin k, P (q i.castSucc) (q i.succ)) * P (q (Fin.last k)) y)) * h y =
        ∑ q : Fin (k + 1) → S, (ν (q 0) * ∏ i : Fin k, P (q i.castSucc) (q i.succ)) *
          (∑ y : S, P (q (Fin.last k)) y * h y) :=
      sum_congr rfl fun q _ ↦ by rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by ring
    rw [hrew, ih (fun x ↦ ∑ y : S, P x y * h y)]
    simp_rw [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [pow_succ, ← vecMul_vecMul]
    simp only [vecMul, dotProduct, sum_mul]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun _ _ ↦ by ring

private lemma sum_prefix_two_point_eq {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ)
    (hstat : IsStationaryMeasure P π) (t s : ℕ) (f₁ f₂ : S → ℝ) :
    ∑ p : Fin (t + s + 1) → S,
      (π (p 0) * ∏ i : Fin (t + s), P (p i.castSucc) (p i.succ)) *
        (f₁ (p ⟨t, by omega⟩) * f₂ (p (Fin.last (t + s)))) =
      l2Inner π f₁ (P ^ s *ᵥ f₂) := by
  induction s generalizing f₂ with
  | zero =>
    have hidx : (⟨t, by omega⟩ : Fin (t + 0 + 1)) = Fin.last (t + 0) := by ext; simp
    simp only [hidx, pow_zero, one_mulVec]
    rw [sum_prefix_last_eq P π (t + 0) (fun x ↦ f₁ x * f₂ x), hstat.pow (t + 0)]; rfl
  | succ k ih =>
    change ∑ p : Fin ((t + k) + 2) → S,
        (π (p 0) * ∏ i : Fin (t + k + 1), P (p i.castSucc) (p i.succ)) *
          (f₁ (p ⟨t, by omega⟩) * f₂ (p (Fin.last (t + k + 1)))) =
        l2Inner π f₁ (P ^ (k + 1) *ᵥ f₂)
    rw [← (snocEquiv (S := S) (t + k)).sum_comp, Fintype.sum_prod_type]
    have ht_eq : (⟨t, by omega⟩ : Fin (t + k + 2)) = (⟨t, by omega⟩ : Fin (t + k + 1)).castSucc :=
      rfl
    have h0 (q : Fin (t + k + 1) → S) (y : S) : Fin.snoc (α := fun _ ↦ S) q y 0 = q 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ S) y q 0
    simp only [snocEquiv_apply, ht_eq, h0, Fin.prod_univ_castSucc, Fin.succ_castSucc,
      Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]
    have hrew : ∑ q : Fin (t + k + 1) → S, ∑ y : S,
        (π (q 0) * ((∏ i : Fin (t + k), P (q i.castSucc) (q i.succ)) *
          P (q (Fin.last (t + k))) y)) * (f₁ (q ⟨t, by omega⟩) * f₂ y) =
        ∑ q : Fin (t + k + 1) → S,
          (π (q 0) * ∏ i : Fin (t + k), P (q i.castSucc) (q i.succ)) *
            (f₁ (q ⟨t, by omega⟩) * (P *ᵥ f₂) (q (Fin.last (t + k)))) := by
      refine sum_congr rfl fun q _ ↦ ?_
      simp only [mulVec, dotProduct, mul_sum]
      exact sum_congr rfl fun y _ ↦ by ring
    rw [hrew, ih (P *ᵥ f₂), mulVec_mulVec, ← pow_succ]

private def tailCondExp {S : Type*} [Fintype S] (P : Matrix S S ℝ) :
    ∀ m : ℕ, ((Fin (m + 1) → S) → ℝ) → S → ℝ
  | 0, G, y => G (fun _ ↦ y)
  | k + 1, G, y =>
    tailCondExp P k (fun q ↦ ∑ z : S, P (q (Fin.last k)) z * G (Fin.snoc q z)) y

private lemma tailCondExp_mem_Icc {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    ∀ (m : ℕ) {G : (Fin (m + 1) → S) → ℝ} {a b : ℝ},
      (∀ q, G q ∈ Set.Icc a b) → ∀ y : S, tailCondExp P m G y ∈ Set.Icc a b
  | 0, _, _, _, hG, y => hG (fun _ ↦ y)
  | k + 1, G, a, b, hG, y =>
    tailCondExp_mem_Icc hP k (fun q ↦ ⟨
      (by simp_rw [← sum_mul, hP.row_sum, one_mul] :
        ∑ z : S, P (q (Fin.last k)) z * a = a).symm.trans_le
        (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hG _).1 (hP.nonneg _ z)),
      (sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hG _).2 (hP.nonneg _ z)).trans_eq
        (by simp_rw [← sum_mul, hP.row_sum, one_mul])⟩) y

private def shiftFin (t m : ℕ) (i : Fin (m + 1)) : Fin (t + m + 1) :=
  ⟨t + i.1, (Nat.add_lt_add_left i.2 t).trans_eq (Nat.add_assoc t m 1).symm⟩

private lemma sum_prefix_shift_eq_tailCondExp {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (ν : S → ℝ) (t : ℕ) :
    ∀ (m : ℕ) (G : (Fin (m + 1) → S) → ℝ),
      (∑ p : Fin (t + m + 1) → S,
        (ν (p 0) * ∏ j : Fin (t + m), P (p j.castSucc) (p j.succ)) *
          G (fun i : Fin (m + 1) ↦ p (shiftFin t m i))) =
      ∑ y : S, (ν ᵥ* P ^ t) y * tailCondExp P m G y
  | 0, G => by
    have hcongr (p : Fin (t + 0 + 1) → S) :
        G (fun i : Fin 1 ↦ p (shiftFin t 0 i)) = G (fun _ ↦ p (Fin.last (t + 0))) :=
      congrArg G (funext fun i ↦ congrArg p (Fin.ext (by simp [shiftFin, Fin.eq_zero i])))
    simp_rw [hcongr]
    exact sum_prefix_last_eq P ν (t + 0) (fun y ↦ G (fun _ ↦ y))
  | k + 1, G => by
    change (∑ p : Fin ((t + k) + 2) → S,
        (ν (p 0) * ∏ j : Fin (t + k + 1), P (p j.castSucc) (p j.succ)) *
          G (fun i : Fin (k + 1 + 1) ↦ p (shiftFin t (k + 1) i))) =
        ∑ y : S, (ν ᵥ* P ^ t) y *
          tailCondExp P k (fun q ↦ ∑ z : S, P (q (Fin.last k)) z * G (Fin.snoc q z)) y
    rw [← (snocEquiv (S := S) (t + k)).sum_comp, Fintype.sum_prod_type]
    have hsnoc_shift (q : Fin (t + k + 1) → S) (z : S) :
        (fun i : Fin (k + 1 + 1) ↦ (Fin.snoc (α := fun _ ↦ S) q z) (shiftFin t (k + 1) i)) =
          Fin.snoc (α := fun _ ↦ S) (fun i : Fin (k + 1) ↦ q (shiftFin t k i)) z := by
      ext i; refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last]
        have hlast : shiftFin t (k + 1) (Fin.last (k + 1)) = Fin.last (t + k + 1) :=
          Fin.ext (by simp [shiftFin, Fin.val_last, Nat.add_assoc])
        rw [hlast, Fin.snoc_last]
      · intro i₀; rw [Fin.snoc_castSucc]
        have hcast : shiftFin t (k + 1) i₀.castSucc = (shiftFin t k i₀).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]
    have h0 (q : Fin (t + k + 1) → S) (z : S) : Fin.snoc (α := fun _ ↦ S) q z 0 = q 0 :=
      Fin.snoc_castSucc (α := fun _ ↦ S) z q 0
    simp only [snocEquiv_apply, h0, Fin.prod_univ_castSucc, Fin.succ_castSucc, Fin.succ_last,
      Fin.snoc_castSucc, Fin.snoc_last, hsnoc_shift]
    have hrew : ∑ q : Fin (t + k + 1) → S, ∑ z : S,
        (ν (q 0) * ((∏ j : Fin (t + k), P (q j.castSucc) (q j.succ)) *
          P (q (Fin.last (t + k))) z)) *
          G (Fin.snoc (fun i : Fin (k + 1) ↦ q (shiftFin t k i)) z) =
        ∑ q : Fin (t + k + 1) → S,
          (ν (q 0) * ∏ j : Fin (t + k), P (q j.castSucc) (q j.succ)) *
            (∑ z : S, P ((fun i : Fin (k + 1) ↦ q (shiftFin t k i)) (Fin.last k)) z *
              G (Fin.snoc (fun i : Fin (k + 1) ↦ q (shiftFin t k i)) z)) := by
      refine sum_congr rfl fun q _ ↦ ?_
      have hlast_q : q (Fin.last (t + k)) =
          (fun i : Fin (k + 1) ↦ q (shiftFin t k i)) (Fin.last k) :=
        congrArg q (Fin.ext (by simp [shiftFin]))
      rw [hlast_q, mul_sum]; exact sum_congr rfl fun z _ ↦ by ring
    rw [hrew]
    exact sum_prefix_shift_eq_tailCondExp P ν t k
      (fun r ↦ ∑ z : S, P (r (Fin.last k)) z * G (Fin.snoc r z))

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Canonical law on `ℕ → S` of the stationary Markov chain with initial law `π` and kernel `P`. -/
def stationaryChainLaw {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π) : Measure (ℕ → S) :=
  TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_prob.nonneg hπ_prob.sum_eq_one)
    (stochasticMatrixKernel P hP.nonneg hP.row_sum)
lemma stationaryChainLaw_def {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π) :
    stationaryChainLaw hP hπ_prob =
      TauCeti.Probability.markovChainLaw (probVecMeasure π hπ_prob.nonneg hπ_prob.sum_eq_one)
        (stochasticMatrixKernel P hP.nonneg hP.row_sum) := by rfl

/-- The stationary Markov chain law on `ℕ → S` is a probability measure. -/
instance stationaryChainLaw_isProbabilityMeasure {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π) :
    IsProbabilityMeasure (stationaryChainLaw hP hπ_prob) := by
  rw [stationaryChainLaw_def]; infer_instance

/-- Canonical law on `ℕ → S` of the Markov chain with transition matrix `P` started
deterministically at `x₀ : S`. -/
def chainLawFrom {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) : Measure (ℕ → S) :=
  TauCeti.Probability.markovChainLaw
    (probVecMeasure (diracProbVec x₀) (diracProbVec_isProbDist x₀).nonneg
      (diracProbVec_isProbDist x₀).sum_eq_one)
    (stochasticMatrixKernel P hP.nonneg hP.row_sum)
lemma chainLawFrom_def {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) :
    chainLawFrom hP x₀ =
      TauCeti.Probability.markovChainLaw
        (probVecMeasure (diracProbVec x₀) (diracProbVec_isProbDist x₀).nonneg
          (diracProbVec_isProbDist x₀).sum_eq_one)
        (stochasticMatrixKernel P hP.nonneg hP.row_sum) := by rfl

/-- The Markov chain law started at `x₀` is a probability measure. -/
instance chainLawFrom_isProbabilityMeasure {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (x₀ : S) :
    IsProbabilityMeasure (chainLawFrom hP x₀) := by
  rw [chainLawFrom_def]; infer_instance

/-- Variance $\mathbb{E}[(F - \mathbb{E}[F])^2]$ of a path functional under the stationary chain. -/
def pathVariance {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π) (F : (ℕ → S) → ℝ) : ℝ :=
  ∫ ω, (F ω - ∫ ω', F ω' ∂(stationaryChainLaw hP hπ_prob)) ^ 2
    ∂(stationaryChainLaw hP hπ_prob)
lemma pathVariance_def {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π) (F : (ℕ → S) → ℝ) :
    pathVariance hP hπ_prob F =
      ∫ ω, (F ω - ∫ ω', F ω' ∂(stationaryChainLaw hP hπ_prob)) ^ 2
        ∂(stationaryChainLaw hP hπ_prob) := by rfl

/-- One-time marginal expectation under the stationary chain:
$\mathbb{E}[f(X_t)] = \mathbb{E}_\pi[f]$. -/
theorem integral_stationaryChainLaw_apply {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (t : ℕ) (f : S → ℝ) :
    ∫ ω, f (ω t) ∂(stationaryChainLaw hP hπ_prob) = stationaryExp π f := by
  rw [stationaryChainLaw_def]
  have h := integral_markovChainLaw_prefix hπ_prob.nonneg hπ_prob.sum_eq_one hP.nonneg hP.row_sum
    t (fun p : Fin (t + 1) → S ↦ f (p (Fin.last t)))
  rw [sum_prefix_last_eq P π t f, (hrev.isStationaryMeasure hP).pow t, ← stationaryExp_def] at h
  exact h

/-- Two-time stationary correlation for $t \le r$:
$\mathbb{E}[f(X_t) f(X_r)] = \langle f, P^{r - t} f \rangle_\pi$. -/
theorem integral_stationaryChainLaw_mul_of_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    {t r : ℕ} (htr : t ≤ r) (f : S → ℝ) :
    ∫ ω, f (ω t) * f (ω r) ∂(stationaryChainLaw hP hπ_prob) =
      l2Inner π f (P ^ (r - t) *ᵥ f) := by
  rw [stationaryChainLaw_def]
  set s := r - t; have hrs : t + s = r := Nat.add_sub_of_le htr
  have h := integral_markovChainLaw_prefix hπ_prob.nonneg hπ_prob.sum_eq_one hP.nonneg hP.row_sum
    (t + s) (fun p : Fin (t + s + 1) → S ↦ f (p ⟨t, by omega⟩) * f (p (Fin.last (t + s))))
  have hproj : (fun ω : ℕ → S ↦ f (ω t) * f (ω r)) =
      fun ω : ℕ → S ↦ f (ω (⟨t, by omega⟩ : Fin (t + s + 1)).1) *
        f (ω (Fin.last (t + s)).1) := by ext ω; simp [hrs]
  rw [hproj]
  exact h.trans (by rw [sum_prefix_two_point_eq P π (hrev.isStationaryMeasure hP) t s f f])

private lemma integral_stationaryChainLaw_prefix_sum {ι : Type*} [Fintype ι]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π)
    (k : ℕ) (H : ι → (Fin (k + 1) → S) → ℝ) :
    ∫ ω, (∑ j : ι, H j (fun i : Fin (k + 1) ↦ ω i)) ∂(stationaryChainLaw hP hπ_prob) =
      ∑ j : ι, ∫ ω, H j (fun i : Fin (k + 1) ↦ ω i) ∂(stationaryChainLaw hP hπ_prob) := by
  rw [stationaryChainLaw_def,
    integral_markovChainLaw_prefix hπ_prob.nonneg hπ_prob.sum_eq_one hP.nonneg hP.row_sum k
      (fun p ↦ ∑ j : ι, H j p)]
  simp_rw [mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun j _ ↦
    (integral_markovChainLaw_prefix hπ_prob.nonneg hπ_prob.sum_eq_one hP.nonneg hP.row_sum k
      (H j)).symm

/-- Expectation of the length-$m$ empirical average under the stationary chain ($m \ge 1$):
$\mathbb{E}\!\left[\frac{1}{m}\sum_{t=0}^{m-1} f(X_t)\right] = \mathbb{E}_\pi[f]$. -/
theorem integral_stationaryChainLaw_pathMean {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    {m : ℕ} (hm : 1 ≤ m) (f : S → ℝ) :
    ∫ ω, pathMean f m ω ∂(stationaryChainLaw hP hπ_prob) = stationaryExp π f := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : (fun ω : ℕ → S ↦ pathMean f m ω) =
      fun ω : ℕ → S ↦ (1 / (m : ℝ)) *
        ∑ t : Fin m, (fun p : Fin (m + 1) → S ↦ f (p ⟨t.1, by omega⟩))
          (fun i : Fin (m + 1) ↦ ω i) := by ext ω; simp [pathMean_apply]
  rw [hrew, integral_const_mul,
    integral_stationaryChainLaw_prefix_sum hP hπ_prob m
      (fun (t : Fin m) (p : Fin (m + 1) → S) ↦ f (p ⟨t.1, by omega⟩))]
  have hterm (t : Fin m) :
      ∫ ω, f (ω t.1) ∂(stationaryChainLaw hP hπ_prob) = stationaryExp π f :=
    integral_stationaryChainLaw_apply hP hrev hπ_prob t.1 f
  simp_rw [show ∀ t : Fin m,
      (∫ ω, (fun p : Fin (m + 1) → S ↦ f (p ⟨t.1, by omega⟩)) (fun i : Fin (m + 1) ↦ ω i)
        ∂(stationaryChainLaw hP hπ_prob)) = stationaryExp π f from hterm]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hm0]

/-- Burn-in expectation contraction: for every horizon $m$, burn-in length $t_{\mathrm{burn}}$,
initial state $x_0 \in S$, and functional $G : (\mathrm{Fin}\ m \to S) \to [0, B]$ ($B \ge 0$),
$\bigl|\mathbb{E}_{x_0}[G(X_{t_{\mathrm{burn}}}, \dots, X_{t_{\mathrm{burn}} + m - 1})] -
\mathbb{E}_\pi[G(X_0, \dots, X_{m - 1})]\bigr| \le
B \, d_{\mathrm{TV}}(P^{t_{\mathrm{burn}}}(x_0, \cdot), \pi)$. -/
theorem abs_integral_shift_chainLawFrom_sub_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π) (x₀ : S) (t_burn m : ℕ)
    {B : ℝ} (hB : 0 ≤ B) {G : (Fin m → S) → ℝ} (hG : ∀ q, G q ∈ Set.Icc 0 B) :
    |(∫ ω, G (fun i : Fin m ↦ ω (t_burn + i)) ∂(chainLawFrom hP x₀)) -
        (∫ ω, G (fun i : Fin m ↦ ω i) ∂(stationaryChainLaw hP hπ_prob))| ≤
      B * tvDistVec ((P ^ t_burn) x₀) π := by
  rcases m with _ | k
  · have hcongr : (fun ω : ℕ → S ↦ G (fun i : Fin 0 ↦ ω (t_burn + i))) =
        fun _ ↦ G Fin.elim0 := funext fun _ ↦ congrArg G (funext fun i ↦ i.elim0)
    have hcongr0 : (fun ω : ℕ → S ↦ G (fun i : Fin 0 ↦ ω i)) =
        fun _ ↦ G Fin.elim0 := funext fun _ ↦ congrArg G (funext fun i ↦ i.elim0)
    rw [hcongr, hcongr0, integral_const, integral_const]
    simp only [probReal_univ, one_smul, sub_self, abs_zero]
    exact mul_nonneg hB (tvDistVec_nonneg _ _)
  · have h1 : ∫ ω, G (fun i : Fin (k + 1) ↦ ω (t_burn + i)) ∂(chainLawFrom hP x₀) =
        ∑ y : S, ((P ^ t_burn) x₀) y * tailCondExp P k G y := by
      let H₁ : (Fin (t_burn + k + 1) → S) → ℝ :=
        fun p ↦ G (fun i : Fin (k + 1) ↦ p (shiftFin t_burn k i))
      have hproj : (fun ω : ℕ → S ↦ G (fun i : Fin (k + 1) ↦ ω (t_burn + i))) =
          fun ω : ℕ → S ↦ H₁ (fun j : Fin (t_burn + k + 1) ↦ ω j) := rfl
      rw [chainLawFrom_def, hproj,
        integral_markovChainLaw_prefix (diracProbVec_isProbDist x₀).nonneg
          (diracProbVec_isProbDist x₀).sum_eq_one hP.nonneg hP.row_sum (t_burn + k) H₁,
        sum_prefix_shift_eq_tailCondExp P (diracProbVec x₀) t_burn k G, vecMul_diracProbVec]
    have h2 : ∫ ω, G (fun i : Fin (k + 1) ↦ ω i) ∂(stationaryChainLaw hP hπ_prob) =
        ∑ y : S, π y * tailCondExp P k G y := by
      let H₂ : (Fin (0 + k + 1) → S) → ℝ :=
        fun p ↦ G (fun i : Fin (k + 1) ↦ p (shiftFin 0 k i))
      have hproj : (fun ω : ℕ → S ↦ G (fun i : Fin (k + 1) ↦ ω i)) =
          fun ω : ℕ → S ↦ H₂ (fun j : Fin (0 + k + 1) ↦ ω j) := by
        ext ω; dsimp only [H₂, shiftFin]; congr 1; ext i; simp
      rw [stationaryChainLaw_def, hproj,
        integral_markovChainLaw_prefix hπ_prob.nonneg hπ_prob.sum_eq_one
          hP.nonneg hP.row_sum (0 + k) H₂,
        sum_prefix_shift_eq_tailCondExp P π 0 k G, pow_zero, vecMul_one]
    rw [h1, h2]
    set g := tailCondExp P k G
    have hg_mem (y : S) : g y ∈ Set.Icc 0 B := tailCondExp_mem_Icc hP k hG y
    have hg_abs (y : S) : |g y - B / 2| ≤ B / 2 :=
      abs_le.mpr ⟨by linarith [(hg_mem y).1], by linarith [(hg_mem y).2]⟩
    have hrow_sum : ∑ y : S, ((P ^ t_burn) x₀) y = 1 := (hP.pow t_burn).row_sum x₀
    have hcenter : (∑ y : S, ((P ^ t_burn) x₀) y * g y) - (∑ y : S, π y * g y) =
        ∑ y : S, (((P ^ t_burn) x₀) y - π y) * (g y - B / 2) := by
      have hzero : ∑ y : S, (((P ^ t_burn) x₀) y - π y) * (B / 2) = 0 := by
        rw [← sum_mul, sum_sub_distrib, hrow_sum, hπ_prob.sum_eq_one, sub_self, zero_mul]
      calc (∑ y : S, ((P ^ t_burn) x₀) y * g y) - (∑ y : S, π y * g y)
          = (∑ y : S, (((P ^ t_burn) x₀) y - π y) * g y) -
              ∑ y : S, (((P ^ t_burn) x₀) y - π y) * (B / 2) := by
            rw [hzero, sub_zero, ← sum_sub_distrib]
            exact sum_congr rfl fun y _ ↦ by ring
        _ = ∑ y : S, (((P ^ t_burn) x₀) y - π y) * (g y - B / 2) := by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ ↦ by ring
    rw [hcenter]
    calc |∑ y : S, (((P ^ t_burn) x₀) y - π y) * (g y - B / 2)|
        ≤ ∑ y : S, |(((P ^ t_burn) x₀) y - π y) * (g y - B / 2)| := abs_sum_le_sum_abs _ _
      _ = ∑ y : S, |((P ^ t_burn) x₀) y - π y| * |g y - B / 2| :=
          sum_congr rfl fun y _ ↦ abs_mul _ _
      _ ≤ ∑ y : S, |((P ^ t_burn) x₀) y - π y| * (B / 2) :=
          sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hg_abs y) (abs_nonneg _)
      _ = B * tvDistVec ((P ^ t_burn) x₀) π := by rw [← sum_mul, tvDistVec_apply]; ring

/-- Burn-in event probability contraction: for every horizon $m$, burn-in length
$t_{\mathrm{burn}}$, initial state $x_0 \in S$, and finite-window event
$E \subseteq (\mathrm{Fin}\ m \to S)$,
$\bigl|\mathbb{P}_{x_0}((X_{t_{\mathrm{burn}}}, \dots, X_{t_{\mathrm{burn}} + m - 1}) \in E) -
\mathbb{P}_\pi((X_0, \dots, X_{m - 1}) \in E)\bigr| \le
d_{\mathrm{TV}}(P^{t_{\mathrm{burn}}}(x_0, \cdot), \pi)$. -/
theorem abs_measureReal_shift_chainLawFrom_sub_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π) (x₀ : S) (t_burn m : ℕ)
    (E : Set (Fin m → S)) :
    |(chainLawFrom hP x₀).real {ω | (fun i : Fin m ↦ ω (t_burn + i)) ∈ E} -
        (stationaryChainLaw hP hπ_prob).real {ω | (fun i : Fin m ↦ ω i) ∈ E}| ≤
      tvDistVec ((P ^ t_burn) x₀) π := by
  let G : (Fin m → S) → ℝ := E.indicator (fun _ ↦ 1)
  have hG (q : Fin m → S) : G q ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [G]; by_cases hq : q ∈ E <;> simp [hq]
  have hind (μ : Measure (ℕ → S)) (s : ℕ) :
      μ.real {ω | (fun i : Fin m ↦ ω (s + i)) ∈ E} =
        ∫ ω, G (fun i : Fin m ↦ ω (s + i)) ∂μ := by
    have hmeas : MeasurableSet {ω : ℕ → S | (fun i : Fin m ↦ ω (s + i)) ∈ E} :=
      (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (s + i.1)) MeasurableSet.of_discrete
    have heq : (fun ω : ℕ → S ↦ G (fun i : Fin m ↦ ω (s + i))) =
        {ω : ℕ → S | (fun i : Fin m ↦ ω (s + i)) ∈ E}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h : (fun i : Fin m ↦ ω (s + i)) ∈ E <;> simp [G, h]
    rw [heq, integral_indicator_const _ hmeas, smul_eq_mul, mul_one]
  have h0 : {ω : ℕ → S | (fun i : Fin m ↦ ω i) ∈ E} =
      {ω : ℕ → S | (fun i : Fin m ↦ ω (0 + i)) ∈ E} := by ext ω; simp
  rw [hind (chainLawFrom hP x₀) t_burn, h0, hind (stationaryChainLaw hP hπ_prob) 0]
  have hbd := abs_integral_shift_chainLawFrom_sub_le hP hπ_prob x₀ t_burn m zero_le_one hG
  simpa only [zero_add, one_mul] using hbd

/-- Upper bound on the probability of a shifted finite-window event after burn-in via the
stationary probability plus the $t_{\mathrm{burn}}$-step total-variation distance. -/
lemma measureReal_shift_chainLawFrom_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π) (x₀ : S) (t_burn m : ℕ)
    (E : Set (Fin m → S)) :
    (chainLawFrom hP x₀).real {ω | (fun i : Fin m ↦ ω (t_burn + i)) ∈ E} ≤
      (stationaryChainLaw hP hπ_prob).real {ω | (fun i : Fin m ↦ ω i) ∈ E} +
        tvDistVec ((P ^ t_burn) x₀) π := by
  linarith [(abs_le.mp (abs_measureReal_shift_chainLawFrom_sub_le hP hπ_prob x₀ t_burn m E)).2]

/-- Upper bound on the probability that a burn-in-shifted empirical average lands in `A` via the
corresponding stationary empirical-average probability plus $t_{\mathrm{burn}}$-step total
variation. -/
lemma measureReal_pathMean_shift_chainLawFrom_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ_prob : IsProbDist π) (x₀ : S) (t_burn m : ℕ)
    (f : S → ℝ) (A : Set ℝ) :
    (chainLawFrom hP x₀).real {ω | pathMean f m (fun t ↦ ω (t_burn + t)) ∈ A} ≤
      (stationaryChainLaw hP hπ_prob).real {ω | pathMean f m ω ∈ A} +
        tvDistVec ((P ^ t_burn) x₀) π := by
  simpa only [pathMean_apply, Set.mem_ofPred_eq] using
    measureReal_shift_chainLawFrom_le hP hπ_prob x₀ t_burn m
      {q : Fin m → S | (1 / (m : ℝ)) * ∑ i : Fin m, f (q i) ∈ A}

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma sum_fin_double_lag {m : ℕ} (a : ℕ → ℝ) :
    (∑ t : Fin m, ∑ r : Fin m, a (Int.natAbs ((r : ℤ) - (t : ℤ)))) =
      (m : ℝ) * a 0 + 2 * ∑ s ∈ Finset.Ico 1 m, ((m - s : ℕ) : ℝ) * a s := by
  have hrow (t : Fin m) : (∑ r : Fin m, a (Int.natAbs ((r : ℤ) - (t : ℤ)))) =
      a 0 + (∑ r ∈ univ.filter (fun r : Fin m ↦ t < r), a (r.1 - t.1)) +
        (∑ r ∈ univ.filter (fun r : Fin m ↦ r < t), a (t.1 - r.1)) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not univ (fun r : Fin m ↦ r = t)
      (fun r : Fin m ↦ a (Int.natAbs ((r : ℤ) - (t : ℤ))))).symm
    rw [Finset.filter_eq' univ t] at hpart
    simp only [mem_univ, ↓reduceIte, sum_singleton, sub_self, Int.natAbs_zero] at hpart
    have hne := (Finset.sum_filter_add_sum_filter_not (univ.filter (fun r : Fin m ↦ ¬ r = t))
      (fun r : Fin m ↦ t < r) (fun r : Fin m ↦ a (Int.natAbs ((r : ℤ) - (t : ℤ))))).symm
    have hf1 : (univ.filter (fun r : Fin m ↦ ¬ r = t)).filter (fun r : Fin m ↦ t < r) =
        univ.filter (fun r : Fin m ↦ t < r) := by
      ext r; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
    have hf2 : (univ.filter (fun r : Fin m ↦ ¬ r = t)).filter (fun r : Fin m ↦ ¬ t < r) =
        univ.filter (fun r : Fin m ↦ r < t) := by
      ext r; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hf1, hf2] at hne
    have hs1 : ∑ r ∈ univ.filter (fun r : Fin m ↦ t < r), a (Int.natAbs ((r : ℤ) - (t : ℤ))) =
        ∑ r ∈ univ.filter (fun r : Fin m ↦ t < r), a (r.1 - t.1) :=
      sum_congr rfl fun r hr ↦ by congr 1; have := (mem_filter.mp hr).2; omega
    have hs2 : ∑ r ∈ univ.filter (fun r : Fin m ↦ r < t), a (Int.natAbs ((r : ℤ) - (t : ℤ))) =
        ∑ r ∈ univ.filter (fun r : Fin m ↦ r < t), a (t.1 - r.1) :=
      sum_congr rfl fun r hr ↦ by congr 1; have := (mem_filter.mp hr).2; omega
    rw [hpart, hne, hs1, hs2, add_assoc]
  have hsymm : (∑ t : Fin m, ∑ r ∈ univ.filter (fun r : Fin m ↦ r < t), a (t.1 - r.1)) =
      ∑ t : Fin m, ∑ r ∈ univ.filter (fun r : Fin m ↦ t < r), a (r.1 - t.1) := by
    simp_rw [sum_filter]; rw [sum_comm]
  have hupper : (∑ t : Fin m, ∑ r ∈ univ.filter (fun r : Fin m ↦ t < r), a (r.1 - t.1)) =
      ∑ s ∈ Finset.Ico 1 m, ((m - s : ℕ) : ℝ) * a s := by
    simp_rw [sum_filter]
    have hfib (t : Fin m) : (∑ r : Fin m, if t < r then a (r.1 - t.1) else 0) =
        ∑ s ∈ Finset.Ico 1 m, if t.1 + s < m then a s else 0 := by
      refine Finset.sum_bij_ne_zero (fun r _ _ ↦ r.1 - t.1) ?_ ?_ ?_ ?_
      · intro r _ hne; have hlt : t < r := by by_contra! hle; simp [hle] at hne
        rw [Fin.lt_def] at hlt; rw [mem_Ico]; exact ⟨by omega, by omega⟩
      · intro r₁ _ hne₁ r₂ _ hne₂ heq
        have hlt₁ : t < r₁ := by by_contra! hle; simp [hle] at hne₁
        have hlt₂ : t < r₂ := by by_contra! hle; simp [hle] at hne₂
        rw [Fin.lt_def] at hlt₁ hlt₂; ext; omega
      · intro s hs hne; by_cases hts : t.1 + s < m
        · have hlt : t < ⟨t.1 + s, hts⟩ := by
            change t.1 < t.1 + s; have := (mem_Ico.mp hs).1; omega
          exact ⟨⟨t.1 + s, hts⟩, mem_univ _,
            by simp [hlt, show a s ≠ 0 by simpa [hts] using hne], by simp⟩
        · simp [hts] at hne
      · intro r _ hne; have hlt : t < r := by by_contra! hle; simp [hle] at hne
        rw [Fin.lt_def] at hlt
        simp [Fin.lt_def.mpr hlt, show t.1 + (r.1 - t.1) < m by omega]
    simp_rw [hfib]; rw [sum_comm]
    refine sum_congr rfl fun s hs ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]; congr 1; norm_cast; rw [← card_range (m - s)]
    refine Finset.card_bij (fun t _ ↦ t.1) ?_ ?_ ?_
    · intro t ht; rw [mem_range]; have := (mem_filter.mp ht).2; omega
    · intro t₁ _ t₂ _ heq; exact Fin.ext heq
    · intro k hk; rw [mem_range] at hk
      exact ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, by simp; omega⟩, rfl⟩
  simp_rw [hrow, sum_add_distrib]
  rw [hsymm, hupper, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Variance bound for stationary empirical averages of block-constant observables:
for every partition $\mathcal{S}$ and every $g \in \mathcal{F}_{\mathcal{S}}$,
$\mathrm{Var}\!\left(\frac{1}{m}\sum_{t=0}^{m-1} g(X_t)\right) \le
\frac{2 \tau_{\mathcal{S}}}{m} \mathrm{Var}_\pi(g)$. -/
theorem pathVariance_pathMean_le_restrictedRelaxationTime {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r)
    (𝒮 : Finpartition (univ : Finset S)) {g : S → ℝ}
    (hg_block : IsBlockConstant 𝒮 g) {m : ℕ} (hm : 1 ≤ m) :
    pathVariance hP hπ_prob (pathMean g m) ≤
      (2 * restrictedRelaxationTime P π 𝒮 / (m : ℝ)) * stationaryVar π g := by
  have hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let g₀ : S → ℝ := fun x ↦ g x - stationaryExp π g
  have hvar_eq : pathVariance hP hπ_prob (pathMean g m) =
      ∫ ω, (pathMean g₀ m ω) ^ 2 ∂(stationaryChainLaw hP hπ_prob) := by
    rw [pathVariance_def, integral_stationaryChainLaw_pathMean hP hrev hπ_prob hm g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    suffices pathMean g m ω - stationaryExp π g = pathMean g₀ m ω by rw [this]
    simp only [pathMean_apply, g₀, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hm_pos.ne']
  rw [hvar_eq, ← stationaryVar_sub_const hπ_prob g (stationaryExp π g)]
  have hsq_expand : (∫ ω, (pathMean g₀ m ω) ^ 2 ∂(stationaryChainLaw hP hπ_prob)) =
      (1 / (m : ℝ) ^ 2) * ∑ t : Fin m, ∑ r : Fin m,
        l2Inner π g₀ (P ^ (Int.natAbs ((r : ℤ) - (t : ℤ))) *ᵥ g₀) := by
    have hpt (ω : ℕ → S) : (pathMean g₀ m ω) ^ 2 =
        (1 / (m : ℝ) ^ 2) * ∑ tr : Fin m × Fin m,
          (fun p : Fin (m + 1) → S ↦ g₀ (p ⟨tr.1.1, by omega⟩) * g₀ (p ⟨tr.2.1, by omega⟩))
            (fun i : Fin (m + 1) ↦ ω i) := by
      rw [pathMean_apply, mul_pow, div_pow, one_pow, sq (∑ _ : Fin m, _), Fintype.sum_prod_type,
        sum_mul]
      simp_rw [mul_sum]
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_stationaryChainLaw_prefix_sum hP hπ_prob m
        (fun (tr : Fin m × Fin m) (p : Fin (m + 1) → S) ↦
          g₀ (p ⟨tr.1.1, by omega⟩) * g₀ (p ⟨tr.2.1, by omega⟩)),
      Fintype.sum_prod_type]
    congr 1; refine sum_congr rfl fun t _ ↦ sum_congr rfl fun r _ ↦ ?_
    change ∫ ω, g₀ (ω t.1) * g₀ (ω r.1) ∂(stationaryChainLaw hP hπ_prob) = _
    rcases le_total t.1 r.1 with htr | hrt
    · rw [show Int.natAbs ((r : ℤ) - (t : ℤ)) = r.1 - t.1 by omega,
        integral_stationaryChainLaw_mul_of_le hP hrev hπ_prob htr g₀]
    · have hcomm : (fun ω : ℕ → S ↦ g₀ (ω t.1) * g₀ (ω r.1)) =
          fun ω : ℕ → S ↦ g₀ (ω r.1) * g₀ (ω t.1) := funext fun ω ↦ mul_comm _ _
      rw [show Int.natAbs ((r : ℤ) - (t : ℤ)) = t.1 - r.1 by omega, hcomm,
        integral_stationaryChainLaw_mul_of_le hP hrev hπ_prob hrt g₀]
  obtain ⟨hsumm, htsum_le⟩ := tsum_l2Inner_pow_le_restrictedRelaxationTime hP hIrr hrev hπ_prob
    hspec 𝒮 (stationaryExp_sub_self hπ_prob g) (isBlockConstant_sub_const hg_block _)
  have hnonneg (s : ℕ) : 0 ≤ l2Inner π g₀ (P ^ s *ᵥ g₀) :=
    l2Inner_pow_mulVec_nonneg_of_spectrum_nonneg hP hrev hπ_prob hπ hspec
      (stationaryExp_sub_self hπ_prob g) s
  have hlag_bound : (m : ℝ) * l2Inner π g₀ (P ^ 0 *ᵥ g₀) +
      2 * ∑ s ∈ Finset.Ico 1 m, ((m - s : ℕ) : ℝ) * l2Inner π g₀ (P ^ s *ᵥ g₀) ≤
      2 * (m : ℝ) * ∑' s : ℕ, l2Inner π g₀ (P ^ s *ᵥ g₀) := by
    have h1 : ∑ s ∈ Finset.Ico 1 m, ((m - s : ℕ) : ℝ) * l2Inner π g₀ (P ^ s *ᵥ g₀) ≤
        (m : ℝ) * ∑ s ∈ Finset.Ico 1 m, l2Inner π g₀ (P ^ s *ᵥ g₀) := by
      rw [mul_sum]; exact sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m s) (hnonneg s)
    have h2 : ∑ s ∈ Finset.Ico 1 m, l2Inner π g₀ (P ^ s *ᵥ g₀) ≤
        ∑' s : ℕ, l2Inner π g₀ (P ^ (s + 1) *ᵥ g₀) := by
      have hsub0 : 0 ∉ Finset.Ico 1 m := by simp
      have hsum_add : l2Inner π g₀ (P ^ 0 *ᵥ g₀) +
          ∑ s ∈ Finset.Ico 1 m, l2Inner π g₀ (P ^ s *ᵥ g₀) ≤
          ∑' s : ℕ, l2Inner π g₀ (P ^ s *ᵥ g₀) := by
        rw [← sum_insert (f := fun s ↦ l2Inner π g₀ (P ^ s *ᵥ g₀)) hsub0]
        exact hsumm.sum_le_tsum (insert 0 (Finset.Ico 1 m)) fun s _ ↦ hnonneg s
      rw [hsumm.tsum_eq_zero_add] at hsum_add; linarith
    rw [hsumm.tsum_eq_zero_add]; nlinarith [hnonneg 0, hm_pos]
  rw [hsq_expand, sum_fin_double_lag (fun s ↦ l2Inner π g₀ (P ^ s *ᵥ g₀))]
  calc (1 / (m : ℝ) ^ 2) *
        ((m : ℝ) * l2Inner π g₀ (P ^ 0 *ᵥ g₀) +
          2 * ∑ s ∈ Finset.Ico 1 m, ((m - s : ℕ) : ℝ) * l2Inner π g₀ (P ^ s *ᵥ g₀))
      ≤ (1 / (m : ℝ) ^ 2) * (2 * (m : ℝ) * ∑' s : ℕ, l2Inner π g₀ (P ^ s *ᵥ g₀)) :=
        mul_le_mul_of_nonneg_left hlag_bound (by positivity)
    _ = (2 / (m : ℝ)) * ∑' s : ℕ, l2Inner π g₀ (P ^ s *ᵥ g₀) := by field_simp [hm_pos.ne']
    _ ≤ (2 / (m : ℝ)) * (restrictedRelaxationTime P π 𝒮 * stationaryVar π g₀) :=
        mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = (2 * restrictedRelaxationTime P π 𝒮 / (m : ℝ)) * stationaryVar π g₀ := by ring

/-- Variance bound for stationary empirical averages under the standard relaxation time:
for every observable $f : S \to \mathbb{R}$,
$\mathrm{Var}\!\left(\frac{1}{m}\sum_{t=0}^{m-1} f(X_t)\right) \le
\frac{2 \tau_{\mathrm{rel}}}{m} \mathrm{Var}_\pi(f)$. -/
theorem pathVariance_pathMean_le_relaxationTime {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r)
    (f : S → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    pathVariance hP hπ_prob (pathMean f m) ≤
      (2 * variationalRelaxationTime P π / (m : ℝ)) * stationaryVar π f := by
  have hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  have h := pathVariance_pathMean_le_restrictedRelaxationTime hP hIrr hrev hπ_prob hspec
    ⊥ (isBlockConstant_bot f) hm
  rwa [restrictedRelaxationTime_bot_eq hπ] at h

end PathLaw

/-! ### 3. Relative-Error Mean Estimation via Median of Independent Trajectories -/

section MeanEstimation

/-- Empirical median of $R$ real samples `x : Fin R → ℝ`, defined as the `(R / 2)`-th order
statistic of the sorted list of values. -/
def sampleMedian {R : ℕ} (x : Fin R → ℝ) : ℝ :=
  ((List.ofFn x).mergeSort (· ≤ ·))[R / 2]?.getD 0
lemma sampleMedian_def {R : ℕ} (x : Fin R → ℝ) :
    sampleMedian x = ((List.ofFn x).mergeSort (· ≤ ·))[R / 2]?.getD 0 := by rfl

private lemma card_filter_eq_countP_mergeSort {R : ℕ} (x : Fin R → ℝ) (p : ℝ → Bool) :
    (univ.filter (fun r : Fin R ↦ p (x r))).card =
      ((List.ofFn x).mergeSort (· ≤ ·)).countP p := by
  have hset : univ.filter (fun r : Fin R ↦ p (x r)) =
      ((List.finRange R).filter (p ∘ x)).toFinset := by ext r; simp
  rw [hset, List.toFinset_card_of_nodup ((List.nodup_finRange R).filter _),
    ← List.countP_eq_length_filter,
    (List.mergeSort_perm (List.ofFn x) (· ≤ ·)).countP_eq p, List.ofFn_eq_map, List.countP_map]

private lemma sampleMedian_mem_Icc {R : ℕ} (hodd : Odd R) (x : Fin R → ℝ) {a b : ℝ}
    (hcnt : R / 2 + 1 ≤ (univ.filter (fun r : Fin R ↦ x r ∈ Set.Icc a b)).card) :
    sampleMedian x ∈ Set.Icc a b := by
  obtain ⟨k, rfl⟩ := hodd
  have hkdiv : (2 * k + 1) / 2 = k := by omega
  let L : List ℝ := (List.ofFn x).mergeSort (· ≤ ·)
  have hlen : L.length = 2 * k + 1 := by simp [L]
  have hpairs : ∀ i j (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i] ≤ L[j] := by
    intro i j hi hj hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · simpa [L] using List.pairwise_iff_getElem.mp
        (List.pairwise_mergeSort' (· ≤ ·) (List.ofFn x)) i j hi hj hlt
  have hget : sampleMedian x = L[k]'(by omega) := by
    rw [sampleMedian_def, hkdiv]
    change L[k]?.getD 0 = L[k]'(by omega)
    rw [List.getElem?_eq_getElem (by omega : k < L.length), Option.getD_some]
  rw [hget]
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hlen_take : (L.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
    have htake : (L.take (k + 1)).countP (fun y ↦ decide (y < a)) = k + 1 := by
      rw [List.countP_eq_length.mpr, hlen_take]
      intro y hy; rw [List.mem_iff_getElem] at hy; obtain ⟨i, hi, rfl⟩ := hy
      have hi' : i < k + 1 := by omega
      rw [List.getElem_take, decide_eq_true_iff]
      exact lt_of_le_of_lt (hpairs i k (by omega) (by omega) (by omega)) hlt
    have hle_cnt : k + 1 ≤ L.countP (fun y ↦ decide (y < a)) :=
      htake ▸ (List.take_sublist (k + 1) L).countP_le
    have hcnt_lt : k + 1 ≤ (univ.filter (fun r : Fin (2 * k + 1) ↦ x r < a)).card := by
      have hflt : univ.filter (fun r : Fin (2 * k + 1) ↦ x r < a) =
          univ.filter (fun r : Fin (2 * k + 1) ↦ (decide (x r < a) : Bool)) := by
        ext r; simp
      rw [hflt, card_filter_eq_countP_mergeSort x (fun y ↦ decide (y < a))]
      exact hle_cnt
    have hdisj : Disjoint (univ.filter (fun r : Fin (2 * k + 1) ↦ x r < a))
        (univ.filter (fun r : Fin (2 * k + 1) ↦ x r ∈ Set.Icc a b)) :=
      disjoint_left.mpr fun r hr1 hr2 ↦ by
        simp only [mem_filter, Set.mem_Icc] at hr1 hr2; linarith [hr1.2, hr2.2.1]
    have hcard_le := card_le_univ (univ.filter (fun r : Fin (2 * k + 1) ↦ x r < a) ∪
      univ.filter (fun r : Fin (2 * k + 1) ↦ x r ∈ Set.Icc a b))
    rw [card_union_of_disjoint hdisj, Fintype.card_fin] at hcard_le; omega
  · by_contra! hgt
    have hlen_drop : (L.drop k).length = k + 1 := by rw [List.length_drop]; omega
    have hdrop : (L.drop k).countP (fun y ↦ decide (b < y)) = k + 1 := by
      rw [List.countP_eq_length.mpr, hlen_drop]
      intro y hy; rw [List.mem_iff_getElem] at hy; obtain ⟨i, hi, rfl⟩ := hy
      have hi' : i < k + 1 := by omega
      rw [List.getElem_drop, decide_eq_true_iff]
      exact lt_of_lt_of_le hgt (hpairs k (k + i) (by omega) (by omega) (by omega))
    have hle_cnt : k + 1 ≤ L.countP (fun y ↦ decide (b < y)) :=
      hdrop ▸ (List.drop_sublist k L).countP_le
    have hcnt_gt : k + 1 ≤ (univ.filter (fun r : Fin (2 * k + 1) ↦ b < x r)).card := by
      have hflt : univ.filter (fun r : Fin (2 * k + 1) ↦ b < x r) =
          univ.filter (fun r : Fin (2 * k + 1) ↦ (decide (b < x r) : Bool)) := by
        ext r; simp
      rw [hflt, card_filter_eq_countP_mergeSort x (fun y ↦ decide (b < y))]
      exact hle_cnt
    have hdisj : Disjoint (univ.filter (fun r : Fin (2 * k + 1) ↦ b < x r))
        (univ.filter (fun r : Fin (2 * k + 1) ↦ x r ∈ Set.Icc a b)) :=
      disjoint_left.mpr fun r hr1 hr2 ↦ by
        simp only [mem_filter, Set.mem_Icc] at hr1 hr2; linarith [hr1.2, hr2.2.2]
    have hcard_le := card_le_univ (univ.filter (fun r : Fin (2 * k + 1) ↦ b < x r) ∪
      univ.filter (fun r : Fin (2 * k + 1) ↦ x r ∈ Set.Icc a b))
    rw [card_union_of_disjoint hdisj, Fintype.card_fin] at hcard_le; omega

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Single-trajectory Chebyshev concentration bound: for $g \in \mathcal{F}_{\mathcal{S}}$ taking
values in $[0, 1]$ with $\mu = \mathbb{E}_\pi[g] > 0$, a stationary trajectory of length
$m_0 \ge 16 \tau_{\mathcal{S}} / (\mu \varepsilon^2)$ achieves relative error at most $\varepsilon$
with failure probability at most $1 / 8$. -/
theorem chebyshev_pathMean_prob_le_eighth {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r)
    (𝒮 : Finpartition (univ : Finset S)) {g : S → ℝ}
    (hg_block : IsBlockConstant 𝒮 g) (hg_range : ∀ x, g x ∈ Set.Icc 0 1)
    (hμ : 0 < stationaryExp π g) {ε : ℝ} (hε : 0 < ε) {m₀ : ℕ} (hm₀_pos : 1 ≤ m₀)
    (hm₀ : 16 * restrictedRelaxationTime P π 𝒮 / (stationaryExp π g * ε ^ 2) ≤ m₀) :
    (stationaryChainLaw hP hπ_prob).real
        {ω | ε * stationaryExp π g < |pathMean g m₀ ω - stationaryExp π g|} ≤ 1 / 8 := by
  set μ := stationaryExp π g
  have hm₀_cast_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr (by omega)
  have hεμ_pos : 0 < ε * μ := mul_pos hε hμ
  have huniv : (univ : Finset S).Nonempty := Finset.univ_nonempty_iff.mpr hπ_prob.nonempty
  let F : (ℕ → S) → ℝ := fun ω ↦ (pathMean g m₀ ω - μ) ^ 2
  have hF_meas : Measurable F := by
    have hpm : Measurable (pathMean g m₀) := by
      rw [pathMean_def]
      exact (Finset.measurable_fun_sum univ fun t _ ↦
        (Measurable.of_discrete : Measurable g).comp (measurable_pi_apply t.1)).const_mul _
    exact (hpm.sub measurable_const).pow_const 2
  have hF_int : Integrable F (stationaryChainLaw hP hπ_prob) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable
      ((univ.sup' huniv (fun x ↦ |g x|) + |μ|) ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hmean_bd : |pathMean g m₀ ω| ≤ univ.sup' huniv (fun x ↦ |g x|) := by
      simp only [pathMean_apply, abs_mul, abs_of_pos (one_div_pos.mpr hm₀_cast_pos)]
      calc (1 / (m₀ : ℝ)) * |∑ t : Fin m₀, g (ω t.1)|
          ≤ (1 / (m₀ : ℝ)) * ∑ t : Fin m₀, |g (ω t.1)| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (m₀ : ℝ)) * ∑ _t : Fin m₀, univ.sup' huniv (fun x ↦ |g x|) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun t _ ↦
              le_sup' (fun x ↦ |g x|) (mem_univ (ω t.1))) (by positivity)
        _ = univ.sup' huniv (fun x ↦ |g x|) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hm₀_cast_pos.ne']
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (add_nonneg
        (le_sup'_of_le (fun x ↦ |g x|) (mem_univ (ω 0)) (abs_nonneg _)) (abs_nonneg _))]
      exact (abs_sub _ _).trans (add_le_add_left hmean_bd _))
  have hsub : {ω | ε * μ < |pathMean g m₀ ω - μ|} ⊆ {ω | (ε * μ) ^ 2 ≤ F ω} := by
    intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢
    exact sq_le_sq.mpr (by rw [abs_of_pos hεμ_pos]; exact hω.le)
  have hmarkov : (ε * μ) ^ 2 * (stationaryChainLaw hP hπ_prob).real
      {ω | (ε * μ) ^ 2 ≤ F ω} ≤ ∫ ω, F ω ∂(stationaryChainLaw hP hπ_prob) :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hF_int _
  have hint_var : ∫ ω, F ω ∂(stationaryChainLaw hP hπ_prob) =
      pathVariance hP hπ_prob (pathMean g m₀) := by
    rw [pathVariance_def, integral_stationaryChainLaw_pathMean hP hrev hπ_prob hm₀_pos g]
  have hvar_bd : pathVariance hP hπ_prob (pathMean g m₀) ≤ (1 / 8 : ℝ) * (ε * μ) ^ 2 := by
    have h1 := pathVariance_pathMean_le_restrictedRelaxationTime hP hIrr hrev hπ_prob hspec
      𝒮 hg_block hm₀_pos
    have hcoeff_nonneg : 0 ≤ 2 * restrictedRelaxationTime P π 𝒮 / (m₀ : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (restrictedRelaxationTime_nonneg hP.nonneg
        hπ_prob.nonneg 𝒮)) hm₀_cast_pos.le
    have h2 : (2 * restrictedRelaxationTime P π 𝒮 / (m₀ : ℝ)) * stationaryVar π g ≤
        (2 * restrictedRelaxationTime P π 𝒮 / (m₀ : ℝ)) * μ :=
      mul_le_mul_of_nonneg_left (stationaryVar_le_stationaryExp hπ_prob hg_range) hcoeff_nonneg
    have h3 : 16 * restrictedRelaxationTime P π 𝒮 ≤ (m₀ : ℝ) * (μ * ε ^ 2) :=
      (div_le_iff₀ (mul_pos hμ (sq_pos_of_pos hε))).mp hm₀
    have h4 : (2 * restrictedRelaxationTime P π 𝒮 / (m₀ : ℝ)) * μ ≤
        (1 / 8 : ℝ) * (ε * μ) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hm₀_cast_pos]; nlinarith
    exact h1.trans (h2.trans h4)
  have hprod_le : (ε * μ) ^ 2 *
      (stationaryChainLaw hP hπ_prob).real {ω | ε * μ < |pathMean g m₀ ω - μ|} ≤
      (ε * μ) ^ 2 * (1 / 8 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left
      (measureReal_mono hsub (measure_ne_top (stationaryChainLaw hP hπ_prob) _))
      (sq_nonneg (ε * μ))
    linarith [hmul.trans hmarkov, hint_var, hvar_bd]
  exact le_of_mul_le_mul_left hprod_le (sq_pos_of_pos hεμ_pos)

/-- Median-of-$R$ relative-error estimation under a partition-restricted relaxation time:
taking the median of $R$ independent stationary trajectories of length
$m_0 \ge 16 \tau_{\mathcal{S}} / (\mu \varepsilon^2)$ with $R$ odd and $R \ge 8 \log(2 / \delta)$
estimates $\mu = \mathbb{E}_\pi[g]$ for $g \in \mathcal{F}_{\mathcal{S}}$ ($g : S \to [0, 1]$)
within relative error $\varepsilon$ with failure probability at most $\delta$. -/
theorem median_pathMean_prob_le_delta {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r)
    (𝒮 : Finpartition (univ : Finset S)) {g : S → ℝ}
    (hg_block : IsBlockConstant 𝒮 g) (hg_range : ∀ x, g x ∈ Set.Icc 0 1)
    (hμ : 0 < stationaryExp π g) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {m₀ R : ℕ} (hm₀_pos : 1 ≤ m₀)
    (hm₀ : 16 * restrictedRelaxationTime P π 𝒮 / (stationaryExp π g * ε ^ 2) ≤ m₀)
    (hR_odd : Odd R) (hR : 8 * Real.log (2 / δ) ≤ R) :
    (Measure.pi (fun _ : Fin R ↦ stationaryChainLaw hP hπ_prob)).real
        {Ω : Fin R → (ℕ → S) |
          ε * stationaryExp π g <
            |sampleMedian (fun r ↦ pathMean g m₀ (Ω r)) - stationaryExp π g|} ≤ δ := by
  set μ := stationaryExp π g
  set P₀ := stationaryChainLaw hP hπ_prob
  set Pprod := Measure.pi (fun _ : Fin R ↦ P₀)
  change Pprod.real _ ≤ δ
  let E : Set (ℕ → S) := {ω | ε * μ < |pathMean g m₀ ω - μ|}
  have hE_prob : P₀ E ≤ ENNReal.ofReal (1 / 8 : ℝ) := by
    have hreal := chebyshev_pathMean_prob_le_eighth hP hIrr hrev hπ_prob hspec 𝒮 hg_block
      hg_range hμ hε hm₀_pos hm₀
    rw [← ENNReal.ofReal_toReal (measure_ne_top P₀ E)]; exact ENNReal.ofReal_le_ofReal hreal
  have hfail_sub : {Ω : Fin R → (ℕ → S) |
      ε * μ < |sampleMedian (fun r ↦ pathMean g m₀ (Ω r)) - μ|} ⊆
      ⋃ A ∈ (univ : Finset (Fin R)).powersetCard (R / 2 + 1), {Ω | ∀ r ∈ A, Ω r ∈ E} := by
    intro Ω hΩ; rw [Set.mem_ofPred_eq] at hΩ
    have hgood_lt : (univ.filter (fun r : Fin R ↦
        pathMean g m₀ (Ω r) ∈ Set.Icc (μ - ε * μ) (μ + ε * μ))).card < R / 2 + 1 := by
      by_contra! hge
      have hmed := sampleMedian_mem_Icc hR_odd (fun r ↦ pathMean g m₀ (Ω r)) hge
      rw [Set.mem_Icc] at hmed
      have habs : |sampleMedian (fun r ↦ pathMean g m₀ (Ω r)) - μ| ≤ ε * μ :=
        abs_le.mpr ⟨by linarith [hmed.1], by linarith [hmed.2]⟩
      linarith
    have hgood_eq : univ.filter (fun r : Fin R ↦
        pathMean g m₀ (Ω r) ∈ Set.Icc (μ - ε * μ) (μ + ε * μ)) =
        univ.filter (fun r : Fin R ↦ ¬ (Ω r ∈ E)) := by
      ext r; simp only [mem_filter, mem_univ, true_and, Set.mem_Icc, E, Set.mem_ofPred_eq,
        not_lt, abs_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin R)))
      (p := fun r : Fin R ↦ Ω r ∈ E)
    rw [card_univ, Fintype.card_fin, ← hgood_eq] at hpart
    obtain ⟨k, hkR⟩ := hR_odd
    have hbad_ge : R / 2 + 1 ≤ (univ.filter (fun r : Fin R ↦ Ω r ∈ E)).card := by omega
    obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hbad_ge
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    exact ⟨A, Finset.mem_powersetCard.mpr ⟨subset_univ A, hA_card⟩,
      fun r hr ↦ (mem_filter.mp (hA_sub hr)).2⟩
  have hsingle (A : Finset (Fin R)) (hA : A.card = R / 2 + 1) :
      Pprod.real {Ω : Fin R → (ℕ → S) | ∀ r ∈ A, Ω r ∈ E} ≤ (1 / 8 : ℝ) ^ (R / 2 + 1) := by
    have hpi_eq : {Ω : Fin R → (ℕ → S) | ∀ r ∈ A, Ω r ∈ E} =
        Set.pi Set.univ (fun r : Fin R ↦ if r ∈ A then E else Set.univ) := by
      ext Ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact forall_congr' fun r ↦ by by_cases hr : r ∈ A <;> simp [hr]
    rw [Measure.real, hpi_eq, Measure.pi_pi]
    have hterm : ∀ r ∈ (univ : Finset (Fin R)),
        P₀ (if r ∈ A then E else Set.univ) ≤
          if r ∈ A then ENNReal.ofReal (1 / 8 : ℝ) else 1 := by
      intro r _; split_ifs
      · exact hE_prob
      · exact prob_le_one
    have hprod_le : (∏ r : Fin R, P₀ (if r ∈ A then E else Set.univ)) ≤
        ENNReal.ofReal ((1 / 8 : ℝ) ^ (R / 2 + 1)) := by
      calc ∏ r : Fin R, P₀ (if r ∈ A then E else Set.univ)
          ≤ ∏ r : Fin R, (if r ∈ A then ENNReal.ofReal (1 / 8 : ℝ) else 1) :=
            Finset.prod_le_prod hterm
        _ = ∏ _r ∈ A, ENNReal.ofReal (1 / 8 : ℝ) := by
            rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, univ_inter]
        _ = ENNReal.ofReal ((1 / 8 : ℝ) ^ (R / 2 + 1)) := by
            rw [prod_const, hA, ← ENNReal.ofReal_pow (by norm_num)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hunion : Pprod.real
      (⋃ A ∈ (univ : Finset (Fin R)).powersetCard (R / 2 + 1), {Ω | ∀ r ∈ A, Ω r ∈ E}) ≤
      ∑ A ∈ (univ : Finset (Fin R)).powersetCard (R / 2 + 1),
        Pprod.real {Ω : Fin R → (ℕ → S) | ∀ r ∈ A, Ω r ∈ E} :=
    measureReal_biUnion_finset_le _ _
  have hsum_le : ∑ A ∈ (univ : Finset (Fin R)).powersetCard (R / 2 + 1),
      Pprod.real {Ω : Fin R → (ℕ → S) | ∀ r ∈ A, Ω r ∈ E} ≤
      (2 : ℝ) ^ R * (1 / 8 : ℝ) ^ (R / 2 + 1) := by
    calc ∑ A ∈ (univ : Finset (Fin R)).powersetCard (R / 2 + 1),
          Pprod.real {Ω : Fin R → (ℕ → S) | ∀ r ∈ A, Ω r ∈ E}
        ≤ ∑ _A ∈ (univ : Finset (Fin R)).powersetCard (R / 2 + 1),
            (1 / 8 : ℝ) ^ (R / 2 + 1) :=
          sum_le_sum fun A hA ↦ hsingle A (Finset.mem_powersetCard.mp hA).2
      _ = (((univ : Finset (Fin R)).powersetCard (R / 2 + 1)).card : ℝ) *
            (1 / 8 : ℝ) ^ (R / 2 + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ R * (1 / 8 : ℝ) ^ (R / 2 + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Finset.card_powersetCard, card_univ, Fintype.card_fin]
          exact_mod_cast Nat.choose_le_two_pow R (R / 2 + 1)
  obtain ⟨k, hkR⟩ := hR_odd
  have hpow_bound : (2 : ℝ) ^ R * (1 / 8 : ℝ) ^ (R / 2 + 1) ≤ 2 * Real.exp (-((R : ℝ) / 8)) := by
    have hkdiv : (2 * k + 1) / 2 = k := by omega
    rw [hkR, hkdiv]
    have h2 : (2 : ℝ) ^ (2 * k + 1) * (1 / 8 : ℝ) ^ (k + 1) =
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      clear * -
      induction k with
      | zero => norm_num
      | succ m ih =>
        calc (2 : ℝ) ^ (2 * (m + 1) + 1) * (1 / 8 : ℝ) ^ (m + 1 + 1)
            = ((2 : ℝ) ^ (2 * m + 1) * (1 / 8 : ℝ) ^ (m + 1)) * (4 * (1 / 8)) := by
              rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, pow_add]; ring
          _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by rw [ih, pow_succ]; ring
    have hexp_half : (1 / 2 : ℝ) ^ (k + 1) ≤ Real.exp (-(((2 * k + 1 : ℕ) : ℝ) / 8)) := by
      have hpos_half : (0 : ℝ) < 1 / 2 := by norm_num
      rw [← Real.exp_log hpos_half, ← Real.exp_nat_mul, Real.exp_le_exp, one_div, Real.log_inv]
      have hhl := half_le_log_two
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast; nlinarith
    rw [h2]
    have hpow_succ : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  have hdelta_bound : 2 * Real.exp (-((R : ℝ) / 8)) ≤ δ := by
    have hlog : Real.log (2 / δ) = -Real.log (δ / 2) := by
      rw [show (2 / δ : ℝ) = (δ / 2)⁻¹ by field_simp [hδ.ne'], Real.log_inv]
    have h1 : -((R : ℝ) / 8) ≤ Real.log (δ / 2) := by linarith
    calc 2 * Real.exp (-((R : ℝ) / 8))
        ≤ 2 * Real.exp (Real.log (δ / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by norm_num)
      _ = 2 * (δ / 2) := by rw [Real.exp_log (half_pos hδ)]
      _ = δ := by ring
  exact ((measureReal_mono hfail_sub (measure_ne_top Pprod _)).trans hunion).trans
    (hsum_le.trans (hpow_bound.trans hdelta_bound))

/-- Standard relaxation-time specialization of `median_pathMean_prob_le_delta` for an arbitrary
observable $f : S \to [0, 1]$ with $\mu = \mathbb{E}_\pi[f] > 0$. -/
theorem median_pathMean_prob_le_delta_standard {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r)
    {f : S → ℝ} (hf_range : ∀ x, f x ∈ Set.Icc 0 1)
    (hμ : 0 < stationaryExp π f) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {m₀ R : ℕ} (hm₀_pos : 1 ≤ m₀)
    (hm₀ : 16 * variationalRelaxationTime P π / (stationaryExp π f * ε ^ 2) ≤ m₀)
    (hR_odd : Odd R) (hR : 8 * Real.log (2 / δ) ≤ R) :
    (Measure.pi (fun _ : Fin R ↦ stationaryChainLaw hP hπ_prob)).real
        {Ω : Fin R → (ℕ → S) |
          ε * stationaryExp π f <
            |sampleMedian (fun r ↦ pathMean f m₀ (Ω r)) - stationaryExp π f|} ≤ δ := by
  have hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  rw [← restrictedRelaxationTime_bot_eq hπ] at hm₀
  exact median_pathMean_prob_le_delta hP hIrr hrev hπ_prob hspec ⊥ (isBlockConstant_bot f)
    hf_range hμ hε hδ hm₀_pos hm₀ hR_odd hR

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem dirichletForm_le_stationaryVar_of_spectrum_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r) (f : S → ℝ) :
    dirichletForm P π f ≤ stationaryVar π f := by
  have hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  set g : S → ℝ := fun x ↦ f x - stationaryExp π f
  have hvar_eq : stationaryVar π f = l2Inner π g (P ^ 0 *ᵥ g) := by
    rw [pow_zero, one_mulVec, ← stationaryVar_eq_l2Inner_sub]
  have hsub : dirichletForm P π f = l2Inner π g (P ^ 0 *ᵥ g) - l2Inner π g (P ^ 1 *ᵥ g) := by
    rw [← dirichletForm_sub_const P π f (stationaryExp π f), dirichletForm_eq_l2Inner_sub hP hrev g]
    simp only [pow_zero, one_mulVec, pow_one, l2Inner_def, Pi.sub_apply, mul_sub, sum_sub_distrib]
  have hnonneg : 0 ≤ l2Inner π g (P ^ 1 *ᵥ g) :=
    l2Inner_pow_mulVec_nonneg_of_spectrum_nonneg hP hrev hπ_prob hπ hspec
      (stationaryExp_sub_self hπ_prob f) 1
  linarith

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem one_le_restrictedRelaxationTime_of_two_parts {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r)
    {𝒮 : Finpartition (univ : Finset S)} (hcard : 2 ≤ 𝒮.parts.card) :
    1 ≤ restrictedRelaxationTime P π 𝒮 := by
  have hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  have hne : 𝒮.parts.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨B, hB⟩ := hne
  have hrest_nonempty : (𝒮.parts.erase B).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hB]; omega
  obtain ⟨B', hB'⟩ := hrest_nonempty
  have hB'_mem : B' ∈ 𝒮.parts := Finset.mem_of_mem_erase hB'
  have hB'_ne : B' ≠ B := Finset.ne_of_mem_erase hB'
  obtain ⟨x, hx⟩ := 𝒮.nonempty_of_mem_parts hB
  obtain ⟨y, hy⟩ := 𝒮.nonempty_of_mem_parts hB'_mem
  let g : S → ℝ := fun z ↦ if z ∈ B then 1 else 0
  have hg_block : IsBlockConstant 𝒮 g := by
    rw [isBlockConstant_iff]
    intro C hC a ha b hb
    have hdisj : Disjoint B C ∨ B = C := by
      rcases eq_or_ne B C with rfl | hne_BC
      · exact Or.inr rfl
      · exact Or.inl (𝒮.disjoint hB hC hne_BC)
    rcases hdisj with hd | rfl
    · have ha' : a ∉ B := Finset.disjoint_right.mp hd ha
      have hb' : b ∉ B := Finset.disjoint_right.mp hd hb
      simp [g, ha', hb']
    · simp [g, ha, hb]
  have hy_not : y ∉ B := Finset.disjoint_right.mp (𝒮.disjoint hB hB'_mem hB'_ne.symm) hy
  have hvar_pos : 0 < stationaryVar π g := by
    rw [stationaryVar_eq_half_sum_sq hπ_prob g]
    have hterm : 0 < π x * π y * (g x - g y) ^ 2 := by
      have hgx : g x = 1 := by simp [g, hx]
      have hgy : g y = 0 := by simp [g, hy_not]
      rw [hgx, hgy]
      exact mul_pos (mul_pos (hπ x) (hπ y)) (by norm_num)
    have hle : π x * π y * (g x - g y) ^ 2 ≤
        ∑ a : S, ∑ b : S, π a * π b * (g a - g b) ^ 2 := by
      refine (Finset.single_le_sum (f := fun b ↦ π x * π b * (g x - g b) ^ 2)
        (fun b _ ↦ mul_nonneg (mul_nonneg (hπ_prob.nonneg x) (hπ_prob.nonneg b)) (sq_nonneg _))
        (mem_univ y)).trans ?_
      exact Finset.single_le_sum (f := fun a ↦ ∑ b : S, π a * π b * (g a - g b) ^ 2)
        (fun a _ ↦ sum_nonneg fun b _ ↦ mul_nonneg (mul_nonneg
          (hπ_prob.nonneg a) (hπ_prob.nonneg b)) (sq_nonneg _)) (mem_univ x)
    linarith
  have hres_eq : restrictedVar π 𝒮 g = stationaryVar π g :=
    restrictedVar_eq_stationaryVar_of_isBlockConstant hπ hg_block
  have hdir_le := dirichletForm_le_stationaryVar_of_spectrum_nonneg hP hIrr hrev hπ_prob hspec g
  have hpoin := restrictedVar_le_restrictedRelaxationTime_mul hP hIrr hrev hπ_prob 𝒮 g
  rw [hres_eq] at hpoin
  have hmul : stationaryVar π g ≤ restrictedRelaxationTime P π 𝒮 * stationaryVar π g :=
    hpoin.trans (mul_le_mul_of_nonneg_left hdir_le
      (restrictedRelaxationTime_nonneg hP.nonneg hπ_prob.nonneg 𝒮))
  exact le_of_mul_le_mul_right (by linarith) hvar_pos

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem isBlockConstant_of_parts_card_le_one {𝒮 : Finpartition (univ : Finset S)}
    (hcard : 𝒮.parts.card ≤ 1) (g : S → ℝ) (hg : IsBlockConstant 𝒮 g) (x y : S) :
    g x = g y := by
  have hx_ex : ∃ B ∈ 𝒮.parts, x ∈ B := by
    have hx_sup : x ∈ 𝒮.parts.sup id := by rw [𝒮.sup_parts]; exact mem_univ x
    simpa only [Finset.mem_sup, id_eq] using hx_sup
  have hy_ex : ∃ B' ∈ 𝒮.parts, y ∈ B' := by
    have hy_sup : y ∈ 𝒮.parts.sup id := by rw [𝒮.sup_parts]; exact mem_univ y
    simpa only [Finset.mem_sup, id_eq] using hy_sup
  rcases hx_ex with ⟨B, hB, hxB⟩
  rcases hy_ex with ⟨B', hB', hyB'⟩
  have hBB' : B = B' := Finset.card_le_one.mp hcard B hB B' hB'
  exact (isBlockConstant_iff 𝒮 g).mp hg B hB x hxB y (hBB' ▸ hyB')

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma pathMean_const {c : ℝ} {m : ℕ} (hm : 1 ≤ m) (ω : ℕ → S) :
    pathMean (fun _ ↦ c) m ω = c := by
  rw [pathMean_apply]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_ne]

/-- Full statement of Corollary 6(b) (`cor:restricted-mean-estimation`): for `0 < ε, δ ≤ 1` and a
block-constant observable $g \in \mathcal{F}_{\mathcal{S}}$ with values in $[0, 1]$ and
$\mu = \mathbb{E}_\pi[g] > 0$, there exist a trajectory count $R$ (odd) and trajectory length
$m_0 \ge 1$ whose median-of-means estimator achieves relative error $\le \varepsilon$ with failure
probability $\le \delta$ and total trajectory length $m = R \cdot m_0$ bounded by
$\max\bigl(1,\, 323 \cdot \frac{\tau_{\mathcal{S}}}{\mu \varepsilon^2} \log(2 / \delta)\bigr)$. -/
theorem restricted_mean_estimation {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r)
    (𝒮 : Finpartition (univ : Finset S)) {g : S → ℝ}
    (hg_block : IsBlockConstant 𝒮 g) (hg_range : ∀ x, g x ∈ Set.Icc 0 1)
    (hμ : 0 < stationaryExp π g) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (R m₀ : ℕ), 1 ≤ m₀ ∧ Odd R ∧
      (Measure.pi (fun _ : Fin R ↦ stationaryChainLaw hP hπ_prob)).real
        {Ω : Fin R → (ℕ → S) |
          ε * stationaryExp π g <
            |sampleMedian (fun r ↦ pathMean g m₀ (Ω r)) - stationaryExp π g|} ≤ δ ∧
      ((R * m₀ : ℕ) : ℝ) ≤
        max 1 (323 * (restrictedRelaxationTime P π 𝒮 /
          (stationaryExp π g * ε ^ 2)) * Real.log (2 / δ)) := by
  classical
  by_cases hcard : 2 ≤ 𝒮.parts.card
  · set τ := restrictedRelaxationTime P π 𝒮
    set μ := stationaryExp π g
    have hτ_ge1 : 1 ≤ τ :=
      one_le_restrictedRelaxationTime_of_two_parts hP hIrr hrev hπ_prob hspec hcard
    have hμ_le1 : μ ≤ 1 := by
      have h1 : stationaryExp π g ≤ stationaryExp π (fun _ ↦ (1 : ℝ)) := by
        rw [stationaryExp_def, stationaryExp_def]
        exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hg_range x).2 (hπ_prob.nonneg x)
      simpa only [stationaryExp_const hπ_prob] using h1
    have hε2_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
    have hμ_ε2_pos : 0 < μ * ε ^ 2 := mul_pos hμ (sq_pos_of_pos hε0)
    have hμ_ε2_le1 : μ * ε ^ 2 ≤ 1 := by
      simpa using mul_le_mul hμ_le1 hε2_le1 (sq_nonneg _) zero_le_one
    have hratio_ge1 : 1 ≤ τ / (μ * ε ^ 2) := (one_le_div hμ_ε2_pos).mpr (hμ_ε2_le1.trans hτ_ge1)
    let m₀ : ℕ := ⌈16 * τ / (μ * ε ^ 2)⌉₊
    let R : ℕ := 2 * ⌈4 * Real.log (2 / δ)⌉₊ + 1
    have hm₀_pos : 1 ≤ m₀ := Nat.ceil_pos.mpr (by positivity)
    have hm₀_ge : 16 * τ / (μ * ε ^ 2) ≤ m₀ := Nat.le_ceil _
    have hR_odd : Odd R := ⟨⌈4 * Real.log (2 / δ)⌉₊, rfl⟩
    have hR_ge : 8 * Real.log (2 / δ) ≤ R := by
      have := Nat.le_ceil (4 * Real.log (2 / δ))
      dsimp only [R]; push_cast; linarith
    have hprob := median_pathMean_prob_le_delta hP hIrr hrev hπ_prob hspec 𝒮 hg_block hg_range
      hμ hε0 hδ0 hm₀_pos hm₀_ge hR_odd hR_ge
    have hm₀_ub : (m₀ : ℝ) ≤ 17 * (τ / (μ * ε ^ 2)) := by
      have hc : (m₀ : ℝ) ≤ 16 * τ / (μ * ε ^ 2) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hrew : 16 * τ / (μ * ε ^ 2) = 16 * (τ / (μ * ε ^ 2)) := by ring
      linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 / δ) := by
      have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have hexp := Real.add_one_le_exp (-(1 / 2 : ℝ))
        rw [Real.exp_neg] at hexp
        have h2 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by linarith
        simpa using Real.log_le_log (Real.exp_pos (1 / 2))
          (((le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h2).trans_eq (by norm_num))
      exact h1.trans (Real.log_le_log (by norm_num) ((le_div_iff₀ hδ0).mpr (by linarith)))
    have hR_ub : (R : ℝ) ≤ 19 * Real.log (2 / δ) := by
      have hc : (⌈4 * Real.log (2 / δ)⌉₊ : ℝ) ≤ 4 * Real.log (2 / δ) + 1 :=
        (Nat.ceil_lt_add_one (by linarith)).le
      dsimp only [R]; push_cast; linarith
    have hprod_le : ((R * m₀ : ℕ) : ℝ) ≤ 323 * (τ / (μ * ε ^ 2)) * Real.log (2 / δ) := by
      rw [Nat.cast_mul]
      have hmul := mul_le_mul hR_ub hm₀_ub (Nat.cast_nonneg _) (by linarith)
      have hrew : (19 * Real.log (2 / δ)) * (17 * (τ / (μ * ε ^ 2))) =
          323 * (τ / (μ * ε ^ 2)) * Real.log (2 / δ) := by ring
      exact hmul.trans_eq hrew
    exact ⟨R, m₀, hm₀_pos, hR_odd, hprob, hprod_le.trans (le_max_right _ _)⟩
  · push Not at hcard
    have hcard_le1 : 𝒮.parts.card ≤ 1 := by omega
    obtain ⟨x₀⟩ := hπ_prob.nonempty
    have hconst : ∀ x : S, g x = g x₀ := fun x ↦
      isBlockConstant_of_parts_card_le_one hcard_le1 g hg_block x x₀
    have hμ_eq : stationaryExp π g = g x₀ := by
      rw [stationaryExp_def]
      calc ∑ x : S, π x * g x = ∑ x : S, π x * g x₀ :=
            sum_congr rfl fun x _ ↦ by rw [hconst x]
        _ = (∑ x : S, π x) * g x₀ := (sum_mul _ _ _).symm
        _ = g x₀ := by rw [hπ_prob.sum_eq_one, one_mul]
    have hset_empty : {Ω : Fin 1 → (ℕ → S) |
        ε * stationaryExp π g <
          |sampleMedian (fun r ↦ pathMean g 1 (Ω r)) - stationaryExp π g|} = ∅ := by
      ext Ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hpm (r : Fin 1) : pathMean g 1 (Ω r) = g x₀ := by
        have hg_eq : g = fun _ ↦ g x₀ := funext hconst
        rw [hg_eq, pathMean_const le_rfl]
      have hmed : sampleMedian (fun r : Fin 1 ↦ pathMean g 1 (Ω r)) = g x₀ := by
        have hconst_fn : (fun r : Fin 1 ↦ pathMean g 1 (Ω r)) = fun _ ↦ g x₀ := funext hpm
        rw [hconst_fn]
        have h1 : (univ.filter fun r : Fin 1 ↦
            (fun _ : Fin 1 ↦ g x₀) r ∈ Set.Icc (g x₀) (g x₀)).card ≥ 1 / 2 + 1 := by simp
        have hm := sampleMedian_mem_Icc (⟨0, rfl⟩ : Odd 1) (fun _ : Fin 1 ↦ g x₀) h1
        exact le_antisymm (Set.mem_Icc.mp hm).2 (Set.mem_Icc.mp hm).1
      rw [hmed, hμ_eq, sub_self, abs_zero]
      exact (mul_pos hε0 (hμ_eq ▸ hμ)).le
    refine ⟨1, 1, le_rfl, ⟨0, rfl⟩, ?_, by simp⟩
    rw [hset_empty, measureReal_empty]
    exact hδ0.le

/-- Full statement of Corollary 6(a) (`cor:restricted-mean-estimation`): for `0 < ε, δ ≤ 1` and
any observable $f : S \to [0, 1]$ with $\mu = \mathbb{E}_\pi[f] > 0$, there exist a trajectory
count $R$ (odd) and trajectory length $m_0 \ge 1$ whose median-of-means estimator achieves relative
error $\le \varepsilon$ with failure probability $\le \delta$ and total trajectory length
$m = R \cdot m_0$ bounded by
$\max\bigl(1,\, 323 \cdot \frac{\tau_{\mathrm{rel}}}{\mu \varepsilon^2} \log(2 / \delta)\bigr)$. -/
theorem standard_mean_estimation {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r)
    {f : S → ℝ} (hf_range : ∀ x, f x ∈ Set.Icc 0 1)
    (hμ : 0 < stationaryExp π f) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (R m₀ : ℕ), 1 ≤ m₀ ∧ Odd R ∧
      (Measure.pi (fun _ : Fin R ↦ stationaryChainLaw hP hπ_prob)).real
        {Ω : Fin R → (ℕ → S) |
          ε * stationaryExp π f <
            |sampleMedian (fun r ↦ pathMean f m₀ (Ω r)) - stationaryExp π f|} ≤ δ ∧
      ((R * m₀ : ℕ) : ℝ) ≤
        max 1 (323 * (variationalRelaxationTime P π /
          (stationaryExp π f * ε ^ 2)) * Real.log (2 / δ)) := by
  have hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  simpa only [restrictedRelaxationTime_bot_eq hπ] using
    restricted_mean_estimation hP hIrr hrev hπ_prob hspec ⊥ (isBlockConstant_bot f)
      hf_range hμ hε0 hε1 hδ0 hδ1

end MeanEstimation
end Papers.arxiv_2608_26599
