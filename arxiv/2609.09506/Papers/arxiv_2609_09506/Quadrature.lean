module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Akil Narayan, John Turnage,
   "Constructive Tchakaloff results and well-conditioned quadrature through randomized least
   squares", arXiv:2609.09506, https://arxiv.org/abs/2609.09506. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09506.Setup

/-!
# Quadrature Rules, Weighted Supremum Space, Condition Number, and Lebesgue Inequality

This module formalizes exact quadrature rules, the weighted supremum space
$\mathcal{B}^\infty_W(D)$, the weighted quadrature condition number $\kappa_W(\mathcal{Q}_M)$, and
the weighted Lebesgue inequality of Section 2 (`sssec:preliminaries-quadrature`) and Appendix B
(`lemma:lebesgue`) of Filip Bělík, Akil Narayan, and John Turnage, *"Constructive Tchakaloff results
and well-conditioned quadrature through randomized least squares"* (`arXiv:2609.09506`).

## Main declarations

- `quadEval`, `IsExactOnV`: finite point-evaluation quadrature functionals and exactness on $V$.
- `WeightedSupMem`, `weightedSupSubmodule`, `weightedSupNorm`: weighted $L^\infty$-type
  supremum space $\mathcal{B}^\infty_W(D)$ of measurable functions.
- `quadCondNum`, `quadCondNum_le_sum_div`, `norm_quadEval_le_quadCondNum_mul`,
  `quadCondNum_eq_sum_div_of_injective`, `quadCondNum_one_eq_of_nonneg`.
- `bestWeightedApproxErr`, `lebesgue_ineq` (`lemma:lebesgue`).

## Source correspondence

- `preliminaries.tex`
  (`\label{eq:Q-V-exact}`–`\label{eq:quad-pointwise-err}`).
- `caratheodory.tex`.
- `lemmas.tex`.

## Formalization Notes

None for the declarations in this file.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_09506

open MeasureTheory Complex
open scoped BigOperators

/-! ### 1. Pointwise Quadrature Functionals and Weighted Supremum Norm -/

section PointwiseQuadrature

variable {D : Type*}

/-- Point-evaluation quadrature functional `Q_M(u) = ∑_{m=1}^M w_m u(x_m)`. -/
def quadEval {M : ℕ} (x : Fin M → D) (w : Fin M → ℂ) (u : D → ℂ) : ℂ :=
  ∑ m : Fin M, w m * u (x m)

lemma quadEval_def {M : ℕ} (x : Fin M → D) (w : Fin M → ℂ) (u : D → ℂ) :
    quadEval x w u = ∑ m : Fin M, w m * u (x m) := by rfl

lemma quadEval_add {M : ℕ} (x : Fin M → D) (w : Fin M → ℂ) (u v : D → ℂ) :
    quadEval x w (u + v) = quadEval x w u + quadEval x w v := by
  simp only [quadEval_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma quadEval_sub {M : ℕ} (x : Fin M → D) (w : Fin M → ℂ) (u v : D → ℂ) :
    quadEval x w (u - v) = quadEval x w u - quadEval x w v := by
  simp only [quadEval_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma quadEval_smul {M : ℕ} (x : Fin M → D) (w : Fin M → ℂ) (c : ℂ) (u : D → ℂ) :
    quadEval x w (c • u) = c * quadEval x w u := by
  simp only [quadEval_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exactness of `(x, w)` for `L` on `trialSubmodule φ`. -/
def IsExactOnV {N : ℕ} (φ : Fin N → D → ℂ) (L : trialSubmodule φ →ₗ[ℂ] ℂ)
    {M : ℕ} (x : Fin M → D) (w : Fin M → ℂ) : Prop :=
  ∀ v : trialSubmodule φ, quadEval x w v.1 = L v

lemma isExactOnV_def {N : ℕ} (φ : Fin N → D → ℂ) (L : trialSubmodule φ →ₗ[ℂ] ℂ)
    {M : ℕ} (x : Fin M → D) (w : Fin M → ℂ) :
    IsExactOnV φ L x w = (∀ v : trialSubmodule φ, quadEval x w v.1 = L v) := by rfl

/-- Weighted supremum norm `‖u‖_{∞, W} = sup_{x ∈ D} W(x) |u(x)|`. -/
def weightedSupNorm (W : D → ℝ) (u : D → ℂ) : ℝ :=
  sSup (Set.range fun x : D ↦ W x * ‖u x‖)

lemma weightedSupNorm_def (W : D → ℝ) (u : D → ℂ) :
    weightedSupNorm W u = sSup (Set.range fun x : D ↦ W x * ‖u x‖) := by rfl

lemma weightedSupNorm_nonneg {W : D → ℝ} (hW : ∀ x, 0 ≤ W x) (u : D → ℂ) :
    0 ≤ weightedSupNorm W u := by
  by_cases hE : IsEmpty D
  · simp [weightedSupNorm_def, Set.range_eq_empty]
  · rw [not_isEmpty_iff] at hE
    obtain ⟨x₀⟩ := hE
    by_cases hbd : BddAbove (Set.range fun x : D ↦ W x * ‖u x‖)
    · exact (mul_nonneg (hW x₀) (norm_nonneg _)).trans (le_csSup hbd ⟨x₀, rfl⟩)
    · simp [weightedSupNorm_def, Real.sSup_of_not_bddAbove hbd]

lemma weightedSupNorm_zero (W : D → ℝ) : weightedSupNorm W 0 = 0 := by
  rw [weightedSupNorm_def]
  by_cases hE : IsEmpty D
  · simp [Set.range_eq_empty]
  · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hE
    refine le_antisymm (csSup_le ⟨0, x₀, by simp⟩ (by rintro _ ⟨_, rfl⟩; simp))
      (le_csSup ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩ ⟨x₀, by simp⟩)

lemma weightedSupNorm_sub_comm (W : D → ℝ) (u v : D → ℂ) :
    weightedSupNorm W (u - v) = weightedSupNorm W (v - u) := by
  simp only [weightedSupNorm_def, Pi.sub_apply, norm_sub_rev]

/-- Best weighted uniform approximation error `e_{V, ∞, W}(u) = inf_{v ∈ V} ‖u - v‖_{∞, W}`. -/
def bestWeightedApproxErr (V : Submodule ℂ (D → ℂ)) (W : D → ℝ) (u : D → ℂ) : ℝ :=
  sInf ((fun v : D → ℂ ↦ weightedSupNorm W (u - v)) '' (V : Set (D → ℂ)))

lemma bestWeightedApproxErr_def (V : Submodule ℂ (D → ℂ)) (W : D → ℝ) (u : D → ℂ) :
    bestWeightedApproxErr V W u =
      sInf ((fun v : D → ℂ ↦ weightedSupNorm W (u - v)) '' (V : Set (D → ℂ))) := by rfl

end PointwiseQuadrature

/-! ### 2. Weighted Supremum Space, Condition Number, and Lebesgue Inequality -/

section QuadratureAndLebesgue

variable {D : Type*} [MeasurableSpace D]

/-- Membership in `B^∞_W(D)`: `u` is measurable and `sup_{x ∈ D} W(x) |u(x)| < ∞`. -/
def WeightedSupMem (W : D → ℝ) (u : D → ℂ) : Prop :=
  Measurable u ∧ BddAbove (Set.range fun x : D ↦ W x * ‖u x‖)

lemma weightedSupMem_def (W : D → ℝ) (u : D → ℂ) :
    WeightedSupMem W u = (Measurable u ∧ BddAbove (Set.range fun x : D ↦ W x * ‖u x‖)) := by
  rfl

lemma weightedSupMem_zero (W : D → ℝ) : WeightedSupMem W 0 :=
  ⟨measurable_zero, ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩⟩

lemma weightedSupMem_add {W : D → ℝ} (hW : ∀ x, 0 ≤ W x) {u v : D → ℂ}
    (hu : WeightedSupMem W u) (hv : WeightedSupMem W v) : WeightedSupMem W (u + v) := by
  refine ⟨hu.1.add hv.1, ?_⟩
  obtain ⟨Cu, hCu⟩ := hu.2
  obtain ⟨Cv, hCv⟩ := hv.2
  refine ⟨Cu + Cv, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 : W x * ‖u x‖ ≤ Cu := hCu ⟨x, rfl⟩
  have h2 : W x * ‖v x‖ ≤ Cv := hCv ⟨x, rfl⟩
  calc
    W x * ‖(u + v) x‖ ≤ W x * (‖u x‖ + ‖v x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (hW x)
    _ = W x * ‖u x‖ + W x * ‖v x‖ := mul_add _ _ _
    _ ≤ Cu + Cv := add_le_add h1 h2

lemma weightedSupMem_smul (W : D → ℝ) (c : ℂ) {u : D → ℂ} (hu : WeightedSupMem W u) :
    WeightedSupMem W (c • u) := by
  refine ⟨measurable_const.mul hu.1, ?_⟩
  obtain ⟨Cu, hCu⟩ := hu.2
  refine ⟨‖c‖ * max Cu 0, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 : W x * ‖u x‖ ≤ max Cu 0 := (hCu ⟨x, rfl⟩).trans (le_max_left _ _)
  calc
    W x * ‖(c • u) x‖ = ‖c‖ * (W x * ‖u x‖) := by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul]; ring
    _ ≤ ‖c‖ * max Cu 0 := mul_le_mul_of_nonneg_left h1 (norm_nonneg c)

/-- The weighted supremum space `B^∞_W(D)` as a complex submodule of `D → ℂ`. -/
def weightedSupSubmodule {W : D → ℝ} (hW : ∀ x, 0 ≤ W x) : Submodule ℂ (D → ℂ) where
  carrier := { u | WeightedSupMem W u }
  zero_mem' := weightedSupMem_zero W
  add_mem' hu hv := weightedSupMem_add hW hu hv
  smul_mem' c _ hu := weightedSupMem_smul W c hu

@[simp]
lemma mem_weightedSupSubmodule_iff {W : D → ℝ} (hW : ∀ x, 0 ≤ W x) {u : D → ℂ} :
    u ∈ weightedSupSubmodule hW ↔ WeightedSupMem W u := Iff.rfl

lemma mul_norm_le_weightedSupNorm {W : D → ℝ} {u : D → ℂ} (hu : WeightedSupMem W u) (x : D) :
    W x * ‖u x‖ ≤ weightedSupNorm W u :=
  le_csSup hu.2 ⟨x, rfl⟩

lemma norm_le_weightedSupNorm_div {W : D → ℝ} (hW : ∀ x, 0 < W x) {u : D → ℂ}
    (hu : WeightedSupMem W u) (x : D) : ‖u x‖ ≤ weightedSupNorm W u / W x :=
  (le_div_iff₀' (hW x)).mpr (mul_norm_le_weightedSupNorm hu x)

/-- Weighted condition number `κ_W(Q_M) = sup { |Q_M(u)| : u ∈ B^∞_W(D), ‖u‖_{∞,W} ≤ 1 }`. -/
def quadCondNum (W : D → ℝ) {M : ℕ} (x : Fin M → D) (w : Fin M → ℂ) : ℝ :=
  sSup { r : ℝ | ∃ u : D → ℂ, WeightedSupMem W u ∧ weightedSupNorm W u ≤ 1 ∧ r = ‖quadEval x w u‖ }

lemma quadCondNum_def (W : D → ℝ) {M : ℕ} (x : Fin M → D) (w : Fin M → ℂ) :
    quadCondNum W x w =
      sSup { r : ℝ | ∃ u : D → ℂ, WeightedSupMem W u ∧ weightedSupNorm W u ≤ 1 ∧
        r = ‖quadEval x w u‖ } := by rfl

private lemma quadCondNum_bddAbove {W : D → ℝ} (hW : ∀ x, 0 < W x) {M : ℕ} (x : Fin M → D)
    (w : Fin M → ℂ) :
    BddAbove { r : ℝ | ∃ u : D → ℂ, WeightedSupMem W u ∧ weightedSupNorm W u ≤ 1 ∧
      r = ‖quadEval x w u‖ } := by
  refine ⟨∑ m : Fin M, ‖w m‖ / W (x m), ?_⟩
  rintro _ ⟨u, hu, hu1, rfl⟩
  calc
    ‖quadEval x w u‖ ≤ ∑ m : Fin M, ‖w m‖ * ‖u (x m)‖ := by
        simpa only [quadEval_def, norm_mul] using
          norm_sum_le Finset.univ (fun m : Fin M ↦ w m * u (x m))
    _ ≤ ∑ m : Fin M, ‖w m‖ * (1 / W (x m)) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
          ((norm_le_weightedSupNorm_div hW hu (x m)).trans
            (div_le_div_of_nonneg_right hu1 (hW (x m)).le)) (norm_nonneg _)
    _ = ∑ m : Fin M, ‖w m‖ / W (x m) := by simp_rw [mul_one_div]

lemma quadCondNum_nonneg (W : D → ℝ) {M : ℕ} (x : Fin M → D) (w : Fin M → ℂ)
    (hbd : BddAbove { r : ℝ | ∃ u : D → ℂ, WeightedSupMem W u ∧ weightedSupNorm W u ≤ 1 ∧
      r = ‖quadEval x w u‖ }) : 0 ≤ quadCondNum W x w := by
  refine le_csSup hbd ⟨0, weightedSupMem_zero W, ?_, ?_⟩
  · rw [weightedSupNorm_zero]; exact zero_le_one
  · simp [quadEval_def]

/-- Coefficient bound `κ_W(Q_M) ≤ ∑_{m=1}^M |w_m| / W(x_m)` (`eq:condition-number`). -/
theorem quadCondNum_le_sum_div {W : D → ℝ} (hW : ∀ x, 0 < W x) {M : ℕ} (x : Fin M → D)
    (w : Fin M → ℂ) : quadCondNum W x w ≤ ∑ m : Fin M, ‖w m‖ / W (x m) := by
  refine csSup_le ⟨0, 0, weightedSupMem_zero W, by rw [weightedSupNorm_zero]; exact zero_le_one,
    by simp [quadEval_def]⟩ ?_
  rintro _ ⟨u, hu, hu1, rfl⟩
  calc
    ‖quadEval x w u‖ ≤ ∑ m : Fin M, ‖w m‖ * ‖u (x m)‖ := by
        simpa only [quadEval_def, norm_mul] using
          norm_sum_le Finset.univ (fun m : Fin M ↦ w m * u (x m))
    _ ≤ ∑ m : Fin M, ‖w m‖ * (1 / W (x m)) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
          ((norm_le_weightedSupNorm_div hW hu (x m)).trans
            (div_le_div_of_nonneg_right hu1 (hW (x m)).le)) (norm_nonneg _)
    _ = ∑ m : Fin M, ‖w m‖ / W (x m) := by simp_rw [mul_one_div]

/-- Operator bound `|Q_M(u)| ≤ κ_W(Q_M) * ‖u‖_{∞,W}` for `u ∈ B^∞_W(D)`. -/
theorem norm_quadEval_le_quadCondNum_mul {W : D → ℝ} (hW : ∀ x, 0 < W x) {M : ℕ}
    (x : Fin M → D) (w : Fin M → ℂ) {u : D → ℂ} (hu : WeightedSupMem W u) :
    ‖quadEval x w u‖ ≤ quadCondNum W x w * weightedSupNorm W u := by
  have hbd := quadCondNum_bddAbove hW x w
  rcases eq_or_lt_of_le (weightedSupNorm_nonneg (fun y ↦ (hW y).le) u) with h0 | hpos
  · have hu0 : ∀ y : D, u y = 0 := fun y ↦ by
      have hle := mul_norm_le_weightedSupNorm hu y
      rw [← h0] at hle
      have hn0 : ‖u y‖ ≤ 0 := (mul_nonpos_iff.mp hle).elim
        (fun h ↦ h.2) (fun h ↦ absurd h.1 (not_le.mpr (hW y)))
      exact norm_eq_zero.mp (le_antisymm hn0 (norm_nonneg _))
    simp [quadEval_def, hu0, ← h0]
  · set c : ℝ := weightedSupNorm W u
    set u' : D → ℂ := ((c : ℂ)⁻¹) • u
    have hu'_mem : WeightedSupMem W u' := weightedSupMem_smul W (c : ℂ)⁻¹ hu
    have hu'_norm : weightedSupNorm W u' ≤ 1 := by
      refine csSup_le ?_ ?_
      · by_cases hE : IsEmpty D
        · exfalso
          have hc0 : c = 0 := by simp [c, weightedSupNorm_def, Set.range_eq_empty]
          exact hpos.ne' hc0
        · obtain ⟨y₀⟩ := not_isEmpty_iff.mp hE
          exact ⟨_, ⟨y₀, rfl⟩⟩
      · rintro _ ⟨y, rfl⟩
        have hle : W y * ‖u y‖ ≤ c := mul_norm_le_weightedSupNorm hu y
        calc
          W y * ‖u' y‖ = c⁻¹ * (W y * ‖u y‖) := by
              simp [u', Complex.norm_real, Real.norm_of_nonneg hpos.le]; ring
          _ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
          _ = 1 := inv_mul_cancel₀ hpos.ne'
    have hκ : ‖quadEval x w u'‖ ≤ quadCondNum W x w := le_csSup hbd ⟨u', hu'_mem, hu'_norm, rfl⟩
    have hscale : ‖quadEval x w u'‖ = c⁻¹ * ‖quadEval x w u‖ := by
      simp [u', quadEval_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [hscale, inv_mul_le_iff₀ hpos] at hκ
    simpa [c, mul_comm] using hκ

/-- Exactness of the coefficient bound `κ_W(Q_M) = ∑ |w_m| / W(x_m)` when nodes are distinct
and singletons are measurable (`preliminaries.tex:279-281`). -/
theorem quadCondNum_eq_sum_div_of_injective [MeasurableSingletonClass D] {W : D → ℝ}
    (hW : ∀ x, 0 < W x) {M : ℕ} {x : Fin M → D} (hx : Function.Injective x)
    (w : Fin M → ℂ) : quadCondNum W x w = ∑ m : Fin M, ‖w m‖ / W (x m) := by
  refine le_antisymm (quadCondNum_le_sum_div hW x w) ?_
  have hbd := quadCondNum_bddAbove hW x w
  classical
  let u : D → ℂ := fun y ↦
    ∑ m : Fin M, if y = x m then ((if w m = 0 then 0 else star (w m) / ‖w m‖) / W (x m)) else 0
  have hu_meas : Measurable u := by
    refine Finset.measurable_sum _ fun m _ ↦
      Measurable.ite (measurableSet_singleton (x m)) measurable_const measurable_const
  have hu_val : ∀ m : Fin M, u (x m) =
      (if w m = 0 then 0 else star (w m) / ‖w m‖) / (W (x m) : ℂ) := fun m ↦ by
    simp [u, hx.eq_iff]
  have hu_bound : ∀ y : D, W y * ‖u y‖ ≤ 1 := fun y ↦ by
    by_cases hy : ∃ m : Fin M, y = x m
    · obtain ⟨m, rfl⟩ := hy
      rw [hu_val m]
      by_cases hwm : w m = 0
      · simp [hwm]
      · have hw_pos : 0 < ‖w m‖ := norm_pos_iff.mpr hwm
        have hnorm_phase : ‖star (w m) / (‖w m‖ : ℂ)‖ = 1 := by
          rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
            div_self hw_pos.ne']
        simp only [hwm, ↓reduceIte, norm_div, hnorm_phase, Complex.norm_real,
          Real.norm_of_nonneg (hW (x m)).le, one_div, mul_inv_cancel₀ (hW (x m)).ne', le_refl]
    · have hu0 : u y = 0 := Finset.sum_eq_zero fun m _ ↦ by
        have hne : y ≠ x m := fun heq ↦ hy ⟨m, heq⟩
        simp [hne]
      simp [hu0]
  have hu_mem : WeightedSupMem W u := ⟨hu_meas, ⟨1, by rintro _ ⟨y, rfl⟩; exact hu_bound y⟩⟩
  have hu1 : weightedSupNorm W u ≤ 1 := by
    by_cases hE : IsEmpty D
    · simp [weightedSupNorm_def, Set.range_eq_empty]
    · obtain ⟨y₀⟩ := not_isEmpty_iff.mp hE
      exact csSup_le ⟨_, ⟨y₀, rfl⟩⟩ (by rintro _ ⟨y, rfl⟩; exact hu_bound y)
  have heval : quadEval x w u = ((∑ m : Fin M, ‖w m‖ / W (x m) : ℝ) : ℂ) := by
    rw [quadEval_def]
    push_cast
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hu_val m]
    by_cases hwm : w m = 0
    · simp [hwm]
    · have hpow : ((‖w m‖ ^ 2 : ℝ) : ℂ) / ((‖w m‖ : ℂ) * (W (x m) : ℂ)) =
          (‖w m‖ : ℂ) / (W (x m) : ℂ) := by
        push_cast; field_simp [(norm_pos_iff.mpr hwm).ne']
      simp only [hwm, ↓reduceIte]
      rw [show w m * (star (w m) / (‖w m‖ : ℂ) / (W (x m) : ℂ)) =
          (w m * star (w m)) / ((‖w m‖ : ℂ) * (W (x m) : ℂ)) by ring,
        Complex.star_def, Complex.mul_conj']
      field_simp [(norm_pos_iff.mpr hwm).ne']
  have hnorm_eval : ‖quadEval x w u‖ = ∑ m : Fin M, ‖w m‖ / W (x m) := by
    rw [heval, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun m _ ↦ div_nonneg (norm_nonneg _) (hW (x m)).le)]
  exact hnorm_eval ▸ le_csSup hbd ⟨u, hu_mem, hu1, rfl⟩

/-- **Weighted Lebesgue inequality** (`lemma:lebesgue`): exactness on `V` gives
`|Q_M(u) - L_W(u)| ≤ (κ_W(Q_M) + ‖L_W‖_{∞,W}^*) * e_{V, ∞, W}(u)`. -/
theorem lebesgue_ineq {N : ℕ} {φ : Fin N → D → ℂ} (L : trialSubmodule φ →ₗ[ℂ] ℂ)
    {W : D → ℝ} (hW : ∀ x, 0 < W x) (hV : trialSubmodule φ ≤ weightedSupSubmodule fun x ↦ (hW x).le)
    (LW : weightedSupSubmodule (fun x ↦ (hW x).le) →ₗ[ℂ] ℂ)
    (hLW_ext : ∀ v : trialSubmodule φ, LW ⟨v.1, hV v.2⟩ = L v)
    (opNormLW : ℝ) (hop_nonneg : 0 ≤ opNormLW)
    (hLW_bdd : ∀ u : weightedSupSubmodule (fun x ↦ (hW x).le),
      ‖LW u‖ ≤ opNormLW * weightedSupNorm W u.1)
    {M : ℕ} {x : Fin M → D} {w : Fin M → ℂ} (hex : IsExactOnV φ L x w)
    (u : weightedSupSubmodule (fun y ↦ (hW y).le)) :
    ‖quadEval x w u.1 - LW u‖ ≤
      (quadCondNum W x w + opNormLW) * bestWeightedApproxErr (trialSubmodule φ) W u.1 := by
  have hbd := quadCondNum_bddAbove hW x w
  have hκ_nn : 0 ≤ quadCondNum W x w := quadCondNum_nonneg W x w hbd
  have hsum_nn : 0 ≤ quadCondNum W x w + opNormLW := add_nonneg hκ_nn hop_nonneg
  have hstep : ∀ v ∈ trialSubmodule φ,
      ‖quadEval x w u.1 - LW u‖ ≤ (quadCondNum W x w + opNormLW) * weightedSupNorm W (u.1 - v) := by
    intro v hv
    have huv_mem : WeightedSupMem W (u.1 - v) :=
      (weightedSupSubmodule fun y ↦ (hW y).le).sub_mem u.2 (hV hv)
    have hdiff : quadEval x w u.1 - LW u =
        quadEval x w (u.1 - v) - LW ⟨u.1 - v, huv_mem⟩ := by
      have hQv : quadEval x w v = L ⟨v, hv⟩ := hex ⟨v, hv⟩
      have hLv : LW ⟨v, hV hv⟩ = L ⟨v, hv⟩ := hLW_ext ⟨v, hv⟩
      have hsub : LW ⟨u.1 - v, huv_mem⟩ = LW u - LW ⟨v, hV hv⟩ := by
        rw [← map_sub]; rfl
      rw [quadEval_sub, hsub, hQv, ← hLv]; ring
    rw [hdiff]
    calc
      ‖quadEval x w (u.1 - v) - LW ⟨u.1 - v, huv_mem⟩‖
          ≤ ‖quadEval x w (u.1 - v)‖ + ‖LW ⟨u.1 - v, huv_mem⟩‖ := norm_sub_le _ _
      _ ≤ quadCondNum W x w * weightedSupNorm W (u.1 - v) +
            opNormLW * weightedSupNorm W (u.1 - v) :=
          add_le_add (norm_quadEval_le_quadCondNum_mul hW x w huv_mem) (hLW_bdd ⟨u.1 - v, huv_mem⟩)
      _ = (quadCondNum W x w + opNormLW) * weightedSupNorm W (u.1 - v) := by ring
  rcases eq_or_lt_of_le hsum_nn with hzero | hpos
  · have hq0 : ‖quadEval x w u.1 - LW u‖ ≤ 0 := by
      simpa [← hzero] using hstep 0 (trialSubmodule φ).zero_mem
    have : ‖quadEval x w u.1 - LW u‖ = 0 := le_antisymm hq0 (norm_nonneg _)
    rw [this, ← hzero, zero_mul]
  · rw [bestWeightedApproxErr_def, ← div_le_iff₀' hpos]
    refine le_csInf ?_ ?_
    · exact ⟨weightedSupNorm W (u.1 - 0), 0, (trialSubmodule φ).zero_mem, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact (div_le_iff₀' hpos).mpr (hstep v hv)

/-- Sharp unweighted condition number `κ_1(Q_M) = (L 1).re` when `1 ∈ V`, `W ≡ 1`, and weights are
real and nonnegative (`preliminaries.tex:299-308`, `caratheodory.tex:64-83`). -/
theorem quadCondNum_one_eq_of_nonneg [Nonempty D] {N : ℕ} {φ : Fin N → D → ℂ}
    (L : trialSubmodule φ →ₗ[ℂ] ℂ) (h1 : (fun _ : D ↦ (1 : ℂ)) ∈ trialSubmodule φ)
    {M : ℕ} {x : Fin M → D} {w : Fin M → ℝ} (hw : ∀ m, 0 ≤ w m)
    (hex : IsExactOnV φ L x (fun m ↦ (w m : ℂ))) :
    quadCondNum (fun _ ↦ (1 : ℝ)) x (fun m ↦ (w m : ℂ)) = (L ⟨fun _ ↦ 1, h1⟩).re ∧
      ∑ m : Fin M, w m = (L ⟨fun _ ↦ 1, h1⟩).re := by
  have hsum_c : (∑ m : Fin M, (w m : ℂ)) = L ⟨fun _ ↦ 1, h1⟩ := by
    simpa [quadEval_def] using hex ⟨fun _ ↦ 1, h1⟩
  have hsum_r : ∑ m : Fin M, w m = (L ⟨fun _ ↦ 1, h1⟩).re := by
    have := congrArg Complex.re hsum_c
    simpa using this
  refine ⟨le_antisymm ?_ ?_, hsum_r⟩
  · refine (quadCondNum_le_sum_div (fun _ ↦ zero_lt_one) x _).trans_eq ?_
    simp_rw [div_one, Complex.norm_real, Real.norm_of_nonneg (hw _), hsum_r]
  · have hbd := quadCondNum_bddAbove (W := fun _ : D ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) x
      (fun m ↦ (w m : ℂ))
    have h1_mem : WeightedSupMem (fun _ : D ↦ 1) (fun _ : D ↦ 1) :=
      ⟨measurable_const, ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩
    have h1_norm : weightedSupNorm (fun _ : D ↦ 1) (fun _ : D ↦ 1) ≤ 1 := by
      refine csSup_le ⟨1, Classical.arbitrary D, by simp⟩ ?_
      rintro _ ⟨_, rfl⟩; simp
    have hnorm_val : ‖quadEval x (fun m ↦ (w m : ℂ)) (fun _ ↦ 1)‖ = (L ⟨fun _ ↦ 1, h1⟩).re := by
      have heval : quadEval x (fun m ↦ (w m : ℂ)) (fun _ ↦ 1) = ((∑ m : Fin M, w m : ℝ) : ℂ) := by
        simp [quadEval_def]
      rw [heval, hsum_r, Complex.norm_real, Real.norm_of_nonneg]
      rw [← hsum_r]
      exact Finset.sum_nonneg fun m _ ↦ hw m
    exact hnorm_val ▸ le_csSup hbd ⟨fun _ ↦ 1, h1_mem, h1_norm, rfl⟩

end QuadratureAndLebesgue

end Papers.arxiv_2609_09506

end
