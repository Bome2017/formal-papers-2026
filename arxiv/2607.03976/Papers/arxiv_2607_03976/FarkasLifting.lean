module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deniz Sezer, Shanukie Vithana, Sara
   Hastings-Simon, Souren Iwazian, "A Static Mean Field Game for Optimal Renewable Energy
   Investment", arXiv:2607.03976, https://arxiv.org/abs/2607.03976. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03976.Defs

import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Farkas Lifting and Polytope Equivalence for the Static MFG Potential Game

This module formalizes Lemma 1 and the resulting polytope
equivalence $P_1 = P_2$ from Section 2.2 and Appendix A.3 of Sezer, Vithana, Hastings-Simon,
and Iwazian (`arXiv:2607.03976`).

## Main declarations

- `Papers.arxiv_2607_03976.liftingMatrix`, `liftingRhs`: the $(n + 1) \times (k n)$ linear
  system encoding `tildeMu cap m = w` together with the unit-mass simplex equation
  $\sum_{(i, x)} m(i, x) = 1$.
- `Papers.arxiv_2607_03976.exists_nonneg_liftingMatrix_mulVec_iff`: exact Farkas feasibility
  alternative for `liftingMatrix cap *ᵥ m = liftingRhs w` with `m ≥ 0`, derived from
  `Matrix.exists_mulVec_le_iff_not_exists_dual`.
- `Papers.arxiv_2607_03976.exists_probDist_tildeMu_eq`: Lemma 1,
  lifting any nonnegative site-capacity vector $w$ with $\sum_x w(x) \in [\tilde{c}, \tilde{C}]$
  to a joint probability distribution $m$ satisfying `tildeMu cap m = w`, via the two-case dual
  refutation (`y none ≥ 0` using $\tilde{C}$ vs. `y none < 0` using $\tilde{c}$).
- `Papers.arxiv_2607_03976.feasibleSiteCapacitySet`, `tildeMu_image_probDist_feasible_eq`,
  `convex_feasibleSiteCapacitySet`, `isCompact_feasibleSiteCapacitySet`: polytope equivalence
  $P_1 = P_2$, convexity, and compactness of the reduced feasible site-capacity set $P_2$.

## Source correspondence

- `StaticMFG.tex:458-469`, `1710-1886`: `liftingMatrix`,
  `liftingRhs`, `exists_nonneg_liftingMatrix_mulVec_iff`, and `exists_probDist_tildeMu_eq`.
- `StaticMFG.tex:477-492`: `feasibleSiteCapacitySet`, `tildeMu_image_probDist_feasible_eq`,
  `convex_feasibleSiteCapacitySet`, and `isCompact_feasibleSiteCapacitySet`.

## Formalization Notes

None in this module.
-/

public section

open scoped BigOperators Matrix
open ProbabilityTheory

namespace Papers.arxiv_2607_03976

section FarkasSystem

/-- Constraint matrix $A \in \mathbb{R}^{(\iota_X \oplus 1) \times (\iota_C \times \iota_X)}$
for the Farkas lifting system (`StaticMFG.tex:1729-1737`): row `some x` extracts the aggregate
site capacity $\tilde{m}(x) = \sum_i c_i m(i, x)$, and row `none` extracts the total mass
$\sum_{(i, x)} m(i, x)$. -/
def liftingMatrix {ιC ιX : Type*} [DecidableEq ιX] (cap : ιC → ℝ) :
    Matrix (Option ιX) (ιC × ιX) ℝ :=
  Matrix.of fun r p ↦ match r with
    | some x => if p.2 = x then cap p.1 else 0
    | none => 1

lemma liftingMatrix_def {ιC ιX : Type*} [DecidableEq ιX] (cap : ιC → ℝ) :
    liftingMatrix cap = Matrix.of (fun r (p : ιC × ιX) ↦ match r with
      | some x => if p.2 = x then cap p.1 else 0
      | none => 1) := by rfl

@[simp]
lemma liftingMatrix_apply_some {ιC ιX : Type*} [DecidableEq ιX] (cap : ιC → ℝ)
    (x : ιX) (p : ιC × ιX) :
    liftingMatrix cap (some x) p = if p.2 = x then cap p.1 else 0 := by rfl

@[simp]
lemma liftingMatrix_apply_none {ιC ιX : Type*} [DecidableEq ιX] (cap : ιC → ℝ)
    (p : ιC × ιX) :
    liftingMatrix cap none p = 1 := by rfl

/-- Right-hand side vector $\mathbf{b} = (w_1, \dots, w_n, 1)^\top$ of the Farkas lifting
system (`StaticMFG.tex:1746-1750`). -/
def liftingRhs {ιX : Type*} (w : ιX → ℝ) : Option ιX → ℝ
  | some x => w x
  | none => 1

lemma liftingRhs_def {ιX : Type*} (w : ιX → ℝ) :
    liftingRhs w = fun r ↦ match r with
      | some x => w x
      | none => 1 := by rfl

@[simp]
lemma liftingRhs_some {ιX : Type*} (w : ιX → ℝ) (x : ιX) :
    liftingRhs w (some x) = w x := by rfl

@[simp]
lemma liftingRhs_none {ιX : Type*} (w : ιX → ℝ) :
    liftingRhs w none = 1 := by rfl

lemma liftingMatrix_mulVec_some {ιC ιX : Type*} [Fintype ιC] [Fintype ιX] [DecidableEq ιX]
    (cap : ιC → ℝ) (m : ιC × ιX → ℝ) (x : ιX) :
    (liftingMatrix cap *ᵥ m) (some x) = tildeMu cap m x := by
  simp only [Matrix.mulVec, dotProduct, liftingMatrix_apply_some, tildeMu_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hne
    simp [hne]
  · intro hx
    exact False.elim (hx (Finset.mem_univ x))

lemma liftingMatrix_mulVec_none {ιC ιX : Type*} [Fintype ιC] [Fintype ιX] [DecidableEq ιX]
    (cap : ιC → ℝ) (m : ιC × ιX → ℝ) :
    (liftingMatrix cap *ᵥ m) none = ∑ p : ιC × ιX, m p := by
  simp [Matrix.mulVec, dotProduct]

lemma liftingMatrix_mulVec_eq_liftingRhs_iff {ιC ιX : Type*} [Fintype ιC] [Fintype ιX]
    [DecidableEq ιX] (cap : ιC → ℝ) (w : ιX → ℝ) (m : ιC × ιX → ℝ) :
    ((∀ p, 0 ≤ m p) ∧ liftingMatrix cap *ᵥ m = liftingRhs w) ↔
      IsProbDist m ∧ tildeMu cap m = w := by
  rw [isProbDist_iff]
  constructor
  · rintro ⟨hm_nonneg, hmul⟩
    refine ⟨⟨hm_nonneg, ?_⟩, funext fun x ↦ ?_⟩
    · have hnone := congrFun hmul none
      simpa [liftingMatrix_mulVec_none] using hnone
    · have hsome := congrFun hmul (some x)
      simpa [liftingMatrix_mulVec_some] using hsome
  · rintro ⟨⟨hm_nonneg, hm_sum⟩, htilde⟩
    refine ⟨hm_nonneg, funext fun r ↦ ?_⟩
    cases r with
    | some x =>
      rw [liftingMatrix_mulVec_some, liftingRhs_some]
      exact congrFun htilde x
    | none =>
      rw [liftingMatrix_mulVec_none, liftingRhs_none]
      exact hm_sum

lemma liftingMatrix_transpose_mulVec_apply {ιC ιX : Type*} [Fintype ιX] [DecidableEq ιX]
    (cap : ιC → ℝ) (y : Option ιX → ℝ) (p : ιC × ιX) :
    ((liftingMatrix cap)ᵀ *ᵥ y) p = cap p.1 * y (some p.2) + y none := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_option,
    liftingMatrix_apply_none, one_mul, liftingMatrix_apply_some]
  rw [Finset.sum_eq_single p.2]
  · simp [add_comm]
  · intro x' _ hne
    simp [hne.symm]
  · intro hp
    exact False.elim (hp (Finset.mem_univ p.2))

lemma liftingRhs_dotProduct {ιX : Type*} [Fintype ιX] (w : ιX → ℝ) (y : Option ιX → ℝ) :
    liftingRhs w ⬝ᵥ y = (∑ x : ιX, w x * y (some x)) + y none := by
  simp only [dotProduct, Fintype.sum_option, liftingRhs_none, one_mul, liftingRhs_some]
  ring

private lemma exists_nonneg_mulVec_eq_iff_not_exists_dual {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    (∃ x : n → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) ↔
      ¬ ∃ y : m → ℝ, 0 ≤ Aᵀ *ᵥ y ∧ b ⬝ᵥ y < 0 := by
  classical
  let D : Matrix (n ⊕ (m ⊕ m)) n ℝ := Matrix.of fun r j ↦ match r with
    | Sum.inl j' => if j' = j then -1 else 0
    | Sum.inr (Sum.inl i) => A i j
    | Sum.inr (Sum.inr i) => -A i j
  let d : n ⊕ (m ⊕ m) → ℝ := fun r ↦ match r with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl i) => b i
    | Sum.inr (Sum.inr i) => -b i
  have hprimal : (∃ x : n → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) ↔ ∃ x : n → ℝ, D *ᵥ x ≤ d := by
    refine exists_congr fun x ↦ ?_
    have hD_inl (j' : n) : (D *ᵥ x) (Sum.inl j') = -x j' := by
      simp only [D, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single j']
      · simp
      · intro j _ hne
        simp [hne.symm]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j'))
    have hD_inr_inl (i : m) : (D *ᵥ x) (Sum.inr (Sum.inl i)) = (A *ᵥ x) i := rfl
    have hD_inr_inr (i : m) : (D *ᵥ x) (Sum.inr (Sum.inr i)) = -(A *ᵥ x) i := by
      simp [D, Matrix.mulVec, dotProduct]
    constructor
    · rintro ⟨hx_nonneg, hAx⟩ r
      rcases r with j' | i | i
      · rw [hD_inl]
        exact neg_nonpos.mpr (hx_nonneg j')
      · rw [hD_inr_inl]
        exact le_of_eq (congrFun hAx i)
      · rw [hD_inr_inr]
        exact neg_le_neg (le_of_eq (congrFun hAx i).symm)
    · intro hDx
      refine ⟨fun j' ↦ ?_, funext fun i ↦ le_antisymm ?_ ?_⟩
      · have hle := hDx (Sum.inl j')
        rw [hD_inl] at hle
        exact neg_nonpos.mp hle
      · have hle := hDx (Sum.inr (Sum.inl i))
        rwa [hD_inr_inl] at hle
      · have hle := hDx (Sum.inr (Sum.inr i))
        rw [hD_inr_inr] at hle
        exact neg_le_neg_iff.mp hle
  have hdual :
      (∃ u : n ⊕ (m ⊕ m) → ℝ, 0 ≤ u ∧ Dᵀ *ᵥ u = 0 ∧ u ⬝ᵥ d < 0) ↔
        ∃ y : m → ℝ, 0 ≤ Aᵀ *ᵥ y ∧ b ⬝ᵥ y < 0 := by
    have hDT (u : n ⊕ (m ⊕ m) → ℝ) (j : n) :
        (Dᵀ *ᵥ u) j = -u (Sum.inl j) +
          (Aᵀ *ᵥ fun i ↦ u (Sum.inr (Sum.inl i)) - u (Sum.inr (Sum.inr i))) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
        Matrix.of_apply, D]
      have hinl : (∑ j' : n, (if j' = j then (-1 : ℝ) else 0) * u (Sum.inl j')) =
          -u (Sum.inl j) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne
          simp [hne]
        · intro hj
          exact False.elim (hj (Finset.mem_univ j))
      rw [hinl]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hud (u : n ⊕ (m ⊕ m) → ℝ) :
        u ⬝ᵥ d = b ⬝ᵥ fun i ↦ u (Sum.inr (Sum.inl i)) - u (Sum.inr (Sum.inr i)) := by
      simp only [dotProduct, Fintype.sum_sum_type, d, mul_zero, Finset.sum_const_zero, zero_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    constructor
    · rintro ⟨u, hu_nonneg, hDu, hud_lt⟩
      refine ⟨fun i ↦ u (Sum.inr (Sum.inl i)) - u (Sum.inr (Sum.inr i)), fun j ↦ ?_, ?_⟩
      · have hj := congrFun hDu j
        rw [hDT] at hj
        have hu_le : 0 ≤ u (Sum.inl j) := hu_nonneg (Sum.inl j)
        linarith
      · rwa [← hud]
    · rintro ⟨y, hy_nonneg, hby_lt⟩
      let u : n ⊕ (m ⊕ m) → ℝ := fun r ↦ match r with
        | Sum.inl j => (Aᵀ *ᵥ y) j
        | Sum.inr (Sum.inl i) => max (y i) 0
        | Sum.inr (Sum.inr i) => max (-y i) 0
      have hdiff (i : m) : max (y i) 0 - max (-y i) 0 = y i := by
        rcases le_total (y i) 0 with hyi | hyi
        · rw [max_eq_right hyi, max_eq_left (neg_nonneg.mpr hyi)]
          ring
        · rw [max_eq_left hyi, max_eq_right (neg_nonpos.mpr hyi)]
          ring
      refine ⟨u, fun r ↦ ?_, funext fun j ↦ ?_, ?_⟩
      · rcases r with j | i | i
        · exact hy_nonneg j
        · exact le_max_right (y i) 0
        · exact le_max_right (-y i) 0
      · rw [hDT]
        have hfn : (fun i ↦ u (Sum.inr (Sum.inl i)) - u (Sum.inr (Sum.inr i))) = y :=
          funext hdiff
        rw [hfn]
        change -(Aᵀ *ᵥ y) j + (Aᵀ *ᵥ y) j = 0
        ring
      · rw [hud]
        have hfn : (fun i ↦ u (Sum.inr (Sum.inl i)) - u (Sum.inr (Sum.inr i))) = y :=
          funext hdiff
        rwa [hfn]
  rw [hprimal, D.exists_mulVec_le_iff_not_exists_dual d, hdual]

/-- Farkas feasibility alternative for the lifting system (`StaticMFG.tex:1754-1758`):
there exists $m \ge 0$ solving `liftingMatrix cap *ᵥ m = liftingRhs w` if and only if no dual
vector $y$ satisfies $0 \le (\text{liftingMatrix cap})^\top y$ and $\mathbf{b}^\top y < 0$. -/
theorem exists_nonneg_liftingMatrix_mulVec_iff {ιC ιX : Type*} [Fintype ιC] [Fintype ιX]
    [DecidableEq ιX] (cap : ιC → ℝ) (w : ιX → ℝ) :
    (∃ m : ιC × ιX → ℝ, (∀ p, 0 ≤ m p) ∧ liftingMatrix cap *ᵥ m = liftingRhs w) ↔
      ¬ ∃ y : Option ιX → ℝ, 0 ≤ (liftingMatrix cap)ᵀ *ᵥ y ∧ liftingRhs w ⬝ᵥ y < 0 :=
  exists_nonneg_mulVec_eq_iff_not_exists_dual (liftingMatrix cap) (liftingRhs w)

end FarkasSystem

section Lemma1AndPolytope

/-- **Lemma 1** (`StaticMFG.tex:458-469`): any nonnegative
site-capacity vector $w : \iota_X \to \mathbb{R}$ whose total mass $\sum_x w(x)$ lies in
$[\tilde{c}, \tilde{C}]$ (with $0 < \tilde{c}$ and
$\tilde{c}, \tilde{C} \in \mathrm{range}(\mathrm{cap})$ bounding all capacities
$c_i \in [\tilde{c}, \tilde{C}]$) is realized as $\tilde{\mu}$ for some probability distribution
$m$ on $\iota_C \times \iota_X$. -/
theorem exists_probDist_tildeMu_eq {ιC ιX : Type*} [Fintype ιC] [Fintype ιX]
    {cap : ιC → ℝ} {cMin cMaxCap : ℝ}
    (hcMin_pos : 0 < cMin) (hcMin_mem : cMin ∈ Set.range cap)
    (hcMax_mem : cMaxCap ∈ Set.range cap) (hcap : ∀ i, cap i ∈ Set.Icc cMin cMaxCap)
    {w : ιX → ℝ} (hw_nonneg : ∀ x, 0 ≤ w x) (hw_ge : cMin ≤ ∑ x, w x)
    (hw_le : ∑ x, w x ≤ cMaxCap) :
    ∃ m : ιC × ιX → ℝ, IsProbDist m ∧ tildeMu cap m = w := by
  classical
  have hiff : (∃ m : ιC × ιX → ℝ, IsProbDist m ∧ tildeMu cap m = w) ↔
      ∃ m : ιC × ιX → ℝ, (∀ p, 0 ≤ m p) ∧ liftingMatrix cap *ᵥ m = liftingRhs w :=
    exists_congr fun m ↦ (liftingMatrix_mulVec_eq_liftingRhs_iff cap w m).symm
  rw [hiff, exists_nonneg_liftingMatrix_mulVec_iff cap w]
  rintro ⟨y, hy_nonneg, hy_lt⟩
  rw [liftingRhs_dotProduct] at hy_lt
  by_cases hy0 : 0 ≤ y none
  · obtain ⟨iMax, hiMax⟩ := hcMax_mem
    have hcMax_pos : 0 < cMaxCap := lt_of_lt_of_le hcMin_pos (hiMax ▸ (hcap iMax).1)
    have hpt (x : ιX) : -(y none / cMaxCap) ≤ y (some x) := by
      have hge : 0 ≤ ((liftingMatrix cap)ᵀ *ᵥ y) (iMax, x) := hy_nonneg (iMax, x)
      rw [liftingMatrix_transpose_mulVec_apply, hiMax] at hge
      have hmul : -y none ≤ cMaxCap * y (some x) := by linarith
      rw [← neg_div]
      exact (div_le_iff₀' hcMax_pos).mpr hmul
    have hsum : (∑ x : ιX, -(w x * (y none / cMaxCap))) ≤ ∑ x : ιX, w x * y (some x) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      calc -(w x * (y none / cMaxCap))
          = w x * -(y none / cMaxCap) := by ring
        _ ≤ w x * y (some x) := mul_le_mul_of_nonneg_left (hpt x) (hw_nonneg x)
    have hrewrite : (∑ x : ιX, -(w x * (y none / cMaxCap))) + y none =
        (1 - (∑ x : ιX, w x) / cMaxCap) * y none := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
      field_simp
      ring
    have hfac : 0 ≤ 1 - (∑ x : ιX, w x) / cMaxCap :=
      sub_nonneg.mpr ((div_le_one hcMax_pos).mpr hw_le)
    have hnonneg : 0 ≤ (∑ x : ιX, w x * y (some x)) + y none := by
      have hprod : 0 ≤ (1 - (∑ x : ιX, w x) / cMaxCap) * y none := mul_nonneg hfac hy0
      linarith
    exact not_lt_of_ge hnonneg hy_lt
  · have hy_neg : y none < 0 := lt_of_not_ge hy0
    obtain ⟨iMin, hiMin⟩ := hcMin_mem
    have hpt (x : ιX) : -(y none / cMin) ≤ y (some x) := by
      have hge : 0 ≤ ((liftingMatrix cap)ᵀ *ᵥ y) (iMin, x) := hy_nonneg (iMin, x)
      rw [liftingMatrix_transpose_mulVec_apply, hiMin] at hge
      have hmul : -y none ≤ cMin * y (some x) := by linarith
      rw [← neg_div]
      exact (div_le_iff₀' hcMin_pos).mpr hmul
    have hsum : (∑ x : ιX, -(w x * (y none / cMin))) ≤ ∑ x : ιX, w x * y (some x) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      calc -(w x * (y none / cMin))
          = w x * -(y none / cMin) := by ring
        _ ≤ w x * y (some x) := mul_le_mul_of_nonneg_left (hpt x) (hw_nonneg x)
    have hrewrite : (∑ x : ιX, -(w x * (y none / cMin))) + y none =
        (1 - (∑ x : ιX, w x) / cMin) * y none := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
      field_simp
      ring
    have hfac : 1 - (∑ x : ιX, w x) / cMin ≤ 0 :=
      sub_nonpos.mpr ((one_le_div hcMin_pos).mpr hw_ge)
    have hnonneg : 0 ≤ (∑ x : ιX, w x * y (some x)) + y none := by
      have hprod : 0 ≤ (1 - (∑ x : ιX, w x) / cMin) * y none :=
        mul_nonneg_of_nonpos_of_nonpos hfac hy_neg.le
      linarith
    exact not_lt_of_ge hnonneg hy_lt

/-- Feasible site-capacity polytope $P_2$ (`StaticMFG.tex:485-488`):
the set of $w : \iota_X \to \mathbb{R}$ with $0 \le w(x) \le C_{\max}$ for all $x$ and
$\sum_x w(x) = C$. -/
def feasibleSiteCapacitySet (ιX : Type*) [Fintype ιX] (cMax C : ℝ) : Set (ιX → ℝ) :=
  {w : ιX → ℝ | (∀ x, 0 ≤ w x ∧ w x ≤ cMax) ∧ ∑ x, w x = C}

lemma feasibleSiteCapacitySet_def (ιX : Type*) [Fintype ιX] (cMax C : ℝ) :
    feasibleSiteCapacitySet ιX cMax C =
      {w : ιX → ℝ | (∀ x, 0 ≤ w x ∧ w x ≤ cMax) ∧ ∑ x, w x = C} := by rfl

@[simp]
lemma mem_feasibleSiteCapacitySet_iff {ιX : Type*} [Fintype ιX] {cMax C : ℝ} {w : ιX → ℝ} :
    w ∈ feasibleSiteCapacitySet ιX cMax C ↔ (∀ x, 0 ≤ w x ∧ w x ≤ cMax) ∧ ∑ x, w x = C :=
  Iff.rfl

/-- Polytope equivalence $P_1 = P_2$ (`StaticMFG.tex:477-490`): for any
$C \in [\tilde{c}, \tilde{C}]$, the feasible site-capacity polytope $P_2$ coincides with the image
under $\tilde{\mu}$ of the density-constrained probability distributions of total capacity $C$. -/
theorem tildeMu_image_probDist_feasible_eq {ιC ιX : Type*} [Fintype ιC] [Fintype ιX]
    {cap : ιC → ℝ} {cMin cMaxCap : ℝ}
    (hcMin_pos : 0 < cMin) (hcMin_mem : cMin ∈ Set.range cap)
    (hcMax_mem : cMaxCap ∈ Set.range cap) (hcap : ∀ i, cap i ∈ Set.Icc cMin cMaxCap)
    {cMax C : ℝ} (hC : C ∈ Set.Icc cMin cMaxCap) :
    feasibleSiteCapacitySet ιX cMax C =
      tildeMu cap '' {m : ιC × ιX → ℝ |
        IsProbDist m ∧ IsFeasibleDensity cap cMax m ∧ ∑ x, tildeMu cap m x = C} := by
  ext w
  simp only [mem_feasibleSiteCapacitySet_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hw_bounds, hw_sum⟩
    have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ (hw_bounds x).1
    have hw_le_cMax : ∀ x, w x ≤ cMax := fun x ↦ (hw_bounds x).2
    obtain ⟨m, hm_prob, hm_tilde⟩ := exists_probDist_tildeMu_eq hcMin_pos hcMin_mem hcMax_mem hcap
      hw_nonneg (hw_sum ▸ hC.1) (hw_sum ▸ hC.2)
    refine ⟨m, ⟨hm_prob, ?_, ?_⟩, hm_tilde⟩
    · rw [isFeasibleDensity_iff, hm_tilde]
      exact hw_le_cMax
    · rw [hm_tilde]
      exact hw_sum
  · rintro ⟨m, ⟨hm_prob, hm_feas, hm_sum⟩, rfl⟩
    refine ⟨fun x ↦ ⟨?_, ?_⟩, hm_sum⟩
    · rw [tildeMu_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hcap_nonneg : 0 ≤ cap i := le_trans hcMin_pos.le (hcap i).1
      exact mul_nonneg hcap_nonneg (hm_prob.nonneg (i, x))
    · exact (isFeasibleDensity_iff.mp hm_feas) x

/-- The feasible site-capacity polytope $P_2$ (`StaticMFG.tex:485-492`) is convex. -/
theorem convex_feasibleSiteCapacitySet {ιX : Type*} [Fintype ιX] (cMax C : ℝ) :
    Convex ℝ (feasibleSiteCapacitySet ιX cMax C) := by
  rw [convex_iff_forall_pos]
  rintro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_feasibleSiteCapacitySet_iff] at hw₁ hw₂ ⊢
  refine ⟨fun x ↦ ⟨?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha.le (hw₁.1 x).1) (mul_nonneg hb.le (hw₂.1 x).1)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * w₁ x + b * w₂ x
        ≤ a * cMax + b * cMax :=
          add_le_add (mul_le_mul_of_nonneg_left (hw₁.1 x).2 ha.le)
            (mul_le_mul_of_nonneg_left (hw₂.1 x).2 hb.le)
      _ = (a + b) * cMax := by ring
      _ = cMax := by rw [hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hw₁.2, hw₂.2]
    calc a * C + b * C = (a + b) * C := by ring
      _ = C := by rw [hab, one_mul]

/-- The feasible site-capacity polytope $P_2$ (`StaticMFG.tex:485-492`) is compact. -/
theorem isCompact_feasibleSiteCapacitySet {ιX : Type*} [Fintype ιX] (cMax C : ℝ) :
    IsCompact (feasibleSiteCapacitySet ιX cMax C) := by
  have heq : feasibleSiteCapacitySet ιX cMax C =
      (Set.pi Set.univ fun _ : ιX ↦ Set.Icc (0 : ℝ) cMax) ∩
        {w : ιX → ℝ | ∑ x : ιX, w x = C} := by
    ext w
    simp only [mem_feasibleSiteCapacitySet_iff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Icc, Set.mem_ofPred_eq]
  rw [heq]
  have hbox : IsCompact (Set.pi Set.univ fun _ : ιX ↦ Set.Icc (0 : ℝ) cMax) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsum_cont : Continuous (fun w : ιX → ℝ ↦ ∑ x : ιX, w x) := by
    classical
    suffices ∀ s : Finset ιX, Continuous fun w : ιX → ℝ ↦ ∑ x ∈ s, w x from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have hadd : (fun w : ιX → ℝ ↦ ∑ x ∈ insert a s, w x) =
          fun w : ιX → ℝ ↦ w a + ∑ x ∈ s, w x := by
        ext w
        exact Finset.sum_insert ha
      rw [hadd]
      exact (continuous_apply a).add ih
  have hplane : IsClosed {w : ιX → ℝ | ∑ x : ιX, w x = C} :=
    isClosed_eq hsum_cont continuous_const
  exact hbox.inter_right hplane

end Lemma1AndPolytope

end Papers.arxiv_2607_03976
