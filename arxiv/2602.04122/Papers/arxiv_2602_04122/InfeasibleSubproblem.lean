/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, He-Yi Liu, Bo Zeng, "New Outer
   Approximation Algorithms for Nonsmooth Convex MINLP Problems", arXiv:2602.04122,
   https://arxiv.org/abs/2602.04122. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_04122/README.md.
-/

public import Papers.arxiv_2602_04122.Defs

/-!
# Infeasible Nonlinear Subproblems and Feasibility Cuts (`arXiv:2602.04122v1`)

This module formalizes Section 3.2 (`Infeasible Nonlinear Subproblem`) of `arXiv:2602.04122v1`:

1. Equivalence between the slack feasibility program `F(y_l)` (`\eqref{3.11-251031}`) and the
   exact `ℓ₁` penalty program `F(y_l)'`.
2. Existence of a minimizer `x_l ∈ X` of `F(y_l)'` and strict positivity of its optimal value
   when `y_l ∈ S := infeasibleYSet g X Y`.
3. Nonsmooth KKT optimality conditions `IsInfeasibleKKT` (`\eqref{3.12-251030}`–
   `\eqref{3.17-251030}`) via Moreau–Rockafellar additivity, the positive-part subdifferential
   calculus (`lem_posPart_subdiff_*`), and partial subgradient lifting
   (`lem_partial_subgradient_lifting`).
4. Proposition 3.3 (`\label{pro3.3}`, `\eqref{3.8a}`): any infeasible integer point `y_l ∈ S`
   is excluded by the resulting joint subgradient linear cuts.

## Main declarations

- `Papers.arxiv_2602_04122.infeasPenaltyObj_le_sum_of_mem_feasSlackSet`,
  `Papers.arxiv_2602_04122.mem_feasSlackSet_posPart`,
  `Papers.arxiv_2602_04122.isInfeasOpt_iff_isMinOn_feasSlackSet`,
  `Papers.arxiv_2602_04122.isInfeasOpt_of_isMinOn_feasSlackSet`: equivalence between `F(y_l)`
  and `F(y_l)'`.
- `Papers.arxiv_2602_04122.exists_isInfeasOpt`,
  `Papers.arxiv_2602_04122.IsMINLPStanding.exists_isInfeasOpt`,
  `Papers.arxiv_2602_04122.infeasPenaltyObj_pos_of_mem_infeasibleYSet`: existence and strict
  positivity on `S`.
- `Papers.arxiv_2602_04122.IsInfeasibleKKT.lam_nonneg`,
  `Papers.arxiv_2602_04122.IsInfeasibleKKT.lam_le_one`,
  `Papers.arxiv_2602_04122.IsInfeasibleKKT.sum_lam_mul_g_eq_infeasPenaltyObj`,
  `Papers.arxiv_2602_04122.exists_isInfeasibleKKT_of_isInfeasOpt`: KKT multiplier properties,
  penalty identity, and lifted subgradient existence.
- `Papers.arxiv_2602_04122.prop_3_3`: validity of the infeasible subproblem cut `\eqref{3.8a}`.

## Source correspondence

Formalizes Section 3.2 (lines 673–787) of
`New_OA_for_convex_MINLP-WLZ-v1.tex` (`arXiv:2602.04122v1`).

## Formalization Notes

None for Section 3.2. (Note: in the printed display of the proof of Proposition 3.3, lines
783–784 write `I^>(y_l)` for `I^>(x_l)`; this minor typographical index slip does not affect
the proof.)
-/

public section

open Filter Set TauCeti Optimization VariationalAnalysis
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2602_04122

private lemma continuous_finsetSum {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hsum : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Equivalence of `F(y_l)` and `F(y_l)'` -/

/-- Any feasible `(x, u)` of `F(y_l)` satisfies `∑ i, max (g_i(x, y_l)) 0 ≤ ∑ i, u_i`. -/
theorem infeasPenaltyObj_le_sum_of_mem_feasSlackSet {n p m : ℕ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {yL : EuclideanSpace ℝ (Fin p)} {x : EuclideanSpace ℝ (Fin n)} {u : Fin m → ℝ}
    (h : (x, u) ∈ feasSlackSet g X yL) :
    infeasPenaltyObj g yL x ≤ ∑ i : Fin m, u i := by
  have hmem := (mem_feasSlackSet_iff.1 h).2
  rw [infeasPenaltyObj_apply]
  exact Finset.sum_le_sum fun i _ ↦ max_le (hmem i).1 (hmem i).2

/-- For `x ∈ X`, the slack vector `u_i := max (g_i(x, y_l)) 0` yields a feasible point of
`F(y_l)`. -/
theorem mem_feasSlackSet_posPart {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    {X : Set (EuclideanSpace ℝ (Fin n))} (yL : EuclideanSpace ℝ (Fin p))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    (x, fun i : Fin m ↦ max (g i (WithLp.toLp 2 (x, yL))) 0) ∈ feasSlackSet g X yL := by
  rw [mem_feasSlackSet_iff]
  exact ⟨hx, fun i ↦ ⟨le_max_left _ _, le_max_right _ _⟩⟩

/-- Equivalence between optimality of `x_l` in `F(y_l)'` and optimality of `(x_l, u_l)` in the
slack formulation `F(y_l)` (`\eqref{3.11-251031}`). -/
theorem isInfeasOpt_iff_isMinOn_feasSlackSet {n p m : ℕ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {yL : EuclideanSpace ℝ (Fin p)} {xL : EuclideanSpace ℝ (Fin n)} :
    IsInfeasOpt g X yL xL ↔
      ∃ uL : Fin m → ℝ,
        (xL, uL) ∈ feasSlackSet g X yL ∧
        IsMinOn (fun q ↦ ∑ i : Fin m, q.2 i) (feasSlackSet g X yL) (xL, uL) ∧
        ∑ i : Fin m, uL i = infeasPenaltyObj g yL xL := by
  constructor
  · intro h
    obtain ⟨hxL, hmin⟩ := isInfeasOpt_iff.1 h
    refine ⟨fun i ↦ max (g i (WithLp.toLp 2 (xL, yL))) 0,
      mem_feasSlackSet_posPart g yL hxL, ?_, (infeasPenaltyObj_apply g yL xL).symm⟩
    rw [isMinOn_iff] at hmin ⊢
    intro q hq
    have h1 : infeasPenaltyObj g yL xL ≤ infeasPenaltyObj g yL q.1 :=
      hmin q.1 (mem_feasSlackSet_iff.1 hq).1
    have h2 : infeasPenaltyObj g yL q.1 ≤ ∑ i : Fin m, q.2 i :=
      infeasPenaltyObj_le_sum_of_mem_feasSlackSet (x := q.1) (u := q.2) hq
    dsimp only
    rw [← infeasPenaltyObj_apply]
    exact h1.trans h2
  · rintro ⟨uL, hmem, hmin, hsum⟩
    refine isInfeasOpt_iff.2 ⟨(mem_feasSlackSet_iff.1 hmem).1, isMinOn_iff.2 fun x hx ↦ ?_⟩
    have hle : ∑ i : Fin m, uL i ≤ ∑ i : Fin m, max (g i (WithLp.toLp 2 (x, yL))) 0 :=
      isMinOn_iff.1 hmin _ (mem_feasSlackSet_posPart g yL hx)
    rwa [hsum, ← infeasPenaltyObj_apply] at hle

/-- Any optimal solution `(x_l, u_l)` of `F(y_l)` projects to an optimal solution `x_l` of
`F(y_l)'` with equal objective value. -/
theorem isInfeasOpt_of_isMinOn_feasSlackSet {n p m : ℕ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {yL : EuclideanSpace ℝ (Fin p)} {xL : EuclideanSpace ℝ (Fin n)} {uL : Fin m → ℝ}
    (hmem : (xL, uL) ∈ feasSlackSet g X yL)
    (hmin : IsMinOn (fun q ↦ ∑ i : Fin m, q.2 i) (feasSlackSet g X yL) (xL, uL)) :
    IsInfeasOpt g X yL xL ∧ ∑ i : Fin m, uL i = infeasPenaltyObj g yL xL := by
  have hxL : xL ∈ X := (mem_feasSlackSet_iff.1 hmem).1
  have hle₁ : infeasPenaltyObj g yL xL ≤ ∑ i : Fin m, uL i :=
    infeasPenaltyObj_le_sum_of_mem_feasSlackSet hmem
  have hle₂ : ∑ i : Fin m, uL i ≤ infeasPenaltyObj g yL xL := by
    have hq : ∑ i : Fin m, uL i ≤ ∑ i : Fin m, max (g i (WithLp.toLp 2 (xL, yL))) 0 :=
      isMinOn_iff.1 hmin _ (mem_feasSlackSet_posPart g yL hxL)
    rwa [← infeasPenaltyObj_apply] at hq
  have heq : ∑ i : Fin m, uL i = infeasPenaltyObj g yL xL := le_antisymm hle₂ hle₁
  exact ⟨isInfeasOpt_iff_isMinOn_feasSlackSet.2 ⟨uL, hmem, hmin, heq⟩, heq⟩

/-! ### 2. Existence and Strict Positivity for Infeasible `y_l ∈ S` -/

/-- Existence of a minimizer `x_l ∈ X` of `F(y_l)'` over a nonempty compact set `X` when the
constraint slices `x ↦ g_i(x, y_l)` are continuous. -/
theorem exists_isInfeasOpt {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {yL : EuclideanSpace ℝ (Fin p)}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hg_cont : ∀ i : Fin m, Continuous (fun x ↦ g i (WithLp.toLp 2 (x, yL)))) :
    ∃ xL : EuclideanSpace ℝ (Fin n), IsInfeasOpt g X yL xL := by
  have hcont : Continuous (infeasPenaltyObj g yL) := by
    have hfun : infeasPenaltyObj g yL =
        fun x ↦ ∑ i : Fin m, max (g i (WithLp.toLp 2 (x, yL))) 0 :=
      funext (infeasPenaltyObj_apply g yL)
    rw [hfun]
    exact continuous_finsetSum Finset.univ fun i _ ↦ (hg_cont i).max continuous_const
  obtain ⟨xL, hxL, hmin⟩ := hX_comp.exists_isMinOn hX_ne hcont.continuousOn
  exact ⟨xL, isInfeasOpt_iff.2 ⟨hxL, hmin⟩⟩

/-- Standing-assumption corollary: for every `y_l ∈ ℝ^p`, `F(y_l)'` admits an optimal solution
`x_l ∈ X`. -/
theorem IsMINLPStanding.exists_isInfeasOpt {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (h : IsMINLPStanding f g X Y)
    (yL : EuclideanSpace ℝ (Fin p)) :
    ∃ xL : EuclideanSpace ℝ (Fin n), IsInfeasOpt g X yL xL :=
  Papers.arxiv_2602_04122.exists_isInfeasOpt (isMINLPStanding_iff.1 h).2.2.2.2.2.1
    h.isCompact_X fun i ↦ h.continuous_slice_g i yL

/-- If `y_l ∈ S` (so `NLP(y_l)` is infeasible) and `x_l ∈ X`, then the penalty objective
`∑ i, max (g_i(x_l, y_l)) 0` is strictly positive. -/
theorem infeasPenaltyObj_pos_of_mem_infeasibleYSet {n p m : ℕ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} {yL : EuclideanSpace ℝ (Fin p)}
    {xL : EuclideanSpace ℝ (Fin n)} (hyL : yL ∈ infeasibleYSet g X Y) (hxL : xL ∈ X) :
    0 < infeasPenaltyObj g yL xL := by
  have hnot_ne : ¬(nlpFeasibleSet g X yL).Nonempty := (mem_infeasibleYSet_iff.1 hyL).2
  have hnot_mem : xL ∉ nlpFeasibleSet g X yL := fun hx_mem ↦ hnot_ne ⟨xL, hx_mem⟩
  rw [mem_nlpFeasibleSet_iff] at hnot_mem
  push Not at hnot_mem
  obtain ⟨i₀, hi₀⟩ := hnot_mem hxL
  have hle : max (g i₀ (WithLp.toLp 2 (xL, yL))) 0 ≤
      ∑ i : Fin m, max (g i (WithLp.toLp 2 (xL, yL))) 0 :=
    Finset.single_le_sum (f := fun i ↦ max (g i (WithLp.toLp 2 (xL, yL))) 0)
      (fun i _ ↦ le_max_right _ _) (Finset.mem_univ i₀)
  calc
    (0 : ℝ) < max (g i₀ (WithLp.toLp 2 (xL, yL))) 0 := lt_max_of_lt_left hi₀
    _ ≤ ∑ i : Fin m, max (g i (WithLp.toLp 2 (xL, yL))) 0 := hle
    _ = infeasPenaltyObj g yL xL := (infeasPenaltyObj_apply g yL xL).symm

/-! ### 3. Nonsmooth KKT Conditions for `F(y_l)'` -/

/-- Every multiplier `λ_{l,i}` in `IsInfeasibleKKT` is nonnegative. -/
lemma IsInfeasibleKKT.lam_nonneg {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xL : EuclideanSpace ℝ (Fin n)}
    {yL : EuclideanSpace ℝ (Fin p)} {lam : Fin m → ℝ}
    {xi : Fin m → EuclideanSpace ℝ (Fin n)} {eta : Fin m → EuclideanSpace ℝ (Fin p)}
    (hkkt : IsInfeasibleKKT g X xL yL lam xi eta) :
    ∀ i : Fin m, 0 ≤ lam i := by
  obtain ⟨hlt, hgt, heq, _⟩ := isInfeasibleKKT_iff.1 hkkt
  intro i
  rcases lt_trichotomy (g i (WithLp.toLp 2 (xL, yL))) 0 with h1 | h2 | h3
  · rw [hlt i h1]
  · exact (heq i h2).1
  · rw [hgt i h3]
    exact zero_le_one

/-- Every multiplier `λ_{l,i}` in `IsInfeasibleKKT` lies in `[0, 1]`. -/
lemma IsInfeasibleKKT.lam_le_one {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xL : EuclideanSpace ℝ (Fin n)}
    {yL : EuclideanSpace ℝ (Fin p)} {lam : Fin m → ℝ}
    {xi : Fin m → EuclideanSpace ℝ (Fin n)} {eta : Fin m → EuclideanSpace ℝ (Fin p)}
    (hkkt : IsInfeasibleKKT g X xL yL lam xi eta) :
    ∀ i : Fin m, lam i ≤ 1 := by
  obtain ⟨hlt, hgt, heq, _⟩ := isInfeasibleKKT_iff.1 hkkt
  intro i
  rcases lt_trichotomy (g i (WithLp.toLp 2 (xL, yL))) 0 with h1 | h2 | h3
  · rw [hlt i h1]
    exact zero_le_one
  · exact (heq i h2).2
  · rw [hgt i h3]

/-- Identity `∑ i, λ_{l,i} * g_i(x_l, y_l) = ∑ i, max (g_i(x_l, y_l)) 0` used in the proof of
Proposition 3.3. -/
lemma IsInfeasibleKKT.sum_lam_mul_g_eq_infeasPenaltyObj {n p m : ℕ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {xL : EuclideanSpace ℝ (Fin n)} {yL : EuclideanSpace ℝ (Fin p)} {lam : Fin m → ℝ}
    {xi : Fin m → EuclideanSpace ℝ (Fin n)} {eta : Fin m → EuclideanSpace ℝ (Fin p)}
    (hkkt : IsInfeasibleKKT g X xL yL lam xi eta) :
    ∑ i : Fin m, lam i * g i (WithLp.toLp 2 (xL, yL)) = infeasPenaltyObj g yL xL := by
  obtain ⟨hlt, hgt, _, _⟩ := isInfeasibleKKT_iff.1 hkkt
  rw [infeasPenaltyObj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (g i (WithLp.toLp 2 (xL, yL))) 0 with h1 | h2 | h3
  · rw [hlt i h1, zero_mul, max_eq_right h1.le]
  · rw [h2, mul_zero, max_self]
  · rw [hgt i h3, one_mul, max_eq_left h3.le]

/-- Derivation of the infeasible KKT system `IsInfeasibleKKT` (`\eqref{3.12-251030}`–
`\eqref{3.17-251030}`) at an optimal solution `x_l ∈ X` of `F(y_l)'`. -/
theorem exists_isInfeasibleKKT_of_isInfeasOpt {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} {yL : EuclideanSpace ℝ (Fin p)}
    {xL : EuclideanSpace ℝ (Fin n)} (hstand : IsMINLPStanding f g X Y)
    (hopt : IsInfeasOpt g X yL xL) :
    ∃ (lam : Fin m → ℝ) (xi : Fin m → EuclideanSpace ℝ (Fin n))
      (eta : Fin m → EuclideanSpace ℝ (Fin p)), IsInfeasibleKKT g X xL yL lam xi eta := by
  have hst := isMINLPStanding_iff.1 hstand
  obtain ⟨hxL, hmin⟩ := isInfeasOpt_iff.1 hopt
  let ψ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ g i (WithLp.toLp 2 (x, yL))
  let φ : Fin m → EuclideanSpace ℝ (Fin n) → ℝ := fun i x ↦ max (ψ i x) 0
  have hψ_conv : ∀ i : Fin m, ConvexOn ℝ Set.univ (ψ i) := fun i ↦ hstand.convex_slice_g i yL
  have hψ_cont : ∀ i : Fin m, Continuous (ψ i) := fun i ↦ hstand.continuous_slice_g i yL
  have hφ_conv : ∀ i : Fin m, ConvexOn ℝ Set.univ (φ i) :=
    fun i ↦ (lem_posPart_convex_continuous (hψ_conv i) (hψ_cont i)).1
  have hφ_cont : ∀ i : Fin m, Continuous (φ i) :=
    fun i ↦ (lem_posPart_convex_continuous (hψ_conv i) (hψ_cont i)).2
  have hobj_eq : infeasPenaltyObj g yL = fun x ↦ ∑ i : Fin m, φ i x :=
    funext (infeasPenaltyObj_apply g yL)
  have hobj_conv : ConvexOn ℝ Set.univ (infeasPenaltyObj g yL) := by
    rw [hobj_eq]
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (hφ_conv i).2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
  have hobj_cont : Continuous (infeasPenaltyObj g yL) := by
    rw [hobj_eq]
    exact continuous_finsetSum Finset.univ fun i _ ↦ hφ_cont i
  obtain ⟨α, hα_sub, hα_norm⟩ :=
    lem_nonsmooth_convex_min_normalCone hstand.convex_X hobj_conv hobj_cont hxL hmin
  have hα_sum : α ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ ((∑ i : Fin m, φ i z : ℝ) : EReal)) xL := by
    simpa [hobj_eq] using hα_sub
  obtain ⟨w, hw, hα_eq⟩ := (lem_moreau_rockafellar_finset_sum Finset.univ
    (fun i _ ↦ hφ_conv i) (fun i _ ↦ hφ_cont i)).1 hα_sum
  have hex_i : ∀ i : Fin m, ∃ (l : ℝ) (ξi : EuclideanSpace ℝ (Fin n)),
      (ψ i xL < 0 → l = 0) ∧
      (0 < ψ i xL → l = 1) ∧
      (ψ i xL = 0 → l ∈ Set.Icc (0 : ℝ) 1) ∧
      ξi ∈ subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun z ↦ (ψ i z : EReal)) xL ∧
      w i = l • ξi := by
    intro i
    have hwi := hw i (Finset.mem_univ i)
    rcases lt_trichotomy (ψ i xL) 0 with hlt | heq | hgt
    · rw [lem_posPart_subdiff_of_lt_zero (hψ_conv i) (hψ_cont i) hlt, Set.mem_singleton_iff]
        at hwi
      have hmin_sing : IsMinOn (ψ i) ({xL} : Set (EuclideanSpace ℝ (Fin n))) xL :=
        isMinOn_iff.2 fun y hy ↦ (Set.mem_singleton_iff.1 hy).symm ▸ le_rfl
      obtain ⟨ξi, hξi, _⟩ := lem_nonsmooth_convex_min_normalCone (convex_singleton xL)
        (hψ_conv i) (hψ_cont i) (Set.mem_singleton xL) hmin_sing
      exact ⟨0, ξi, fun _ ↦ rfl, fun h ↦ absurd h (lt_asymm hlt), fun h ↦ absurd h hlt.ne,
        hξi, by simp [hwi]⟩
    · rw [lem_posPart_subdiff_of_eq_zero (hψ_conv i) (hψ_cont i) heq, Set.mem_ofPred_eq] at hwi
      obtain ⟨t, ht, γ, hγ, hwt⟩ := hwi
      exact ⟨t, γ, fun h ↦ absurd heq h.ne, fun h ↦ absurd heq h.ne', fun _ ↦ ht, hγ, hwt⟩
    · rw [lem_posPart_subdiff_of_pos (hψ_conv i) (hψ_cont i) hgt] at hwi
      exact ⟨1, w i, fun h ↦ absurd h (lt_asymm hgt), fun _ ↦ rfl, fun h ↦ absurd h hgt.ne',
        hwi, (one_smul ℝ (w i)).symm⟩
  choose lam xi hlt_lam hgt_lam heq_lam hxi hwi using hex_i
  have hsum_eq : α = ∑ i : Fin m, lam i • xi i := by
    rw [hα_eq]
    exact Finset.sum_congr rfl fun i _ ↦ hwi i
  have hnorm : -(∑ i : Fin m, lam i • xi i) ∈ normalCone X xL := hsum_eq ▸ hα_norm
  have hex_eta : ∀ i : Fin m, ∃ ηi : EuclideanSpace ℝ (Fin p),
      WithLp.toLp 2 (xi i, ηi) ∈ subdifferential (innerₗ (JointSpace n p))
        (fun z ↦ (g i z : EReal)) (WithLp.toLp 2 (xL, yL)) :=
    fun i ↦ lem_partial_subgradient_lifting (hst.2.2.1 i) (hst.2.2.2.1 i) (hxi i)
  choose eta heta using hex_eta
  exact ⟨lam, xi, eta, isInfeasibleKKT_iff.2 ⟨hlt_lam, hgt_lam, heq_lam, hnorm, heta⟩⟩

/-! ### 4. Feasibility Cut Validity (`Proposition 3.3`) -/

/-- **Proposition 3.3** (`\label{pro3.3}`, `\eqref{3.8a}`): any point `(x, y)` with `x ∈ X`
satisfying all infeasible-subproblem cuts `g_i(x_l, y_l) + ⟨(ξ_{l,i}, η_{l,i}),
(x - x_l, y - y_l)⟩ ≤ 0` (`i = 1, …, m`) must satisfy `y ≠ y_l`. -/
theorem prop_3_3 {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xL : EuclideanSpace ℝ (Fin n)} {yL : EuclideanSpace ℝ (Fin p)}
    {lam : Fin m → ℝ} {xi : Fin m → EuclideanSpace ℝ (Fin n)}
    {eta : Fin m → EuclideanSpace ℝ (Fin p)}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)}
    (hX : Convex ℝ X) (hyL : yL ∈ infeasibleYSet g X Y) (hxL : xL ∈ X)
    (hkkt : IsInfeasibleKKT g X xL yL lam xi eta) (hx : x ∈ X)
    (hcut : ∀ i : Fin m, g i (WithLp.toLp 2 (xL, yL)) +
      ⟪WithLp.toLp 2 (xi i, eta i), WithLp.toLp 2 (x - xL, y - yL)⟫_ℝ ≤ 0) :
    y ≠ yL := by
  intro hy_eq
  have hcut_x : ∀ i : Fin m, g i (WithLp.toLp 2 (xL, yL)) + ⟪xi i, x - xL⟫_ℝ ≤ 0 := by
    intro i
    have hci := hcut i
    rw [hy_eq, WithLp.prod_inner_apply] at hci
    simpa only [sub_self, inner_zero_right, add_zero] using hci
  have hsum_le : ∑ i : Fin m, lam i * g i (WithLp.toLp 2 (xL, yL)) +
      ∑ i : Fin m, lam i * ⟪xi i, x - xL⟫_ℝ ≤ 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hcut_x i) (hkkt.lam_nonneg i)
    linarith
  have hpos : 0 < ∑ i : Fin m, lam i * g i (WithLp.toLp 2 (xL, yL)) := by
    rw [hkkt.sum_lam_mul_g_eq_infeasPenaltyObj]
    exact infeasPenaltyObj_pos_of_mem_infeasibleYSet hyL hxL
  have hnorm : -(∑ i : Fin m, lam i • xi i) ∈ normalCone X xL :=
    (isInfeasibleKKT_iff.1 hkkt).2.2.2.1
  have htan : ⟪-(∑ i : Fin m, lam i • xi i), x - xL⟫_ℝ ≤ 0 :=
    (contingent_normal_polarity hX hxL).1 hnorm (x - xL) (sub_mem_contingentCone hX hxL hx)
  have hnonneg : 0 ≤ ∑ i : Fin m, lam i * ⟪xi i, x - xL⟫_ℝ := by
    have heq : ∑ i : Fin m, lam i * ⟪xi i, x - xL⟫_ℝ =
        -⟪-(∑ i : Fin m, lam i • xi i), x - xL⟫_ℝ := by
      simp only [inner_neg_left, neg_neg, sum_inner, real_inner_smul_left]
    linarith
  linarith

end Papers.arxiv_2602_04122
