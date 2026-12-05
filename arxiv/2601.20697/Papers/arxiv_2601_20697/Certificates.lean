module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Bai, Clarice Poon, Jingwei Liang,
   "Adaptive Dimension Reduction for Overlapping Group Sparsity", arXiv:2601.20697 (v1),
   https://arxiv.org/abs/2601.20697. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20697.LiftingProperties

/-!
# LASSO and OGN Dual Certificates, Tightness Analysis, and Static Screening

Formalizes Sections 3.2 and 4.2 and Appendices B and C of `main.tex`
(`arXiv:2601.20697v1`):
* LASSO certificate screening, exact squared-norm
  decomposition, and overlapping non-tightness witness.
* OGN certificate optimality, screening, and comparison bound (,
  , Appendix B), plus coincidence in the nonoverlapping case.
* Example  comparing $u^\dagger_{J_2}$ and
  $\frac{1}{w_2}\beta^\star_{G_2}$ (with a counterexample witness for the minor omission of
  $w_2^{-1}$ on the LHS of `main.tex:596-601`).
* Appendix C (, , `fig:two_terms`) analysis of
  the discarded terms $T_1, T_2$ (noting that  swaps $T_1, T_2$ relative to
   and `main.tex:1871-1907`).
* Section 4.2 FoGLASSO rule (`main.tex:920-924`) and Lee–Xing static screening bound
  (`main.tex:927-945`, with a rational counterexample for the unconstrained minimum in
  `main.tex:936` and its sharp repair using active-group subdifferential constraints).
-/

open Filter Finset Set
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2601_20697

public section
noncomputable section

section LassoCertificate

variable {ι γ κ : Type*}

/-- Overlap bias term at primal coordinate `i` relative to group `t`:
$\sum_{k \in \mathscr{K}_i \setminus \{k_i\}} w_{\phi(k)} u_k$. -/
def lassoOverlapBias [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ)
    (u : EuclideanSpace ℝ (LiftedIdx G)) (t : γ) (i : ι) : ℝ := by
  classical exact ∑ k ∈ (rowSupport G i).filter (fun k ↦ groupOf k ≠ t), w (groupOf k) * u k

theorem lassoOverlapBias_def [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ)
    (u : EuclideanSpace ℝ (LiftedIdx G)) (t : γ) (i : ι) :
    lassoOverlapBias G w u t i =
      (by
        classical
        exact ∑ k ∈ (rowSupport G i).filter (fun k ↦ groupOf k ≠ t), w (groupOf k) * u k) := by
  rfl

/-- First discarded sum in  / Appendix C (`main.tex:1871-1888`):
$\sum_{i \in G_t, x_i \neq 0} \sum_{k \in \mathscr{K}_i \setminus \{k_i\}} (w_{\phi(k)} u_k)^2$. -/
def lassoDiscardedTerm1 [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ)
    (x : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ (LiftedIdx G)) (t : γ) : ℝ := by
  classical exact
    ∑ i ∈ (G t).filter (fun i ↦ x i ≠ 0),
      ∑ k ∈ (rowSupport G i).filter (fun k ↦ groupOf k ≠ t), (w (groupOf k) * u k) ^ 2

theorem lassoDiscardedTerm1_def [Fintype γ] (G : γ → Finset ι) (w : γ → ℝ)
    (x : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ (LiftedIdx G)) (t : γ) :
    lassoDiscardedTerm1 G w x u t =
      (by
        classical
        exact ∑ i ∈ (G t).filter (fun i ↦ x i ≠ 0),
          ∑ k ∈ (rowSupport G i).filter (fun k ↦ groupOf k ≠ t),
            (w (groupOf k) * u k) ^ 2) := by
  rfl

/-- Second discarded sum in  / Appendix C (`main.tex:1892-1907`):
$T_2 = \sum_{i \in G_t, x_i = 0} \beta_i^2$. -/
def lassoDiscardedTerm2 (G : γ → Finset ι) (x beta : EuclideanSpace ℝ ι) (t : γ) : ℝ := by
  classical exact ∑ i ∈ (G t).filter (fun i ↦ x i = 0), (beta i) ^ 2

theorem lassoDiscardedTerm2_def (G : γ → Finset ι) (x beta : EuclideanSpace ℝ ι) (t : γ) :
    lassoDiscardedTerm2 G x beta t =
      (by
        classical
        exact ∑ i ∈ (G t).filter (fun i ↦ x i = 0), (beta i) ^ 2) := by rfl

private lemma liftedSubgrad_entry_of_coord_ne_zero [Fintype ι] [DecidableEq ι] [Fintype γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hw : ∀ s, 0 < w s) {x : EuclideanSpace ℝ ι}
    {u : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x))
    {s : γ} {i : ι} (his : i ∈ G s) (hxi : x i ≠ 0) :
    u ⟨s, ⟨i, his⟩⟩ = ‖groupSlice G x s‖⁻¹ * x i := by
  have hgs : groupSlice G x s ≠ 0 := fun h0 ↦ hxi ((groupSlice_eq_zero_iff G x s).mp h0 i his)
  have hblk := ((mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw x u).mp hu).2 s hgs
  have hpt := congrArg (fun v : EuclideanSpace ℝ (G s) ↦ v ⟨i, his⟩) hblk
  simpa only [liftedBlock_apply, PiLp.smul_apply, smul_eq_mul, groupSlice_apply] using hpt

private lemma liftOp_adjoint_apply_eq_add_bias [Fintype ι] [DecidableEq ι] [Fintype γ]
    (G : γ → Finset ι) (w : γ → ℝ) (u : EuclideanSpace ℝ (LiftedIdx G))
    (t : γ) {i : ι} (hit : i ∈ G t) :
    (liftOp G w).adjoint u i = w t * u ⟨t, ⟨i, hit⟩⟩ + lassoOverlapBias G w u t i := by
  classical
  rw [liftOp_adjoint_apply, lassoOverlapBias_def, Finset.sum_filter]
  have hrow : ∑ k ∈ rowSupport G i, (if groupOf k ≠ t then w (groupOf k) * u k else 0) =
      ∑ s : γ, if h : i ∈ G s then (if s ≠ t then w s * u ⟨s, ⟨i, h⟩⟩ else 0) else 0 := by
    rw [rowSupport_def, Finset.sum_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases his : i ∈ G s
    · rw [dite_eq_left_of_eq_true (eq_true his), Finset.sum_eq_single ⟨i, his⟩]
      · simp
      · intro j _ hj
        have hne : j.1 ≠ i := fun hEq ↦ hj (Subtype.ext hEq)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ (⟨i, his⟩ : G s)) hm
    · rw [dite_eq_right_of_eq_false (eq_false his)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : j.1 ≠ i := fun hEq ↦ his (hEq ▸ j.2)
      simp [hne]
  rw [hrow, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t),
    dite_eq_left_of_eq_true (eq_true hit)]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ
    (fun s ↦ if h : i ∈ G s then (if s ≠ t then w s * u ⟨s, ⟨i, h⟩⟩ else 0) else 0)
    (Finset.mem_univ t)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, dite_eq_ite, ite_self, zero_add]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hst : s ≠ t := (Finset.mem_erase.mp hs).1
  simp [hst]

/-- Exact decomposition identity  (`main.tex:470-473`):
$\|\beta_{G_t}\|^2 = \sum_{i \in G_t, x_i \neq 0} (w_t u_{k_i} + T_1(i))^2 + T_2$. -/
theorem norm_sq_groupSlice_eq_lassoDiscarded [Fintype ι] [DecidableEq ι] [Fintype γ]
    (G : γ → Finset ι) (w : γ → ℝ) {u : EuclideanSpace ℝ (LiftedIdx G)}
    {beta : EuclideanSpace ℝ ι} (hbu : (liftOp G w).adjoint u = beta)
    (x : EuclideanSpace ℝ ι) (t : γ) :
    ‖groupSlice G beta t‖ ^ 2 =
      (∑ i ∈ G t with x i ≠ 0,
        ((if h : i ∈ G t then w t * u ⟨t, ⟨i, h⟩⟩ else 0) +
          lassoOverlapBias G w u t i) ^ 2) +
        lassoDiscardedTerm2 G x beta t := by
  classical
  rw [norm_sq_groupSlice, ← Finset.sum_filter_add_sum_filter_not (G t) (fun i ↦ x i ≠ 0)]
  simp only [not_ne_iff, ← lassoDiscardedTerm2_def]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hit : i ∈ G t := (Finset.mem_filter.mp hi).1
  rw [← hbu, liftOp_adjoint_apply_eq_add_bias G w u t hit, dite_eq_left_of_eq_true (eq_true hit)]

/-- Same-sign positivity of every lifted subgradient contribution at a nonzero coordinate:
$(L^\top u)_i = \big(\sum_{s : i \in G_s} w_s \|x_{G_s}\|^{-1}\big) x_i$. -/
theorem liftOp_adjoint_apply_of_mem_subdiff_coord_ne_zero [Fintype ι] [DecidableEq ι] [Fintype γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hw : ∀ s, 0 < w s) {x : EuclideanSpace ℝ ι}
    {u : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x))
    {i : ι} (hxi : x i ≠ 0) :
    (liftOp G w).adjoint u i =
      (∑ s : γ with i ∈ G s, w s * ‖groupSlice G x s‖⁻¹) * x i := by
  rw [liftOp_adjoint_apply, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases his : i ∈ G s
  · simp [his, liftedSubgrad_entry_of_coord_ne_zero hw hu his hxi, mul_assoc]
  · simp [his]

/-- General LASSO screening contrapositive for any `beta = L^\top u` with
$u \in \partial \|L x\|_{1,2}$: $x_{G_t} \neq 0 \implies w_t \le \|\beta_{G_t}\|$. -/
theorem norm_groupSlice_ge_of_mem_subdiff [Fintype ι] [DecidableEq ι] [Fintype γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hw : ∀ s, 0 < w s) {x beta : EuclideanSpace ℝ ι}
    {u : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x))
    (hbu : (liftOp G w).adjoint u = beta) {t : γ} (hxt : groupSlice G x t ≠ 0) :
    w t ≤ ‖groupSlice G beta t‖ := by
  classical
  have hsq : (w t) ^ 2 ≤ ‖groupSlice G beta t‖ ^ 2 := by
    have hcoeff : ∀ i ∈ G t, (w t * ‖groupSlice G x t‖⁻¹ * x i) ^ 2 ≤ (beta i) ^ 2 := by
      intro i hit
      by_cases hxi : x i = 0
      · simp [hxi, sq_nonneg]
      · rw [← hbu, liftOp_adjoint_apply_of_mem_subdiff_coord_ne_zero hw hu hxi]
        have hle : w t * ‖groupSlice G x t‖⁻¹ ≤
            ∑ s : γ with i ∈ G s, w s * ‖groupSlice G x s‖⁻¹ :=
          Finset.single_le_sum (fun s _ ↦ mul_nonneg (hw s).le (inv_nonneg.mpr (norm_nonneg _)))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hit⟩)
        have hnonneg : 0 ≤ w t * ‖groupSlice G x t‖⁻¹ :=
          mul_nonneg (hw t).le (inv_nonneg.mpr (norm_nonneg _))
        rw [mul_pow (w t * ‖groupSlice G x t‖⁻¹),
          mul_pow (∑ s : γ with i ∈ G s, w s * ‖groupSlice G x s‖⁻¹)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnonneg hle 2) (sq_nonneg _)
    have hsum : ∑ i ∈ G t, (w t * ‖groupSlice G x t‖⁻¹ * x i) ^ 2 ≤ ∑ i ∈ G t, (beta i) ^ 2 :=
      Finset.sum_le_sum hcoeff
    have hnorm : ‖groupSlice G x t‖ ≠ 0 := norm_ne_zero_iff.mpr hxt
    have hlhs : ∑ i ∈ G t, (w t * ‖groupSlice G x t‖⁻¹ * x i) ^ 2 = (w t) ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum, ← norm_sq_groupSlice]
      field_simp [hnorm]
    rwa [hlhs, ← norm_sq_groupSlice] at hsum
  nlinarith [hw t, norm_nonneg (groupSlice G beta t)]

/-- Contrapositive of  at an optimal solution of `groupLassoObj`:
$x_{G_t} \neq 0 \implies w_t \le \|\beta^\star_{G_t}\|$. -/
theorem norm_groupSlice_lassoCert_ge_of_ne_zero [Fintype ι] [Fintype γ] [Fintype κ]
    {G : γ → Finset ι} {w : γ → ℝ} (hw : ∀ s, 0 < w s)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam) {x : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (groupLassoObj G w A y lam) Set.univ x)
    {t : γ} (hxt : groupSlice G x t ≠ 0) :
    w t ≤ ‖groupSlice G (lassoCert A y lam x) t‖ := by
  classical
  obtain ⟨u, hu, hbu⟩ :=
    (isMinOn_groupLassoObj_iff_exists_lifted_subgrad G (fun s ↦ (hw s).le) A y hlam x).mp hmin
  exact norm_groupSlice_ge_of_mem_subdiff hw hu hbu hxt

/-- Proposition  (`main.tex:441-444`):
if $\|\beta^\star_{G_t}\| < w_t$ at a global minimizer $x^\star$ of `groupLassoObj`, then
$x^\star_{G_t} = 0$. -/
theorem lassoCert_screening [Fintype ι] [Fintype γ] [Fintype κ]
    {G : γ → Finset ι} {w : γ → ℝ} (hw : ∀ s, 0 < w s)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam) {x : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (groupLassoObj G w A y lam) Set.univ x)
    {t : γ} (hlt : ‖groupSlice G (lassoCert A y lam x) t‖ < w t) :
    groupSlice G x t = 0 := by
  by_contra hxt
  exact absurd (norm_groupSlice_lassoCert_ge_of_ne_zero hw A y hlam hmin hxt) (not_le.mpr hlt)

/-- Witness for Remark  (`main.tex:501-517`): in the overlapping case,
one can have $x^\star_{G_t} = 0$ and $w_t < \|\beta^\star_{G_t}\|$ at a global minimizer. -/
theorem lassoCert_conservative_witness :
    ∃ (G : Fin 3 → Finset (Fin 4)) (w : Fin 3 → ℝ) (y x : EuclideanSpace ℝ (Fin 4)),
      (∀ i, ∃ t, i ∈ G t) ∧ (∀ t, 0 < w t) ∧
      IsMinOn (groupLassoObj G w (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) y 1)
        Set.univ x ∧
      x ≠ 0 ∧ groupSlice G x 1 = 0 ∧
      w 1 < ‖groupSlice G (lassoCert (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) y 1 x)
        1‖ := by
  let G : Fin 3 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}]
  let w : Fin 3 → ℝ := fun _ ↦ 1
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 0, 1]
  let beta : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, 1, 1]
  let y : EuclideanSpace ℝ (Fin 4) := x + beta
  let u : EuclideanSpace ℝ (LiftedIdx G) := WithLp.toLp 2 fun k ↦
    if (k.1 = 0 ∧ k.2.1 = 1) ∨ (k.1 = 1 ∧ k.2.1 = 2) ∨ (k.1 = 2 ∧ k.2.1 = 3) then 1 else 0
  have hcov : ∀ i : Fin 4, ∃ t : Fin 3, i ∈ G t := by decide
  have hw : ∀ t : Fin 3, 0 < w t := fun _ ↦ zero_lt_one
  have hnorm_u : ∀ t : Fin 3, ‖liftedBlock G u t‖ ≤ 1 := by
    intro t
    have hsq : ‖liftedBlock G u t‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [liftedBlock_apply, Real.norm_eq_abs, sq_abs]
      fin_cases t
      · rw [Finset.sum_eq_single ⟨1, by decide⟩]
        · simp [u]
        · rintro ⟨j, hj⟩ _ hne
          have hj1 : j ≠ 1 := fun h ↦ hne (Subtype.ext h)
          simp [u, hj1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [Finset.sum_eq_single ⟨2, by decide⟩]
        · simp [u]
        · rintro ⟨j, hj⟩ _ hne
          have hj2 : j ≠ 2 := fun h ↦ hne (Subtype.ext h)
          simp [u, hj2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [Finset.sum_eq_single ⟨3, by decide⟩]
        · simp [u]
        · rintro ⟨j, hj⟩ _ hne
          have hj3 : j ≠ 3 := fun h ↦ hne (Subtype.ext h)
          simp [u, hj3]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    nlinarith [norm_nonneg (liftedBlock G u t)]
  have hx0 : groupSlice G x 0 = 0 := by
    rw [groupSlice_eq_zero_iff]; intro i hi; fin_cases i <;> simp [G, x] at hi ⊢
  have hx1 : groupSlice G x 1 = 0 := by
    rw [groupSlice_eq_zero_iff]; intro i hi; fin_cases i <;> simp [G, x] at hi ⊢
  have hx2norm : ‖groupSlice G x 2‖ = 1 := by
    have hsq : ‖groupSlice G x 2‖ ^ 2 = 1 := by rw [norm_sq_groupSlice]; simp [G, x]
    nlinarith [norm_nonneg (groupSlice G x 2)]
  have hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x) := by
    rw [mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw x u]
    refine ⟨hnorm_u, fun t ht ↦ ?_⟩
    fin_cases t
    · exact absurd hx0 ht
    · exact absurd hx1 ht
    · ext ⟨j, hj⟩
      have hj' : j = 2 ∨ j = 3 := by
        simpa [G] using hj
      rcases hj' with rfl | rfl <;>
        simp [u, x, hx2norm, liftedBlock_apply, groupSlice_apply]
  have hbu : (liftOp G w).adjoint u = beta := by
    ext i
    rw [liftOp_adjoint_apply]
    fin_cases i <;> simp [u, w, beta, G, Fin.sum_univ_three]
  have hcert : lassoCert (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) y 1 x = beta := by
    ext i
    simp [lassoCert_def, ContinuousLinearMap.adjoint_id, y]
  have hmin : IsMinOn
      (groupLassoObj G w (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) y 1)
      Set.univ x := by
    rw [isMinOn_groupLassoObj_iff_exists_lifted_subgrad G (fun s ↦ (hw s).le) _ y zero_lt_one x]
    exact ⟨u, hu, hbu.trans hcert.symm⟩
  have hne : x ≠ 0 := by
    intro h
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) h
    simp [x] at h3
  have hgt : w 1 < ‖groupSlice G
      (lassoCert (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) y 1 x) 1‖ := by
    rw [hcert]
    have hsq : 1 < ‖groupSlice G beta 1‖ ^ 2 := by
      rw [norm_sq_groupSlice]
      norm_num [beta, G]
    have h1 : w 1 = 1 := rfl
    nlinarith [norm_nonneg (groupSlice G beta 1)]
  exact ⟨G, w, y, x, hcov, hw, hmin, hne, hx1, hgt⟩

/-- Nonoverlapping case of  (`main.tex:428`): when the groups are
pairwise disjoint and weights are positive, any active group $x_{G_t} \neq 0$ at a global minimizer
satisfies $\|\beta^\star_{G_t}\| = w_t$. -/
theorem norm_groupSlice_lassoCert_eq_of_pairwiseDisjoint [Fintype ι] [Fintype γ]
    [Fintype κ] {G : γ → Finset ι} (hdisj : Pairwise fun s t ↦ Disjoint (G s) (G t))
    {w : γ → ℝ} (hw : ∀ s, 0 < w s)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam) {x : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (groupLassoObj G w A y lam) Set.univ x)
    {t : γ} (hxt : groupSlice G x t ≠ 0) :
    ‖groupSlice G (lassoCert A y lam x) t‖ = w t := by
  classical
  obtain ⟨u, hu, hbu⟩ :=
    (isMinOn_groupLassoObj_iff_exists_lifted_subgrad G (fun s ↦ (hw s).le) A y hlam x).mp hmin
  have huniq : ∀ {s₁ s₂ : γ} {i : ι}, i ∈ G s₁ → i ∈ G s₂ → s₁ = s₂ := by
    intro s₁ s₂ i h1 h2
    by_contra hne
    exact (Finset.disjoint_left.mp (hdisj hne) h1) h2
  have hblk := ((mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw x u).mp hu).2 t hxt
  have hslice : groupSlice G (lassoCert A y lam x) t = w t • liftedBlock G u t := by
    ext ⟨i, hi⟩
    rw [groupSlice_apply, ← hbu, liftOp_adjoint_apply, Finset.sum_eq_single t]
    · rw [dite_eq_left_of_eq_true (eq_true hi), PiLp.smul_apply, smul_eq_mul, liftedBlock_apply]
    · intro s _ hst
      by_cases his : i ∈ G s
      · exact absurd (huniq his hi) hst
      · simp [his]
    · intro hm; exact absurd (Finset.mem_univ t) hm
  have hu_norm : ‖liftedBlock G u t‖ = 1 := by
    rw [hblk, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxt)]
  rw [hslice, norm_smul, Real.norm_of_nonneg (hw t).le, hu_norm, mul_one]

/-- Nonoverlapping nondegeneracy equivalence (, `main.tex:503-512`):
for pairwise-disjoint groups with positive weights, if $\beta^\star$ is nondegenerate on inactive
groups ($\|\beta^\star_{G_s}\| < w_s$ whenever $x^\star_{G_s} = 0$), then both directions of the
screening and norm-saturation characterizations hold. -/
theorem lassoCert_nondegenerate_iff_of_pairwiseDisjoint [Fintype ι] [Fintype γ]
    [Fintype κ] {G : γ → Finset ι} (hdisj : Pairwise fun s t ↦ Disjoint (G s) (G t))
    {w : γ → ℝ} (hw : ∀ s, 0 < w s)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam) {x : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (groupLassoObj G w A y lam) Set.univ x)
    (hnd : ∀ s : γ, groupSlice G x s = 0 → ‖groupSlice G (lassoCert A y lam x) s‖ < w s)
    (t : γ) :
    (‖groupSlice G (lassoCert A y lam x) t‖ < w t ↔ groupSlice G x t = 0) ∧
      (groupSlice G x t ≠ 0 ↔ ‖groupSlice G (lassoCert A y lam x) t‖ = w t) := by
  refine ⟨⟨lassoCert_screening hw A y hlam hmin, hnd t⟩,
    ⟨norm_groupSlice_lassoCert_eq_of_pairwiseDisjoint hdisj hw A y hlam hmin, fun heq h0 ↦ ?_⟩⟩
  have hlt := hnd t h0
  linarith

end LassoCertificate

section OgnCertificate

variable {ι γ κ : Type*}

/-- Lifted pre-certificate screening (, `main.tex:534-542`):
for any $u \in \partial \|L x\|_{1,2}$, $\|u_{J_t}\| < 1 \implies x_{G_t} = 0$. -/
theorem liftedSubgrad_screening [Fintype ι] [DecidableEq ι] [Fintype γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hw : ∀ s, 0 < w s) {x : EuclideanSpace ℝ ι}
    {u : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x))
    {t : γ} (hlt : ‖liftedBlock G u t‖ < 1) :
    groupSlice G x t = 0 := by
  by_contra hxt
  have hblk := ((mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw x u).mp hu).2 t hxt
  have hnorm : ‖liftedBlock G u t‖ = 1 := by
    rw [hblk, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxt)]
  linarith

/-- Complementary half of :
for $u \in \partial \|L x\|_{1,2}$, $x_{G_t} \neq 0 \implies \|u_{J_t}\| = 1$. -/
theorem norm_liftedBlock_eq_one_of_mem_subdiff [Fintype ι] [DecidableEq ι] [Fintype γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hw : ∀ s, 0 < w s) {x : EuclideanSpace ℝ ι}
    {u : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x))
    {t : γ} (hxt : groupSlice G x t ≠ 0) :
    ‖liftedBlock G u t‖ = 1 := by
  have hblk := ((mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw x u).mp hu).2 t hxt
  rw [hblk, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxt)]

/-- Coordinate formula for `uHatMin G w I beta` on inactive groups $t \notin I$. -/
theorem uHatMin_apply_of_notMem [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (hw : ∀ t : γ, w t ≠ 0) {I : Finset γ} (beta : EuclideanSpace ℝ ι)
    {t : γ} (ht : t ∉ I) {i : ι} (hi : i ∈ G t) :
    uHatMin G w I beta ⟨t, ⟨i, hi⟩⟩ = w t * (beta i / effGramDiag G w I i) := by
  classical
  rw [uHatMin_def, effLiftOp_apply, groupOf_mk, coordOf_mk]
  simp only [ht, false_and, ↓reduceIte]
  congr 1
  change (Matrix.toLpLin 2 2 ((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ beta) i = _
  rw [Matrix.toLpLin_apply, PiLp.toLp_apply]
  exact effLiftMatrix_gram_inv_apply hcov hw I beta.ofLp i

/-- Right-inverse identity $L^\top \widehat{u}_{\min} = \beta$ (`main.tex:386-389`). -/
theorem liftOp_adjoint_uHatMin_eq [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (hw : ∀ t : γ, w t ≠ 0) (I : Finset γ) (beta : EuclideanSpace ℝ ι) :
    (liftOp G w).adjoint (uHatMin G w I beta) = beta := by
  classical
  let v : EuclideanSpace ℝ ι :=
    Matrix.toEuclideanLin ((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ beta
  have hu : uHatMin G w I beta = effLiftOp G w I v := by rw [uHatMin_def]
  rw [hu]
  ext i
  have hcomp := congrArg (fun f : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι ↦ f v i)
    (liftOp_adjoint_comp_effLiftOp G w I)
  simp only [ContinuousLinearMap.comp_apply] at hcomp
  rw [hcomp, effLiftOp_adjoint_effLiftOp_apply]
  have hv : v i = beta i / effGramDiag G w I i := by
    change (Matrix.toLpLin 2 2 ((effLiftMatrix G w I)ᵀ * effLiftMatrix G w I)⁻¹ beta) i = _
    rw [Matrix.toLpLin_apply, PiLp.toLp_apply]
    exact effLiftMatrix_gram_inv_apply hcov hw I beta.ofLp i
  rw [hv, mul_div_cancel₀ _ (effGramDiag_pos hcov hw I i).ne']

/-- Proposition  part 1 (Appendix B, `main.tex:550-554`,
`1766-1806`): $L^\top u^\dagger = \beta$ whenever $\beta = L^\top u$ for some
$u \in \partial \|L x\|_{1,2}$. -/
theorem ognCert_adjoint_eq [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (hw : ∀ t : γ, 0 < w t) {x beta : EuclideanSpace ℝ ι}
    (hu : ∃ u : EuclideanSpace ℝ (LiftedIdx G),
      u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x) ∧
      (liftOp G w).adjoint u = beta) :
    (liftOp G w).adjoint (ognCert G w x beta) = beta := by
  classical
  obtain ⟨u, hu_sub, hbu⟩ := hu
  let I := activeGroups G x
  ext i
  by_cases hi : i ∈ extCoordSupp G I
  · have heq : ((liftOp G w).adjoint (ognCert G w x beta)) i = ((liftOp G w).adjoint u) i := by
      simp only [liftOp_adjoint_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hit : i ∈ G t
      · rw [dite_eq_left_of_eq_true (eq_true hit), dite_eq_left_of_eq_true (eq_true hit)]
        have htI : t ∈ I := (mem_extCoordSupp_iff.mp hi) t hit
        rw [ognCert_apply, groupOf_mk, coordOf_mk]
        simp only [show t ∈ activeGroups G x from htI, ↓reduceIte]
        have hxt : groupSlice G x t ≠ 0 := mem_activeGroups_iff.mp htI
        have hblk := ((mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw x u).mp hu_sub).2
          t hxt
        have hpt := congrArg (fun v : EuclideanSpace ℝ (G t) ↦ v ⟨i, hit⟩) hblk
        simp only [liftedBlock_apply, PiLp.smul_apply, smul_eq_mul, groupSlice_apply] at hpt
        rw [hpt, div_eq_inv_mul]
      · simp [hit]
    rw [heq, hbu]
  · have hmin : ((liftOp G w).adjoint (ognCert G w x beta)) i =
        ((liftOp G w).adjoint (uHatMin G w I beta)) i := by
      simp only [liftOp_adjoint_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hit : i ∈ G t
      · rw [dite_eq_left_of_eq_true (eq_true hit), dite_eq_left_of_eq_true (eq_true hit)]
        by_cases htI : t ∈ I
        · rw [ognCert_apply, groupOf_mk, coordOf_mk]
          simp only [show t ∈ activeGroups G x from htI, ↓reduceIte]
          rw [mem_extCoordSupp_iff] at hi; push Not at hi
          obtain ⟨s, his, hsI⟩ := hi
          have hxs : groupSlice G x s = 0 := by
            by_contra hnz; exact hsI (mem_activeGroups_iff.mpr hnz)
          have hxi : x i = 0 := (groupSlice_eq_zero_iff G x s).mp hxs i his
          rw [hxi, zero_div, mul_zero]
          symm
          rw [uHatMin_def, effLiftOp_apply, groupOf_mk, coordOf_mk]
          have hnot : i ∉ extCoordSupp G I := fun hm ↦
            hsI ((mem_extCoordSupp_iff.mp hm) s his)
          simp only [htI, hnot, not_false_eq_true, and_true, ↓reduceIte, mul_zero]
        · rw [ognCert_apply, groupOf_mk]
          simp only [show t ∉ activeGroups G x from htI, ↓reduceIte]
          rfl
      · simp [hit]
    rw [hmin, liftOp_adjoint_uHatMin_eq hcov (fun s ↦ (hw s).ne') I beta]

/-- Proposition  part 1 at a minimizer of `groupLassoObj`. -/
theorem ognCert_adjoint_eq_lassoCert [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Fintype κ]
    {G : γ → Finset ι} {w : γ → ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (hw : ∀ t : γ, 0 < w t) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) {lam : ℝ} (hlam : 0 < lam) {x : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (groupLassoObj G w A y lam) Set.univ x) :
    (liftOp G w).adjoint (ognCert G w x (lassoCert A y lam x)) = lassoCert A y lam x := by
  exact ognCert_adjoint_eq hcov hw
    ((isMinOn_groupLassoObj_iff_exists_lifted_subgrad G (fun s ↦ (hw s).le) A y hlam x).mp hmin)

/-- Proposition  part 2 (`main.tex:553`, `1809`):
$\|u^\dagger_{J_t}\| < 1 \implies x^\star_{G_t} = 0$. -/
theorem ognCert_screening [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {G : γ → Finset ι} {w : γ → ℝ} {x beta : EuclideanSpace ℝ ι}
    {t : γ} (hlt : ‖liftedBlock G (ognCert G w x beta) t‖ < 1) :
    groupSlice G x t = 0 := by
  by_contra hxt
  have ht : t ∈ activeGroups G x := mem_activeGroups_iff.mpr hxt
  rw [liftedBlock_ognCert_of_mem G w ht, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxt)] at hlt
  linarith

/-- Inactive-group bound in  (`main.tex:1815-1848`):
for $t \notin \mathcal{I}_x$ and any $\beta$,
$\|u^\dagger_{J_t}\| \le \|\beta_{G_t}\| / w_t$. -/
theorem norm_liftedBlock_ognCert_le_of_notMem [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (hw : ∀ s : γ, 0 < w s) {x beta : EuclideanSpace ℝ ι}
    {t : γ} (ht : t ∉ activeGroups G x) :
    ‖liftedBlock G (ognCert G w x beta) t‖ ≤ ‖groupSlice G beta t‖ / w t := by
  classical
  have hsq : ‖liftedBlock G (ognCert G w x beta) t‖ ^ 2 ≤ (‖groupSlice G beta t‖ / w t) ^ 2 := by
    rw [liftedBlock_ognCert_of_notMem G w ht, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, liftedBlock_apply]
    have hterm : ∀ i : G t,
        (uHatMin G w (activeGroups G x) beta ⟨t, i⟩) ^ 2 ≤ (beta i.1 / w t) ^ 2 := by
      intro ⟨i, hi⟩
      rw [uHatMin_apply_of_notMem hcov (fun s ↦ (hw s).ne') beta ht hi]
      have hi_not : i ∉ extCoordSupp G (activeGroups G x) :=
        fun hm ↦ ht ((mem_extCoordSupp_iff.mp hm) t hi)
      have hdiag_ge : (w t) ^ 2 ≤ effGramDiag G w (activeGroups G x) i := by
        rw [effGramDiag_def]
        simp only [hi_not, ↓reduceIte]
        exact Finset.single_le_sum (fun s _ ↦ sq_nonneg (w s))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht, hi⟩)
      have hwt2 : 0 < (w t) ^ 2 := sq_pos_of_pos (hw t)
      have hratio : (w t / effGramDiag G w (activeGroups G x) i) ^ 2 ≤ (1 / w t) ^ 2 := by
        have hpos_d : 0 < effGramDiag G w (activeGroups G x) i := lt_of_lt_of_le hwt2 hdiag_ge
        have h1 : w t / effGramDiag G w (activeGroups G x) i ≤ 1 / w t := by
          rw [div_le_div_iff₀ hpos_d (hw t)]
          linarith
        exact pow_le_pow_left₀ (div_nonneg (hw t).le hpos_d.le) h1 2
      calc (w t * (beta i / effGramDiag G w (activeGroups G x) i)) ^ 2
          = (w t / effGramDiag G w (activeGroups G x) i) ^ 2 * (beta i) ^ 2 := by ring
        _ ≤ (1 / w t) ^ 2 * (beta i) ^ 2 := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
        _ = (beta i / w t) ^ 2 := by ring
    calc ∑ i : G t, (uHatMin G w (activeGroups G x) beta ⟨t, i⟩) ^ 2
        ≤ ∑ i : G t, (beta i.1 / w t) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i ∈ G t, (beta i) ^ 2) / (w t) ^ 2 := by
          simp_rw [div_pow, ← Finset.sum_div, Finset.sum_coe_sort (G t) fun i ↦ (beta i) ^ 2]
      _ = (‖groupSlice G beta t‖ / w t) ^ 2 := by rw [← norm_sq_groupSlice, div_pow]
  have hwt : 0 ≤ ‖groupSlice G beta t‖ / w t := div_nonneg (norm_nonneg _) (hw t).le
  nlinarith [norm_nonneg (liftedBlock G (ognCert G w x beta) t), hwt]

/-- Proposition  (`main.tex:560-563`):
for all $t \in \gamma$, $\|u^\dagger_{J_t}\| \le \|\beta_{G_t}\| / w_t$. -/
theorem norm_liftedBlock_ognCert_le [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (hw : ∀ s : γ, 0 < w s) {x beta : EuclideanSpace ℝ ι}
    (hu : ∃ u : EuclideanSpace ℝ (LiftedIdx G),
      u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x) ∧
      (liftOp G w).adjoint u = beta)
    (t : γ) :
    ‖liftedBlock G (ognCert G w x beta) t‖ ≤ ‖groupSlice G beta t‖ / w t := by
  classical
  by_cases ht : t ∈ activeGroups G x
  · have hxt : groupSlice G x t ≠ 0 := mem_activeGroups_iff.mp ht
    rw [liftedBlock_ognCert_of_mem G w ht, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxt)]
    obtain ⟨u, hu_sub, hbu⟩ := hu
    exact (one_le_div (hw t)).mpr (norm_groupSlice_ge_of_mem_subdiff hw hu_sub hbu hxt)
  · exact norm_liftedBlock_ognCert_le_of_notMem hcov hw ht

/-- Proposition  specialized to `lassoCert A y lam x` at a minimizer. -/
theorem norm_liftedBlock_ognCert_lassoCert_le [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ] [Fintype κ]
    {G : γ → Finset ι} {w : γ → ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t)
    (hw : ∀ s : γ, 0 < w s) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ κ) {lam : ℝ} (hlam : 0 < lam) {x : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (groupLassoObj G w A y lam) Set.univ x) (t : γ) :
    ‖liftedBlock G (ognCert G w x (lassoCert A y lam x)) t‖ ≤
      ‖groupSlice G (lassoCert A y lam x) t‖ / w t :=
  norm_liftedBlock_ognCert_le hcov hw
    ((isMinOn_groupLassoObj_iff_exists_lifted_subgrad G (fun s ↦ (hw s).le) A y hlam x).mp hmin) t

/-- Nonoverlapping-groups remark (`main.tex:414-416`): when the groups are pairwise disjoint, the
OGN certificate agrees with $w_t^{-1} \beta_{G_t}$ on every block $t$, so equality holds in
. -/
theorem liftedBlock_ognCert_eq_of_pairwiseDisjoint [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ]
    {G : γ → Finset ι} (hdisj : Pairwise fun s t ↦ Disjoint (G s) (G t))
    {w : γ → ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ s : γ, 0 < w s)
    {x beta : EuclideanSpace ℝ ι}
    (hu : ∃ u : EuclideanSpace ℝ (LiftedIdx G),
      u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x) ∧
      (liftOp G w).adjoint u = beta)
    (t : γ) :
    liftedBlock G (ognCert G w x beta) t = (w t)⁻¹ • groupSlice G beta t := by
  classical
  have huniq : ∀ {s₁ s₂ : γ} {i : ι}, i ∈ G s₁ → i ∈ G s₂ → s₁ = s₂ := by
    intro s₁ s₂ i h1 h2
    by_contra hne
    exact (Finset.disjoint_left.mp (hdisj hne) h1) h2
  ext ⟨i, hi⟩
  simp only [PiLp.smul_apply, smul_eq_mul, groupSlice_apply]
  by_cases ht : t ∈ activeGroups G x
  · obtain ⟨u, hu_sub, hbu⟩ := hu
    have hxt : groupSlice G x t ≠ 0 := mem_activeGroups_iff.mp ht
    have hblk := ((mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw x u).mp hu_sub).2 t hxt
    have hu_pt := congrArg (fun v : EuclideanSpace ℝ (G t) ↦ v ⟨i, hi⟩) hblk
    have hbeta_i : beta i = w t * u ⟨t, ⟨i, hi⟩⟩ := by
      rw [← hbu, liftOp_adjoint_apply, Finset.sum_eq_single t]
      · rw [dite_eq_left_of_eq_true (eq_true hi)]
      · intro s _ hst
        by_cases his : i ∈ G s
        · exact absurd (huniq his hi) hst
        · simp [his]
      · intro hm; exact absurd (Finset.mem_univ t) hm
    rw [liftedBlock_ognCert_of_mem G w ht]
    simp only [PiLp.smul_apply, smul_eq_mul, groupSlice_apply]
    simp only [liftedBlock_apply, PiLp.smul_apply, smul_eq_mul, groupSlice_apply] at hu_pt
    rw [hbeta_i, ← hu_pt, inv_mul_cancel_left₀ (hw t).ne']
  · have hdiag : effGramDiag G w (activeGroups G x) i = (w t) ^ 2 := by
      have hi_not : i ∉ extCoordSupp G (activeGroups G x) :=
        fun hm ↦ ht ((mem_extCoordSupp_iff.mp hm) t hi)
      rw [effGramDiag_def]
      simp only [hi_not, ↓reduceIte]
      rw [Finset.sum_eq_single t]
      · intro s hs hst
        have his : i ∈ G s := (Finset.mem_filter.mp hs).2.2
        exact absurd (huniq his hi) hst
      · intro hm
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht, hi⟩) hm
    rw [liftedBlock_ognCert_of_notMem G w ht, liftedBlock_apply,
      uHatMin_apply_of_notMem hcov (fun s ↦ (hw s).ne') beta ht hi, hdiag]
    field_simp [(hw t).ne']

/-- In the pairwise-disjoint case, equality holds in  for every $t$. -/
theorem norm_liftedBlock_ognCert_eq_of_pairwiseDisjoint [Fintype ι] [DecidableEq ι] [Fintype γ]
    [DecidableEq γ]
    {G : γ → Finset ι} (hdisj : Pairwise fun s t ↦ Disjoint (G s) (G t))
    {w : γ → ℝ} (hcov : ∀ i : ι, ∃ t : γ, i ∈ G t) (hw : ∀ s : γ, 0 < w s)
    {x beta : EuclideanSpace ℝ ι}
    (hu : ∃ u : EuclideanSpace ℝ (LiftedIdx G),
      u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
        (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x) ∧
      (liftOp G w).adjoint u = beta)
    (t : γ) :
    ‖liftedBlock G (ognCert G w x beta) t‖ = ‖groupSlice G beta t‖ / w t := by
  rw [liftedBlock_ognCert_eq_of_pairwiseDisjoint hdisj hcov hw hu t, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (hw t).le), inv_mul_eq_div]

end OgnCertificate

section ExampleInequality

/-- Overlapping 3-group covering `{{0,1,2}, {1,2,3}, {2,3,4}}` on `Fin 5` from
 (`main.tex:592-616`). -/
def exIneqGroups : Fin 3 → Finset (Fin 5) :=
  ![{0, 1, 2}, {1, 2, 3}, {2, 3, 4}]

theorem exIneqGroups_covers (i : Fin 5) : ∃ t : Fin 3, i ∈ exIneqGroups t := by
  fin_cases i <;> [exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩;
    exact ⟨1, by decide⟩; exact ⟨2, by decide⟩]

/-- Effective Gram diagonal values on `G₁ = {1, 2, 3}` when only group `0` is active. -/
theorem exIneq_effGramDiag (w : Fin 3 → ℝ) :
    effGramDiag exIneqGroups w {0} 1 = (w 1) ^ 2 ∧
    effGramDiag exIneqGroups w {0} 2 = (w 1) ^ 2 + (w 2) ^ 2 ∧
    effGramDiag exIneqGroups w {0} 3 = (w 1) ^ 2 + (w 2) ^ 2 := by
  have h1 : (1 : Fin 5) ∉ extCoordSupp exIneqGroups {0} := by
    rw [mem_extCoordSupp_iff]; push Not; exact ⟨1, by decide, by decide⟩
  have h2 : (2 : Fin 5) ∉ extCoordSupp exIneqGroups {0} := by
    rw [mem_extCoordSupp_iff]; push Not; exact ⟨1, by decide, by decide⟩
  have h3 : (3 : Fin 5) ∉ extCoordSupp exIneqGroups {0} := by
    rw [mem_extCoordSupp_iff]; push Not; exact ⟨1, by decide, by decide⟩
  simp only [effGramDiag_def, h1, h2, h3, ↓reduceIte, Finset.sum_filter,
    Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩ <;> simp [exIneqGroups]

/-- Exact formula for $u^\dagger_{J_1}$ (`J_2` in 1-indexed paper notation) in
 (`main.tex:603-608`). -/
theorem exIneq_liftedBlock_ognCert_one {w : Fin 3 → ℝ} (hw : ∀ t, 0 < w t)
    {x beta : EuclideanSpace ℝ (Fin 5)} (hx : activeGroups exIneqGroups x = {0}) :
    liftedBlock exIneqGroups (ognCert exIneqGroups w x beta) 1 =
      WithLp.toLp 2 fun i : exIneqGroups 1 ↦
        if i.1 = 1 then (1 / w 1) * beta 1
        else (w 1 / ((w 1) ^ 2 + (w 2) ^ 2)) * beta i.1 := by
  have ht : (1 : Fin 3) ∉ activeGroups exIneqGroups x := by rw [hx]; decide
  rw [liftedBlock_ognCert_of_notMem exIneqGroups w ht]
  obtain ⟨hd1, hd2, hd3⟩ := exIneq_effGramDiag w
  ext ⟨i, hi⟩
  rw [liftedBlock_apply,
    uHatMin_apply_of_notMem exIneqGroups_covers (fun s ↦ (hw s).ne') beta ht hi, hx,
    PiLp.toLp_apply]
  have hmem : i = 1 ∨ i = 2 ∨ i = 3 := by simpa [exIneqGroups] using hi
  rcases hmem with rfl | rfl | rfl
  · rw [hd1]; simp; field_simp [(hw 1).ne']
  · rw [hd2]; simp [Fin.ext_iff]; ring
  · rw [hd3]; simp [Fin.ext_iff]; ring

/-- Exact formula for $w_1^{-1} \beta_{G_1}$ in . -/
theorem exIneq_inv_weight_smul_groupSlice_one (w : Fin 3 → ℝ) (beta : EuclideanSpace ℝ (Fin 5)) :
    (w 1)⁻¹ • groupSlice exIneqGroups beta 1 =
      WithLp.toLp 2 fun i : exIneqGroups 1 ↦ (1 / w 1) * beta i.1 := by
  ext ⟨i, hi⟩; simp [one_div]

/-- Strict inequality $\|u^\dagger_{J_1}\| < \|\beta_{G_1}\| / w_1$ in
 (`main.tex:614-615`) when $w_1 = w_2 > 0$ and
$(\beta_2, \beta_3) \neq (0, 0)$. -/
theorem exIneq_strict_inequality {w : Fin 3 → ℝ} (hw : ∀ t, 0 < w t) (hweq : w 1 = w 2)
    {x beta : EuclideanSpace ℝ (Fin 5)} (hx : activeGroups exIneqGroups x = {0})
    (hb : beta 2 ≠ 0 ∨ beta 3 ≠ 0) :
    ‖liftedBlock exIneqGroups (ognCert exIneqGroups w x beta) 1‖ <
      ‖groupSlice exIneqGroups beta 1‖ / w 1 := by
  have hu := exIneq_liftedBlock_ognCert_one hw (beta := beta) hx
  have h1 : (1 : Fin 5) ∈ exIneqGroups 1 := by decide
  have h2 : (2 : Fin 5) ∈ exIneqGroups 1 := by decide
  have h3 : (3 : Fin 5) ∈ exIneqGroups 1 := by decide
  have hsum_u : ‖liftedBlock exIneqGroups (ognCert exIneqGroups w x beta) 1‖ ^ 2 =
      (beta 1 / w 1) ^ 2 + (1 / 4) * ((beta 2 / w 1) ^ 2 + (beta 3 / w 1) ^ 2) := by
    rw [hu, EuclideanSpace.norm_sq_eq]
    have hsplit : ∑ i : exIneqGroups 1,
        ‖(if i.1 = 1 then (1 / w 1) * beta 1
          else (w 1 / ((w 1) ^ 2 + (w 2) ^ 2)) * beta i.1)‖ ^ 2 =
        ((1 / w 1) * beta 1) ^ 2 +
          ((w 1 / ((w 1) ^ 2 + (w 2) ^ 2)) * beta 2) ^ 2 +
          ((w 1 / ((w 1) ^ 2 + (w 2) ^ 2)) * beta 3) ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs]
      have hset : (Finset.univ : Finset (exIneqGroups 1)) =
          {⟨1, h1⟩, ⟨2, h2⟩, ⟨3, h3⟩} := by decide +revert
      rw [hset, Finset.sum_insert (by decide +revert), Finset.sum_insert (by decide +revert),
        Finset.sum_singleton]
      simp [add_assoc]
    rw [hsplit, ← hweq]
    have hw1 : w 1 ≠ 0 := (hw 1).ne'
    field_simp [hw1]
    ring
  have hsum_b : (‖groupSlice exIneqGroups beta 1‖ / w 1) ^ 2 =
      (beta 1 / w 1) ^ 2 + ((beta 2 / w 1) ^ 2 + (beta 3 / w 1) ^ 2) := by
    rw [div_pow, norm_sq_groupSlice]
    have hG1 : exIneqGroups 1 = {1, 2, 3} := by decide
    rw [hG1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ring
  have hpos : 0 < (beta 2 / w 1) ^ 2 + (beta 3 / w 1) ^ 2 := by
    rcases hb with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (div_ne_zero h (hw 1).ne'))
        (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (div_ne_zero h (hw 1).ne'))
  have hsq_lt : ‖liftedBlock exIneqGroups (ognCert exIneqGroups w x beta) 1‖ ^ 2 <
      (‖groupSlice exIneqGroups beta 1‖ / w 1) ^ 2 := by
    rw [hsum_u, hsum_b]; linarith
  have hnonneg : 0 ≤ ‖groupSlice exIneqGroups beta 1‖ / w 1 :=
    div_nonneg (norm_nonneg _) (hw 1).le
  nlinarith [norm_nonneg (liftedBlock exIneqGroups (ognCert exIneqGroups w x beta) 1), hnonneg]

/-- Discrepancy witness for `main.tex:596-601`: the display writes $\beta^\star_{G_2}$
instead of $\frac{1}{w_2}\beta^\star_{G_2}$ on the left-hand side, which fails at a genuine
global minimizer of `groupLassoObj` with `activeGroups = {0}` whenever $w_2 \neq 1$. -/
theorem exIneq_typo_counterexample :
    ∃ (w : Fin 3 → ℝ) (A : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5))
      (y xStar : EuclideanSpace ℝ (Fin 5)) (lam : ℝ),
      (∀ t, 0 < w t) ∧ 0 < lam ∧
      IsMinOn (groupLassoObj exIneqGroups w A y lam) Set.univ xStar ∧
      activeGroups exIneqGroups xStar = {0} ∧
      lassoCert A y lam xStar 2 ≠ 0 ∧
      groupSlice exIneqGroups (lassoCert A y lam xStar) 1 ≠
        WithLp.toLp 2
          (fun i : exIneqGroups 1 ↦ (1 / w 1) * lassoCert A y lam xStar i.1) := by
  let w : Fin 3 → ℝ := fun _ ↦ 2
  let A : EuclideanSpace ℝ (Fin 5) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 5))
  let xStar : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 0, 0, 0, 0]
  let beta : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![2, 1, 1, 0, 0]
  let y : EuclideanSpace ℝ (Fin 5) := xStar + beta
  let u : EuclideanSpace ℝ (LiftedIdx exIneqGroups) := WithLp.toLp 2 fun k ↦
    if k.1 = 0 ∧ k.2.1 = 0 then 1
    else if k.1 = 1 ∧ (k.2.1 = 1 ∨ k.2.1 = 2) then 1 / 2
    else 0
  have hw : ∀ t : Fin 3, 0 < w t := fun _ ↦ zero_lt_two
  have hx0_norm : ‖groupSlice exIneqGroups xStar 0‖ = 1 := by
    have hsq : ‖groupSlice exIneqGroups xStar 0‖ ^ 2 = 1 := by
      rw [norm_sq_groupSlice]
      have hG0 : exIneqGroups 0 = {0, 1, 2} := by decide
      rw [hG0, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [xStar]
    nlinarith [norm_nonneg (groupSlice exIneqGroups xStar 0)]
  have hx1 : groupSlice exIneqGroups xStar 1 = 0 := by
    rw [groupSlice_eq_zero_iff]; intro i hi; fin_cases i <;> simp [exIneqGroups, xStar] at hi ⊢
  have hx2 : groupSlice exIneqGroups xStar 2 = 0 := by
    rw [groupSlice_eq_zero_iff]; intro i hi; fin_cases i <;> simp [exIneqGroups, xStar] at hi ⊢
  have hact : activeGroups exIneqGroups xStar = {0} := by
    ext t; rw [mem_activeGroups_iff, Finset.mem_singleton]
    fin_cases t
    · refine ⟨fun _ ↦ rfl, fun _ h0 ↦ ?_⟩
      dsimp at h0; rw [h0, norm_zero] at hx0_norm; norm_num at hx0_norm
    · exact ⟨fun h ↦ absurd hx1 h, fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun h ↦ absurd hx2 h, fun h ↦ absurd h (by decide)⟩
  have hnorm_u : ∀ t : Fin 3, ‖liftedBlock exIneqGroups u t‖ ≤ 1 := by
    intro t
    have hsq : ‖liftedBlock exIneqGroups u t‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [liftedBlock_apply, Real.norm_eq_abs, sq_abs]
      fin_cases t
      · have h0 : (0 : Fin 5) ∈ exIneqGroups 0 := by decide
        rw [Finset.sum_eq_single ⟨0, h0⟩]
        · simp [u]
        · rintro ⟨j, hj⟩ _ hne
          have hj0 : j ≠ 0 := fun h ↦ hne (Subtype.ext h)
          simp [u, hj0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have h1 : (1 : Fin 5) ∈ exIneqGroups 1 := by decide
        have h2 : (2 : Fin 5) ∈ exIneqGroups 1 := by decide
        have h3 : (3 : Fin 5) ∈ exIneqGroups 1 := by decide
        have huniv : (Finset.univ : Finset (exIneqGroups 1)) =
            {⟨1, h1⟩, ⟨2, h2⟩, ⟨3, h3⟩} := by decide +revert
        rw [huniv, Finset.sum_insert (by decide +revert), Finset.sum_insert (by decide +revert),
          Finset.sum_singleton]
        simp [u]; norm_num
      · simp [u]
    nlinarith [norm_nonneg (liftedBlock exIneqGroups u t)]
  have hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx exIneqGroups)))
      (fun z ↦ (liftedGroupL12Norm exIneqGroups z : EReal)) (liftOp exIneqGroups w xStar) := by
    rw [mem_subdifferential_liftedGroupL12Norm_liftOp_iff exIneqGroups hw xStar u]
    refine ⟨hnorm_u, fun t ht ↦ ?_⟩
    fin_cases t
    · ext ⟨j, hj⟩
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by simpa [exIneqGroups] using hj
      rcases hj' with rfl | rfl | rfl <;>
        simp [u, xStar, hx0_norm, liftedBlock_apply, groupSlice_apply]
    · exact absurd hx1 ht
    · exact absurd hx2 ht
  have hbu : (liftOp exIneqGroups w).adjoint u = beta := by
    ext i
    rw [liftOp_adjoint_apply]
    fin_cases i <;> simp [u, w, beta, exIneqGroups, Fin.sum_univ_three]
  have hcert : lassoCert A y 1 xStar = beta := by
    ext i; simp [lassoCert_def, A, ContinuousLinearMap.adjoint_id, y]
  have hmin : IsMinOn (groupLassoObj exIneqGroups w A y 1) Set.univ xStar := by
    rw [isMinOn_groupLassoObj_iff_exists_lifted_subgrad exIneqGroups (fun s ↦ (hw s).le) A y
      zero_lt_one xStar]
    exact ⟨u, hu, hbu.trans hcert.symm⟩
  refine ⟨w, A, y, xStar, 1, hw, zero_lt_one, hmin, hact, ?_, fun heq ↦ ?_⟩
  · rw [hcert]; norm_num [beta]
  · rw [hcert] at heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (exIneqGroups 1) ↦ v ⟨1, by decide⟩) heq
    norm_num [beta, w] at h1

end ExampleInequality

section AppendixCRelaxation

variable {ι γ : Type*}

/-- Appendix C simplification of $T_1$ (`main.tex:1871-1888`) when $G_t$ overlaps with only one
nonzero group $G_s$ ($s \neq t$) and every entry in $O_t = G_t \cap G_s$ is nonzero:
$T_1 = w_s^2 \|x_{O_t}\|^2 / \|x_{G_s}\|^2$. -/
theorem lassoDiscardedTerm1_single_overlap [Fintype ι] [DecidableEq ι] [Fintype γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hw : ∀ r, 0 < w r) {x : EuclideanSpace ℝ ι}
    {u : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x))
    {t s : γ} (hst : s ≠ t)
    (honly : ∀ r : γ, r ≠ t → groupSlice G x r ≠ 0 → (Disjoint (G t) (G r) ∨ r = s))
    (hover : ∀ i ∈ G t ∩ G s, x i ≠ 0) (hs_act : groupSlice G x s ≠ 0) :
    lassoDiscardedTerm1 G w x u t =
      (w s) ^ 2 * (∑ i ∈ G t ∩ G s, (x i) ^ 2) / ‖groupSlice G x s‖ ^ 2 := by
  classical
  rw [lassoDiscardedTerm1_def]
  have hinner (i : ι) (hit : i ∈ G t) (hxi : x i ≠ 0) :
      ∑ k ∈ rowSupport G i with groupOf k ≠ t, (w (groupOf k) * u k) ^ 2 =
        if i ∈ G s then (w s) ^ 2 * (x i) ^ 2 / ‖groupSlice G x s‖ ^ 2 else 0 := by
    have hrow : ∑ k ∈ rowSupport G i with groupOf k ≠ t, (w (groupOf k) * u k) ^ 2 =
        ∑ r : γ, if h : i ∈ G r then
          (if r ≠ t then (w r * u ⟨r, ⟨i, h⟩⟩) ^ 2 else 0) else 0 := by
      rw [Finset.sum_filter, rowSupport_def, Finset.sum_filter, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hir : i ∈ G r
      · rw [dite_eq_left_of_eq_true (eq_true hir), Finset.sum_eq_single ⟨i, hir⟩]
        · simp
        · intro j _ hj; simp [show j.1 ≠ i from fun h ↦ hj (Subtype.ext h)]
        · intro hm; exact absurd (Finset.mem_univ (⟨i, hir⟩ : G r)) hm
      · rw [dite_eq_right_of_eq_false (eq_false hir)]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ i from fun h ↦ hir (h ▸ j.2)]
    rw [hrow]
    by_cases his : i ∈ G s
    · simp only [his, ↓reduceIte]
      rw [Finset.sum_eq_single s]
      · rw [dite_eq_left_of_eq_true (eq_true his)]
        simp only [hst, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [liftedSubgrad_entry_of_coord_ne_zero hw hu his hxi]
        ring
      · intro r _ hrs
        by_cases hir : i ∈ G r
        · by_cases hrt : r ≠ t
          · have hgr : groupSlice G x r ≠ 0 :=
              fun h0 ↦ hxi ((groupSlice_eq_zero_iff G x r).mp h0 i hir)
            rcases honly r hrt hgr with hdisj | rfl
            · exact absurd hir (Finset.disjoint_left.mp hdisj hit)
            · exact absurd rfl hrs
          · simp [hrt]
        · simp [hir]
      · intro hm; exact absurd (Finset.mem_univ s) hm
    · simp only [his, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hir : i ∈ G r
      · by_cases hrt : r ≠ t
        · have hgr : groupSlice G x r ≠ 0 :=
            fun h0 ↦ hxi ((groupSlice_eq_zero_iff G x r).mp h0 i hir)
          rcases honly r hrt hgr with hdisj | rfl
          · exact absurd hir (Finset.disjoint_left.mp hdisj hit)
          · exact absurd hir his
        · simp [hrt]
      · simp [hir]
  calc ∑ i ∈ G t with x i ≠ 0,
          ∑ k ∈ rowSupport G i with groupOf k ≠ t, (w (groupOf k) * u k) ^ 2
      = ∑ i ∈ G t with x i ≠ 0,
          if i ∈ G s then (w s) ^ 2 * (x i) ^ 2 / ‖groupSlice G x s‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          exact hinner i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    _ = ∑ i ∈ ((G t).filter fun i ↦ x i ≠ 0) with i ∈ G s,
          (w s) ^ 2 * (x i) ^ 2 / ‖groupSlice G x s‖ ^ 2 := by
          conv_rhs => rw [Finset.sum_filter]
    _ = ∑ i ∈ G t ∩ G s, (w s) ^ 2 * (x i) ^ 2 / ‖groupSlice G x s‖ ^ 2 := by
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext i
          simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun ⟨⟨hit, _⟩, his⟩ ↦ ⟨hit, his⟩,
            fun ⟨hit, his⟩ ↦ ⟨⟨hit, hover i (Finset.mem_inter.mpr ⟨hit, his⟩)⟩, his⟩⟩
    _ = (w s) ^ 2 * (∑ i ∈ G t ∩ G s, (x i) ^ 2) / ‖groupSlice G x s‖ ^ 2 := by
          simp_rw [← Finset.sum_div, ← Finset.mul_sum]

/-- Appendix C (`main.tex:1894`): if $x_i = 0$ and every group containing $i$ is active, then
$\beta_i = (L^\top u)_i = 0$ for every $u \in \partial \|L x\|_{1,2}$. -/
theorem adjoint_apply_eq_zero_of_all_active [Fintype ι] [DecidableEq ι] [Fintype γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hw : ∀ s, 0 < w s) {x : EuclideanSpace ℝ ι}
    {u : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x))
    {i : ι} (hxi : x i = 0) (hact : ∀ s : γ, i ∈ G s → s ∈ activeGroups G x) :
    (liftOp G w).adjoint u i = 0 := by
  rw [liftOp_adjoint_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases his : i ∈ G s
  · rw [dite_eq_left_of_eq_true (eq_true his)]
    have hs : groupSlice G x s ≠ 0 := mem_activeGroups_iff.mp (hact s his)
    have hblk := ((mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw x u).mp hu).2 s hs
    have hpt := congrArg (fun v : EuclideanSpace ℝ (G s) ↦ v ⟨i, his⟩) hblk
    simp only [liftedBlock_apply, PiLp.smul_apply, smul_eq_mul, groupSlice_apply] at hpt
    rw [hpt, hxi, mul_zero, mul_zero]
  · simp [his]

/-- Appendix C simplification of $T_2$ (`main.tex:1901-1906`): only inactive groups contribute to
$\beta_i$ at coordinates with $x_i = 0$. -/
theorem lassoDiscardedTerm2_eq_inactive_sum [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hw : ∀ s, 0 < w s) {x beta : EuclideanSpace ℝ ι}
    {u : EuclideanSpace ℝ (LiftedIdx G)}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x))
    (hbu : (liftOp G w).adjoint u = beta) (t : γ) :
    lassoDiscardedTerm2 G x beta t =
      ∑ i ∈ G t with x i = 0,
        (∑ k ∈ rowSupport G i with groupOf k ∉ activeGroups G x, w (groupOf k) * u k) ^ 2 := by
  classical
  rw [lassoDiscardedTerm2_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hxi : x i = 0 := (Finset.mem_filter.mp hi).2
  congr 1
  rw [← hbu, liftOp_adjoint_apply, Finset.sum_filter, rowSupport_def, Finset.sum_filter,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases his : i ∈ G s
  · rw [dite_eq_left_of_eq_true (eq_true his), Finset.sum_eq_single ⟨i, his⟩]
    · simp only [groupOf_mk, coordOf_mk, ↓reduceIte]
      by_cases hs : s ∈ activeGroups G x
      · simp only [hs, not_true_eq_false, ↓reduceIte]
        have hblk := ((mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw x u).mp hu).2 s
          (mem_activeGroups_iff.mp hs)
        have hpt := congrArg (fun v : EuclideanSpace ℝ (G s) ↦ v ⟨i, his⟩) hblk
        simp only [liftedBlock_apply, PiLp.smul_apply, smul_eq_mul, groupSlice_apply] at hpt
        rw [hpt, hxi, mul_zero, mul_zero]
      · simp only [hs, not_false_eq_true, ↓reduceIte]
    · intro j _ hj; simp [show j.1 ≠ i from fun h ↦ hj (Subtype.ext h)]
    · intro hm; exact absurd (Finset.mem_univ (⟨i, his⟩ : G s)) hm
  · rw [dite_eq_right_of_eq_false (eq_false his)]
    symm
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ i from fun h ↦ his (h ▸ j.2)]

/-- Covering `{{0,1,2}, {1,2,3}, {3,4,5}}` on `Fin 6` from `fig:two_terms`
(`main.tex:1864-1866`). -/
def twoTermsExampleGroups : Fin 3 → Finset (Fin 6) :=
  ![{0, 1, 2}, {1, 2, 3}, {3, 4, 5}]

/-- Exact support and discarded-term computation for `fig:two_terms` (`main.tex:1864-1907`) when
only `x 1 ≠ 0`. -/
theorem twoTermsExample_supports_and_terms {w : Fin 3 → ℝ} (hw : ∀ s, 0 < w s)
    {x beta : EuclideanSpace ℝ (Fin 6)} {u : EuclideanSpace ℝ (LiftedIdx twoTermsExampleGroups)}
    (hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx twoTermsExampleGroups)))
      (fun z ↦ (liftedGroupL12Norm twoTermsExampleGroups z : EReal))
      (liftOp twoTermsExampleGroups w x))
    (hbu : (liftOp twoTermsExampleGroups w).adjoint u = beta)
    (hx1 : x 1 ≠ 0) (hx0 : ∀ i : Fin 6, i ≠ 1 → x i = 0) :
    activeGroups twoTermsExampleGroups x = {0, 1} ∧
    extCoordSupp twoTermsExampleGroups (activeGroups twoTermsExampleGroups x) = {0, 1, 2} ∧
    lassoDiscardedTerm1 twoTermsExampleGroups w x u 0 = (w 1) ^ 2 ∧
    ∃ h3 : (3 : Fin 6) ∈ twoTermsExampleGroups 2,
      lassoDiscardedTerm2 twoTermsExampleGroups x beta 1 =
        (w 2 * u ⟨2, ⟨3, h3⟩⟩) ^ 2 := by
  have hact : activeGroups twoTermsExampleGroups x = {0, 1} := by
    ext t
    rw [mem_activeGroups_iff, ne_eq, groupSlice_eq_zero_iff]
    fin_cases t
    · simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ h ↦ hx1 (h 1 (by decide))⟩
    · simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun _ ↦ Or.inr rfl, fun _ h ↦ hx1 (h 1 (by decide))⟩
    · simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h; exfalso; apply h; intro i hi
        exact hx0 i (by fin_cases i <;> simp [twoTermsExampleGroups] at hi ⊢)
      · rintro (h | h) <;> exact absurd h (by decide)
  have hext : extCoordSupp twoTermsExampleGroups (activeGroups twoTermsExampleGroups x) =
      {0, 1, 2} := by
    rw [hact]
    ext i
    rw [mem_extCoordSupp_iff]
    fin_cases i
    · refine ⟨fun _ ↦ by decide, fun _ t ht ↦ ?_⟩
      fin_cases t <;> simp [twoTermsExampleGroups] at ht ⊢
    · refine ⟨fun _ ↦ by decide, fun _ t ht ↦ ?_⟩
      fin_cases t <;> simp [twoTermsExampleGroups] at ht ⊢
    · refine ⟨fun _ ↦ by decide, fun _ t ht ↦ ?_⟩
      fin_cases t <;> simp [twoTermsExampleGroups] at ht ⊢
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ absurd (h 2 (by decide)) (by decide), fun h ↦ by cases h <;> contradiction⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ absurd (h 2 (by decide)) (by decide), fun h ↦ by cases h <;> contradiction⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ absurd (h 2 (by decide)) (by decide), fun h ↦ by cases h <;> contradiction⟩
  have hT1 : lassoDiscardedTerm1 twoTermsExampleGroups w x u 0 = (w 1) ^ 2 := by
    rw [lassoDiscardedTerm1_def]
    have hflt : (twoTermsExampleGroups 0).filter (fun i ↦ x i ≠ 0) = {1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hne⟩
        by_contra hi1
        exact hne (hx0 i hi1)
      · rintro rfl
        exact ⟨by decide, hx1⟩
    rw [hflt, Finset.sum_singleton, Finset.sum_filter, rowSupport_def, Finset.sum_filter,
      Fintype.sum_sigma, Fin.sum_univ_three]
    have h0 : (∑ j : twoTermsExampleGroups 0,
        if j.1 = 1 then if (0 : Fin 3) ≠ 0 then (w 0 * u ⟨0, j⟩) ^ 2 else 0 else 0) = 0 := by
      simp
    have h2 : (∑ j : twoTermsExampleGroups 2,
        if j.1 = 1 then if (2 : Fin 3) ≠ 0 then (w 2 * u ⟨2, j⟩) ^ 2 else 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j.1 ≠ 1 := by
        rcases j with ⟨k, hk⟩
        fin_cases k <;> simp [twoTermsExampleGroups] at hk ⊢
      simp [hj]
    have h1mem : (1 : Fin 6) ∈ twoTermsExampleGroups 1 := by decide
    have h1 : (∑ j : twoTermsExampleGroups 1,
        if j.1 = 1 then if (1 : Fin 3) ≠ 0 then (w 1 * u ⟨1, j⟩) ^ 2 else 0 else 0) =
        (w 1 * u ⟨1, ⟨1, h1mem⟩⟩) ^ 2 := by
      rw [Finset.sum_eq_single ⟨1, h1mem⟩]
      · simp
      · intro j _ hj
        have hne : j.1 ≠ 1 := fun hEq ↦ hj (Subtype.ext hEq)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ (⟨1, h1mem⟩ : twoTermsExampleGroups 1)) hm
    simp only [groupOf_mk, coordOf_mk]
    rw [h0, h1, h2, zero_add, add_zero, liftedSubgrad_entry_of_coord_ne_zero hw hu h1mem hx1]
    have hnorm_sq : ‖groupSlice twoTermsExampleGroups x 1‖ ^ 2 = (x 1) ^ 2 := by
      rw [norm_sq_groupSlice]
      have hG1 : twoTermsExampleGroups 1 = {1, 2, 3} := by decide
      rw [hG1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, hx0 2 (by decide), hx0 3 (by decide)]
      ring
    have hnorm : ‖groupSlice twoTermsExampleGroups x 1‖ = |x 1| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), hnorm_sq, sq_abs]
    rw [hnorm, mul_pow, mul_pow, inv_pow, sq_abs, inv_mul_cancel₀ (pow_ne_zero 2 hx1), mul_one]
  have h3 : (3 : Fin 6) ∈ twoTermsExampleGroups 2 := by decide
  have hT2 : lassoDiscardedTerm2 twoTermsExampleGroups x beta 1 =
      (w 2 * u ⟨2, ⟨3, h3⟩⟩) ^ 2 := by
    rw [lassoDiscardedTerm2_eq_inactive_sum hw hu hbu 1]
    have hflt : (twoTermsExampleGroups 1).filter (fun i ↦ x i = 0) = {2, 3} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hx_eq⟩
        have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by simpa [twoTermsExampleGroups] using hi
        rcases hi' with rfl | rfl | rfl
        · exact absurd hx_eq hx1
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨by decide, hx0 2 (by decide)⟩
        · exact ⟨by decide, hx0 3 (by decide)⟩
    rw [hflt, Finset.sum_pair (by decide), hact]
    have hin2 : ∑ k ∈ rowSupport twoTermsExampleGroups 2 with groupOf k ∉ ({0, 1} : Finset (Fin 3)),
        w (groupOf k) * u k = 0 := by
      rw [Finset.sum_filter, rowSupport_def, Finset.sum_filter, Fintype.sum_sigma,
        Fin.sum_univ_three]
      simp only [groupOf_mk, coordOf_mk]
      have s0 : (∑ j : twoTermsExampleGroups 0,
          if j.1 = 2 then if (0 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) then w 0 * u ⟨0, j⟩ else 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_; simp
      have s1 : (∑ j : twoTermsExampleGroups 1,
          if j.1 = 2 then if (1 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) then w 1 * u ⟨1, j⟩ else 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_; simp
      have s2 : (∑ j : twoTermsExampleGroups 2,
          if j.1 = 2 then if (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) then w 2 * u ⟨2, j⟩ else 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj : j.1 ≠ 2 := by
          rcases j with ⟨k, hk⟩
          fin_cases k <;> simp [twoTermsExampleGroups] at hk ⊢
        simp [hj]
      rw [s0, s1, s2]; norm_num
    have hin3 : ∑ k ∈ rowSupport twoTermsExampleGroups 3 with groupOf k ∉ ({0, 1} : Finset (Fin 3)),
        w (groupOf k) * u k = w 2 * u ⟨2, ⟨3, h3⟩⟩ := by
      rw [Finset.sum_filter, rowSupport_def, Finset.sum_filter, Fintype.sum_sigma,
        Fin.sum_univ_three]
      simp only [groupOf_mk, coordOf_mk]
      have s0 : (∑ j : twoTermsExampleGroups 0,
          if j.1 = 3 then if (0 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) then w 0 * u ⟨0, j⟩ else 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_; simp
      have s1 : (∑ j : twoTermsExampleGroups 1,
          if j.1 = 3 then if (1 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) then w 1 * u ⟨1, j⟩ else 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_; simp
      have s2 : (∑ j : twoTermsExampleGroups 2,
          if j.1 = 3 then if (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) then w 2 * u ⟨2, j⟩ else 0
          else 0) = w 2 * u ⟨2, ⟨3, h3⟩⟩ := by
        rw [Finset.sum_eq_single ⟨3, h3⟩]
        · simp
        · intro j _ hj
          have hne : j.1 ≠ 3 := fun hEq ↦ hj (Subtype.ext hEq)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ (⟨3, h3⟩ : twoTermsExampleGroups 2)) hm
      rw [s0, s1, s2]; norm_num
    rw [hin2, hin3, zero_pow two_ne_zero, zero_add]
  exact ⟨hact, hext, hT1, ⟨h3, hT2⟩⟩

end AppendixCRelaxation

section StaticScreeningComparison

variable {ι γ κ : Type*}

/-- Section 4.2 FoGLASSO rule (`main.tex:920-924`): for $A = \mathrm{Id}$ and $\lambda > 0$,
if $\|y_{G_t}\| < \lambda w_t$ at a global minimizer $x^\star$, then $x^\star_{G_t} = 0$. -/
theorem foglasso_screening [Fintype ι] [Fintype γ]
    {G : γ → Finset ι} {w : γ → ℝ} (hw : ∀ s, 0 < w s)
    (y : EuclideanSpace ℝ ι) {lam : ℝ} (hlam : 0 < lam) {x : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (groupLassoObj G w (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) y lam)
      Set.univ x)
    {t : γ} (hlt : ‖groupSlice G y t‖ < lam * w t) :
    groupSlice G x t = 0 := by
  classical
  by_contra hxt
  obtain ⟨u, hu, hbu⟩ :=
    (isMinOn_groupLassoObj_iff_exists_lifted_subgrad G (fun s ↦ (hw s).le)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) y hlam x).mp hmin
  have hcert_eq : ∀ i : ι, lassoCert (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) y lam x i =
      (1 / lam) * (y i - x i) := by
    intro i
    simp [lassoCert_def, ContinuousLinearMap.adjoint_id, smul_eq_mul]
    ring
  have hy_lb : ∀ i ∈ G t, (lam * w t * ‖groupSlice G x t‖⁻¹ * x i) ^ 2 ≤ (y i) ^ 2 := by
    intro i hit
    by_cases hxi : x i = 0
    · simp [hxi, sq_nonneg]
    · have hbeta : lassoCert (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) y lam x i =
          (∑ s : γ with i ∈ G s, w s * ‖groupSlice G x s‖⁻¹) * x i := by
        rw [← hbu, liftOp_adjoint_apply_of_mem_subdiff_coord_ne_zero hw hu hxi]
      have hy_eq : y i = (1 + lam * ∑ s : γ with i ∈ G s, w s * ‖groupSlice G x s‖⁻¹) * x i := by
        have h1 := hcert_eq i
        rw [hbeta] at h1
        have hlam_ne : lam ≠ 0 := hlam.ne'
        have h2 : lam * ((∑ s : γ with i ∈ G s, w s * ‖groupSlice G x s‖⁻¹) * x i) =
            y i - x i := by
          have h3 := congrArg (lam * ·) h1
          simpa only [one_div, ← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul] using h3
        linarith
      have hc_ge : w t * ‖groupSlice G x t‖⁻¹ ≤
          ∑ s : γ with i ∈ G s, w s * ‖groupSlice G x s‖⁻¹ :=
        Finset.single_le_sum (fun s _ ↦ mul_nonneg (hw s).le (inv_nonneg.mpr (norm_nonneg _)))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hit⟩)
      have hnonneg : 0 ≤ lam * w t * ‖groupSlice G x t‖⁻¹ :=
        mul_nonneg (mul_nonneg hlam.le (hw t).le) (inv_nonneg.mpr (norm_nonneg _))
      have hfactor : lam * w t * ‖groupSlice G x t‖⁻¹ ≤
          1 + lam * ∑ s : γ with i ∈ G s, w s * ‖groupSlice G x s‖⁻¹ := by
        have hmul : lam * (w t * ‖groupSlice G x t‖⁻¹) ≤
            lam * ∑ s : γ with i ∈ G s, w s * ‖groupSlice G x s‖⁻¹ :=
          mul_le_mul_of_nonneg_left hc_ge hlam.le
        linarith
      rw [hy_eq, mul_pow (lam * w t * ‖groupSlice G x t‖⁻¹),
        mul_pow (1 + lam * ∑ s : γ with i ∈ G s, w s * ‖groupSlice G x s‖⁻¹)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnonneg hfactor 2) (sq_nonneg _)
  have hnorm_x : ‖groupSlice G x t‖ ≠ 0 := norm_ne_zero_iff.mpr hxt
  have hsum : (lam * w t) ^ 2 ≤ ‖groupSlice G y t‖ ^ 2 := by
    have hlhs : ∑ i ∈ G t, (lam * w t * ‖groupSlice G x t‖⁻¹ * x i) ^ 2 = (lam * w t) ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum, ← norm_sq_groupSlice]
      field_simp [hnorm_x]
    rw [← hlhs, norm_sq_groupSlice]
    exact Finset.sum_le_sum hy_lb
  have hnonneg_lw : 0 ≤ lam * w t := mul_nonneg hlam.le (hw t).le
  have hge : lam * w t ≤ ‖groupSlice G y t‖ := by
    nlinarith [norm_nonneg (groupSlice G y t)]
  linarith

/-- Rational counterexample to the unconstrained Lee–Xing minimization rule in
`main.tex:936`: on `Fin 2` with overlapping groups `G₀ = {0}`, `G₁ = {0, 1}`, weights `1`,
`λ = 1`, `A = id`, `x = (3, 4)`, and `y = (23/5, 24/5)`, `x` is a global minimizer with
`x_{G₀} ≠ 0`, yet taking `u_{J₁} = (1, 0)` gives objective value `3/5 < 1 = w₀`. -/
theorem leeXing_unconstrained_counterexample :
    ∃ (G : Fin 2 → Finset (Fin 2)) (w : Fin 2 → ℝ)
      (y x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (LiftedIdx G)),
      (∀ i : Fin 2, ∃ s : Fin 2, i ∈ G s) ∧
      (∀ s : Fin 2, 0 < w s) ∧
      IsMinOn (groupLassoObj G w (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y 1)
        Set.univ x ∧
      groupSlice G x 0 ≠ 0 ∧
      (∀ s : Fin 2, s ≠ 0 → ‖liftedBlock G u s‖ ≤ 1) ∧
      Real.sqrt (∑ i ∈ G 0,
        (lassoCert (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y 1 x i -
          lassoOverlapBias G w u 0 i) ^ 2) < w 0 := by
  let G : Fin 2 → Finset (Fin 2) := ![{0}, {0, 1}]
  let w : Fin 2 → ℝ := fun _ ↦ 1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![23 / 5, 24 / 5]
  let uStar : EuclideanSpace ℝ (LiftedIdx G) := WithLp.toLp 2 fun k ↦
    if k.1 = 0 then 1 else if k.2.1 = 0 then 3 / 5 else 4 / 5
  let uTest : EuclideanSpace ℝ (LiftedIdx G) := WithLp.toLp 2 fun k ↦
    if k.1 = 1 ∧ k.2.1 = 0 then 1 else 0
  have hcov : ∀ i : Fin 2, ∃ s : Fin 2, i ∈ G s := fun i ↦ by
    fin_cases i
    · exact ⟨0, by simp [G]⟩
    · exact ⟨1, by simp [G]⟩
  have hw : ∀ s : Fin 2, 0 < w s := fun _ ↦ zero_lt_one
  have hx0_norm : ‖groupSlice G x 0‖ = 3 := by
    have hsq : ‖groupSlice G x 0‖ ^ 2 = 9 := by
      rw [norm_sq_groupSlice]; simp [G, x]; norm_num
    nlinarith [norm_nonneg (groupSlice G x 0)]
  have hx1_norm : ‖groupSlice G x 1‖ = 5 := by
    have hsq : ‖groupSlice G x 1‖ ^ 2 = 25 := by
      rw [norm_sq_groupSlice]; simp [G, x]; norm_num
    nlinarith [norm_nonneg (groupSlice G x 1)]
  have huStar_sub : uStar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (LiftedIdx G)))
      (fun z ↦ (liftedGroupL12Norm G z : EReal)) (liftOp G w x) := by
    rw [mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw x uStar]
    refine ⟨fun s ↦ ?_, fun s hs ↦ ?_⟩
    · have hsq : ‖liftedBlock G uStar s‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [liftedBlock_apply, Real.norm_eq_abs, sq_abs]
        fin_cases s
        · have h0 : (0 : Fin 2) ∈ G 0 := by simp [G]
          rw [Finset.sum_eq_single ⟨0, h0⟩]
          · simp [uStar]
          · rintro ⟨j, hj⟩ _ hne
            have hj0 : j = 0 := by simpa [G] using hj
            subst hj0; exact absurd rfl hne
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have h01 : (0 : Fin 2) ∈ G 1 := by simp [G]
          have h11 : (1 : Fin 2) ∈ G 1 := by simp [G]
          have huniv : (Finset.univ : Finset (G 1)) = {⟨0, h01⟩, ⟨1, h11⟩} := by
            ext ⟨j, hj⟩
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
              true_iff]
            simpa [G] using hj
          rw [huniv, Finset.sum_pair (fun h ↦ by cases h)]
          simp [uStar]; norm_num
      nlinarith [norm_nonneg (liftedBlock G uStar s)]
    · fin_cases s
      · ext ⟨j, hj⟩
        have hj0 : j = 0 := by simpa [G] using hj
        subst hj0
        simp [uStar, x, hx0_norm, liftedBlock_apply, groupSlice_apply]
      · ext ⟨j, hj⟩
        have hj01 : j = 0 ∨ j = 1 := by simpa [G] using hj
        rcases hj01 with rfl | rfl <;>
          simp [uStar, x, hx1_norm, liftedBlock_apply, groupSlice_apply] <;> norm_num
  have hbu : (liftOp G w).adjoint uStar =
      lassoCert (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y 1 x := by
    ext i
    rw [liftOp_adjoint_apply]
    fin_cases i <;>
      simp [uStar, w, lassoCert_def, ContinuousLinearMap.adjoint_id, x, y, G,
        Fin.sum_univ_two] <;> norm_num
  have hmin : IsMinOn
      (groupLassoObj G w (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y 1)
      Set.univ x := by
    rw [isMinOn_groupLassoObj_iff_exists_lifted_subgrad G (fun s ↦ (hw s).le) _ y zero_lt_one x]
    exact ⟨uStar, huStar_sub, hbu⟩
  have hne : groupSlice G x 0 ≠ 0 := by
    intro h0
    have hpt := (groupSlice_eq_zero_iff G x 0).mp h0 0 (by simp [G])
    norm_num [x] at hpt
  have hnorm_test : ∀ s : Fin 2, s ≠ 0 → ‖liftedBlock G uTest s‖ ≤ 1 := by
    intro s hs
    fin_cases s
    · exact absurd rfl hs
    · change ‖liftedBlock G uTest 1‖ ≤ 1
      have hsq : ‖liftedBlock G uTest 1‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [liftedBlock_apply, Real.norm_eq_abs, sq_abs]
        have h01 : (0 : Fin 2) ∈ G 1 := by simp [G]
        rw [Finset.sum_eq_single ⟨0, h01⟩]
        · simp [uTest]
        · rintro ⟨j, hj⟩ _ hne
          have hj0 : j ≠ 0 := fun h ↦ hne (Subtype.ext h)
          simp [uTest, hj0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      nlinarith [norm_nonneg (liftedBlock G uTest 1)]
  have hlt : Real.sqrt (∑ i ∈ G 0,
      (lassoCert (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y 1 x i -
        lassoOverlapBias G w uTest 0 i) ^ 2) < w 0 := by
    have hbias : lassoOverlapBias G w uTest 0 0 = 1 := by
      rw [lassoOverlapBias_def, Finset.sum_filter, rowSupport_def, Finset.sum_filter,
        Fintype.sum_sigma, Fin.sum_univ_two]
      simp only [groupOf_mk, coordOf_mk]
      have s0 : (∑ j : G 0,
          if j.1 = 0 then if (0 : Fin 2) ≠ 0 then w 0 * uTest ⟨0, j⟩ else 0 else 0) = 0 := by
        simp
      have h01 : (0 : Fin 2) ∈ G 1 := by simp [G]
      have s1 : (∑ j : G 1,
          if j.1 = 0 then if (1 : Fin 2) ≠ 0 then w 1 * uTest ⟨1, j⟩ else 0 else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨0, h01⟩]
        · simp [uTest, w]
        · intro j _ hj
          have hne_j : j.1 ≠ 0 := fun hEq ↦ hj (Subtype.ext hEq)
          simp [hne_j]
        · intro hm; exact absurd (Finset.mem_univ (⟨0, h01⟩ : G 1)) hm
      rw [s0, s1, zero_add]
    have hcert0 : lassoCert (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y 1 x 0 =
        8 / 5 := by
      simp [lassoCert_def, ContinuousLinearMap.adjoint_id, x, y]; norm_num
    have hG0 : G 0 = {0} := by simp [G]
    rw [hG0, Finset.sum_singleton, hcert0, hbias,
      show (8 / 5 - 1 : ℝ) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [w]
  exact ⟨G, w, y, x, uTest, hcov, hw, hmin, hne, hnorm_test, hlt⟩

/-- Sharp repair of the Lee–Xing screening rule (`main.tex:936`): when `u` satisfies the
active-group subdifferential constraints on `s ≠ t` (without needing extra assumptions on inactive
groups), the Lee–Xing condition `< w_t` implies `x_{G_t} = 0`. -/
theorem leeXing_screening_repaired [Fintype ι] [Fintype γ] [Fintype κ]
    {G : γ → Finset ι} {w : γ → ℝ} (hw : ∀ s, 0 < w s)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (y : EuclideanSpace ℝ κ)
    {lam : ℝ} (hlam : 0 < lam) {x : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (groupLassoObj G w A y lam) Set.univ x)
    {t : γ} {u : EuclideanSpace ℝ (LiftedIdx G)}
    (hu_act : ∀ s : γ, s ≠ t → groupSlice G x s ≠ 0 →
      liftedBlock G u s = ‖groupSlice G x s‖⁻¹ • groupSlice G x s)
    (hlt : Real.sqrt (∑ i ∈ G t,
      (lassoCert A y lam x i - lassoOverlapBias G w u t i) ^ 2) < w t) :
    groupSlice G x t = 0 := by
  classical
  by_contra hxt
  obtain ⟨uStar, huStar, hbuStar⟩ :=
    (isMinOn_groupLassoObj_iff_exists_lifted_subgrad G (fun s ↦ (hw s).le) A y hlam x).mp hmin
  have hagree : ∀ (s : γ) (hst : s ≠ t) {i : ι} (his : i ∈ G s) (hxi : x i ≠ 0),
      u ⟨s, ⟨i, his⟩⟩ = uStar ⟨s, ⟨i, his⟩⟩ := by
    intro s hst i his hxi
    have hgs : groupSlice G x s ≠ 0 := fun h0 ↦ hxi ((groupSlice_eq_zero_iff G x s).mp h0 i his)
    have hpt := congrArg (fun v : EuclideanSpace ℝ (G s) ↦ v ⟨i, his⟩) (hu_act s hst hgs)
    simp only [liftedBlock_apply, PiLp.smul_apply, smul_eq_mul, groupSlice_apply] at hpt
    rw [hpt, liftedSubgrad_entry_of_coord_ne_zero hw huStar his hxi]
  have hterm : ∀ (i : G t), x i.1 ≠ 0 →
      (lassoCert A y lam x i.1 - lassoOverlapBias G w u t i.1) ^ 2 =
        (w t * uStar ⟨t, i⟩) ^ 2 := by
    intro ⟨i, hit⟩ hxi
    have hbias_eq : lassoOverlapBias G w u t i = lassoOverlapBias G w uStar t i := by
      simp only [lassoOverlapBias_def, Finset.sum_filter, rowSupport_def, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j.1 = i
      · subst hji
        by_cases hst : s = t
        · simp [hst]
        · simp [hst, hagree s hst j.2 hxi]
      · simp [hji]
    rw [hbias_eq, ← hbuStar, liftOp_adjoint_apply_eq_add_bias G w uStar t hit]
    ring
  have hnorm_uStar : ‖liftedBlock G uStar t‖ = 1 :=
    norm_liftedBlock_eq_one_of_mem_subdiff hw huStar hxt
  have hsq : (w t) ^ 2 ≤ ∑ i ∈ G t, (lassoCert A y lam x i - lassoOverlapBias G w u t i) ^ 2 := by
    have h1 : (w t) ^ 2 = ∑ i : G t, (w t * uStar ⟨t, i⟩) ^ 2 := by
      have hunit : ∑ i : G t, (uStar ⟨t, i⟩) ^ 2 = 1 := by
        have hsq1 : ‖liftedBlock G uStar t‖ ^ 2 = 1 := by rw [hnorm_uStar, one_pow]
        simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, liftedBlock_apply]
          using hsq1
      simp_rw [mul_pow, ← Finset.mul_sum, hunit, mul_one]
    have h2 : ∑ i : G t, (w t * uStar ⟨t, i⟩) ^ 2 ≤
        ∑ i : G t, (lassoCert A y lam x i.1 - lassoOverlapBias G w u t i.1) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hxi : x i.1 = 0
      · have h0 : uStar ⟨t, i⟩ = 0 := by
          have hblk :=
            ((mem_subdifferential_liftedGroupL12Norm_liftOp_iff G hw x uStar).mp huStar).2 t hxt
          have hpt := congrArg (fun v : EuclideanSpace ℝ (G t) ↦ v i) hblk
          simpa only [liftedBlock_apply, PiLp.smul_apply, smul_eq_mul, groupSlice_apply, hxi,
            mul_zero] using hpt
        rw [h0, mul_zero, zero_pow two_ne_zero]
        exact sq_nonneg _
      · rw [hterm i hxi]
    have h3 : ∑ i : G t, (lassoCert A y lam x i.1 - lassoOverlapBias G w u t i.1) ^ 2 =
        ∑ i ∈ G t, (lassoCert A y lam x i - lassoOverlapBias G w u t i) ^ 2 := by
      rw [← Finset.sum_coe_sort (G t)
        (fun i ↦ (lassoCert A y lam x i - lassoOverlapBias G w u t i) ^ 2)]
    linarith
  have hlt_sq :
      ∑ i ∈ G t, (lassoCert A y lam x i - lassoOverlapBias G w u t i) ^ 2 < (w t) ^ 2 := by
    have hsqrt : Real.sqrt (∑ i ∈ G t,
        (lassoCert A y lam x i - lassoOverlapBias G w u t i) ^ 2) ^ 2 < (w t) ^ 2 :=
      pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsqrt
  linarith

end StaticScreeningComparison

end
end
end Papers.arxiv_2601_20697
