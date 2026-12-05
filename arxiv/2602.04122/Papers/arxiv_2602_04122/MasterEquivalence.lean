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

public import Papers.arxiv_2602_04122.FeasibleSubproblem
public import Papers.arxiv_2602_04122.InfeasibleSubproblem

/-!
# Full Master MILP Equivalence and Algorithm 1 Convergence (`arXiv:2602.04122v1`)

Formalization of Section 3.3 (`Construction of New OA Algorithm`, lines 801–987) of
`arXiv:2602.04122v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_04122.feasible_cut_le_of_rho_eq_one`,
  `Papers.arxiv_2602_04122.feasible_cut_le_of_rhoParam`,
  `Papers.arxiv_2602_04122.thm_3_2_of_rho_pos_cut`,
  `Papers.arxiv_2602_04122.thm_3_2`: full MILP master equivalence.
- `Papers.arxiv_2602_04122.remark_non_kkt_subgradient_insufficient`: counterexample when
  non-KKT subgradients are used (Remark, lines 826–828).
- `Papers.arxiv_2602_04122.IsRelaxedMPOptimal`, `Papers.arxiv_2602_04122.Alg1Step`,
  `Papers.arxiv_2602_04122.Alg1Run`, `Papers.arxiv_2602_04122.exists_alg1Run`,
  `Papers.arxiv_2602_04122.not_mem_union_of_mem_relaxedMPSet`,
  `Papers.arxiv_2602_04122.exists_isRelaxedMPOptimal_of_nonempty`,
  `Papers.arxiv_2602_04122.thm_3_3_dichotomy`,
  `Papers.arxiv_2602_04122.thm_3_3_finite_termination`,
  `Papers.arxiv_2602_04122.exists_valid_oa_data_of_slater`,
  `Papers.arxiv_2602_04122.thm_3_3_exists_terminating_run_of_slater`: relaxed master program
  `MP(T^k, S^k)` and finite termination of Algorithm 1.
- `Papers.arxiv_2602_04122.erratum_empty_Tk_relaxedMPSet_unbounded`,
  `Papers.arxiv_2602_04122.erratum_op_without_compl_slackness_counterexample`: erratum
  counterexamples for `T^k = ∅` unboundedness in `\eqref{4.1a}` and missing complementary
  slackness in `\eqref{3-10}`.

## Source correspondence

Formalizes Section 3.3 (lines 801–987) of
`New_OA_for_convex_MINLP-WLZ-v1.tex` (`arXiv:2602.04122v1`):
Theorem 3.2 (`\label{th3.2}`, `\eqref{3.28-251030}`), Remark (lines 826–828), `OP(x_k, y_k)`
(`\eqref{3-10}`), `Sub-OP(x_k, y_k)` (`\eqref{3-11}`), `MP(T^k, S^k)` (`\eqref{4.1a}`),
Algorithm 1 (lines 914–946), and Theorem 3.3 (lines 950–987).

## Formalization Notes

See `README.md#formalization-notes` for missing finiteness of `Y ∩ ℤ^p` in Theorem 3.2,
unboundedness of `MP(∅, S^k)` at line 899, and omitted complementary slackness in `\eqref{3-10}`.
-/

public section

open Filter Set TauCeti Optimization VariationalAnalysis
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2602_04122

private lemma sub_toLp_pair {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (z : WithLp 2 (E × F)) (x : E) (y : F) :
    z - WithLp.toLp 2 (x, y) = WithLp.toLp 2 (z.fst - x, z.snd - y) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E F).injective
  simp only [map_sub, WithLp.prodContinuousLinearEquiv_apply]; ext <;> rfl

private lemma icc1_poly_bd (a b : ℝ) :
    IsConvexPolyhedron ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b}) ∧
    Bornology.IsBounded ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b}) := by
  let aff (c d : ℝ) : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ :=
  { toFun := fun x ↦ c * x 0 + d
    linear := ⟨⟨fun x ↦ c * x 0, fun _ _ ↦ by simp only [PiLp.add_apply]; ring⟩,
      fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩
    map_vadd' := fun _ _ ↦ by
      simp only [vadd_eq_add, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
    cont := (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add continuous_const }
  let φ : Fin 2 → (EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ) := ![aff (-1) a, aff 1 (-b)]
  refine ⟨?_, (Metric.isBounded_closedBall : Bornology.IsBounded
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (|a| + |b|))).subset fun x hx ↦ ?_⟩
  · rw [show {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} = {x | ∀ i : Fin 2, φ i x ≤ 0}
      from Set.ext fun x ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, Fin.forall_fin_two, φ, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        change (a ≤ x 0 ∧ x 0 ≤ b) ↔ (-1 * x 0 + a ≤ 0 ∧ 1 * x 0 + -b ≤ 0)
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]
    exact isConvexPolyhedron_setOf_forall φ
  · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simpa only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] using abs_le.2 ⟨by
      linarith [hx.1, neg_abs_le a, abs_nonneg b], by linarith [hx.2, le_abs_self b, abs_nonneg a]⟩

private lemma affine1_props (a b c : ℝ) :
    ConvexOn ℝ Set.univ (fun z : JointSpace 1 1 ↦ a * z.fst 0 + b * z.snd 0 + c) ∧
    Continuous (fun z : JointSpace 1 1 ↦ a * z.fst 0 + b * z.snd 0 + c) ∧
    ∀ z₀ : JointSpace 1 1,
      WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 1 ↦ a), WithLp.toLp 2 (fun _ : Fin 1 ↦ b)) ∈
        subdifferential (innerₗ (JointSpace 1 1))
          (fun z ↦ ((a * z.fst 0 + b * z.snd 0 + c : ℝ) : EReal)) z₀ := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))).continuous
  refine ⟨⟨convex_univ, fun z₁ _ z₂ _ u v _ _ huv ↦ ?_⟩,
    ((continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp e.fst)).add
      (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp e.snd))).add continuous_const,
    fun z₀ ↦ (mem_subdifferential_coe_iff _ _).2 fun z ↦ ?_⟩
  · change a * (u * z₁.fst 0 + v * z₂.fst 0) + b * (u * z₁.snd 0 + v * z₂.snd 0) + c ≤ _
    linear_combination -c * huv
  · rw [innerₗ_apply_apply, show z₀ = WithLp.toLp 2 (z₀.fst, z₀.snd) from rfl, sub_toLp_pair,
      WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      RCLike.inner_apply, conj_trivial, PiLp.sub_apply, WithLp.toLp_fst, WithLp.toLp_snd]; linarith

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {φ : ι → X → ℝ} (hφ : ∀ i ∈ s, Continuous (φ i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ φ i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hφ a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun x ↦ (Finset.cons a s ha).sup' ⟨a, Finset.mem_cons_self a s⟩ fun i ↦ φ i x) =
        fun x ↦ max (φ a x) (s.sup' hs fun i ↦ φ i x) :=
      funext fun x ↦ Finset.sup'_cons hs _
    rw [hfun]
    exact (hφ a (Finset.mem_cons_self a s)).max (ih fun i hi ↦ hφ i (Finset.mem_cons_of_mem hi))

private lemma obj_cut_le_of_subdiff {n p : ℕ} {f : JointSpace n p → ℝ}
    {xJ : EuclideanSpace ℝ (Fin n)} {yJ : EuclideanSpace ℝ (Fin p)}
    {alpha : EuclideanSpace ℝ (Fin n)} {beta : EuclideanSpace ℝ (Fin p)}
    (hf_sub : WithLp.toLp 2 (alpha, beta) ∈
      subdifferential (innerₗ (JointSpace n p)) (fun w ↦ (f w : EReal)) (WithLp.toLp 2 (xJ, yJ)))
    (z : JointSpace n p) :
    f (WithLp.toLp 2 (xJ, yJ)) +
      ⟪WithLp.toLp 2 (alpha, beta), WithLp.toLp 2 (z.fst - xJ, z.snd - yJ)⟫_ℝ ≤ f z := by
  have hsub := (mem_subdifferential_coe_iff _ _).1 hf_sub z
  rwa [innerₗ_apply_apply, real_inner_comm, sub_toLp_pair] at hsub

/-! ### 1. Full Master MILP Equivalence (`\label{th3.2}`, `\eqref{3.28-251030}`) -/

section MasterVars
variable {n p m : ℕ} {f : JointSpace n p → ℝ} {g : Fin m → JointSpace n p → ℝ}
  {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
  {xT alpha xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
  {beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
  {xiT xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n)}
  {etaT etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)}
  {rho : EuclideanSpace ℝ (Fin p) → ℝ}

/-- Cut validity of the feasible-branch linearizations when `rho yJ = 1` (classical OA). -/
theorem feasible_cut_le_of_rho_eq_one {yJ : EuclideanSpace ℝ (Fin p)} {lam : Fin m → ℝ}
    (hKKT : IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ))
    (hrho : rho yJ = 1) {z : JointSpace n p} (hz : z ∈ minlpFeasibleSet g X Y) (i : Fin m) :
    g i (WithLp.toLp 2 (xT yJ, yJ)) + rho yJ * ⟪WithLp.toLp 2 (xiT yJ i, etaT yJ i),
      WithLp.toLp 2 (z.fst - xT yJ, z.snd - yJ)⟫_ℝ ≤ 0 := by
  rw [hrho, one_mul]
  exact (obj_cut_le_of_subdiff ((isFeasibleKKT_iff.1 hKKT).2.2.2.2 i) z).trans
    ((mem_minlpFeasibleSet_iff.1 hz).2.2 i)

/-- Cut validity of the feasible-branch linearizations under `rho = rhoParam`. -/
theorem feasible_cut_le_of_rhoParam (hX_bd : Bornology.IsBounded X) (hYfin : (intSubset Y).Finite)
    (hxT : ∀ yJ ∈ feasibleYSet g X Y, xT yJ ∈ nlpFeasibleSet g X yJ)
    (hKKT_T : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ))
    (hrho : ∀ yJ ∈ feasibleYSet g X Y, rho yJ = rhoParam g X Y (xT yJ) yJ (xiT yJ) (etaT yJ))
    {yJ : EuclideanSpace ℝ (Fin p)} (hyJ : yJ ∈ feasibleYSet g X Y) {w : JointSpace n p}
    (hw : w ∈ minlpFeasibleSet g X Y) (i : Fin m) :
    g i (WithLp.toLp 2 (xT yJ, yJ)) + rho yJ * ⟪WithLp.toLp 2 (xiT yJ i, etaT yJ i),
      WithLp.toLp 2 (w.fst - xT yJ, w.snd - yJ)⟫_ℝ ≤ 0 :=
  (mem_feasMILPSet_iff.1
    (mem_feasMILPSet_of_mem_minlpFeasibleSet hX_bd hYfin hxT hKKT_T hrho hw)).2.2.2 yJ hyJ i

private lemma infeasible_cut_le_of_isInfeasibleKKT {yL : EuclideanSpace ℝ (Fin p)}
    {lam : Fin m → ℝ} (hKKT : IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL))
    {z : JointSpace n p} (hz : z ∈ minlpFeasibleSet g X Y) (i : Fin m) :
    g i (WithLp.toLp 2 (xS yL, yL)) + ⟪WithLp.toLp 2 (xiS yL i, etaS yL i),
      WithLp.toLp 2 (z.fst - xS yL, z.snd - yL)⟫_ℝ ≤ 0 :=
  (obj_cut_le_of_subdiff ((isInfeasibleKKT_iff.1 hKKT).2.2.2.2 i) z).trans
    ((mem_minlpFeasibleSet_iff.1 hz).2.2 i)

/-- General version of `mem_mpSet_of_mem_minlpFeasibleSet` for any cut-valid scaling `rho`. -/
theorem mem_mpSet_of_mem_minlpFeasibleSet_of_cut
    (hKKT_T : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ))
    (hrho_cut : ∀ yJ ∈ feasibleYSet g X Y, ∀ w ∈ minlpFeasibleSet g X Y, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xT yJ, yJ)) + rho yJ * ⟪WithLp.toLp 2 (xiT yJ i, etaT yJ i),
        WithLp.toLp 2 (w.fst - xT yJ, w.snd - yJ)⟫_ℝ ≤ 0)
    (hKKT_S : ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL))
    {z : JointSpace n p} (hz : z ∈ minlpFeasibleSet g X Y) :
    (z, f z) ∈ mpSet f g X Y xT alpha beta xiT etaT rho xS xiS etaS :=
  have hzm := mem_minlpFeasibleSet_iff.1 hz
  mem_mpSet_iff.2 ⟨hzm.1, hzm.2.1, fun yJ hyJ ↦
    obj_cut_le_of_subdiff (isFeasibleKKT_iff.1 (hKKT_T yJ hyJ).choose_spec).2.2.2.1 z,
    fun yJ hyJ i ↦ hrho_cut yJ hyJ z hz i,
    fun yL hyL i ↦ infeasible_cut_le_of_isInfeasibleKKT (hKKT_S yL hyL).choose_spec hz i⟩

/-- Any feasible point `z` of `(P)` yields `(z, f z)` in `(MP)` (`\eqref{3.28-251030}`). -/
theorem mem_mpSet_of_mem_minlpFeasibleSet (hX_bd : Bornology.IsBounded X)
    (hYfin : (intSubset Y).Finite)
    (hxT : ∀ yJ ∈ feasibleYSet g X Y, xT yJ ∈ nlpFeasibleSet g X yJ)
    (hKKT_T : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ))
    (hrho : ∀ yJ ∈ feasibleYSet g X Y, rho yJ = rhoParam g X Y (xT yJ) yJ (xiT yJ) (etaT yJ))
    (hKKT_S : ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL))
    {z : JointSpace n p} (hz : z ∈ minlpFeasibleSet g X Y) :
    (z, f z) ∈ mpSet f g X Y xT alpha beta xiT etaT rho xS xiS etaS :=
  mem_mpSet_of_mem_minlpFeasibleSet_of_cut hKKT_T
    (fun _ hyJ _ hw i ↦ feasible_cut_le_of_rhoParam hX_bd hYfin hxT hKKT_T hrho hyJ hw i)
    hKKT_S hz

/-- Any `q ∈ mpSet` satisfies `q.1.snd ∈ feasibleYSet` by Proposition 3.3 and lies in
`feasMILPSet` (`\eqref{3.25-251030}`). -/
theorem mem_feasMILPSet_of_mem_mpSet (hX : Convex ℝ X)
    (hxS : ∀ yL ∈ infeasibleYSet g X Y, xS yL ∈ X)
    (hKKT_S : ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL))
    {q : JointSpace n p × ℝ}
    (hq : q ∈ mpSet f g X Y xT alpha beta xiT etaT rho xS xiS etaS) :
    q.1.snd ∈ feasibleYSet g X Y ∧ q ∈ feasMILPSet f g X Y xT alpha beta xiT etaT rho := by
  obtain ⟨hqX, hqy, hobj, hconT, hconS⟩ := mem_mpSet_iff.1 hq
  have hqy_T : q.1.snd ∈ feasibleYSet g X Y :=
    (feasibleYSet_union_infeasibleYSet g X Y ▸ hqy).elim id fun hS ↦ absurd rfl
      (prop_3_3 hX hS (hxS q.1.snd hS) (hKKT_S q.1.snd hS).choose_spec hqX (hconS q.1.snd hS))
  exact ⟨hqy_T, mem_feasMILPSet_iff.2 ⟨hqX, hqy_T, hobj, hconT⟩⟩

/-- General version of Theorem 3.2 for any positive cut-valid scaling `rho`. -/
theorem thm_3_2_of_rho_pos_cut (hX : Convex ℝ X)
    (hxT : ∀ yJ ∈ feasibleYSet g X Y, xT yJ ∈ nlpFeasibleSet g X yJ)
    (hKKT_T : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ))
    (hrho_pos : ∀ yJ ∈ feasibleYSet g X Y, 0 < rho yJ)
    (hrho_cut : ∀ yJ ∈ feasibleYSet g X Y, ∀ w ∈ minlpFeasibleSet g X Y, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xT yJ, yJ)) + rho yJ * ⟪WithLp.toLp 2 (xiT yJ i, etaT yJ i),
        WithLp.toLp 2 (w.fst - xT yJ, w.snd - yJ)⟫_ℝ ≤ 0)
    (hxS : ∀ yL ∈ infeasibleYSet g X Y, xS yL ∈ X)
    (hKKT_S : ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL)) :
    minlpOptVal f g X Y = mpOptVal f g X Y xT alpha beta xiT etaT rho xS xiS etaS ∧
    (∀ z : JointSpace n p, IsMINLPOptimal f g X Y z →
      IsMPOptimal f g X Y xT alpha beta xiT etaT rho xS xiS etaS (z, f z)) ∧
    (∀ q : JointSpace n p × ℝ, IsMPOptimal f g X Y xT alpha beta xiT etaT rho xS xiS etaS q →
      q.1.snd ∈ feasibleYSet g X Y ∧
      IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT q.1.snd, q.1.snd)) ∧
      q.2 = f (WithLp.toLp 2 (xT q.1.snd, q.1.snd))) := by
  have hmem := fun {z} (hz : z ∈ minlpFeasibleSet g X Y) ↦
    mem_mpSet_of_mem_minlpFeasibleSet_of_cut hKKT_T hrho_cut hKKT_S hz
  have hproj : ∀ {yJ}, yJ ∈ feasibleYSet g X Y →
      WithLp.toLp 2 (xT yJ, yJ) ∈ minlpFeasibleSet g X Y := fun {yJ} hyJ ↦
    have hx := mem_nlpFeasibleSet_iff.1 (hxT yJ hyJ)
    mem_minlpFeasibleSet_iff.2 ⟨hx.1, (mem_feasibleYSet_iff.1 hyJ).1, hx.2⟩
  have hle_snd : ∀ q ∈ mpSet f g X Y xT alpha beta xiT etaT rho xS xiS etaS,
      q.1.snd ∈ feasibleYSet g X Y ∧ f (WithLp.toLp 2 (xT q.1.snd, q.1.snd)) ≤ q.2 := fun q hq ↦
    let ⟨hqy, hfeas⟩ := mem_feasMILPSet_of_mem_mpSet hX hxS hKKT_S hq
    ⟨hqy, le_snd_of_mem_feasMILPSet hX hfeas (mem_nlpFeasibleSet_iff.1 (hxT q.1.snd hqy)).1
      (hKKT_T q.1.snd hqy).choose_spec (hrho_pos q.1.snd hqy)⟩
  refine ⟨le_antisymm ?_ ?_, fun z hz ↦ isMPOptimal_iff.2 ⟨hmem (isMINLPOptimal_iff.1 hz).1,
      fun q hq ↦ ((isMINLPOptimal_iff.1 hz).2 (hproj (hle_snd q hq).1)).trans
        (hle_snd q hq).2⟩, fun q hq ↦ ?_⟩
  · rw [mpOptVal_def]; exact le_iInf₂_iff.2 fun q hq ↦
      (minlpOptVal_le f g X Y (hproj (hle_snd q hq).1)).trans
        (EReal.coe_le_coe_iff.2 (hle_snd q hq).2)
  · rw [le_minlpOptVal_iff]; intro z hz; rw [mpOptVal_def]; exact iInf₂_le _ (hmem hz)
  · obtain ⟨hqy, hle_q⟩ := hle_snd q (isMPOptimal_iff.1 hq).1; have hz₀ := hproj hqy
    exact ⟨hqy, isMINLPOptimal_iff.2 ⟨hz₀, fun w hw ↦ hle_q.trans ((isMPOptimal_iff.1 hq).2
      (hmem hw))⟩, le_antisymm ((isMPOptimal_iff.1 hq).2 (hmem hz₀)) hle_q⟩

/-- **Theorem 3.2** (`\label{th3.2}`, `\eqref{3.28-251030}`): equivalence between convex MINLP
`(P)` and the full MILP master program `(MP)` with parameter `rho = rhoParam`. -/
theorem thm_3_2 (hstand : IsMINLPStanding f g X Y) (hYfin : (intSubset Y).Finite)
    (hxT : ∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ))
    (hKKT_T : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ))
    (hrho : ∀ yJ ∈ feasibleYSet g X Y, rho yJ = rhoParam g X Y (xT yJ) yJ (xiT yJ) (etaT yJ))
    (hxS : ∀ yL ∈ infeasibleYSet g X Y, xS yL ∈ X)
    (hKKT_S : ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL)) :
    minlpOptVal f g X Y = mpOptVal f g X Y xT alpha beta xiT etaT rho xS xiS etaS ∧
    (∀ z : JointSpace n p, IsMINLPOptimal f g X Y z →
      IsMPOptimal f g X Y xT alpha beta xiT etaT rho xS xiS etaS (z, f z)) ∧
    (∀ q : JointSpace n p × ℝ, IsMPOptimal f g X Y xT alpha beta xiT etaT rho xS xiS etaS q →
      q.1.snd ∈ feasibleYSet g X Y ∧
      IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT q.1.snd, q.1.snd)) ∧
      q.2 = f (WithLp.toLp 2 (xT q.1.snd, q.1.snd))) :=
  have hxT_f := fun yJ hyJ ↦ (isNLPOptimal_iff.1 (hxT yJ hyJ)).1
  thm_3_2_of_rho_pos_cut hstand.convex_X hxT_f hKKT_T
    (fun yJ hyJ ↦ by rw [hrho yJ hyJ]; exact rhoParam_pos (hxT_f yJ hyJ))
    (fun _ hyJ _ hw i ↦ feasible_cut_le_of_rhoParam
      (isMINLPStanding_iff.1 hstand).2.2.2.2.2.2.1 hYfin hxT_f hKKT_T hrho hyJ hw i)
    hxS hKKT_S

/-! ### 2. Non-KKT Subgradient Counterexample (`Remark`, lines 826–828) -/

/-- **Remark (lines 826–828)**: non-KKT subgradients are insufficient for `(MP)` equivalence. -/
theorem remark_non_kkt_subgradient_insufficient :
    ∃ (f : JointSpace 1 1 → ℝ) (g : Fin 1 → JointSpace 1 1 → ℝ)
      (X Y : Set (EuclideanSpace ℝ (Fin 1)))
      (xT alpha beta xS : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xiT etaT xiS etaS : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (rho : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsMINLPStanding f g X Y ∧ HasMINLPSlater g X Y ∧ (intSubset Y).Finite ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ feasibleYSet g X Y ∧
      (∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ)) ∧
      (∀ yJ ∈ feasibleYSet g X Y,
        WithLp.toLp 2 (alpha yJ, beta yJ) ∈
          subdifferential (innerₗ (JointSpace 1 1)) (fun z ↦ (f z : EReal))
            (WithLp.toLp 2 (xT yJ, yJ))) ∧
      (∀ yJ ∈ feasibleYSet g X Y, ∀ i : Fin 1,
        WithLp.toLp 2 (xiT yJ i, etaT yJ i) ∈
          subdifferential (innerₗ (JointSpace 1 1)) (fun z ↦ (g i z : EReal))
            (WithLp.toLp 2 (xT yJ, yJ))) ∧
      ¬ (∃ lam : Fin 1 → ℝ, IsFeasibleKKT f g X (xT 0) 0 lam
          (alpha 0) (beta 0) (xiT 0) (etaT 0)) ∧
      (∀ yJ ∈ feasibleYSet g X Y, rho yJ = rhoParam g X Y (xT yJ) yJ (xiT yJ) (etaT yJ)) ∧
      (∀ yL ∈ infeasibleYSet g X Y, xS yL ∈ X ∧
        ∃ lam : Fin 1 → ℝ, IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL)) ∧
      mpOptVal f g X Y xT alpha beta xiT etaT rho xS xiS etaS < minlpOptVal f g X Y := by
  let f : JointSpace 1 1 → ℝ := fun z ↦ |z.fst 0|
  let g : Fin 1 → JointSpace 1 1 → ℝ := fun _ z ↦ 1 * z.fst 0 + 0 * z.snd 0 + (-1)
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Icc (0 : ℝ) 0}
  let one1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let rho := fun yJ ↦ rhoParam g X Y 0 yJ (fun _ ↦ one1) (fun _ ↦ 0)
  have hg_aff := affine1_props 1 0 (-1)
  have hX_pb := icc1_poly_bd (-1) 1; have hY_pb := icc1_poly_bd 0 0
  have hY0 : ∀ y ∈ intSubset Y, y = 0 := fun y hy ↦ PiLp.ext fun i ↦ by
    fin_cases i; simp; linarith [(mem_intSubset_iff.1 hy).1.1, (mem_intSubset_iff.1 hy).1.2]
  have h0_intY : (0 : EuclideanSpace ℝ (Fin 1)) ∈ intSubset Y :=
    mem_intSubset_iff.2 ⟨by simp [Y], isIntegralVec_iff.2 fun _ ↦ ⟨0, by simp⟩⟩
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 1)) ∈ nlpFeasibleSet g X 0 :=
    mem_nlpFeasibleSet_iff.2 ⟨by simp [X], fun _ ↦ by simp [g]⟩
  have hS_not : ∀ y, y ∉ infeasibleYSet g X Y := fun y hy ↦ (mem_infeasibleYSet_iff.1 hy).2
    ⟨0, by rw [hY0 y (mem_infeasibleYSet_iff.1 hy).1]; exact h0_feas⟩
  refine ⟨f, g, X, Y, (fun _ ↦ 0), (fun _ ↦ one1), (fun _ ↦ 0), (fun _ ↦ 0),
    (fun _ _ ↦ one1), (fun _ _ ↦ 0), (fun _ _ ↦ 0), (fun _ _ ↦ 0), rho,
    isMINLPStanding_iff.2 ⟨⟨convex_univ, fun z₁ _ z₂ _ a b ha hb _ ↦ by
        change |a * z₁.fst 0 + b * z₂.fst 0| ≤ a * |z₁.fst 0| + b * |z₂.fst 0|
        exact (abs_add_le _ _).trans_eq
          (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩,
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst).abs,
      fun _ ↦ hg_aff.1, fun _ ↦ hg_aff.2.1, hX_pb.1, ⟨0, by simp [X]⟩, hX_pb.2, hY_pb.1⟩,
    hasMINLPSlater_iff.2 fun _ _ ↦ hasSlaterCondition_iff.2 ⟨0, by simp [X], fun _ ↦ by simp [g]⟩,
    (Set.finite_singleton 0).subset (fun y hy ↦ hY0 y hy),
    mem_feasibleYSet_iff.2 ⟨h0_intY, ⟨0, h0_feas⟩⟩, fun y hy ↦ by
      rw [hY0 y (mem_feasibleYSet_iff.1 hy).1]; exact isNLPOptimal_iff.2 ⟨h0_feas, fun x _ ↦ by
        simp [f]⟩,
    fun _ _ ↦ (mem_subdifferential_coe_iff _ _).2 fun z ↦ by
      rw [innerₗ_apply_apply, WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
      simpa [f, one1] using le_abs_self (z.fst 0),
    (fun _ _ _ ↦ hg_aff.2.2 _), ?_, fun _ _ ↦ rfl, fun _ hyL ↦ False.elim (hS_not _ hyL), ?_⟩
  · rintro ⟨lam, hKKT⟩; obtain ⟨_, hcompl, hnorm, _⟩ := isFeasibleKKT_iff.1 hKKT
    have hlam0 : lam 0 = 0 := by have h0 := hcompl 0; simp [g] at h0; linarith
    have hle := (mem_normalCone_iff.1 (by simpa [Fin.sum_univ_one, hlam0] using hnorm :
      -one1 ∈ normalCone X 0)).2 (-one1) (by simp [X, one1])
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial] at hle
    have hone0 : one1 0 = 1 := rfl; simp only [sub_zero, PiLp.neg_apply, hone0] at hle; linarith
  · have hrho_pos : 0 < rho 0 := rhoParam_pos h0_feas
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by norm_num :
        (-1 : ℝ) < 0)) (le_minlpOptVal_iff.2 fun z _ ↦ EReal.coe_le_coe_iff.2 (by simp [f])))
    rw [mpOptVal_def]; refine iInf₂_le (WithLp.toLp 2 (-one1, (0 : EuclideanSpace ℝ (Fin 1))),
      (-1 : ℝ)) (mem_mpSet_iff.2 ⟨by simp [X, one1], h0_intY, fun yJ hyJ ↦ by
          rw [hY0 yJ (mem_feasibleYSet_iff.1 hyJ).1, WithLp.prod_inner_apply, PiLp.inner_apply,
            PiLp.inner_apply]; simp [f, one1],
        fun yJ hyJ _ ↦ by
          rw [hY0 yJ (mem_feasibleYSet_iff.1 hyJ).1, WithLp.prod_inner_apply, PiLp.inner_apply,
            PiLp.inner_apply]; simp [g, one1]; linarith,
        fun _ hyL ↦ False.elim (hS_not _ hyL)⟩)

/-! ### 3. Relaxed Master Program `MP(T^k, S^k)` (`\eqref{4.1a}`) and Theorem 3.3 -/

/-- Optimality predicate for `(x, y, θ)` in `MP(T^k, S^k)` (`\eqref{4.1a}`). -/
def IsRelaxedMPOptimal {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (Tk Sk : Finset (EuclideanSpace ℝ (Fin p)))
    (xT alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ)
    (xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (q : JointSpace n p × ℝ) : Prop :=
  q ∈ relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS ∧
    IsMinOn Prod.snd (relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS) q

section RelaxedVars
variable {Tk Sk : Finset (EuclideanSpace ℝ (Fin p))}

lemma isRelaxedMPOptimal_def (q : JointSpace n p × ℝ) :
    IsRelaxedMPOptimal f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS q ↔
      q ∈ relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS ∧
        IsMinOn Prod.snd (relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS) q :=
  Iff.rfl

@[simp]
lemma isRelaxedMPOptimal_iff {q : JointSpace n p × ℝ} :
    IsRelaxedMPOptimal f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS q ↔
      q ∈ relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS ∧
        IsMinOn Prod.snd (relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS) q :=
  Iff.rfl

/-- **Non-repetition claim in Theorem 3.3 (lines 956–976)**: `q ∈ relaxedMPSet ... Tk Sk ...`
implies `q.1.snd ∉ Tk ∧ q.1.snd ∉ Sk` for any `rho yJ > 0`. -/
theorem not_mem_union_of_mem_relaxedMPSet (hX : Convex ℝ X)
    (hSk_sub : (Sk : Set (EuclideanSpace ℝ (Fin p))) ⊆ infeasibleYSet g X Y)
    (hxT : ∀ yJ ∈ Tk, xT yJ ∈ X)
    (hKKT_T : ∀ yJ ∈ Tk, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ))
    (hrho : ∀ yJ ∈ Tk, 0 < rho yJ) (hxS : ∀ yL ∈ Sk, xS yL ∈ X)
    (hKKT_S : ∀ yL ∈ Sk, ∃ lam : Fin m → ℝ, IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL))
    {q : JointSpace n p × ℝ}
    (hq : q ∈ relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS) :
    q.1.snd ∉ Tk ∧ q.1.snd ∉ Sk := by
  obtain ⟨hqX, _, hlt_ubd, hobj, hconT, hconS⟩ := mem_relaxedMPSet_iff.1 hq
  refine ⟨fun hyT ↦ ?_, fun hyS ↦ absurd rfl (prop_3_3 hX (hSk_sub hyS) (hxS q.1.snd hyS)
    (hKKT_S q.1.snd hyS).choose_spec hqX (hconS q.1.snd hyS))⟩
  have hnn := prop_3_1_joint hX (hxT q.1.snd hyT) (hKKT_T q.1.snd hyT).choose_spec
    (hrho q.1.snd hyT) hqX (fun i ↦ by simpa [sub_self] using hconT q.1.snd hyT i)
  have hobj_y : f (WithLp.toLp 2 (xT q.1.snd, q.1.snd)) + ⟪WithLp.toLp 2 (alpha q.1.snd,
      beta q.1.snd), WithLp.toLp 2 (q.1.fst - xT q.1.snd, (0 : EuclideanSpace ℝ (Fin p)))⟫_ℝ ≤
      q.2 := by simpa [sub_self] using hobj q.1.snd hyT
  linarith [lt_ubdVal_iff.1 hlt_ubd q.1.snd hyT]

private lemma continuous_inner_sub_pair {n p : ℕ} (v1 : EuclideanSpace ℝ (Fin n))
    (v2 : EuclideanSpace ℝ (Fin p)) (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin p)) : Continuous (fun z : JointSpace n p ↦
      ⟪WithLp.toLp 2 (v1, v2), WithLp.toLp 2 (z.fst - x₀, z.snd - y₀)⟫_ℝ) := by
  rw [show (fun z : JointSpace n p ↦ ⟪WithLp.toLp 2 (v1, v2),
      WithLp.toLp 2 (z.fst - x₀, z.snd - y₀)⟫_ℝ) = fun z ↦ ⟪WithLp.toLp 2 (v1, v2),
      z - WithLp.toLp 2 (x₀, y₀)⟫_ℝ from funext fun z ↦ by rw [sub_toLp_pair]]
  exact continuous_const.inner (continuous_id.sub continuous_const)

/-- Whenever `T^k` is nonempty and `MP(T^k, S^k)` is feasible over compact `X` and finite
`Y ∩ ℤ^p`, `MP(T^k, S^k)` attains its minimum despite the strict constraint `θ < UBD^k`. -/
theorem exists_isRelaxedMPOptimal_of_nonempty (hX_comp : IsCompact X)
    (hYfin : (intSubset Y).Finite) (hTk_ne : Tk.Nonempty)
    (hne : (relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS).Nonempty) :
    ∃ q : JointSpace n p × ℝ,
      IsRelaxedMPOptimal f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS q := by
  classical
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))
  have hS₀ : e.symm '' (X ×ˢ intSubset Y) =
      {z : JointSpace n p | z.fst ∈ X ∧ z.snd ∈ intSubset Y} := Set.ext fun z ↦
    ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨(z.fst, z.snd), h, e.symm_apply_apply z⟩⟩
  let K : Set (JointSpace n p) := {z : JointSpace n p | z.fst ∈ X ∧ z.snd ∈ intSubset Y} ∩
    ((⋂ yJ ∈ Tk, ⋂ i : Fin m, {z : JointSpace n p | g i (WithLp.toLp 2 (xT yJ, yJ)) +
      rho yJ * ⟪WithLp.toLp 2 (xiT yJ i, etaT yJ i),
        WithLp.toLp 2 (z.fst - xT yJ, z.snd - yJ)⟫_ℝ ≤ 0}) ∩
     (⋂ yL ∈ Sk, ⋂ i : Fin m, {z : JointSpace n p | g i (WithLp.toLp 2 (xS yL, yL)) +
      ⟪WithLp.toLp 2 (xiS yL i, etaS yL i), WithLp.toLp 2 (z.fst - xS yL, z.snd - yL)⟫_ℝ ≤ 0}))
  let thetaFn : JointSpace n p → ℝ := fun z ↦ Tk.sup' hTk_ne fun yJ ↦
    f (WithLp.toLp 2 (xT yJ, yJ)) +
      ⟪WithLp.toLp 2 (alpha yJ, beta yJ), WithLp.toLp 2 (z.fst - xT yJ, z.snd - yJ)⟫_ℝ
  obtain ⟨q₀, hq₀⟩ := hne; have hq₀_m := mem_relaxedMPSet_iff.1 hq₀
  have hq₀_K : q₀.1 ∈ K := by
    simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨⟨hq₀_m.1, hq₀_m.2.1⟩, hq₀_m.2.2.2.2.1, hq₀_m.2.2.2.2.2⟩
  obtain ⟨zStar, hzStar_K, hzStar_min⟩ :=
    ((hS₀ ▸ (hX_comp.prod hYfin.isCompact).image e.symm.continuous).inter_right
      ((isClosed_biInter fun yJ _ ↦ isClosed_iInter fun i ↦ isClosed_le (continuous_const.add
        (continuous_const.mul (continuous_inner_sub_pair (xiT yJ i) (etaT yJ i) (xT yJ) yJ)))
        continuous_const).inter
      (isClosed_biInter fun yL _ ↦ isClosed_iInter fun i ↦ isClosed_le (continuous_const.add
        (continuous_inner_sub_pair (xiS yL i) (etaS yL i) (xS yL) yL))
        continuous_const))).exists_isMinOn ⟨q₀.1, hq₀_K⟩ (continuous_finset_sup' hTk_ne
      fun yJ _ ↦ continuous_const.add (continuous_inner_sub_pair
        (alpha yJ) (beta yJ) (xT yJ) yJ)).continuousOn
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hzStar_K
  refine ⟨(zStar, thetaFn zStar), isRelaxedMPOptimal_iff.2 ⟨mem_relaxedMPSet_iff.2 ⟨hzStar_K.1.1,
      hzStar_K.1.2, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 ((hzStar_min hq₀_K).trans
        (Finset.sup'_le hTk_ne _ fun yJ hyJ ↦ hq₀_m.2.2.2.1 yJ hyJ))) hq₀_m.2.2.1,
      fun yJ hyJ ↦ Finset.le_sup' (fun yJ ↦ f (WithLp.toLp 2 (xT yJ, yJ)) +
        ⟪WithLp.toLp 2 (alpha yJ, beta yJ),
          WithLp.toLp 2 (zStar.fst - xT yJ, zStar.snd - yJ)⟫_ℝ) hyJ,
      hzStar_K.2.1, hzStar_K.2.2⟩, fun q hq ↦ have hm := mem_relaxedMPSet_iff.1 hq; (hzStar_min
    (by simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨⟨hm.1, hm.2.1⟩, hm.2.2.2.2.1, hm.2.2.2.2.2⟩)).trans
      (Finset.sup'_le hTk_ne _ fun yJ hyJ ↦ hm.2.2.2.1 yJ hyJ)⟩⟩

/-- General version of `mem_relaxedMPSet_of_lt_ubdVal` on `(T^k, S^k)` for cut-valid `rho`. -/
theorem mem_relaxedMPSet_of_lt_ubdVal_of_cut
    (hKKT_T : ∀ yJ ∈ Tk, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ))
    (hrho_cut : ∀ yJ ∈ Tk, ∀ w ∈ minlpFeasibleSet g X Y, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xT yJ, yJ)) + rho yJ * ⟪WithLp.toLp 2 (xiT yJ i, etaT yJ i),
        WithLp.toLp 2 (w.fst - xT yJ, w.snd - yJ)⟫_ℝ ≤ 0)
    (hKKT_S : ∀ yL ∈ Sk, ∃ lam : Fin m → ℝ, IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL))
    {z : JointSpace n p} (hz : z ∈ minlpFeasibleSet g X Y)
    (hlt : (f z : EReal) < ubdVal f xT Tk) :
    (z, f z) ∈ relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS :=
  have hzm := mem_minlpFeasibleSet_iff.1 hz
  mem_relaxedMPSet_iff.2 ⟨hzm.1, hzm.2.1, hlt, fun yJ hyJ ↦
    obj_cut_le_of_subdiff (isFeasibleKKT_iff.1 (hKKT_T yJ hyJ).choose_spec).2.2.2.1 z,
    fun yJ hyJ i ↦ hrho_cut yJ hyJ z hz i,
    fun yL hyL i ↦ infeasible_cut_le_of_isInfeasibleKKT (hKKT_S yL hyL).choose_spec hz i⟩

/-- Any feasible point `z` of `(P)` strictly below `UBD^k` belongs to `MP(T^k, S^k)` under
`rho = rhoParam`. -/
theorem mem_relaxedMPSet_of_lt_ubdVal (hstand : IsMINLPStanding f g X Y)
    (hYfin : (intSubset Y).Finite)
    (hTk_sub : (Tk : Set (EuclideanSpace ℝ (Fin p))) ⊆ feasibleYSet g X Y)
    (hSk_sub : (Sk : Set (EuclideanSpace ℝ (Fin p))) ⊆ infeasibleYSet g X Y)
    (hxT : ∀ yJ ∈ feasibleYSet g X Y, xT yJ ∈ nlpFeasibleSet g X yJ)
    (hKKT_T : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ))
    (hrho : ∀ yJ ∈ feasibleYSet g X Y, rho yJ = rhoParam g X Y (xT yJ) yJ (xiT yJ) (etaT yJ))
    (hKKT_S : ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL))
    {z : JointSpace n p} (hz : z ∈ minlpFeasibleSet g X Y)
    (hlt : (f z : EReal) < ubdVal f xT Tk) :
    (z, f z) ∈ relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS :=
  mem_relaxedMPSet_of_lt_ubdVal_of_cut (fun yJ hyJ ↦ hKKT_T yJ (hTk_sub hyJ))
    (fun _ hyJ _ hw i ↦ feasible_cut_le_of_rhoParam
      (isMINLPStanding_iff.1 hstand).2.2.2.2.2.2.1 hYfin hxT hKKT_T hrho (hTk_sub hyJ) hw i)
    (fun yL hyL ↦ hKKT_S yL (hSk_sub hyL)) hz hlt

/-- General dichotomy at termination (`MP(T^k, S^k) = ∅`) for any cut-valid scaling `rho`. -/
theorem thm_3_3_dichotomy_of_cut
    (hTk_sub : (Tk : Set (EuclideanSpace ℝ (Fin p))) ⊆ feasibleYSet g X Y)
    (hxT : ∀ yJ ∈ Tk, xT yJ ∈ nlpFeasibleSet g X yJ)
    (hKKT_T : ∀ yJ ∈ Tk, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ))
    (hrho_cut : ∀ yJ ∈ Tk, ∀ w ∈ minlpFeasibleSet g X Y, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xT yJ, yJ)) + rho yJ * ⟪WithLp.toLp 2 (xiT yJ i, etaT yJ i),
        WithLp.toLp 2 (w.fst - xT yJ, w.snd - yJ)⟫_ℝ ≤ 0)
    (hKKT_S : ∀ yL ∈ Sk, ∃ lam : Fin m → ℝ, IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL))
    (hempty : relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS = ∅) :
    (Tk = ∅ ∧ minlpFeasibleSet g X Y = ∅) ∨
      (Tk.Nonempty ∧ ∃ yStar ∈ Tk,
        IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT yStar, yStar)) ∧
        ubdVal f xT Tk = minlpOptVal f g X Y) := by
  by_cases hTk_ne : Tk.Nonempty
  · right; obtain ⟨yStar, hyStar, hyStar_min⟩ :=
      Tk.exists_min_image (fun yJ ↦ f (WithLp.toLp 2 (xT yJ, yJ))) hTk_ne
    have hxStar := mem_nlpFeasibleSet_iff.1 (hxT yStar hyStar)
    have hubd_eq : ubdVal f xT Tk = (f (WithLp.toLp 2 (xT yStar, yStar)) : EReal) :=
      le_antisymm (ubdVal_le f xT hyStar) (by
        rw [ubdVal_def]
        exact le_iInf₂_iff.2 fun yJ hyJ ↦ EReal.coe_le_coe_iff.2 (hyStar_min yJ hyJ))
    have hzStar_opt : IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT yStar, yStar)) :=
      isMINLPOptimal_iff.2 ⟨mem_minlpFeasibleSet_iff.2 ⟨hxStar.1,
        (mem_feasibleYSet_iff.1 (hTk_sub hyStar)).1, hxStar.2⟩, fun z hz ↦ by_contra fun hlt ↦
        Set.notMem_empty _ (hempty ▸ mem_relaxedMPSet_of_lt_ubdVal_of_cut hKKT_T hrho_cut hKKT_S
          hz (hubd_eq ▸ EReal.coe_lt_coe_iff.2 (not_le.1 hlt)))⟩
    exact ⟨hTk_ne, yStar, hyStar, hzStar_opt,
      hubd_eq.trans (minlpOptVal_eq_coe_of_isMINLPOptimal hzStar_opt).symm⟩
  · left; rw [Finset.not_nonempty_iff_eq_empty] at hTk_ne
    exact ⟨hTk_ne, Set.eq_empty_iff_forall_notMem.2 fun z hz ↦ Set.notMem_empty _ (hempty ▸
      mem_relaxedMPSet_of_lt_ubdVal_of_cut hKKT_T hrho_cut hKKT_S hz
        (by rw [hTk_ne, ubdVal_empty]; exact EReal.coe_lt_top _))⟩

/-- **Dichotomy at termination of Algorithm 1** (`\label{th3.3}`, lines 978–987) under
`rho = rhoParam`. -/
theorem thm_3_3_dichotomy (hstand : IsMINLPStanding f g X Y) (hYfin : (intSubset Y).Finite)
    (hTk_sub : (Tk : Set (EuclideanSpace ℝ (Fin p))) ⊆ feasibleYSet g X Y)
    (hSk_sub : (Sk : Set (EuclideanSpace ℝ (Fin p))) ⊆ infeasibleYSet g X Y)
    (hxT : ∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ))
    (hKKT_T : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ))
    (hrho : ∀ yJ ∈ feasibleYSet g X Y, rho yJ = rhoParam g X Y (xT yJ) yJ (xiT yJ) (etaT yJ))
    (hKKT_S : ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL))
    (hempty : relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS = ∅) :
    (Tk = ∅ ∧ minlpFeasibleSet g X Y = ∅) ∨
      (Tk.Nonempty ∧ ∃ yStar ∈ Tk,
        IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT yStar, yStar)) ∧
        ubdVal f xT Tk = minlpOptVal f g X Y) :=
  have hxT_f := fun yJ hyJ ↦ (isNLPOptimal_iff.1 (hxT yJ hyJ)).1
  thm_3_3_dichotomy_of_cut hTk_sub (fun yJ hyJ ↦ hxT_f yJ (hTk_sub hyJ))
    (fun yJ hyJ ↦ hKKT_T yJ (hTk_sub hyJ))
    (fun _ hyJ _ hw i ↦ feasible_cut_le_of_rhoParam
      (isMINLPStanding_iff.1 hstand).2.2.2.2.2.2.1 hYfin hxT_f hKKT_T hrho (hTk_sub hyJ) hw i)
    (fun yL hyL ↦ hKKT_S yL (hSk_sub hyL)) hempty

end RelaxedVars

/-- Single iteration transition `(Tk, Sk) ↦ (Tk', Sk', y')` of Algorithm 1 (lines 914–946). -/
structure Alg1Step {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ)
    (xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (Tk Sk Tk' Sk' : Finset (EuclideanSpace ℝ (Fin p)))
    (y' : EuclideanSpace ℝ (Fin p)) : Prop where
  step_nonempty :
    (relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS).Nonempty →
      ∃ q ∈ relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS,
        (Tk.Nonempty →
          IsRelaxedMPOptimal f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS q) ∧
        y' = q.1.snd ∧
        ((y' ∈ feasibleYSet g X Y ∧ Tk' = insert y' Tk ∧ Sk' = Sk) ∨
         (y' ∈ infeasibleYSet g X Y ∧ Tk' = Tk ∧ Sk' = insert y' Sk))
  step_empty :
    relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS = ∅ → Tk' = Tk ∧ Sk' = Sk

/-- Full execution sequence `(T^k, S^k, y^k)_{k ∈ ℕ}` of Algorithm 1 starting from `T⁰ = ∅`,
`S⁰ = ∅`, and `y⁰ ∈ Y ∩ ℤ^p`. -/
structure Alg1Run {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ)
    (xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)) where
  /-- Feasible integer iterate history `T^k`. -/
  Tk : ℕ → Finset (EuclideanSpace ℝ (Fin p))
  /-- Infeasible integer iterate history `S^k`. -/
  Sk : ℕ → Finset (EuclideanSpace ℝ (Fin p))
  /-- Generated integer iterate sequence `y^k`. -/
  ySeq : ℕ → EuclideanSpace ℝ (Fin p)
  init_Tk : Tk 0 = ∅
  init_Sk : Sk 0 = ∅
  init_y : ySeq 0 ∈ intSubset Y
  step : ∀ k : ℕ, Alg1Step f g X Y xT alpha beta xiT etaT rho xS xiS etaS
    (Tk k) (Sk k) (Tk (k + 1)) (Sk (k + 1)) (ySeq (k + 1))

/-- Existence of an Algorithm 1 execution sequence whenever `X` is compact, `Y ∩ ℤ^p` is finite
and nonempty, and arbitrary oracle data are provided. -/
theorem exists_alg1Run {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (hX_comp : IsCompact X) (hYfin : (intSubset Y).Finite) (hYne : (intSubset Y).Nonempty)
    (xT alpha : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xiT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaT : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
    (rho : EuclideanSpace ℝ (Fin p) → ℝ)
    (xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
    (etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p)) :
    Nonempty (Alg1Run f g X Y xT alpha beta xiT etaT rho xS xiS etaS) := by
  classical
  obtain ⟨y₀, hy₀⟩ := hYne
  let pick (Tk Sk : Finset (EuclideanSpace ℝ (Fin p)))
      (h : (relaxedMPSet f g X Y Tk Sk xT alpha beta xiT etaT rho xS xiS etaS).Nonempty) :=
    if hT : Tk.Nonempty then
      Classical.choose (exists_isRelaxedMPOptimal_of_nonempty hX_comp hYfin hT h) else h.some
  let stepFn (s : Finset (EuclideanSpace ℝ (Fin p)) × Finset (EuclideanSpace ℝ (Fin p)) ×
      EuclideanSpace ℝ (Fin p)) :=
    if hne : (relaxedMPSet f g X Y s.1 s.2.1 xT alpha beta xiT etaT rho xS xiS etaS).Nonempty
    then let q := pick s.1 s.2.1 hne
      if q.1.snd ∈ feasibleYSet g X Y then (insert q.1.snd s.1, s.2.1, q.1.snd)
      else (s.1, insert q.1.snd s.2.1, q.1.snd)
    else s
  let seq : ℕ → Finset (EuclideanSpace ℝ (Fin p)) × Finset (EuclideanSpace ℝ (Fin p)) ×
      EuclideanSpace ℝ (Fin p) := Nat.rec (∅, ∅, y₀) fun _ ↦ stepFn
  refine ⟨⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2, rfl, rfl, hy₀,
    fun k ↦ ⟨fun hne ↦ ?_, fun hempty ↦ by
      have hnot := Set.not_nonempty_iff_eq_empty.2 hempty
      have hs : seq (k + 1) = seq k := by
        change stepFn (seq k) = _; dsimp [stepFn]; split_ifs; rfl
      exact ⟨congrArg Prod.fst hs, congrArg (Prod.fst ∘ Prod.snd) hs⟩⟩⟩⟩
  let q := pick (seq k).1 (seq k).2.1 hne
  have hq_mem : q ∈ relaxedMPSet f g X Y (seq k).1 (seq k).2.1
      xT alpha beta xiT etaT rho xS xiS etaS := by
    dsimp only [q, pick]; split_ifs with hT
    exacts [(Classical.choose_spec
      (exists_isRelaxedMPOptimal_of_nonempty hX_comp hYfin hT hne)).1, hne.some_mem]
  have hstep : seq (k + 1) = if q.1.snd ∈ feasibleYSet g X Y then (insert q.1.snd (seq k).1,
      (seq k).2.1, q.1.snd) else ((seq k).1, insert q.1.snd (seq k).2.1, q.1.snd) := by
    change stepFn (seq k) = _; dsimp only [stepFn, q]; split_ifs <;> rfl
  refine ⟨q, hq_mem, ?_, by rw [hstep]; split_ifs <;> rfl, ?_⟩
  · intro hT; dsimp only [q, pick]; split_ifs
    exact Classical.choose_spec (exists_isRelaxedMPOptimal_of_nonempty hX_comp hYfin hT hne)
  · by_cases hyT : q.1.snd ∈ feasibleYSet g X Y <;> rw [hstep] <;> split_ifs
    · exact Or.inl ⟨hyT, rfl, rfl⟩
    · exact Or.inr ⟨(feasibleYSet_union_infeasibleYSet g X Y ▸
        (mem_relaxedMPSet_iff.1 hq_mem).2.1).resolve_left hyT, rfl, rfl⟩

private lemma alg1Run_subsets
    (run : Alg1Run f g X Y xT alpha beta xiT etaT rho xS xiS etaS) (k : ℕ) :
    ((run.Tk k : Set (EuclideanSpace ℝ (Fin p))) ⊆ feasibleYSet g X Y) ∧
    ((run.Sk k : Set (EuclideanSpace ℝ (Fin p))) ⊆ infeasibleYSet g X Y) := by
  induction k with
  | zero => simp [run.init_Tk, run.init_Sk]
  | succ k ih =>
    by_cases hne : (relaxedMPSet f g X Y (run.Tk k) (run.Sk k)
        xT alpha beta xiT etaT rho xS xiS etaS).Nonempty
    · rcases ((run.step k).step_nonempty hne).choose_spec.2.2.2 with ⟨h, hT, hS⟩ | ⟨h, hT, hS⟩ <;>
        rw [hT, hS, Finset.coe_insert]
      exacts [⟨Set.insert_subset h ih.1, ih.2⟩, ⟨ih.1, Set.insert_subset h ih.2⟩]
    · obtain ⟨hT, hS⟩ := (run.step k).step_empty (Set.not_nonempty_iff_eq_empty.1 hne)
      rwa [hT, hS]

/-- General finite termination theorem for Algorithm 1 under any positive cut-valid scaling `rho`.
-/
theorem thm_3_3_finite_termination_of_rho_pos_cut (hX : Convex ℝ X)
    (hYfin : (intSubset Y).Finite)
    (hxT : ∀ yJ ∈ feasibleYSet g X Y, xT yJ ∈ nlpFeasibleSet g X yJ)
    (hKKT_T : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ))
    (hrho_pos : ∀ yJ ∈ feasibleYSet g X Y, 0 < rho yJ)
    (hrho_cut : ∀ yJ ∈ feasibleYSet g X Y, ∀ w ∈ minlpFeasibleSet g X Y, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xT yJ, yJ)) + rho yJ * ⟪WithLp.toLp 2 (xiT yJ i, etaT yJ i),
        WithLp.toLp 2 (w.fst - xT yJ, w.snd - yJ)⟫_ℝ ≤ 0)
    (hxS : ∀ yL ∈ infeasibleYSet g X Y, xS yL ∈ X)
    (hKKT_S : ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL))
    (run : Alg1Run f g X Y xT alpha beta xiT etaT rho xS xiS etaS) :
    ∃ K : ℕ,
      relaxedMPSet f g X Y (run.Tk K) (run.Sk K) xT alpha beta xiT etaT rho xS xiS etaS = ∅ ∧
      ((run.Tk K = ∅ ∧ minlpFeasibleSet g X Y = ∅) ∨
       (∃ yStar ∈ run.Tk K, IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT yStar, yStar)))) := by
  classical
  have hcard : ∀ k : ℕ, (∀ j < k, (relaxedMPSet f g X Y (run.Tk j) (run.Sk j)
        xT alpha beta xiT etaT rho xS xiS etaS).Nonempty) → (run.Tk k ∪ run.Sk k).card = k := by
    intro k; induction k with
    | zero => intro _; simp [run.init_Tk, run.init_Sk]
    | succ k ih =>
      intro hall
      obtain ⟨_, hq, _, hy', hbr⟩ := (run.step k).step_nonempty (hall k (Nat.lt_succ_self k))
      have hsub := alg1Run_subsets run k
      have hnot := not_mem_union_of_mem_relaxedMPSet hX hsub.2
        (fun yJ hyJ ↦ (mem_nlpFeasibleSet_iff.1 (hxT yJ (hsub.1 hyJ))).1)
        (fun yJ hyJ ↦ hKKT_T yJ (hsub.1 hyJ)) (fun yJ hyJ ↦ hrho_pos yJ (hsub.1 hyJ))
        (fun yL hyL ↦ hxS yL (hsub.2 hyL)) (fun yL hyL ↦ hKKT_S yL (hsub.2 hyL)) hq
      have hu : run.Tk (k + 1) ∪ run.Sk (k + 1) = insert (run.ySeq (k + 1))
          (run.Tk k ∪ run.Sk k) := by
        rcases hbr with ⟨_, hT, hS⟩ | ⟨_, hT, hS⟩ <;>
          [rw [hT, hS, Finset.insert_union]; rw [hT, hS, Finset.union_insert]]
      rw [hu, Finset.card_insert_of_notMem (by rw [Finset.mem_union, not_or]; rwa [hy']),
        ih fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)]
  obtain ⟨K, -, hK_empty⟩ : ∃ K < hYfin.toFinset.card + 1, relaxedMPSet f g X Y
      (run.Tk K) (run.Sk K) xT alpha beta xiT etaT rho xS xiS etaS = ∅ := by
    by_contra hall; push Not at hall; have hsubN := alg1Run_subsets run (hYfin.toFinset.card + 1)
    have hle := Finset.card_le_card (fun y hy ↦ hYfin.mem_toFinset.2 ((Finset.mem_union.1 hy).elim
      (fun h ↦ (mem_feasibleYSet_iff.1 (hsubN.1 h)).1)
      (fun h ↦ (mem_infeasibleYSet_iff.1 (hsubN.2 h)).1)))
    have hN := hcard (hYfin.toFinset.card + 1) hall; omega
  have hsubK := alg1Run_subsets run K
  exact ⟨K, hK_empty, (thm_3_3_dichotomy_of_cut hsubK.1 (fun yJ hyJ ↦ hxT yJ (hsubK.1 hyJ))
    (fun yJ hyJ ↦ hKKT_T yJ (hsubK.1 hyJ)) (fun yJ hyJ w hw i ↦ hrho_cut yJ (hsubK.1 hyJ) w hw i)
    (fun yL hyL ↦ hKKT_S yL (hsubK.2 hyL)) hK_empty).elim Or.inl
      fun ⟨_, yStar, hyStar, hopt, _⟩ ↦ Or.inr ⟨yStar, hyStar, hopt⟩⟩

/-- **Theorem 3.3** (`\label{th3.3}`, lines 950–987): finite termination of Algorithm 1 when
`Y ∩ ℤ^p` is finite and `rho = rhoParam`. -/
theorem thm_3_3_finite_termination (hstand : IsMINLPStanding f g X Y)
    (hYfin : (intSubset Y).Finite)
    (hxT : ∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ))
    (hKKT_T : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ))
    (hrho : ∀ yJ ∈ feasibleYSet g X Y, rho yJ = rhoParam g X Y (xT yJ) yJ (xiT yJ) (etaT yJ))
    (hxS : ∀ yL ∈ infeasibleYSet g X Y, xS yL ∈ X)
    (hKKT_S : ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL))
    (run : Alg1Run f g X Y xT alpha beta xiT etaT rho xS xiS etaS) :
    ∃ K : ℕ,
      relaxedMPSet f g X Y (run.Tk K) (run.Sk K) xT alpha beta xiT etaT rho xS xiS etaS = ∅ ∧
      ((run.Tk K = ∅ ∧ minlpFeasibleSet g X Y = ∅) ∨
       (∃ yStar ∈ run.Tk K, IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT yStar, yStar)))) :=
  have hxT_f := fun yJ hyJ ↦ (isNLPOptimal_iff.1 (hxT yJ hyJ)).1
  thm_3_3_finite_termination_of_rho_pos_cut hstand.convex_X hYfin hxT_f hKKT_T
    (fun yJ hyJ ↦ by rw [hrho yJ hyJ]; exact rhoParam_pos (hxT_f yJ hyJ))
    (fun _ hyJ _ hw i ↦ feasible_cut_le_of_rhoParam
      (isMINLPStanding_iff.1 hstand).2.2.2.2.2.2.1 hYfin hxT_f hKKT_T hrho hyJ hw i)
    hxS hKKT_S run

end MasterVars

/-! ### 4. Erratum Witness: Unboundedness of `MP(∅, S^k)` (`\eqref{4.1a}` line 899) -/

/-- **Erratum witness (`\eqref{4.1a}` line 899)**: when `T^k = ∅`, `MP(∅, S^k)` is unbounded below
even for a feasible convex MINLP satisfying Slater's condition `(A1)`. -/
theorem erratum_empty_Tk_relaxedMPSet_unbounded :
    ∃ (f : JointSpace 1 1 → ℝ) (g : Fin 1 → JointSpace 1 1 → ℝ)
      (X Y : Set (EuclideanSpace ℝ (Fin 1)))
      (xT alpha beta xS : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xiT etaT xiS etaS : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (rho : EuclideanSpace ℝ (Fin 1) → ℝ) (yOne : EuclideanSpace ℝ (Fin 1)),
      IsMINLPStanding f g X Y ∧ HasMINLPSlater g X Y ∧ (intSubset Y).Finite ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ infeasibleYSet g X Y ∧
      WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 1)), yOne) ∈ minlpFeasibleSet g X Y ∧
      (∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ) ∧
        ∃ lam : Fin 1 → ℝ,
          IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ)) ∧
      (∀ yJ ∈ feasibleYSet g X Y, rho yJ = rhoParam g X Y (xT yJ) yJ (xiT yJ) (etaT yJ)) ∧
      (∀ yL ∈ infeasibleYSet g X Y, IsInfeasOpt g X yL (xS yL) ∧
        ∃ lam : Fin 1 → ℝ, IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL)) ∧
      (∀ θ : ℝ, (WithLp.toLp 2 (0, yOne), θ) ∈
        relaxedMPSet f g X Y ∅ {0} xT alpha beta xiT etaT rho xS xiS etaS) ∧
      ¬ ∃ q : JointSpace 1 1 × ℝ,
        IsRelaxedMPOptimal f g X Y ∅ {0} xT alpha beta xiT etaT rho xS xiS etaS q := by
  let f : JointSpace 1 1 → ℝ := fun z ↦ 1 * z.fst 0 + 0 * z.snd 0 + 0
  let g : Fin 1 → JointSpace 1 1 → ℝ := fun _ z ↦ 1 * z.fst 0 + (-2) * z.snd 0 + 1
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Icc (0 : ℝ) 1}
  let one1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let mTwo1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-2 : ℝ))
  let rho := fun yJ ↦ rhoParam g X Y 0 yJ (fun _ ↦ one1) (fun _ ↦ mTwo1)
  have hf_aff := affine1_props 1 0 0; have hg_aff := affine1_props 1 (-2) 1
  have hXY := icc1_poly_bd 0 1
  have h01_intY : (0 : EuclideanSpace ℝ (Fin 1)) ∈ intSubset Y ∧ one1 ∈ intSubset Y :=
    ⟨mem_intSubset_iff.2 ⟨by simp [Y], isIntegralVec_iff.2 fun _ ↦ ⟨0, by simp⟩⟩,
     mem_intSubset_iff.2 ⟨by simp [Y, one1], isIntegralVec_iff.2 fun _ ↦ ⟨1, by simp [one1]⟩⟩⟩
  have hintY : ∀ y ∈ intSubset Y, y = 0 ∨ y = one1 := fun y hy ↦ by
    obtain ⟨k, hk⟩ := (isIntegralVec_iff.1 (mem_intSubset_iff.1 hy).2) 0
    have : (0 : ℤ) ≤ k ∧ k ≤ 1 := ⟨by exact_mod_cast hk ▸ (mem_intSubset_iff.1 hy).1.1,
      by exact_mod_cast hk ▸ (mem_intSubset_iff.1 hy).1.2⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> [left; right] <;>
      apply PiLp.ext <;> intro i <;> fin_cases i <;> simpa [one1] using hk
  have h01_nlp : (0 : EuclideanSpace ℝ (Fin 1)) ∈ nlpFeasibleSet g X one1 :=
    mem_nlpFeasibleSet_iff.2 ⟨by simp [X], fun _ ↦ by simp [g, one1]⟩
  have h0_S : (0 : EuclideanSpace ℝ (Fin 1)) ∈ infeasibleYSet g X Y := mem_infeasibleYSet_iff.2
    ⟨h01_intY.1, fun ⟨_, hx⟩ ↦ by
      have h0 := (mem_nlpFeasibleSet_iff.1 hx).2 0; simp [g] at h0
      linarith [(mem_nlpFeasibleSet_iff.1 hx).1.1]⟩
  have hT_eq : ∀ yJ ∈ feasibleYSet g X Y, yJ = one1 := fun yJ hyJ ↦
    (hintY yJ (mem_feasibleYSet_iff.1 hyJ).1).resolve_left fun h ↦
      (mem_infeasibleYSet_iff.1 h0_S).2 (h ▸ (mem_feasibleYSet_iff.1 hyJ).2)
  have hnorm : -one1 ∈ normalCone X 0 := mem_normalCone_iff.2
    ⟨by simp [X], fun x hx ↦ by rw [PiLp.inner_apply]; simpa [one1] using hx.1⟩
  have hθ_mem : ∀ θ : ℝ, (WithLp.toLp 2 (0, one1), θ) ∈
      relaxedMPSet f g X Y ∅ {0} (fun _ ↦ 0) (fun _ ↦ one1) (fun _ ↦ 0) (fun _ _ ↦ one1)
        (fun _ _ ↦ mTwo1) rho (fun _ ↦ 0) (fun _ _ ↦ one1) (fun _ _ ↦ mTwo1) := fun θ ↦
    mem_relaxedMPSet_iff.2 ⟨by simp [X], h01_intY.2, ubdVal_empty (f := f) (xT := fun _ ↦ 0) ▸
      EReal.coe_lt_top θ, fun _ h ↦ absurd h (by simp), fun _ h ↦ absurd h (by simp),
      fun yL hyL i ↦ by
        obtain rfl : yL = 0 := by simpa using hyL
        fin_cases i; rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
        simp [g, one1, mTwo1]⟩
  refine ⟨f, g, X, Y, (fun _ ↦ 0), (fun _ ↦ one1), (fun _ ↦ 0), (fun _ ↦ 0),
    (fun _ _ ↦ one1), (fun _ _ ↦ mTwo1), (fun _ _ ↦ one1), (fun _ _ ↦ mTwo1), rho, one1,
    isMINLPStanding_iff.2 ⟨hf_aff.1, hf_aff.2.1, fun _ ↦ hg_aff.1, fun _ ↦ hg_aff.2.1,
      hXY.1, ⟨0, by simp [X]⟩, hXY.2, hXY.1⟩,
    hasMINLPSlater_iff.2 fun y hy ↦ by
      rw [hT_eq y hy]; exact hasSlaterCondition_iff.2 ⟨0, by simp [X], fun _ ↦ by simp [g, one1]⟩,
    ((Set.finite_singleton 0).insert one1).subset fun y hy ↦ by
      rcases hintY y hy with rfl | rfl <;> simp,
    h0_S, mem_minlpFeasibleSet_iff.2 ⟨by simp [X], h01_intY.2, fun _ ↦ by simp [g, one1]⟩,
    fun yJ hyJ ↦ by
      rw [hT_eq yJ hyJ]; exact ⟨isNLPOptimal_iff.2 ⟨h01_nlp, fun x hx ↦ by
        simpa [f] using (mem_nlpFeasibleSet_iff.1 hx).1.1⟩, 0, isFeasibleKKT_iff.2
        ⟨fun _ ↦ le_rfl, fun _ ↦ by simp, by simpa using hnorm,
          hf_aff.2.2 _, fun _ ↦ hg_aff.2.2 _⟩⟩,
    fun _ _ ↦ rfl, fun yL hyL ↦ by
      obtain rfl : yL = 0 := (hintY yL (mem_infeasibleYSet_iff.1 hyL).1).resolve_right fun h ↦
        (mem_infeasibleYSet_iff.1 hyL).2 (h ▸ ⟨0, h01_nlp⟩)
      exact ⟨isInfeasOpt_iff.2 ⟨by simp [X], fun x hx ↦ by
        simp only [infeasPenaltyObj_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
          Finset.sum_singleton, g, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.zero_apply, mul_zero,
          add_zero, zero_add]; exact max_le_max (by linarith [hx.1]) le_rfl⟩,
        fun _ ↦ 1, isInfeasibleKKT_iff.2 ⟨fun _ h ↦ by simp [g] at h; linarith, fun _ _ ↦ rfl,
          fun _ h ↦ by simp [g] at h, by simpa using hnorm, fun _ ↦ hg_aff.2.2 _⟩⟩,
    hθ_mem, fun ⟨q, hq⟩ ↦ by
      linarith [isMinOn_iff.1 (isRelaxedMPOptimal_iff.1 hq).2 _ (hθ_mem (q.2 - 1))]⟩

/-! ### 5. End-to-End Existence under Slater `(A1)` and `\eqref{3-10}` Complementarity Erratum -/

/-- Under standing assumptions `IsMINLPStanding` and Slater CQ `(A1)`, every feasible `y_j ∈ T`
admits an `NLP(y_j)` minimizer with KKT data and every infeasible `y_l ∈ S` admits an `F(y_l)'`
minimizer with infeasible KKT data. -/
theorem exists_valid_oa_data_of_slater {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hstand : IsMINLPStanding f g X Y)
    (hslater : HasMINLPSlater g X Y) :
    ∃ (xT alpha xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
      (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (xiT xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
      (etaT etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
      (rho : EuclideanSpace ℝ (Fin p) → ℝ),
      (∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ) ∧
        ∃ lam : Fin m → ℝ,
          IsFeasibleKKT f g X (xT yJ) yJ lam (alpha yJ) (beta yJ) (xiT yJ) (etaT yJ)) ∧
      (∀ yJ ∈ feasibleYSet g X Y,
        rho yJ = rhoParam g X Y (xT yJ) yJ (xiT yJ) (etaT yJ)) ∧
      (∀ yL ∈ infeasibleYSet g X Y, IsInfeasOpt g X yL (xS yL) ∧
        ∃ lam : Fin m → ℝ, IsInfeasibleKKT g X (xS yL) yL lam (xiS yL) (etaS yL)) := by
  classical
  have hT_ex : ∀ yJ : EuclideanSpace ℝ (Fin p),
      ∃ data : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin p) × (Fin m → EuclideanSpace ℝ (Fin n)) ×
        (Fin m → EuclideanSpace ℝ (Fin p)),
        yJ ∈ feasibleYSet g X Y →
          IsNLPOptimal f g X yJ data.1 ∧
          ∃ lam : Fin m → ℝ, IsFeasibleKKT f g X data.1 yJ lam data.2.1 data.2.2.1
            data.2.2.2.1 data.2.2.2.2 := by
    intro yJ
    by_cases hyJ : yJ ∈ feasibleYSet g X Y
    · obtain ⟨xJ, hxJ⟩ := exists_isNLPOptimal_of_mem_feasibleYSet hstand hyJ
      obtain ⟨lam, a, b, xV, eV, hKKT⟩ :=
        exists_isFeasibleKKT_of_isNLPOptimal hstand hslater hyJ hxJ
      exact ⟨(xJ, a, b, xV, eV), fun _ ↦ ⟨hxJ, lam, hKKT⟩⟩
    · exact ⟨(0, 0, 0, 0, 0), fun h ↦ absurd h hyJ⟩
  have hS_ex : ∀ yL : EuclideanSpace ℝ (Fin p),
      ∃ data : EuclideanSpace ℝ (Fin n) × (Fin m → EuclideanSpace ℝ (Fin n)) ×
        (Fin m → EuclideanSpace ℝ (Fin p)),
        yL ∈ infeasibleYSet g X Y →
          IsInfeasOpt g X yL data.1 ∧
          ∃ lam : Fin m → ℝ, IsInfeasibleKKT g X data.1 yL lam data.2.1 data.2.2 := by
    intro yL
    by_cases hyL : yL ∈ infeasibleYSet g X Y
    · obtain ⟨xL, hxL⟩ := hstand.exists_isInfeasOpt yL
      obtain ⟨lam, xV, eV, hKKT⟩ := exists_isInfeasibleKKT_of_isInfeasOpt hstand hxL
      exact ⟨(xL, xV, eV), fun _ ↦ ⟨hxL, lam, hKKT⟩⟩
    · exact ⟨(0, 0, 0), fun h ↦ absurd h hyL⟩
  choose dT hdT using hT_ex
  choose dS hdS using hS_ex
  let xT := fun yJ ↦ (dT yJ).1
  let alpha := fun yJ ↦ (dT yJ).2.1
  let beta := fun yJ ↦ (dT yJ).2.2.1
  let xiT := fun yJ ↦ (dT yJ).2.2.2.1
  let etaT := fun yJ ↦ (dT yJ).2.2.2.2
  let rho := fun yJ ↦ rhoParam g X Y (xT yJ) yJ (xiT yJ) (etaT yJ)
  let xS := fun yL ↦ (dS yL).1
  let xiS := fun yL ↦ (dS yL).2.1
  let etaS := fun yL ↦ (dS yL).2.2
  exact ⟨xT, alpha, xS, beta, xiT, xiS, etaT, etaS, rho,
    fun yJ hyJ ↦ hdT yJ hyJ, fun _ _ ↦ rfl, fun yL hyL ↦ hdS yL hyL⟩

/-- End-to-end Algorithm 1 existence and finite termination assuming only
`IsMINLPStanding`, `HasMINLPSlater`, `(intSubset Y).Finite`, and `(intSubset Y).Nonempty`. -/
theorem thm_3_3_exists_terminating_run_of_slater {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hstand : IsMINLPStanding f g X Y)
    (hslater : HasMINLPSlater g X Y) (hYfin : (intSubset Y).Finite)
    (hYne : (intSubset Y).Nonempty) :
    ∃ (xT alpha xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
      (beta : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (xiT xiS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin n))
      (etaT etaS : EuclideanSpace ℝ (Fin p) → Fin m → EuclideanSpace ℝ (Fin p))
      (rho : EuclideanSpace ℝ (Fin p) → ℝ)
      (run : Alg1Run f g X Y xT alpha beta xiT etaT rho xS xiS etaS) (K : ℕ),
      relaxedMPSet f g X Y (run.Tk K) (run.Sk K) xT alpha beta xiT etaT rho xS xiS etaS = ∅ ∧
      ((run.Tk K = ∅ ∧ minlpFeasibleSet g X Y = ∅) ∨
       (∃ yStar ∈ run.Tk K, IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT yStar, yStar)))) := by
  obtain ⟨xT, alpha, xS, beta, xiT, xiS, etaT, etaS, rho, hT, hrho, hS⟩ :=
    exists_valid_oa_data_of_slater hstand hslater
  obtain ⟨run⟩ := exists_alg1Run f g X Y hstand.isCompact_X hYfin hYne
    xT alpha beta xiT etaT rho xS xiS etaS
  obtain ⟨K, hK⟩ := thm_3_3_finite_termination hstand hYfin (fun yJ hyJ ↦ (hT yJ hyJ).1)
    (fun yJ hyJ ↦ (hT yJ hyJ).2) hrho (fun yL hyL ↦ (isInfeasOpt_iff.1 (hS yL hyL).1).1)
    (fun yL hyL ↦ (hS yL hyL).2) run
  exact ⟨xT, alpha, xS, beta, xiT, xiS, etaT, etaS, rho, run, K, hK⟩

/-- **Erratum witness (`\eqref{3-10}`, lines 849–866)**: omitting the complementary slackness
condition `λ_{k,i} * g_i(x_k, y_k) = 0` from `OP(x_k, y_k)` allows a multiplier-subgradient choice
satisfying all four displayed lines of `\eqref{3-10}` for which `mpOptVal < minlpOptVal` and
the repeated point `y = 0 ∈ T^1` remains feasible in `MP({0}, ∅)`. -/
theorem erratum_op_without_compl_slackness_counterexample :
    ∃ (f : JointSpace 1 1 → ℝ) (g : Fin 1 → JointSpace 1 1 → ℝ)
      (X Y : Set (EuclideanSpace ℝ (Fin 1)))
      (xT alpha beta xS : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xiT etaT xiS etaS : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (rho : EuclideanSpace ℝ (Fin 1) → ℝ) (lam : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ),
      IsMINLPStanding f g X Y ∧ HasMINLPSlater g X Y ∧ (intSubset Y).Finite ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ feasibleYSet g X Y ∧
      (∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ) ∧
        -(alpha yJ + ∑ i : Fin 1, lam yJ i • xiT yJ i) ∈ normalCone X (xT yJ) ∧
        WithLp.toLp 2 (alpha yJ, beta yJ) ∈
          subdifferential (innerₗ (JointSpace 1 1)) (fun z ↦ (f z : EReal))
            (WithLp.toLp 2 (xT yJ, yJ)) ∧
        (∀ i : Fin 1, WithLp.toLp 2 (xiT yJ i, etaT yJ i) ∈
          subdifferential (innerₗ (JointSpace 1 1)) (fun z ↦ (g i z : EReal))
            (WithLp.toLp 2 (xT yJ, yJ))) ∧
        (∀ i : Fin 1, 0 ≤ lam yJ i)) ∧
      (∀ yJ ∈ feasibleYSet g X Y, rho yJ = rhoParam g X Y (xT yJ) yJ (xiT yJ) (etaT yJ)) ∧
      mpOptVal f g X Y xT alpha beta xiT etaT rho xS xiS etaS < minlpOptVal f g X Y ∧
      ∃ x : EuclideanSpace ℝ (Fin 1), ∃ θ : ℝ,
        (WithLp.toLp 2 (x, (0 : EuclideanSpace ℝ (Fin 1))), θ) ∈
          relaxedMPSet f g X Y {0} ∅ xT alpha beta xiT etaT rho xS xiS etaS := by
  let f : JointSpace 1 1 → ℝ := fun z ↦ |z.fst 0|
  let g : Fin 1 → JointSpace 1 1 → ℝ := fun _ z ↦ (-1) * z.fst 0 + 0 * z.snd 0 + (-1)
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
  let Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Icc (0 : ℝ) 0}
  let one1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let mOne1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let rho := fun yJ ↦ rhoParam g X Y 0 yJ (fun _ ↦ mOne1) (fun _ ↦ 0)
  have hg_aff := affine1_props (-1) 0 (-1)
  have hX_pb := icc1_poly_bd (-1) 1; have hY_pb := icc1_poly_bd 0 0
  have hY0 : ∀ y ∈ intSubset Y, y = 0 := fun y hy ↦ PiLp.ext fun i ↦ by
    fin_cases i; simp; linarith [(mem_intSubset_iff.1 hy).1.1, (mem_intSubset_iff.1 hy).1.2]
  have h0_intY : (0 : EuclideanSpace ℝ (Fin 1)) ∈ intSubset Y :=
    mem_intSubset_iff.2 ⟨by simp [Y], isIntegralVec_iff.2 fun _ ↦ ⟨0, by simp⟩⟩
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 1)) ∈ nlpFeasibleSet g X 0 :=
    mem_nlpFeasibleSet_iff.2 ⟨by simp [X], fun _ ↦ by simp [g]⟩
  have hS_not : ∀ y, y ∉ infeasibleYSet g X Y := fun y hy ↦ (mem_infeasibleYSet_iff.1 hy).2
    ⟨0, by rw [hY0 y (mem_infeasibleYSet_iff.1 hy).1]; exact h0_feas⟩
  have hpi_le : piParam g X Y 0 0 (fun _ ↦ mOne1) (fun _ ↦ 0) = 1 := by
    rw [piParam_def]
    have hmem : (1 : ℝ) ∈ piSet g X Y 0 0 (fun _ ↦ mOne1) (fun _ ↦ 0) :=
      mem_piSet_iff.2 ⟨0, mem_inactiveIndices_iff.2 (by simp [g]), mOne1, by simp [X, mOne1],
        0, h0_intY, by rw [WithLp.prod_inner_apply, PiLp.inner_apply]; simp [mOne1]⟩
    refine le_antisymm (csSup_le ⟨1, hmem⟩ fun v hv ↦ ?_)
      (le_csSup ⟨1, fun v hv ↦ ?_⟩ hmem)
    · rcases mem_piSet_iff.1 hv with ⟨_, _, x, hxX, y, hyY, rfl⟩
      rw [WithLp.prod_inner_apply, sub_zero, inner_zero_left, add_zero, PiLp.inner_apply,
        Fin.sum_univ_one]
      have hx1 : (-1 : ℝ) ≤ x 0 := hxX.1
      have hm1 : mOne1 0 = -1 := rfl
      simp only [RCLike.inner_apply, conj_trivial, hm1]; linarith
    · rcases mem_piSet_iff.1 hv with ⟨_, _, x, hxX, y, hyY, rfl⟩
      rw [WithLp.prod_inner_apply, sub_zero, inner_zero_left, add_zero, PiLp.inner_apply,
        Fin.sum_univ_one]
      have hx1 : (-1 : ℝ) ≤ x 0 := hxX.1
      have hm1 : mOne1 0 = -1 := rfl
      simp only [RCLike.inner_apply, conj_trivial, hm1]; linarith
  have hrho0 : rho 0 = 1 := by
    rw [show rho 0 = rhoParam g X Y 0 0 (fun _ ↦ mOne1) (fun _ ↦ 0) from rfl, rhoParam_def]
    dsimp only; rw [hpi_le]
    have hJ : (inactiveIndices g 0 0).Nonempty := ⟨0, mem_inactiveIndices_iff.2 (by simp [g])⟩
    split_ifs with hcond
    · simp [g]
    · exact absurd ⟨hJ, one_pos⟩ hcond
  have hq_mp : (WithLp.toLp 2 (mOne1, (0 : EuclideanSpace ℝ (Fin 1))), (-1 : ℝ)) ∈
      mpSet f g X Y (fun _ ↦ 0) (fun _ ↦ one1) (fun _ ↦ 0) (fun _ _ ↦ mOne1)
        (fun _ _ ↦ 0) rho (fun _ ↦ 0) (fun _ _ ↦ mOne1) (fun _ _ ↦ 0) :=
    mem_mpSet_iff.2 ⟨by simp [X, mOne1], h0_intY, fun yJ hyJ ↦ by
        rw [hY0 yJ (mem_feasibleYSet_iff.1 hyJ).1, WithLp.prod_inner_apply, PiLp.inner_apply,
          PiLp.inner_apply]; simp [f, one1, mOne1],
      fun yJ hyJ _ ↦ by
        rw [hY0 yJ (mem_feasibleYSet_iff.1 hyJ).1, hrho0, WithLp.prod_inner_apply,
          PiLp.inner_apply, PiLp.inner_apply]; simp [g, mOne1],
      fun _ hyL ↦ False.elim (hS_not _ hyL)⟩
  refine ⟨f, g, X, Y, (fun _ ↦ 0), (fun _ ↦ one1), (fun _ ↦ 0), (fun _ ↦ 0),
    (fun _ _ ↦ mOne1), (fun _ _ ↦ 0), (fun _ _ ↦ mOne1), (fun _ _ ↦ 0), rho, (fun _ _ ↦ 1),
    isMINLPStanding_iff.2 ⟨⟨convex_univ, fun z₁ _ z₂ _ a b ha hb _ ↦ by
        change |a * z₁.fst 0 + b * z₂.fst 0| ≤ a * |z₁.fst 0| + b * |z₂.fst 0|
        exact (abs_add_le _ _).trans_eq
          (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩,
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.fst).abs,
      fun _ ↦ hg_aff.1, fun _ ↦ hg_aff.2.1, hX_pb.1, ⟨0, by simp [X]⟩, hX_pb.2, hY_pb.1⟩,
    hasMINLPSlater_iff.2 fun _ _ ↦ hasSlaterCondition_iff.2 ⟨0, by simp [X], fun _ ↦ by simp [g]⟩,
    (Set.finite_singleton 0).subset (fun y hy ↦ hY0 y hy),
    mem_feasibleYSet_iff.2 ⟨h0_intY, ⟨0, h0_feas⟩⟩, fun y hy ↦ ?_, fun _ _ ↦ rfl, ?_,
    mOne1, -1, mem_relaxedMPSet_iff.2 ⟨by simp [X, mOne1], h0_intY, ?_, ?_, ?_, by simp⟩⟩
  · rw [hY0 y (mem_feasibleYSet_iff.1 hy).1]
    refine ⟨isNLPOptimal_iff.2 ⟨h0_feas, fun x _ ↦ by simp [f]⟩, ?_, ?_, fun _ ↦ hg_aff.2.2 _,
      fun _ ↦ zero_le_one⟩
    · have hsum : one1 + ∑ _ : Fin 1, (1 : ℝ) • mOne1 = 0 := by
        ext i; fin_cases i; simp [one1, mOne1]
      rw [hsum, neg_zero]; exact zero_mem_normalCone (by simp [X])
    · refine (mem_subdifferential_coe_iff _ _).2 fun z ↦ ?_
      rw [innerₗ_apply_apply, WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
      simpa [f, one1] using le_abs_self (z.fst 0)
  · rw [mpOptVal_def]
    refine lt_of_le_of_lt (iInf₂_le _ hq_mp) (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by norm_num :
      (-1 : ℝ) < 0)) (le_minlpOptVal_iff.2 fun z _ ↦ EReal.coe_le_coe_iff.2 (by simp [f])))
  · rw [lt_ubdVal_iff]; intro yJ hyJ; obtain rfl : yJ = 0 := by simpa using hyJ
    simp [f]
  · intro yJ hyJ; obtain rfl : yJ = 0 := by simpa using hyJ
    rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]; simp [f, one1, mOne1]
  · intro yJ hyJ i; obtain rfl : yJ = 0 := by simpa using hyJ
    rw [hrho0, WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]; simp [g, mOne1]

end Papers.arxiv_2602_04122
