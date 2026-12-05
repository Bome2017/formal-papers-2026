module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manohar Choudhary, Triloki Nath, Ram K.
   Pandey, "A Generalized Heron-Waist Problem: Optimality Conditions and Convergence Analysis",
   arXiv:2603.00071, https://arxiv.org/abs/2603.00071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00071.Defs

/-!
# Generalized Heron–Waist Problem: Structural Formulation Properties

Structural properties of the composite Euclidean space, feasible region, metric projection,
normal cone, convex objective functional, optimal value, and weight nondegeneracy necessity for the
Generalized Heron–Waist Problem (GHWP) from Section 1.2 of
`Heron_Waist_Final.tex` (`arXiv:2603.00071`).

Core definitions live in `Papers.arxiv_2603_00071.Defs`.

## Main declarations

- **Composite Euclidean space identities**: `norm_sq_ghwpPoint`, `inner_ghwpPoint`.
- **Feasible region**: `nonempty_ghwpFeasible_iff`, `isClosed_ghwpFeasible`,
  `convex_ghwpFeasible`, `isBounded_ghwpFeasible`, `midpoint_mem_ghwpFeasible`,
  `exists_midpoint_mem_interior_of_ne`.
- **Projection and normal cone**: `mem_normalCone_ghwpFeasible_iff`,
  `metricProj_ghwpFeasible`, `metricProj_ghwpFeasible_fst_apply`, `metricProj_ghwpFeasible_snd`.
- **Objective functional and optimal value**: `edgeLength_le_ghwpObj_div`,
  `norm_chain_sub_hub_le_ghwpObj_div`, `ghwpObj_nonneg`, `convexOn_ghwpObj`,
  `ghwpObj_midpoint_le`, `continuous_ghwpObj`, `bddBelow_ghwpObj_image`,
  `ghwpOptVal_le_of_mem`, `ghwpOptVal_nonneg`, `isGHWPOptimal_iff_eq_ghwpOptVal`,
  `isGHWPOptimal_midpoint`.
- **Nondegeneracy necessity**: `ghwpObj_update_eq_of_degenerate`,
  `isGHWPOptimal_update_of_degenerate`, `not_unique_isGHWPOptimal_of_degenerate`.

## Source correspondence

- `\label{Formulation_GHWP}` (Section 1.2, lines 185–266): inner product and norm decompositions on
  `GHWPPoint` (`norm_sq_ghwpPoint`, `inner_ghwpPoint`), topological and convex properties of
  `\eqref{eq:feasible_region}` (`nonempty_ghwpFeasible_iff`, `isClosed_ghwpFeasible`,
  `convex_ghwpFeasible`, `isBounded_ghwpFeasible`, `midpoint_mem_ghwpFeasible`,
  `exists_midpoint_mem_interior_of_ne`), product normal cone and metric projection splitting
  (`mem_normalCone_ghwpFeasible_iff`, `metricProj_ghwpFeasible`,
  `metricProj_ghwpFeasible_fst_apply`, `metricProj_ghwpFeasible_snd`), and properties of the
  objective `\eqref{eq:objective_ghwp}` and problem `\eqref{Heron_Waist_Problem}`
  (`edgeLength_le_ghwpObj_div`, `norm_chain_sub_hub_le_ghwpObj_div`, `ghwpObj_nonneg`,
  `convexOn_ghwpObj`, `ghwpObj_midpoint_le`, `continuous_ghwpObj`, `bddBelow_ghwpObj_image`,
  `ghwpOptVal_le_of_mem`, `ghwpOptVal_nonneg`, `isGHWPOptimal_iff_eq_ghwpOptVal`,
  `isGHWPOptimal_midpoint`).
- `\label{rem:nondegeneracy_necessity}` (Remark 1, lines 268–288): coordinate-update invariance
  and non-uniqueness when `ρ (k - 1) + ρ k + ω k = 0` (`ghwpObj_update_eq_of_degenerate`,
  `isGHWPOptimal_update_of_degenerate`, `not_unique_isGHWPOptimal_of_degenerate`).
-/

public section

namespace Papers.arxiv_2603_00071

open scoped InnerProductSpace

/-! ### Composite Euclidean space identities -/

section CompositeSpace

/-- Squared `L²` norm decomposition on `GHWPPoint m E`. -/
theorem norm_sq_ghwpPoint {m : ℕ} {E : Type*} [SeminormedAddCommGroup E] (u : GHWPPoint m E) :
    ‖u‖ ^ 2 = (∑ i : Fin m, ‖u.ofLp.1 i‖ ^ 2) + ‖u.ofLp.2‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.ofLp_fst, WithLp.ofLp_snd, PiLp.norm_sq_eq_of_L2]

/-- Real inner product decomposition on `GHWPPoint m E`. -/
theorem inner_ghwpPoint {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : GHWPPoint m E) :
    ⟪u, v⟫_ℝ = (∑ i : Fin m, ⟪u.ofLp.1 i, v.ofLp.1 i⟫_ℝ) + ⟪u.ofLp.2, v.ofLp.2⟫_ℝ := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]

end CompositeSpace

/-! ### Feasible region, projection, and normal cone -/

section FeasibleRegion

/-- `ghwpFeasible C S` is nonempty if and only if each `C i` and `S` are nonempty. -/
theorem nonempty_ghwpFeasible_iff {m : ℕ} {E : Type*} (C : Fin m → Set E) (S : Set E) :
    (ghwpFeasible C S).Nonempty ↔ (∀ i, (C i).Nonempty) ∧ S.Nonempty := by
  classical
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨fun i ↦ ⟨u.ofLp.1 i, hu.1 i⟩, ⟨u.ofLp.2, hu.2⟩⟩,
    fun ⟨hC, hS⟩ ↦ ⟨ghwpMk (fun i ↦ (hC i).some) hS.some,
      fun i ↦ (hC i).some_mem, hS.some_mem⟩⟩

/-- `ghwpFeasible C S` is closed when every `C i` and `S` are closed. -/
theorem isClosed_ghwpFeasible {m : ℕ} {E : Type*} [TopologicalSpace E] {C : Fin m → Set E}
    {S : Set E} (hC : ∀ i, IsClosed (C i)) (hS : IsClosed S) :
    IsClosed (ghwpFeasible C S) := by
  have hfst : Continuous (fun u : GHWPPoint m E ↦ u.ofLp.1) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (GHWPChain m E) E)
  have hsnd : Continuous (fun u : GHWPPoint m E ↦ u.ofLp.2) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (GHWPChain m E) E)
  have heq : ghwpFeasible C S =
      (⋂ i : Fin m, (fun u : GHWPPoint m E ↦ u.ofLp.1 i) ⁻¹' C i) ∩
        ((fun u : GHWPPoint m E ↦ u.ofLp.2) ⁻¹' S) := by
    ext u
    simp
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ (hC i).preimage ?_) (hS.preimage hsnd)
  exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ E) i).comp hfst

/-- `ghwpFeasible C S` is convex when every `C i` and `S` are convex. -/
theorem convex_ghwpFeasible {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Fin m → Set E} {S : Set E} (hC : ∀ i, Convex ℝ (C i)) (hS : Convex ℝ S) :
    Convex ℝ (ghwpFeasible C S) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · simpa using hC i (hu.1 i) (hv.1 i) ha hb hab
  · simpa using hS hu.2 hv.2 ha hb hab

/-- `ghwpFeasible C S` is bounded when every `C i` and `S` are bounded. -/
theorem isBounded_ghwpFeasible {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {C : Fin m → Set E} {S : Set E} (hC : ∀ i, Bornology.IsBounded (C i))
    (hS : Bornology.IsBounded S) : Bornology.IsBounded (ghwpFeasible C S) := by
  choose RC hRC using fun i ↦ isBounded_iff_forall_norm_le.mp (hC i)
  obtain ⟨RS, hRS⟩ := isBounded_iff_forall_norm_le.mp hS
  refine isBounded_iff_forall_norm_le.mpr ⟨√((∑ i : Fin m, (max (RC i) 0) ^ 2) +
      (max RS 0) ^ 2), fun u hu ↦ ?_⟩
  have hsq : ‖u‖ ^ 2 ≤ (∑ i : Fin m, (max (RC i) 0) ^ 2) + (max RS 0) ^ 2 := by
    rw [norm_sq_ghwpPoint]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
    · have hi : ‖u.ofLp.1 i‖ ≤ max (RC i) 0 := (hRC i _ (hu.1 i)).trans (le_max_left _ _)
      exact sq_le_sq' (by linarith [norm_nonneg (u.ofLp.1 i)]) hi
    · have hs : ‖u.ofLp.2‖ ≤ max RS 0 := (hRS _ hu.2).trans (le_max_left _ _)
      exact sq_le_sq' (by linarith [norm_nonneg u.ofLp.2]) hs
  exact Real.le_sqrt_of_sq_le hsq

/-- Midpoint of two feasible points lies in `ghwpFeasible C S` when `C` and `S` are convex. -/
theorem midpoint_mem_ghwpFeasible {m : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Fin m → Set E} {S : Set E} (hC : ∀ i, Convex ℝ (C i)) (hS : Convex ℝ S)
    {u v : GHWPPoint m E} (hu : u ∈ ghwpFeasible C S) (hv : v ∈ ghwpFeasible C S) :
    (1 / 2 : ℝ) • (u + v) ∈ ghwpFeasible C S := by
  rw [smul_add]
  exact convex_ghwpFeasible hC hS hu hv (by norm_num) (by norm_num) (by norm_num)

/-- Strict convexity implies the midpoint of two distinct feasible points lies in the interior
of at least one constraint set. -/
theorem exists_midpoint_mem_interior_of_ne {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Fin m → Set E} {S : Set E} (hC : ∀ i, StrictConvex ℝ (C i))
    (hS : StrictConvex ℝ S) {u v : GHWPPoint m E} (hu : u ∈ ghwpFeasible C S)
    (hv : v ∈ ghwpFeasible C S) (hne : u ≠ v) :
    (∃ k : Fin m, (1 / 2 : ℝ) • (u.ofLp.1 k + v.ofLp.1 k) ∈ interior (C k)) ∨
      (1 / 2 : ℝ) • (u.ofLp.2 + v.ofLp.2) ∈ interior S := by
  by_cases hhub : u.ofLp.2 = v.ofLp.2
  · have hchain : ∃ k : Fin m, u.ofLp.1 k ≠ v.ofLp.1 k := by
      by_contra hno
      push Not at hno
      exact hne (ghwpMk_ext hno hhub)
    obtain ⟨k, hk⟩ := hchain
    refine Or.inl ⟨k, ?_⟩
    rw [smul_add]
    exact hC k (hu.1 k) (hv.1 k) hk (by norm_num) (by norm_num) (by norm_num)
  · refine Or.inr ?_
    rw [smul_add]
    exact hS hu.2 hv.2 hhub (by norm_num) (by norm_num) (by norm_num)

section ProjectionAndNormalCone

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinatewise splitting of the normal cone `Optimization.normalCone (ghwpFeasible C S) u`. -/
theorem mem_normalCone_ghwpFeasible_iff {C : Fin m → Set E} {S : Set E}
    {u v : GHWPPoint m E} :
    v ∈ Optimization.normalCone (ghwpFeasible C S) u ↔
      (∀ i, v.ofLp.1 i ∈ Optimization.normalCone (C i) (u.ofLp.1 i)) ∧
        v.ofLp.2 ∈ Optimization.normalCone S u.ofLp.2 := by
  classical
  simp only [Optimization.mem_normalCone_iff, mem_ghwpFeasible_iff]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨fun i ↦ ⟨hu.1 i, fun yi hyi ↦ ?_⟩, ⟨hu.2, fun yS hyS ↦ ?_⟩⟩,
    fun h ↦ ⟨⟨fun i ↦ (h.1 i).1, h.2.1⟩, fun y hy ↦ ?_⟩⟩
  · let y : GHWPPoint m E := ghwpMk (Function.update (fun j ↦ u.ofLp.1 j) i yi) u.ofLp.2
    have hy : (∀ j, y.ofLp.1 j ∈ C j) ∧ y.ofLp.2 ∈ S := by
      refine ⟨fun j ↦ ?_, hu.2⟩
      dsimp only [y]
      rw [ghwpMk_fst_apply]
      by_cases hj : j = i
      · subst hj; simpa using hyi
      · simpa [hj] using hu.1 j
    have hle := h y hy
    rw [inner_ghwpPoint] at hle
    have hsum : (∑ j : Fin m, ⟪v.ofLp.1 j, (y - u).ofLp.1 j⟫_ℝ) =
        ⟪v.ofLp.1 i, yi - u.ofLp.1 i⟫_ℝ := by
      refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans ?_
      · have h0 : (y - u).ofLp.1 j = 0 := by
          rw [WithLp.ofLp_sub, Prod.fst_sub, PiLp.sub_apply]
          dsimp only [y]
          rw [ghwpMk_fst_apply, Function.update_of_ne hj, sub_self]
        rw [h0, inner_zero_right]
      · have hi : (y - u).ofLp.1 i = yi - u.ofLp.1 i := by
          rw [WithLp.ofLp_sub, Prod.fst_sub, PiLp.sub_apply]
          dsimp only [y]
          rw [ghwpMk_fst_apply, Function.update_self]
        rw [hi]
    have hsnd : (y - u).ofLp.2 = 0 := by
      rw [WithLp.ofLp_sub, Prod.snd_sub]
      dsimp only [y]
      rw [ghwpMk_snd, sub_self]
    rwa [hsum, hsnd, inner_zero_right, add_zero] at hle
  · let y : GHWPPoint m E := ghwpMk (fun j ↦ u.ofLp.1 j) yS
    have hy : (∀ j, y.ofLp.1 j ∈ C j) ∧ y.ofLp.2 ∈ S := ⟨hu.1, hyS⟩
    have hle := h y hy
    rw [inner_ghwpPoint] at hle
    have hsum : (∑ j : Fin m, ⟪v.ofLp.1 j, (y - u).ofLp.1 j⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have h0 : (y - u).ofLp.1 j = 0 := by
          rw [WithLp.ofLp_sub, Prod.fst_sub, PiLp.sub_apply]
          dsimp only [y]
          rw [ghwpMk_fst_apply, sub_self]
        rw [h0, inner_zero_right]
    have hsnd : (y - u).ofLp.2 = yS - u.ofLp.2 := rfl
    rwa [hsum, zero_add, hsnd] at hle
  · rw [inner_ghwpPoint]
    exact add_nonpos
      (Finset.sum_nonpos fun i _ ↦ (h.1 i).2 (y.ofLp.1 i) (hy.1 i))
      (h.2.2 y.ofLp.2 hy.2)

variable [CompleteSpace E]

/-- Coordinatewise splitting of `Optimization.metricProj (ghwpFeasible C S) u` in a complete inner
product space. -/
theorem metricProj_ghwpFeasible {C : Fin m → Set E} {S : Set E}
    (hneC : ∀ i, (C i).Nonempty) (hclosedC : ∀ i, IsClosed (C i)) (hconvC : ∀ i, Convex ℝ (C i))
    (hneS : S.Nonempty) (hclosedS : IsClosed S) (hconvS : Convex ℝ S) (u : GHWPPoint m E) :
    Optimization.metricProj (ghwpFeasible C S) u =
      ghwpMk (fun i ↦ Optimization.metricProj (C i) (u.ofLp.1 i))
        (Optimization.metricProj S u.ofLp.2) := by
  symm
  rw [Optimization.eq_metricProj_iff ((nonempty_ghwpFeasible_iff C S).mpr ⟨hneC, hneS⟩)
    (isClosed_ghwpFeasible hclosedC hclosedS) (convex_ghwpFeasible hconvC hconvS)]
  refine ⟨⟨fun i ↦ Optimization.metricProj_mem (hneC i) (hclosedC i) (hconvC i) (u.ofLp.1 i),
    Optimization.metricProj_mem hneS hclosedS hconvS u.ofLp.2⟩, fun y hy ↦ ?_⟩
  rw [inner_ghwpPoint]
  have h1 : ∀ i : Fin m,
      ⟪(u - ghwpMk (fun j ↦ Optimization.metricProj (C j) (u.ofLp.1 j))
          (Optimization.metricProj S u.ofLp.2)).ofLp.1 i,
        (y - ghwpMk (fun j ↦ Optimization.metricProj (C j) (u.ofLp.1 j))
          (Optimization.metricProj S u.ofLp.2)).ofLp.1 i⟫_ℝ ≤ 0 := fun i ↦ by
    change ⟪u.ofLp.1 i - Optimization.metricProj (C i) (u.ofLp.1 i),
      y.ofLp.1 i - Optimization.metricProj (C i) (u.ofLp.1 i)⟫_ℝ ≤ 0
    exact (Optimization.eq_metricProj_iff (hneC i) (hclosedC i) (hconvC i)).mp
      rfl |>.2 (y.ofLp.1 i) (hy.1 i)
  have h2 :
      ⟪(u - ghwpMk (fun j ↦ Optimization.metricProj (C j) (u.ofLp.1 j))
          (Optimization.metricProj S u.ofLp.2)).ofLp.2,
        (y - ghwpMk (fun j ↦ Optimization.metricProj (C j) (u.ofLp.1 j))
          (Optimization.metricProj S u.ofLp.2)).ofLp.2⟫_ℝ ≤ 0 := by
    change ⟪u.ofLp.2 - Optimization.metricProj S u.ofLp.2,
      y.ofLp.2 - Optimization.metricProj S u.ofLp.2⟫_ℝ ≤ 0
    exact (Optimization.eq_metricProj_iff hneS hclosedS hconvS).mp rfl |>.2 y.ofLp.2 hy.2
  exact add_nonpos (Finset.sum_nonpos fun i _ ↦ h1 i) h2

/-- Chain-coordinate projection splitting for `Optimization.metricProj (ghwpFeasible C S) u`. -/
theorem metricProj_ghwpFeasible_fst_apply {C : Fin m → Set E} {S : Set E}
    (hneC : ∀ i, (C i).Nonempty) (hclosedC : ∀ i, IsClosed (C i)) (hconvC : ∀ i, Convex ℝ (C i))
    (hneS : S.Nonempty) (hclosedS : IsClosed S) (hconvS : Convex ℝ S) (u : GHWPPoint m E)
    (i : Fin m) :
    (Optimization.metricProj (ghwpFeasible C S) u).ofLp.1 i =
      Optimization.metricProj (C i) (u.ofLp.1 i) := by
  rw [metricProj_ghwpFeasible hneC hclosedC hconvC hneS hclosedS hconvS u, ghwpMk_fst_apply]

/-- Hub-coordinate projection splitting for `Optimization.metricProj (ghwpFeasible C S) u`. -/
theorem metricProj_ghwpFeasible_snd {C : Fin m → Set E} {S : Set E}
    (hneC : ∀ i, (C i).Nonempty) (hclosedC : ∀ i, IsClosed (C i)) (hconvC : ∀ i, Convex ℝ (C i))
    (hneS : S.Nonempty) (hclosedS : IsClosed S) (hconvS : Convex ℝ S) (u : GHWPPoint m E) :
    (Optimization.metricProj (ghwpFeasible C S) u).ofLp.2 =
      Optimization.metricProj S u.ofLp.2 := by
  rw [metricProj_ghwpFeasible hneC hclosedC hconvC hneS hclosedS hconvS u, ghwpMk_snd]

end ProjectionAndNormalCone

end FeasibleRegion

/-! ### Objective functional, edge length, and optimality -/

section ObjectiveAndProblem

/-- Under nonnegative weights, the edge length at a positive-weight index `j` is bounded by
`ghwpObj ρ ω u / ρ j`. -/
theorem edgeLength_le_ghwpObj_div {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) {j : Fin m} (hρj : 0 < ρ j)
    (u : GHWPPoint m E) : edgeLength u j ≤ ghwpObj ρ ω u / ρ j := by
  rw [le_div_iff₀ hρj, mul_comm, edgeLength_def, ghwpObj_apply]
  have hterm : ρ j * ‖u.ofLp.1 j - u.ofLp.1 (j + 1)‖ ≤
      ∑ i : Fin m, ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖ :=
    Finset.single_le_sum (f := fun i ↦ ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖)
      (fun i _ ↦ mul_nonneg (hρ i) (norm_nonneg _)) (Finset.mem_univ j)
  have hheron : 0 ≤ ∑ i : Fin m, ω i * ‖u.ofLp.1 i - u.ofLp.2‖ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω i) (norm_nonneg _)
  linarith

/-- Under nonnegative weights, the radial distance `‖a_j - x‖` at an index `j` with `0 < ω j` is
bounded by `ghwpObj ρ ω u / ω j`. -/
theorem norm_chain_sub_hub_le_ghwpObj_div {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) {j : Fin m} (hωj : 0 < ω j)
    (u : GHWPPoint m E) : ‖u.ofLp.1 j - u.ofLp.2‖ ≤ ghwpObj ρ ω u / ω j := by
  rw [le_div_iff₀ hωj, mul_comm, ghwpObj_apply]
  have hwaist : 0 ≤ ∑ i : Fin m, ρ i * ‖u.ofLp.1 i - u.ofLp.1 (i + 1)‖ :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hρ i) (norm_nonneg _)
  have hterm : ω j * ‖u.ofLp.1 j - u.ofLp.2‖ ≤
      ∑ i : Fin m, ω i * ‖u.ofLp.1 i - u.ofLp.2‖ :=
    Finset.single_le_sum (f := fun i ↦ ω i * ‖u.ofLp.1 i - u.ofLp.2‖)
      (fun i _ ↦ mul_nonneg (hω i) (norm_nonneg _)) (Finset.mem_univ j)
  linarith

/-- Under nonnegative weights, `ghwpObj ρ ω u ≥ 0` everywhere. -/
theorem ghwpObj_nonneg {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) (u : GHWPPoint m E) :
    0 ≤ ghwpObj ρ ω u := by
  rw [ghwpObj_apply]
  exact add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hρ i) (norm_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω i) (norm_nonneg _))

private lemma convexOn_finset_sum_univ {α ι : Type*} [AddCommMonoid α] [Module ℝ α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Under nonnegative weights, `ghwpObj ρ ω` is globally convex on `GHWPPoint m E`. -/
theorem convexOn_ghwpObj {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) :
    ConvexOn ℝ Set.univ (ghwpObj (E := E) ρ ω) := by
  have hterm : ∀ L : GHWPPoint m E →ₗ[ℝ] E, ConvexOn ℝ Set.univ (fun u ↦ ‖L u‖) := by
    intro L
    refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
    calc
      ‖L (a • u + b • v)‖ = ‖a • L u + b • L v‖ := by rw [map_add, map_smul, map_smul]
      _ ≤ ‖a • L u‖ + ‖b • L v‖ := norm_add_le _ _
      _ = a * ‖L u‖ + b * ‖L v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = a • ‖L u‖ + b • ‖L v‖ := rfl
  have hw : ConvexOn ℝ Set.univ (ghwpWaist (E := E) ρ) := by
    rw [ghwpWaist_def]
    refine convexOn_finset_sum_univ Finset.univ _ fun i _ ↦ ?_
    let L : GHWPPoint m E →ₗ[ℝ] E :=
      { toFun := fun u ↦ u.ofLp.1 i - u.ofLp.1 (i + 1)
        map_add' := fun u v ↦ by simp only [WithLp.ofLp_add, Prod.fst_add, PiLp.add_apply]; abel
        map_smul' := fun c u ↦ by
          simp only [WithLp.ofLp_smul, Prod.smul_fst, PiLp.smul_apply, smul_sub, RingHom.id_apply] }
    exact (hterm L).smul (hρ i)
  have hh : ConvexOn ℝ Set.univ (ghwpHeron (E := E) ω) := by
    rw [ghwpHeron_def]
    refine convexOn_finset_sum_univ Finset.univ _ fun i _ ↦ ?_
    let L : GHWPPoint m E →ₗ[ℝ] E :=
      { toFun := fun u ↦ u.ofLp.1 i - u.ofLp.2
        map_add' := fun u v ↦ by
          simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, PiLp.add_apply]; abel
        map_smul' := fun c u ↦ by
          simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_sub,
            RingHom.id_apply] }
    exact (hterm L).smul (hω i)
  change ConvexOn ℝ Set.univ (fun u ↦ ghwpWaist ρ u + ghwpHeron ω u)
  exact hw.add hh

/-- Midpoint Jensen inequality for `ghwpObj` under nonnegative weights. -/
theorem ghwpObj_midpoint_le {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    (u v : GHWPPoint m E) :
    ghwpObj ρ ω ((1 / 2 : ℝ) • (u + v)) ≤
      (1 / 2 : ℝ) * ghwpObj ρ ω u + (1 / 2 : ℝ) * ghwpObj ρ ω v := by
  rw [smul_add]
  exact (convexOn_ghwpObj hρ hω).2 (Set.mem_univ u) (Set.mem_univ v)
    (by norm_num) (by norm_num) (by norm_num)

/-- `ghwpObj ρ ω` is globally continuous on `GHWPPoint m E`. -/
theorem continuous_ghwpObj {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    (ρ ω : Fin m → ℝ) : Continuous (ghwpObj (E := E) ρ ω) := by
  have hfst : Continuous (fun u : GHWPPoint m E ↦ u.ofLp.1) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (GHWPChain m E) E)
  have hsnd : Continuous (fun u : GHWPPoint m E ↦ u.ofLp.2) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (GHWPChain m E) E)
  have hcoord : ∀ i : Fin m, Continuous (fun u : GHWPPoint m E ↦ u.ofLp.1 i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ E) i).comp hfst
  have hw : Continuous (ghwpWaist (E := E) ρ) := by
    rw [ghwpWaist_def]
    fun_prop
  have hh : Continuous (ghwpHeron (E := E) ω) := by
    rw [ghwpHeron_def]
    fun_prop
  change Continuous (fun u ↦ ghwpWaist ρ u + ghwpHeron ω u)
  exact hw.add hh

/-- Under nonnegative weights, the image `ghwpObj ρ ω '' ghwpFeasible C S` is bounded below. -/
theorem bddBelow_ghwpObj_image {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) (C : Fin m → Set E) (S : Set E) :
    BddBelow (ghwpObj ρ ω '' ghwpFeasible C S) :=
  ⟨0, by rintro _ ⟨u, _, rfl⟩; exact ghwpObj_nonneg hρ hω u⟩

/-- Under nonnegative weights, `ghwpOptVal ρ ω C S` bounds `ghwpObj ρ ω u` from below on any
feasible point `u ∈ ghwpFeasible C S`. -/
theorem ghwpOptVal_le_of_mem {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) {C : Fin m → Set E} {S : Set E}
    {u : GHWPPoint m E} (hu : u ∈ ghwpFeasible C S) :
    ghwpOptVal ρ ω C S ≤ ghwpObj ρ ω u := by
  rw [ghwpOptVal_def]
  exact csInf_le (bddBelow_ghwpObj_image hρ hω C S) ⟨u, hu, rfl⟩

/-- Under nonnegative weights and a nonempty feasible region, `ghwpOptVal ρ ω C S ≥ 0`. -/
theorem ghwpOptVal_nonneg {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) {C : Fin m → Set E} {S : Set E}
    (hne : (ghwpFeasible C S).Nonempty) : 0 ≤ ghwpOptVal ρ ω C S := by
  rw [ghwpOptVal_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨u, _, rfl⟩
  exact ghwpObj_nonneg hρ hω u

/-- Under nonnegative weights and a nonempty feasible region, `u` is optimal if and only if
`u` is feasible and attains `ghwpOptVal`. -/
theorem isGHWPOptimal_iff_eq_ghwpOptVal {m : ℕ} [NeZero m] {E : Type*}
    [SeminormedAddCommGroup E] {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    {C : Fin m → Set E} {S : Set E} (hne : (ghwpFeasible C S).Nonempty) {u : GHWPPoint m E} :
    IsGHWPOptimal ρ ω C S u ↔ u ∈ ghwpFeasible C S ∧ ghwpObj ρ ω u = ghwpOptVal ρ ω C S := by
  have hbdd : BddBelow (ghwpObj ρ ω '' ghwpFeasible C S) :=
    bddBelow_ghwpObj_image hρ hω C S
  have himg : (ghwpObj ρ ω '' ghwpFeasible C S).Nonempty := hne.image _
  rw [isGHWPOptimal_iff, ghwpOptVal_def]
  refine and_congr_right fun hu ↦ ⟨fun hmin ↦ ?_, fun heq v hv ↦ ?_⟩
  · refine le_antisymm ?_ (csInf_le hbdd ⟨u, hu, rfl⟩)
    refine le_csInf himg ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hmin v hv
  · rw [heq]
    exact csInf_le hbdd ⟨v, hv, rfl⟩

/-- The midpoint of two optimal solutions to a convex GHWP instance is again optimal. -/
theorem isGHWPOptimal_midpoint {m : ℕ} [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    {C : Fin m → Set E} {S : Set E} (hC : ∀ i, Convex ℝ (C i)) (hS : Convex ℝ S)
    {u v : GHWPPoint m E} (hu : IsGHWPOptimal ρ ω C S u) (hv : IsGHWPOptimal ρ ω C S v) :
    IsGHWPOptimal ρ ω C S ((1 / 2 : ℝ) • (u + v)) := by
  have hmid : (1 / 2 : ℝ) • (u + v) ∈ ghwpFeasible C S :=
    midpoint_mem_ghwpFeasible hC hS hu.1 hv.1
  refine ⟨hmid, fun w hw ↦ ?_⟩
  have h1 : ghwpObj ρ ω u ≤ ghwpObj ρ ω w := hu.2 w hw
  have h2 : ghwpObj ρ ω v ≤ ghwpObj ρ ω w := hv.2 w hw
  linarith [ghwpObj_midpoint_le hρ hω u v]

end ObjectiveAndProblem

/-! ### Nondegeneracy necessity (Remark 1) -/

section Nondegeneracy

/-- If nonnegative weights satisfy `ρ (k - 1) + ρ k + ω k = 0`, updating the `k`-th chain
coordinate of `u` to any `y : E` leaves `ghwpObj ρ ω` unchanged. -/
theorem ghwpObj_update_eq_of_degenerate {m : ℕ} [NeZero m] {E : Type*} [SeminormedAddCommGroup E]
    {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i) {k : Fin m}
    (hdeg : ρ (k - 1) + ρ k + ω k = 0) (u : GHWPPoint m E) (y : E) :
    ghwpObj ρ ω (ghwpMk (Function.update (fun i ↦ u.ofLp.1 i) k y) u.ofLp.2) =
      ghwpObj ρ ω u := by
  classical
  have hρ_prev : ρ (k - 1) = 0 := by linarith [hρ (k - 1), hρ k, hω k]
  have hρ_k : ρ k = 0 := by linarith [hρ (k - 1), hρ k, hω k]
  have hω_k : ω k = 0 := by linarith [hρ (k - 1), hρ k, hω k]
  simp only [ghwpObj_apply, ghwpMk_fst_apply, ghwpMk_snd]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = k
    · subst hi; simp [hρ_k]
    · by_cases hi1 : i + 1 = k
      · have hik : i = k - 1 := eq_sub_iff_add_eq.mpr hi1
        subst hik; simp [hρ_prev]
      · simp [Function.update_of_ne hi, Function.update_of_ne hi1]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = k
    · subst hi; simp [hω_k]
    · simp [Function.update_of_ne hi]

/-- At a degenerate coordinate `k` with `ρ (k - 1) + ρ k + ω k = 0`, any optimal solution remains
optimal when replacing its `k`-th coordinate by an arbitrary `y ∈ C k`. -/
theorem isGHWPOptimal_update_of_degenerate {m : ℕ} [NeZero m] {E : Type*}
    [SeminormedAddCommGroup E] {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    {C : Fin m → Set E} {S : Set E} {k : Fin m} (hdeg : ρ (k - 1) + ρ k + ω k = 0)
    {u : GHWPPoint m E} (hu : IsGHWPOptimal ρ ω C S u) {y : E} (hy : y ∈ C k) :
    IsGHWPOptimal ρ ω C S (ghwpMk (Function.update (fun i ↦ u.ofLp.1 i) k y) u.ofLp.2) := by
  classical
  refine ⟨⟨fun i ↦ ?_, hu.1.2⟩, fun v hv ↦ ?_⟩
  · rw [ghwpMk_fst_apply]
    by_cases hi : i = k
    · subst hi; simpa using hy
    · simpa [hi] using hu.1.1 i
  · rw [ghwpObj_update_eq_of_degenerate hρ hω hdeg u y]
    exact hu.2 v hv

/-- Under nonnegative weights, if `ρ (k - 1) + ρ k + ω k = 0` and `C k` contains a point
distinct from the `k`-th coordinate of an optimal solution `u`, then the optimal solution is not
unique. -/
theorem not_unique_isGHWPOptimal_of_degenerate {m : ℕ} [NeZero m] {E : Type*}
    [SeminormedAddCommGroup E] {ρ ω : Fin m → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hω : ∀ i, 0 ≤ ω i)
    {C : Fin m → Set E} {S : Set E} {k : Fin m} (hdeg : ρ (k - 1) + ρ k + ω k = 0)
    {u : GHWPPoint m E} (hu : IsGHWPOptimal ρ ω C S u) {y : E} (hy : y ∈ C k)
    (hne : y ≠ u.ofLp.1 k) :
    ¬ ∃! v : GHWPPoint m E, IsGHWPOptimal ρ ω C S v := by
  rintro ⟨w, _, huniq⟩
  let u' : GHWPPoint m E := ghwpMk (Function.update (fun i ↦ u.ofLp.1 i) k y) u.ofLp.2
  have hu' : IsGHWPOptimal ρ ω C S u' :=
    isGHWPOptimal_update_of_degenerate hρ hω hdeg hu hy
  have heq : u' = u := (huniq u' hu').trans (huniq u hu).symm
  have hcoord : u'.ofLp.1 k = u.ofLp.1 k := congrArg (fun z : GHWPPoint m E ↦ z.ofLp.1 k) heq
  rw [ghwpMk_fst_apply, Function.update_self] at hcoord
  exact hne hcoord

end Nondegeneracy

end Papers.arxiv_2603_00071
