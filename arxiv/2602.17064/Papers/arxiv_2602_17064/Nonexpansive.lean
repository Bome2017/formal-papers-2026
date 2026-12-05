module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Bai, Yantao Li, Jian Yu, and
   Jingwei Liang, "Formalization of Two Fixed-Point Algorithms in Hilbert Spaces",
   arXiv:2602.17064 (v1, 2026-02-19), https://arxiv.org/abs/2602.17064v1. Original paper
   copyright (c) 2026 Yifan Bai, Yantao Li, Jian Yu, and Jingwei Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized and generalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import Papers.arxiv_2602_17064.WeakTopology

/-!
# Nonexpansive, Quasi-Nonexpansive, and Demiclosed Operators

This module formalizes the operator-theoretic foundations of Section 3.1 of Yifan Bai, Yantao Li,
Jian Yu, and Jingwei Liang, *Formalization of Two Fixed-Point Algorithms in Hilbert Spaces*
(`arXiv:2602.17064v1`, https://arxiv.org/abs/2602.17064v1), stated on general normed additive
commutative groups and real inner product spaces without completeness or separability hypotheses:

- Equivalence bridges connecting subset quasi-nonexpansiveness
  (`Optimization.IsQuasiNonexpansiveOn`) with the intersection formulation on
  $\mathrm{Fix}(T) \cap D$ and with ambient quasi-nonexpansiveness
  (`MonotoneOperator.IsQuasiNonexpansive`), together with the implication from `1`-Lipschitz
  continuity (`LipschitzOnWith 1`) to quasi-nonexpansiveness.
- Half-space intersection identity
  $$\mathrm{Fix}(T) \cap D = \bigcap_{x \in D}
    \left\{y \in D \;\middle|\; \langle y - T(x), x - T(x) \rangle \le
      \frac{1}{2} \|T(x) - x\|^2\right\}$$
  for quasi-nonexpansive operators on nonempty subsets $D$ of a real inner product space, and the
  resulting closedness and convexity of $\mathrm{Fix}(T) \cap D$ when $D$ is closed and convex.
- Subset demiclosedness at a point (`IsDemiclosedAt`) and on a subset (`IsDemiclosedOn`),
  simplification on weakly sequentially closed domains, Browder's demiclosedness principle for
  $\mathrm{Id} - T$ on arbitrary subsets $D$ of a real inner product space, and fixed-point
  membership criteria for weak sequential limits with vanishing residuals $x_n - T(x_n) \to 0$.
- Concrete separation benchmarks: a discontinuous self-map of $[-1, 1] \subseteq \mathbb{R}$ that is
  quasi-nonexpansive on $[-1, 1]$ yet not `1`-Lipschitz on $[-1, 1]$, and a `1`-Lipschitz map on
  $\ell^2(\mathbb{N}, \mathbb{R})$ that fails to be demiclosed on the closed unit ball.

## Main declarations

- `isQuasiNonexpansiveOn_iff_fixedPoints_inter`, `isQuasiNonexpansiveOn_univ_iff`,
  `isQuasiNonexpansiveOn_of_lipschitzOnWith_one`
- `fixedPoints_inter_eq_biInter_halfSpace`,
  `isQuasiNonexpansiveOn_isClosed_and_convex_fixedPoints_inter`,
  `lipschitzOnWith_isClosed_and_convex_fixedPoints_inter`
- `IsDemiclosedAt`, `isDemiclosedAt_def`, `isDemiclosedAt_iff`,
  `isDemiclosedAt_iff_of_isWeaklySeqClosed`, `IsDemiclosedOn`, `isDemiclosedOn_def`,
  `isDemiclosedOn_iff`, `isDemiclosedAt_univ_id_sub_zero_iff`
- `isNonexpansiveOn_isDemiclosedOn_id_sub`, `browder_demiclosed_principle`,
  `weakLimit_mem_fixedPoints_of_tendsto_sub_zero`,
  `weakLimit_mem_fixedPoints_inter_of_isClosed_convex`
- `fixedPoints_inter_Icc_if_abs_le`, `isQuasiNonexpansiveOn_Icc_if_abs_le`,
  `not_lipschitzOnWith_one_Icc_if_abs_le`,
  `exists_isQuasiNonexpansiveOn_Icc_not_lipschitzOnWith_one`
- `lipschitzWith_one_norm_smul_lp_single`,
  `not_isDemiclosedAt_closedBall_norm_smul_lp_single`,
  `not_isDemiclosedOn_closedBall_norm_smul_lp_single`

## Source correspondence

Anchored to `main.tex` (`arXiv:2602.17064v1`), Section 3.1
(`\label{sec:nonexp}`, lines 472–587):
- Quasi-nonexpansive operators and `nonexpansive_quasinonexpansive` (lines 493–518):
  `isQuasiNonexpansiveOn_iff_fixedPoints_inter`, `isQuasiNonexpansiveOn_univ_iff`,
  `isQuasiNonexpansiveOn_of_lipschitzOnWith_one`, alongside the separation benchmark
  `isQuasiNonexpansiveOn_Icc_if_abs_le` and `not_lipschitzOnWith_one_Icc_if_abs_le`.
- Half-space characterization `quasinonexpansive_fixedPoint_characterization` and closedness and
  convexity `quasinonexpansive_fixedPoint_closed_convex` (lines 522–537):
  `fixedPoints_inter_eq_biInter_halfSpace`,
  `isQuasiNonexpansiveOn_isClosed_and_convex_fixedPoints_inter`,
  `lipschitzOnWith_isClosed_and_convex_fixedPoints_inter`.
- `\label{def:demiclosed}` (lines 541–553): `IsDemiclosedAt`, `isDemiclosedAt_def`,
  `isDemiclosedAt_iff`, `isDemiclosedAt_iff_of_isWeaklySeqClosed`, `IsDemiclosedOn`,
  `isDemiclosedOn_def`, `isDemiclosedOn_iff`, `isDemiclosedAt_univ_id_sub_zero_iff`, alongside
  the infinite-dimensional non-demiclosedness benchmark
  `lipschitzWith_one_norm_smul_lp_single`,
  `not_isDemiclosedAt_closedBall_norm_smul_lp_single`, and
  `not_isDemiclosedOn_closedBall_norm_smul_lp_single`.
- `\label{thm:demiclosed}` (lines 559–566): `isNonexpansiveOn_isDemiclosedOn_id_sub`,
  `browder_demiclosed_principle`.
- `\label{lem:x-in-FixT}` (lines 575–586): `weakLimit_mem_fixedPoints_of_tendsto_sub_zero`,
  `weakLimit_mem_fixedPoints_inter_of_isClosed_convex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17064

open Filter MonotoneOperator Optimization Set Topology
open scoped InnerProductSpace NNReal

/-! ### Quasi-Nonexpansiveness Bridges and Lipschitz Implication -/

section QuasiNonexpansiveBridges

variable {E : Type*} [NormedAddCommGroup E]

/-- Characterization of `Optimization.IsQuasiNonexpansiveOn` directly in terms of
`Function.fixedPoints T ∩ D`: for every $x \in D$ and $y \in \mathrm{Fix}(T) \cap D$,
$\|T(x) - y\| \le \|x - y\|$. -/
theorem isQuasiNonexpansiveOn_iff_fixedPoints_inter {D : Set E} {T : E → E} :
    Optimization.IsQuasiNonexpansiveOn D T ↔
      ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ Function.fixedPoints T ∩ D → ‖T x - y‖ ≤ ‖x - y‖ := by
  rw [Optimization.isQuasiNonexpansiveOn_iff]
  refine forall₂_congr fun x _ ↦ ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · exact h (mem_fixedPointsOn_iff.mpr ⟨hy.2, hy.1⟩)
  · rw [mem_fixedPointsOn_iff] at hy
    exact h ⟨hy.2, hy.1⟩

/-- On `Set.univ`, subset quasi-nonexpansiveness (`Optimization.IsQuasiNonexpansiveOn`) is
equivalent to ambient quasi-nonexpansiveness (`MonotoneOperator.IsQuasiNonexpansive`). -/
theorem isQuasiNonexpansiveOn_univ_iff {T : E → E} :
    Optimization.IsQuasiNonexpansiveOn Set.univ T ↔ MonotoneOperator.IsQuasiNonexpansive T := by
  simp only [Optimization.isQuasiNonexpansiveOn_iff, mem_univ, forall_true_left, fixedPointsOn_univ,
    MonotoneOperator.isQuasiNonexpansive_iff]

/-- Every operator that is `1`-Lipschitz (`LipschitzOnWith 1`) on $D \subseteq E$ is
quasi-nonexpansive on $D$. -/
theorem isQuasiNonexpansiveOn_of_lipschitzOnWith_one {D : Set E} {T : E → E}
    (hT : LipschitzOnWith 1 T D) : Optimization.IsQuasiNonexpansiveOn D T := by
  rw [Optimization.isQuasiNonexpansiveOn_iff]
  intro x hx y hy
  rw [mem_fixedPointsOn_iff] at hy
  have hd := hT.dist_le_mul x hx y hy.1
  simpa only [hy.2.eq, NNReal.coe_one, one_mul, dist_eq_norm] using hd

end QuasiNonexpansiveBridges

/-! ### Half-Space Characterization and Closedness/Convexity of Fixed-Point Sets -/

section HalfSpaceFixedPoints

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Half-space intersection characterization of $\mathrm{Fix}(T) \cap D$ for an operator $T$ that
is quasi-nonexpansive on a nonempty subset $D$ of a real inner product space $H$:
$$\mathrm{Fix}(T) \cap D = \bigcap_{x \in D}
  \left\{y \in D \;\middle|\; \langle y - T(x), x - T(x) \rangle \le
    \frac{1}{2} \|T(x) - x\|^2\right\}.$$ -/
theorem fixedPoints_inter_eq_biInter_halfSpace {D : Set H} {T : H → H} (hD : D.Nonempty)
    (hT : Optimization.IsQuasiNonexpansiveOn D T) :
    Function.fixedPoints T ∩ D =
      ⋂ x ∈ D, {y ∈ D | ⟪y - T x, x - T x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖T x - x‖ ^ 2} := by
  rw [isQuasiNonexpansiveOn_iff_fixedPoints_inter] at hT
  ext y
  simp only [mem_inter_iff, Function.mem_fixedPoints_iff, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨hyT, hyD⟩ x hx
    refine ⟨hyD, ?_⟩
    have hqne : ‖T x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hT hx ⟨hyT, hyD⟩) 2
    have hsub : (y - T x) - (x - T x) = y - x := by abel
    have hexp : ‖y - x‖ ^ 2 =
        ‖y - T x‖ ^ 2 - 2 * ⟪y - T x, x - T x⟫_ℝ + ‖x - T x‖ ^ 2 := by
      rw [← hsub, norm_sub_sq_real]
    rw [norm_sub_rev y x, norm_sub_rev y (T x), norm_sub_rev x (T x)] at hexp
    linarith
  · intro hy
    obtain ⟨x₀, hx₀⟩ := hD
    have hyD : y ∈ D := (hy x₀ hx₀).1
    have hyy : ⟪y - T y, y - T y⟫_ℝ ≤ (1 / 2 : ℝ) * ‖T y - y‖ ^ 2 := (hy y hyD).2
    rw [real_inner_self_eq_norm_sq, norm_sub_rev y (T y)] at hyy
    have hzero : ‖T y - y‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (T y - y)]) (norm_nonneg _)
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hzero), hyD⟩

/-- If $D$ is a closed convex subset of a real inner product space $H$ and $T : H \to H$ is
quasi-nonexpansive on $D$, then $\mathrm{Fix}(T) \cap D$ is closed and convex. -/
theorem isQuasiNonexpansiveOn_isClosed_and_convex_fixedPoints_inter {D : Set H}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {T : H → H}
    (hT : Optimization.IsQuasiNonexpansiveOn D T) :
    IsClosed (Function.fixedPoints T ∩ D) ∧ Convex ℝ (Function.fixedPoints T ∩ D) := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp only [inter_empty, isClosed_empty, convex_empty, and_self]
  · rw [fixedPoints_inter_eq_biInter_halfSpace hD hT]
    refine ⟨isClosed_biInter fun x _ ↦ ?_, convex_iInter fun x ↦ convex_iInter fun _ ↦ ?_⟩
    · change IsClosed (D ∩ {y : H | ⟪y - T x, x - T x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖T x - x‖ ^ 2})
      refine hD_closed.inter (isClosed_le ?_ continuous_const)
      exact Continuous.inner (continuous_id.sub continuous_const) continuous_const
    · intro u hu v hv a b ha hb hab
      refine ⟨hD_conv hu.1 hv.1 ha hb hab, ?_⟩
      have hcomb : (a • u + b • v) - T x = a • (u - T x) + b • (v - T x) := by
        calc (a • u + b • v) - T x
            = (a • u + b • v) - (a + b) • T x := by rw [hab, one_smul]
          _ = a • (u - T x) + b • (v - T x) := by rw [add_smul, smul_sub, smul_sub]; abel
      calc ⟪(a • u + b • v) - T x, x - T x⟫_ℝ
          = a * ⟪u - T x, x - T x⟫_ℝ + b * ⟪v - T x, x - T x⟫_ℝ := by
              rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        _ ≤ a * ((1 / 2 : ℝ) * ‖T x - x‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖T x - x‖ ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
        _ = (a + b) * ((1 / 2 : ℝ) * ‖T x - x‖ ^ 2) := by ring
        _ = (1 / 2 : ℝ) * ‖T x - x‖ ^ 2 := by rw [hab, one_mul]

/-- If $D$ is a closed convex subset of a real inner product space $H$ and $T : H \to H$ is
`1`-Lipschitz on $D$, then $\mathrm{Fix}(T) \cap D$ is closed and convex. -/
theorem lipschitzOnWith_isClosed_and_convex_fixedPoints_inter {D : Set H}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {T : H → H}
    (hT : LipschitzOnWith 1 T D) :
    IsClosed (Function.fixedPoints T ∩ D) ∧ Convex ℝ (Function.fixedPoints T ∩ D) :=
  isQuasiNonexpansiveOn_isClosed_and_convex_fixedPoints_inter
    hD_closed hD_conv (isQuasiNonexpansiveOn_of_lipschitzOnWith_one hT)

end HalfSpaceFixedPoints

/-! ### Demiclosed Operators and Browder's Demiclosedness Principle -/

section Demiclosed

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator $T : H \to H$ on a real inner product space is *demiclosed at $u \in H$ on
$D \subseteq H$* if for every sequence $x : \mathbb{N} \to H$ in $D$ and every $l \in D$ such that
$x_n$ converges weakly to $l$ and $T(x_n)$ converges strongly to $u$, one has $T(l) = u$. -/
@[expose]
def IsDemiclosedAt (D : Set H) (T : H → H) (u : H) : Prop :=
  ∀ ⦃x : ℕ → H⦄, (∀ n, x n ∈ D) → ∀ ⦃l : H⦄, l ∈ D →
    TendstoWeakly x l →
    Filter.Tendsto (fun n ↦ T (x n)) Filter.atTop (nhds u) → T l = u

/-- Definitional equality for `IsDemiclosedAt`. -/
theorem isDemiclosedAt_def (D : Set H) (T : H → H) (u : H) :
    IsDemiclosedAt D T u =
      (∀ ⦃x : ℕ → H⦄, (∀ n, x n ∈ D) → ∀ ⦃l : H⦄, l ∈ D →
        TendstoWeakly x l →
        Filter.Tendsto (fun n ↦ T (x n)) Filter.atTop (nhds u) → T l = u) :=
  rfl

/-- Sequential characterization of `IsDemiclosedAt`. -/
@[simp, grind =]
theorem isDemiclosedAt_iff {D : Set H} {T : H → H} {u : H} :
    IsDemiclosedAt D T u ↔
      ∀ ⦃x : ℕ → H⦄, (∀ n, x n ∈ D) → ∀ ⦃l : H⦄, l ∈ D →
        TendstoWeakly x l →
        Filter.Tendsto (fun n ↦ T (x n)) Filter.atTop (nhds u) → T l = u :=
  Iff.rfl

/-- When $D \subseteq H$ is weakly sequentially closed, every weak limit $l$ of a sequence in $D$
already lies in $D$, so `IsDemiclosedAt` is equivalent to the formulation without an
explicit $l \in D$ hypothesis. -/
theorem isDemiclosedAt_iff_of_isWeaklySeqClosed {D : Set H}
    (hw : IsWeaklySeqClosed D) {T : H → H} {u : H} :
    IsDemiclosedAt D T u ↔
      ∀ (x : ℕ → H), (∀ n, x n ∈ D) → ∀ (l : H),
        TendstoWeakly x l →
        Filter.Tendsto (fun n ↦ T (x n)) Filter.atTop (nhds u) → T l = u := by
  rw [isDemiclosedAt_iff]
  exact ⟨fun h x hx l hxl hTu ↦ h hx (hw.mem_of_tendstoWeakly hx hxl) hxl hTu,
    fun h x hx l _ hxl hTu ↦ h x hx l hxl hTu⟩

/-- An operator $T : H \to H$ on a real inner product space is *demiclosed on $D \subseteq H$* if
it is demiclosed at every point $u \in H$ on $D$. -/
@[expose]
def IsDemiclosedOn (D : Set H) (T : H → H) : Prop :=
  ∀ u : H, IsDemiclosedAt D T u

/-- Definitional equality for `IsDemiclosedOn`. -/
theorem isDemiclosedOn_def (D : Set H) (T : H → H) :
    IsDemiclosedOn D T = (∀ u : H, IsDemiclosedAt D T u) :=
  rfl

/-- Characterization of `IsDemiclosedOn` via `IsDemiclosedAt`. -/
@[simp, grind =]
theorem isDemiclosedOn_iff {D : Set H} {T : H → H} :
    IsDemiclosedOn D T ↔ ∀ u : H, IsDemiclosedAt D T u :=
  Iff.rfl

/-- On `Set.univ`, demiclosedness of `id - T` at `0` coincides with
`MonotoneOperator.IsWeaklyDemiclosedAtZero T`. -/
theorem isDemiclosedAt_univ_id_sub_zero_iff {T : H → H} :
    IsDemiclosedAt Set.univ (id - T) 0 ↔ MonotoneOperator.IsWeaklyDemiclosedAtZero T := by
  rw [isDemiclosedAt_iff, MonotoneOperator.isWeaklyDemiclosedAtZero_iff]
  constructor
  · intro h x l hxl hres
    have h0 : l - T l = 0 :=
      h (fun _ ↦ mem_univ _) (mem_univ l) (tendstoWeakly_iff.mpr hxl) hres
    exact (sub_eq_zero.mp h0).symm
  · intro h x _ l _ hxl hres
    have hfix : T l = l := h x l (tendstoWeakly_iff.mp hxl) hres
    exact sub_eq_zero.mpr hfix.symm

/-- **Browder's demiclosedness principle** for subset-nonexpansive operators: if $T : H \to H$ is
nonexpansive on a subset $D$ of a real inner product space $H$, then $\mathrm{Id} - T$ is
demiclosed on $D$. -/
theorem isNonexpansiveOn_isDemiclosedOn_id_sub {D : Set H} {T : H → H}
    (hT : IsNonexpansiveOn D T) : IsDemiclosedOn D (id - T) := by
  rw [isDemiclosedOn_iff]
  intro u
  rw [isDemiclosedAt_iff]
  intro x hx l hl hxl hTu
  let S' : H → H := fun z ↦ T z + u
  have hS' : ∀ n : ℕ, ‖S' (x n) - S' l‖ ≤ ‖x n - l‖ := fun n ↦ by
    have hsub : S' (x n) - S' l = T (x n) - T l := by
      dsimp only [S']
      abel
    rw [hsub]
    exact hT (hx n) hl
  let r : ℕ → H := fun n ↦ x n - S' (x n)
  have hr : Tendsto (fun n ↦ ‖r n‖) atTop (𝓝 0) := by
    have hr_sub : ∀ n : ℕ, r n = ((id : H → H) - T) (x n) - u := fun n ↦ by
      dsimp only [r, S']
      change x n - (T (x n) + u) = (x n - T (x n)) - u
      abel
    simp_rw [hr_sub]
    simpa only [sub_self, norm_zero] using (hTu.sub (tendsto_const_nhds (x := u))).norm
  have hstep : ∀ n : ℕ,
      ‖l - S' l‖ ^ 2 ≤
        ‖r n‖ ^ 2 + 2 * ‖r n‖ * ‖x n - l‖ - 2 * ⟪x n - l, l - S' l⟫_ℝ := fun n ↦ by
    have h1 : x n - S' l = r n + (S' (x n) - S' l) := by
      dsimp only [r]
      abel
    have hupper : ‖x n - S' l‖ ^ 2 ≤
        ‖r n‖ ^ 2 + 2 * ‖r n‖ * ‖x n - l‖ + ‖x n - l‖ ^ 2 := by
      rw [h1, norm_add_sq_real]
      have hcs : ⟪r n, S' (x n) - S' l⟫_ℝ ≤ ‖r n‖ * ‖x n - l‖ :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hS' n) (norm_nonneg _))
      have hnsq : ‖S' (x n) - S' l‖ ^ 2 ≤ ‖x n - l‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hS' n) 2
      linarith
    have h2 : x n - S' l = (x n - l) + (l - S' l) := by abel
    have hlower : ‖x n - S' l‖ ^ 2 =
        ‖x n - l‖ ^ 2 + 2 * ⟪x n - l, l - S' l⟫_ℝ + ‖l - S' l‖ ^ 2 := by
      rw [h2, norm_add_sq_real]
    linarith
  obtain ⟨C, hC⟩ := hxl.exists_norm_le
  let M : ℝ := max 0 C + ‖l‖
  have hbound : ∀ n : ℕ, ‖x n - l‖ ≤ M := fun n ↦
    calc ‖x n - l‖ ≤ ‖x n‖ + ‖l‖ := norm_sub_le (x n) l
      _ ≤ C + ‖l‖ := add_le_add_left (hC n) ‖l‖
      _ ≤ M := add_le_add_left (le_max_right 0 C) ‖l‖
  have hinner : Tendsto (fun n ↦ ⟪x n - l, l - S' l⟫_ℝ) atTop (𝓝 0) := by
    have hsub := (hxl.tendsto_inner_left (l - S' l)).sub
      (tendsto_const_nhds (x := ⟪l, l - S' l⟫_ℝ))
    rw [sub_self] at hsub
    exact hsub.congr fun n ↦ (inner_sub_left (x n) l (l - S' l)).symm
  have hprod : Tendsto (fun n ↦ 2 * ‖r n‖ * ‖x n - l‖) atTop (𝓝 0) :=
    squeeze_zero (g := fun n ↦ 2 * ‖r n‖ * M) (fun _ ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_left (hbound n) (by positivity))
      (by simpa using (hr.const_mul 2).mul_const M)
  have hrhs : Tendsto
      (fun n ↦ ‖r n‖ ^ 2 + 2 * ‖r n‖ * ‖x n - l‖ - 2 * ⟪x n - l, l - S' l⟫_ℝ)
      atTop (𝓝 0) := by
    simpa using ((hr.pow 2).add hprod).sub (hinner.const_mul 2)
  have hsq_le : ‖l - S' l‖ ^ 2 ≤ 0 :=
    ge_of_tendsto hrhs (Eventually.of_forall hstep)
  have hzero : l - S' l = 0 :=
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg (l - S' l)])
  dsimp only [S'] at hzero
  change l - T l = u
  exact eq_of_sub_eq_zero (by rw [← sub_sub] at hzero; exact hzero)

/-- **Browder's demiclosedness principle** for `1`-Lipschitz operators on subsets: if $T : H \to H$
satisfies `LipschitzOnWith 1 T D` on a subset $D$ of a real inner product space $H$, then
$\mathrm{Id} - T$ is demiclosed on $D$. -/
theorem browder_demiclosed_principle {D : Set H} {T : H → H}
    (hT : LipschitzOnWith 1 T D) : IsDemiclosedOn D (id - T) := by
  have hT_ne : IsNonexpansiveOn D T := fun x hx y hy ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using hT.dist_le_mul x hx y hy
  exact isNonexpansiveOn_isDemiclosedOn_id_sub hT_ne

/-- Fixed-point membership criterion via Browder's demiclosedness principle: if $T : H \to H$ is
`1`-Lipschitz on $D \subseteq H$, $x : \mathbb{N} \to H$ is a sequence in $D$ converging weakly to
$p \in D$, and $x_n - T(x_n) \to 0$ strongly, then $p \in \mathrm{Fix}(T)$. -/
theorem weakLimit_mem_fixedPoints_of_tendsto_sub_zero {D : Set H} {T : H → H}
    (hT : LipschitzOnWith 1 T D) {x : ℕ → H} (hx : ∀ n, x n ∈ D) {p : H} (hp : p ∈ D)
    (hw : TendstoWeakly x p)
    (he : Filter.Tendsto (fun n ↦ x n - T (x n)) Filter.atTop (nhds 0)) :
    p ∈ Function.fixedPoints T := by
  have h0 : p - T p = 0 := browder_demiclosed_principle hT 0 hx hp hw he
  exact (sub_eq_zero.mp h0).symm

/-- Fixed-point and domain membership on closed convex subsets: if $D \subseteq H$ is closed and
convex, $T : H \to H$ is `1`-Lipschitz on $D$, $x : \mathbb{N} \to H$ is a sequence in $D$
converging weakly to $p \in H$, and $x_n - T(x_n) \to 0$ strongly, then
$p \in \mathrm{Fix}(T) \cap D$. -/
theorem weakLimit_mem_fixedPoints_inter_of_isClosed_convex {D : Set H}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {T : H → H}
    (hT : LipschitzOnWith 1 T D) {x : ℕ → H} (hx : ∀ n, x n ∈ D) {p : H}
    (hw : TendstoWeakly x p)
    (he : Filter.Tendsto (fun n ↦ x n - T (x n)) Filter.atTop (nhds 0)) :
    p ∈ Function.fixedPoints T ∩ D := by
  have hp : p ∈ D :=
    (convex_isWeaklySeqClosed_of_isClosed hD_conv hD_closed).mem_of_tendstoWeakly hx hw
  exact ⟨weakLimit_mem_fixedPoints_of_tendsto_sub_zero hT hx hp hw he, hp⟩

end Demiclosed

/-! ### Concrete Separation Benchmarks -/

section SeparationBenchmarks

/-- On $[-1, 1] \subseteq \mathbb{R}$, the discontinuous piecewise-halving map
$x \mapsto x / 2$ for $|x| \le 1 / 2$ and $x \mapsto 0$ otherwise has `{0}` as its fixed-point set
in $[-1, 1]$. -/
theorem fixedPoints_inter_Icc_if_abs_le :
    Function.fixedPoints (fun x : ℝ ↦ if |x| ≤ 1 / 2 then x / 2 else 0) ∩
        Set.Icc (-1 : ℝ) 1 =
      {0} := by
  ext x
  simp only [mem_inter_iff, Function.mem_fixedPoints_iff, mem_Icc, mem_singleton_iff]
  constructor
  · rintro ⟨hfix, -⟩
    split_ifs at hfix with h
    · linarith
    · linarith
  · rintro rfl
    norm_num

/-- The discontinuous piecewise-halving map $x \mapsto x / 2$ for $|x| \le 1 / 2$ and
$x \mapsto 0$ otherwise is quasi-nonexpansive on $[-1, 1] \subseteq \mathbb{R}$. -/
theorem isQuasiNonexpansiveOn_Icc_if_abs_le :
    Optimization.IsQuasiNonexpansiveOn (Set.Icc (-1 : ℝ) 1)
      (fun x : ℝ ↦ if |x| ≤ 1 / 2 then x / 2 else 0) := by
  rw [isQuasiNonexpansiveOn_iff_fixedPoints_inter, fixedPoints_inter_Icc_if_abs_le]
  intro x _ y hy
  rw [mem_singleton_iff.mp hy, sub_zero, sub_zero]
  split_ifs with h
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_two' ℝ)]
    linarith [abs_nonneg x]
  · simp only [norm_zero, norm_nonneg]

/-- The discontinuous piecewise-halving map $x \mapsto x / 2$ for $|x| \le 1 / 2$ and
$x \mapsto 0$ otherwise is not `1`-Lipschitz on $[-1, 1] \subseteq \mathbb{R}$. -/
theorem not_lipschitzOnWith_one_Icc_if_abs_le :
    ¬ LipschitzOnWith 1 (fun x : ℝ ↦ if |x| ≤ 1 / 2 then x / 2 else 0)
        (Set.Icc (-1 : ℝ) 1) := by
  intro hT
  have hdist := hT.dist_le_mul (1 / 2 : ℝ) (by norm_num) (5 / 8 : ℝ) (by norm_num)
  norm_num [Real.dist_eq] at hdist

/-- Quasi-nonexpansiveness on $[-1, 1] \subseteq \mathbb{R}$ is strictly weaker than
`LipschitzOnWith 1`, even among self-maps of $[-1, 1]$. -/
theorem exists_isQuasiNonexpansiveOn_Icc_not_lipschitzOnWith_one :
    ∃ T : ℝ → ℝ, Set.MapsTo T (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1) ∧
      Optimization.IsQuasiNonexpansiveOn (Set.Icc (-1 : ℝ) 1) T ∧
      ¬ LipschitzOnWith 1 T (Set.Icc (-1 : ℝ) 1) := by
  refine ⟨fun x ↦ if |x| ≤ 1 / 2 then x / 2 else 0, fun x _ ↦ ?_,
    isQuasiNonexpansiveOn_Icc_if_abs_le, not_lipschitzOnWith_one_Icc_if_abs_le⟩
  dsimp only
  split_ifs with h
  · rw [abs_le] at h
    exact ⟨by linarith, by linarith⟩
  · norm_num

/-- On $\ell^2(\mathbb{N}, \mathbb{R})$, the radial-to-first-basis map
$x \mapsto \|x\| e_0$ is globally `1`-Lipschitz (`LipschitzWith 1`). -/
theorem lipschitzWith_one_norm_smul_lp_single :
    LipschitzWith 1
      (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
        ‖x‖ • (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul,
    norm_lp_single_one, mul_one, Real.norm_eq_abs]
  exact abs_norm_sub_norm_le x y

/-- On $\ell^2(\mathbb{N}, \mathbb{R})$, the `1`-Lipschitz map $x \mapsto \|x\| e_0$ is not
demiclosed at $e_0$ on the closed unit ball `Metric.closedBall 0 1`: the orthonormal basis vectors
$e_n$ lie in `Metric.closedBall 0 1` and converge weakly to $0 \in \mathrm{closedBall}(0, 1)$,
while $\|e_n\| e_0 = e_0 \to e_0 \ne 0$. -/
theorem not_isDemiclosedAt_closedBall_norm_smul_lp_single :
    ¬ IsDemiclosedAt (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
        (fun x ↦ ‖x‖ • (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2))
        (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro h
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_mem : ∀ n : ℕ, e n ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_lp_single_one]
  have h0_mem : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ Metric.closedBall 0 1 :=
    Metric.mem_closedBall_self zero_le_one
  have himg : Tendsto (fun n ↦ ‖e n‖ • e 0) atTop (𝓝 (e 0)) := by
    have heq : (fun n : ℕ ↦ ‖e n‖ • e 0) = fun _ ↦ e 0 := by
      ext n
      rw [norm_lp_single_one, one_smul]
    rw [heq]
    exact tendsto_const_nhds
  have hval := h he_mem h0_mem tendstoWeakly_lp_single_zero himg
  simp only [norm_zero, zero_smul] at hval
  have hnorm : (0 : ℝ) = 1 := by
    have hcongr := congrArg norm hval
    rwa [norm_zero, norm_lp_single_one] at hcongr
  exact zero_ne_one hnorm

/-- On $\ell^2(\mathbb{N}, \mathbb{R})$, the `1`-Lipschitz map $x \mapsto \|x\| e_0$ is not
demiclosed on the closed unit ball `Metric.closedBall 0 1`. -/
theorem not_isDemiclosedOn_closedBall_norm_smul_lp_single :
    ¬ IsDemiclosedOn (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
        (fun x ↦ ‖x‖ • (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) :=
  fun h ↦ not_isDemiclosedAt_closedBall_norm_smul_lp_single (h _)

end SeparationBenchmarks

end Papers.arxiv_2602_17064
