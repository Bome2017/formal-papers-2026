module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Radial measures of
   pseudo-cones", arXiv:2601.06594 (v1), https://arxiv.org/abs/2601.06594. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06594.DualMinkowski

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Counterexamples to Three Intermediate Claims in `arXiv:2601.06594v1`

Explicit finite-dimensional counterexamples on genuine Euclidean cones and $C$-pseudo-cones
refuting three intermediate claims in Rolf Schneider's *Radial measures of pseudo-cones*
(`arXiv:2601.06594v1`):

1. **Discontinuity of $h_K$ on $\partial C^\circ$ in dimension $n \ge 3$**
   (`Radial.measures.tex`, line 248): on the three-dimensional second-order (ice-cream) cone
   `iceCreamConeFinThree` in $\mathbb{R}^3$, the parabolic slice `parabolicSliceIceCream` is a
   $C$-pseudo-cone whose support function $h_K$ has value $-1/\sqrt{2}$ at the boundary dual
   direction $u_0 = (1/\sqrt{2}, 0, -1/\sqrt{2}) \in \partial C^\circ$, while along the boundary
   dual arc $u(s) = ((1 - s^2)/(1 + s^2), 2s/(1 + s^2), -1)/\sqrt{2} \in \partial C^\circ$
   ($0 < s < 1$) we have $h_K(u(s)) = 0$ even though $u(s) \to u_0$ as $s \to 0^+$.
2. **Singular outer normal of a Wulff shape failing $f(u_*) = |\langle \varrho_{[f]}(v)v,
   u_* \rangle|$** (`Radial.measures.tex`, lines 274–279 and 290–291): on the nonnegative
   quadrant `nonnegQuadrantFinTwo` in $\mathbb{R}^2$ with the continuous positive weight
   `maxNegCoordFinTwo` $f(u) = \max(-u_0, -u_1)$ on $\mathrm{cl}\,\Omega_{C^\circ}$, the Wulff
   shape $[f]$ equals the shifted quadrant `shiftedQuadrantFinTwo`. At the diagonal direction
   $v_0 = (1/\sqrt{2}, 1/\sqrt{2}) \in \Omega_C$, the boundary point $\varrho_{[f]}(v_0)v_0 =
   (1, 1)$ is singular, and the diagonal outer unit normal $u_* = (-1/\sqrt{2}, -1/\sqrt{2})$
   satisfies $f(u_*) = 1/\sqrt{2} \ne \sqrt{2} = |\langle \varrho_{[f]}(v_0)v_0, u_* \rangle|$
   and fails to maximize $u \mapsto f(u)/|\langle v_0, u \rangle|$ on
   $\mathrm{cl}\,\Omega_{C^\circ}$.
3. **Failure of pointwise convergence of $\overline{h}_{K_i}$ on $\partial \Omega_{C^\circ}$
   under pseudo-cone convergence** (`Radial.measures.tex`, line 431): on `iceCreamConeFinThree`,
   the tilted slices $K_i = \{x \in C \mid x_2 - x_0 \ge 1 - x_2 / (i + 1)\}$ converge as
   $C$-pseudo-cones to $K_0 = \{x \in C \mid x_2 - x_0 \ge 1\}$, yet at the boundary dual unit
   vector $u_0 = (1/\sqrt{2}, 0, -1/\sqrt{2}) \in \partial\Omega_{C^\circ}$ we have
   $\overline{h}_{K_i}(u_0) = 0$ for all $i \in \mathbb{N}$ while
   $\overline{h}_{K_0}(u_0) = 1/\sqrt{2}$.

## Main declarations

- **Counterexample 1**: `iceCreamConeFinThree`, `salient_iceCreamConeFinThree`,
  `interior_iceCreamConeFinThree_nonempty`, `mem_polarCone_iceCreamConeFinThree`,
  `parabolicSliceIceCream`, `isCPseudoCone_parabolicSliceIceCream`, `iceCreamDualRaySeq`,
  `iceCreamDualRayLimit`, `tendsto_iceCreamDualRaySeq`,
  `pseudoSupportFun_parabolicSliceIceCream_limit`, `pseudoSupportFun_parabolicSliceIceCream_seq`,
  `discontinuousOn_pseudoSupportFun_polarCone`.
- **Counterexample 2**: `maxNegCoordFinTwo`, `continuousOn_maxNegCoordFinTwo`,
  `maxNegCoordFinTwo_pos_of_mem_closure_omegaDualCone`, `closedWulffShape_maxNegCoordFinTwo_eq`,
  `diagUnitFinTwo`, `diagUnitFinTwo_mem_omegaCone`,
  `pseudoRadialMap_shiftedQuadrantFinTwo_diagUnit`,
  `isPseudoOuterNormal_shiftedQuadrantFinTwo_negDiagUnit`,
  `maxNegCoordFinTwo_negDiagUnit_ne_abs_inner`,
  `not_isMaxOn_maxNegCoordFinTwo_div_inner_negDiagUnit`.
- **Counterexample 3**: `tiltedIceCreamLimit`, `tiltedIceCreamSeq`,
  `isCPseudoCone_tiltedIceCreamLimit`, `isCPseudoCone_tiltedIceCreamSeq`,
  `iceCreamAxisFinThree`, `neg_iceCreamAxisFinThree_mem_interior_polarCone`,
  `tendstoPseudoCone_tiltedIceCreamSeq`, `iceCreamDualRayLimitUnit`,
  `iceCreamDualRayLimitUnit_mem_closure_omegaDualCone`,
  `absPseudoSupportFun_tiltedIceCreamLimit_eq`, `absPseudoSupportFun_tiltedIceCreamSeq_eq_zero`,
  `not_tendsto_absPseudoSupportFun_tiltedIceCreamSeq`.

## Source correspondence

`Radial.measures.tex` (`arXiv:2601.06594v1`):
- Section 3 (line 248): Counterexample 1 (`discontinuousOn_pseudoSupportFun_polarCone`).
- Section 3 (lines 274–279, 290–291, `(3.4)`, `(3.3b)`): Counterexample 2
  (`maxNegCoordFinTwo_negDiagUnit_ne_abs_inner`,
  `not_isMaxOn_maxNegCoordFinTwo_div_inner_negDiagUnit`).
- Section 4 (line 431): Counterexample 3 (`not_tendsto_absPseudoSupportFun_tiltedIceCreamSeq`).

## Formalization notes

See `README.md#formalization-notes` for full mathematical discussion of all three notes.
-/

public section

open Convex Filter Metric Module Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2601_06594

/-! ### Private coordinate and inner-product helpers -/

private noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp]
private lemma vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl

@[simp]
private lemma vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

private lemma inner_vec2_left (x y : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪vec2 x y, z⟫ = x * z 0 + y * z 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma inner_vec2_right (z : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    ⟪z, vec2 x y⟫ = z 0 * x + z 1 * y := by
  rw [real_inner_comm, inner_vec2_left]
  ring

private noncomputable def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

@[simp]
private lemma vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl

@[simp]
private lemma vec3_one (x y z : ℝ) : vec3 x y z 1 = y := rfl

@[simp]
private lemma vec3_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

private lemma inner_vec3_left (x y z : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    ⟪vec3 x y z, w⟫ = x * w 0 + y * w 1 + z * w 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm, add_assoc]

private lemma inner_vec3_right (w : EuclideanSpace ℝ (Fin 3)) (x y z : ℝ) :
    ⟪w, vec3 x y z⟫ = w 0 * x + w 1 * y + w 2 * z := by
  rw [real_inner_comm, inner_vec3_left]
  ring

private lemma two_dim_cauchy_schwarz {x₀ x₁ y₀ y₁ : ℝ} :
    x₀ * y₀ + x₁ * y₁ ≤ Real.sqrt (x₀ ^ 2 + x₁ ^ 2) * Real.sqrt (y₀ ^ 2 + y₁ ^ 2) := by
  set r₁ := Real.sqrt (x₀ ^ 2 + x₁ ^ 2)
  set r₂ := Real.sqrt (y₀ ^ 2 + y₁ ^ 2)
  have hr₁ : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂ : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr₁_sq : r₁ ^ 2 = x₀ ^ 2 + x₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hr₂_sq : r₂ ^ 2 = y₀ ^ 2 + y₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : (x₀ * y₀ + x₁ * y₁) ^ 2 ≤ (r₁ * r₂) ^ 2 := by
    rw [mul_pow, hr₁_sq, hr₂_sq]
    nlinarith [sq_nonneg (x₀ * y₁ - x₁ * y₀)]
  nlinarith [sq_nonneg (r₁ * r₂ - (x₀ * y₀ + x₁ * y₁)), mul_nonneg hr₁ hr₂]

private lemma recessionCone_subset_cone_of_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : ProperCone ℝ E} {S : Set E} (hne : S.Nonempty) (hSC : S ⊆ (C : Set E)) :
    (Set.recessionCone ℝ S : Set E) ⊆ (C : Set E) := by
  intro w hw
  obtain ⟨x₀, hx₀⟩ := hne
  have hray : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ • x₀ + w ∈ (C : Set E) := fun n ↦ by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    have hmem : x₀ + ((n : ℝ) + 1) • w ∈ S :=
      Set.mem_recessionCone.mp hw x₀ hx₀ ((n : ℝ) + 1) hpos.le
    have hCmem : ((n : ℝ) + 1)⁻¹ • (x₀ + ((n : ℝ) + 1) • w) ∈ (C : Set E) :=
      C.smul_mem (hSC hmem) (inv_nonneg.mpr hpos.le)
    rwa [smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hCmem
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x₀ + w) atTop (nhds w) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (hinv.smul_const x₀).add tendsto_const_nhds
  exact C.isClosed.mem_of_tendsto hlim (Eventually.of_forall hray)

/-! ### Section 1: Counterexample 1 — Discontinuity of $h_K$ on $\partial C^\circ$ ($n = 3$) -/

section CounterexampleOne

/-- The three-dimensional second-order (ice-cream) cone
$C = \{x \in \mathbb{R}^3 \mid \sqrt{x_0^2 + x_1^2} \le x_2\}$. -/
noncomputable def iceCreamConeFinThree : ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {x | Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ x 2}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ x 2 at hx
    change Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ≤ y 2 at hy
    change Real.sqrt ((x 0 + y 0) ^ 2 + (x 1 + y 1) ^ 2) ≤ x 2 + y 2
    have hx₂ : 0 ≤ x 2 := (Real.sqrt_nonneg _).trans hx
    have hy₂ : 0 ≤ y 2 := (Real.sqrt_nonneg _).trans hy
    rw [Real.sqrt_le_left (by linarith)]
    have hcs : x 0 * y 0 + x 1 * y 1 ≤ x 2 * y 2 :=
      two_dim_cauchy_schwarz.trans (mul_le_mul hx hy (Real.sqrt_nonneg _) hx₂)
    have hx_sq : x 0 ^ 2 + x 1 ^ 2 ≤ x 2 ^ 2 := by
      have h1 := Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)
      nlinarith [Real.sqrt_nonneg (x 0 ^ 2 + x 1 ^ 2)]
    have hy_sq : y 0 ^ 2 + y 1 ^ 2 ≤ y 2 ^ 2 := by
      have h1 := Real.sq_sqrt (by positivity : 0 ≤ y 0 ^ 2 + y 1 ^ 2)
      nlinarith [Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2)]
    nlinarith
  smul_mem' := by
    intro c x hx
    change Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ x 2 at hx
    change Real.sqrt (((c : ℝ) * x 0) ^ 2 + ((c : ℝ) * x 1) ^ 2) ≤ (c : ℝ) * x 2
    have hrew : ((c : ℝ) * x 0) ^ 2 + ((c : ℝ) * x 1) ^ 2 =
        (c : ℝ) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
    rw [hrew, Real.sqrt_mul (sq_nonneg (c : ℝ)), Real.sqrt_sq c.2]
    exact mul_le_mul_of_nonneg_left hx c.2
  isClosed' :=
    isClosed_le
      (Real.continuous_sqrt.comp (((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2).add
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.pow 2)))
      (EuclideanSpace.proj (2 : Fin 3)).continuous

/-- Definitional unfolding of `iceCreamConeFinThree`. -/
theorem iceCreamConeFinThree_def :
    (iceCreamConeFinThree : Set (EuclideanSpace ℝ (Fin 3))) =
      {x | Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ x 2} := by
  unfold iceCreamConeFinThree
  rfl

@[simp, grind =]
theorem mem_iceCreamConeFinThree {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ iceCreamConeFinThree ↔ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ x 2 := by
  unfold iceCreamConeFinThree
  rfl

theorem mem_coe_iceCreamConeFinThree {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ (iceCreamConeFinThree : Set (EuclideanSpace ℝ (Fin 3))) ↔
      Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ x 2 := by
  unfold iceCreamConeFinThree
  rfl

/-- `iceCreamConeFinThree` is salient. -/
theorem salient_iceCreamConeFinThree :
    ((iceCreamConeFinThree : PointedCone ℝ (EuclideanSpace ℝ (Fin 3))) :
      ConvexCone ℝ (EuclideanSpace ℝ (Fin 3))).Salient := by
  intro x hx hx0 hnx
  apply hx0
  have hx' : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ x 2 := mem_iceCreamConeFinThree.mp hx
  have hnx' : Real.sqrt ((-x) 0 ^ 2 + (-x) 1 ^ 2) ≤ (-x) 2 := mem_iceCreamConeFinThree.mp hnx
  have hx₂ : 0 ≤ x 2 := (Real.sqrt_nonneg _).trans hx'
  have hnx₂ : 0 ≤ -x 2 := (Real.sqrt_nonneg _).trans (by simpa using hnx')
  have h2 : x 2 = 0 := by linarith
  have hsq : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ 0 := h2 ▸ hx'
  have hsum : x 0 ^ 2 + x 1 ^ 2 ≤ 0 := by
    have h0 : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) = 0 := le_antisymm hsq (Real.sqrt_nonneg _)
    have h1 := congrArg (· ^ 2) h0
    rw [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at h1
    exact h1.le
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  ext i
  fin_cases i <;> assumption

/-- `iceCreamConeFinThree` has nonempty interior. -/
theorem interior_iceCreamConeFinThree_nonempty :
    (interior (iceCreamConeFinThree : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty := by
  refine ⟨vec3 0 0 1, mem_interior.mpr ⟨Metric.ball (vec3 0 0 1) (1 / 4), fun x hx ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
  have hc : ∀ i : Fin 3, |x i - vec3 0 0 1 i| < 1 / 4 := fun i ↦
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - vec3 0 0 1) i)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  have hx0 : |x 0| < 1 / 4 := by simpa using hc 0
  have hx1 : |x 1| < 1 / 4 := by simpa using hc 1
  have hx2 : 3 / 4 < x 2 := by linarith [(abs_lt.mp (hc 2)).1, vec3_two 0 0 1]
  rw [mem_coe_iceCreamConeFinThree, Real.sqrt_le_left (by linarith)]
  have hs0 : x 0 ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith [abs_lt.mp hx0]
  have hs1 : x 1 ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith [abs_lt.mp hx1]
  nlinarith

/-- Membership in the polar cone of `iceCreamConeFinThree` is characterized by
$\sqrt{u_0^2 + u_1^2} \le -u_2$. -/
theorem mem_polarCone_iceCreamConeFinThree {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ polarCone iceCreamConeFinThree ↔ Real.sqrt (u 0 ^ 2 + u 1 ^ 2) ≤ -u 2 := by
  rw [mem_polarCone]
  refine ⟨fun hu ↦ ?_, fun hu y hy ↦ ?_⟩
  · have hu2 : u 2 ≤ 0 := by
      have h := hu (vec3 0 0 1) (by simp)
      rw [inner_vec3_right] at h
      linarith
    set r : ℝ := Real.sqrt (u 0 ^ 2 + u 1 ^ 2)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hmem : vec3 (u 0) (u 1) r ∈ iceCreamConeFinThree := by
      rw [mem_iceCreamConeFinThree]
      simp [r]
    have hinner : u 0 * u 0 + u 1 * u 1 + u 2 * r ≤ 0 := by
      have h := hu (vec3 (u 0) (u 1) r) hmem
      rw [inner_vec3_right] at h
      exact h
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
    · linarith
    · have hprod : r * (r + u 2) ≤ 0 := by nlinarith
      have hsum : r + u 2 ≤ 0 := nonpos_of_mul_nonpos_right hprod hr_pos
      linarith
  · rw [mem_iceCreamConeFinThree] at hy
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    have hcs : u 0 * y 0 + u 1 * y 1 ≤ (-u 2) * y 2 :=
      two_dim_cauchy_schwarz.trans
        (mul_le_mul hu hy (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) hu))
    simp only [RCLike.inner_apply, conj_trivial]
    nlinarith [mul_comm (y 0) (u 0), mul_comm (y 1) (u 1), mul_comm (y 2) (u 2)]

private lemma sub_zero_nonneg_of_mem_iceCreamCone {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ iceCreamConeFinThree) : 0 ≤ x 2 - x 0 := by
  rw [mem_iceCreamConeFinThree] at hx
  have hx₂ : 0 ≤ x 2 := (Real.sqrt_nonneg _).trans hx
  rw [Real.sqrt_le_left hx₂] at hx
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2 - x 0)]

/-- The parabolic slice $K = \{x \in C \mid 1 \le x_2 - x_0\}$ of the three-dimensional ice-cream
cone. -/
noncomputable def parabolicSliceIceCream : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ (iceCreamConeFinThree : Set (EuclideanSpace ℝ (Fin 3))) | 1 ≤ x 2 - x 0}

/-- Definitional unfolding of `parabolicSliceIceCream`. -/
theorem parabolicSliceIceCream_def :
    parabolicSliceIceCream =
      {x ∈ (iceCreamConeFinThree : Set (EuclideanSpace ℝ (Fin 3))) | 1 ≤ x 2 - x 0} := by
  unfold parabolicSliceIceCream
  rfl

@[simp, grind =]
theorem mem_parabolicSliceIceCream {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ parabolicSliceIceCream ↔ x ∈ iceCreamConeFinThree ∧ 1 ≤ x 2 - x 0 := by
  unfold parabolicSliceIceCream
  rfl

/-- `parabolicSliceIceCream` is an `iceCreamConeFinThree`-pseudo-cone. -/
theorem isCPseudoCone_parabolicSliceIceCream :
    IsCPseudoCone iceCreamConeFinThree parabolicSliceIceCream := by
  have hp : vec3 0 0 1 ∈ parabolicSliceIceCream := by
    refine ⟨?_, ?_⟩
    · rw [mem_coe_iceCreamConeFinThree]
      simp
    · simp
  have hsub : parabolicSliceIceCream ⊆ (iceCreamConeFinThree : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun _ hx ↦ hx.1
  refine ⟨⟨⟨vec3 0 0 1, hp⟩,
    iceCreamConeFinThree.isClosed.inter
      (isClosed_le continuous_const
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.sub
          (EuclideanSpace.proj (0 : Fin 3)).continuous)),
    fun x hx y hy a b ha hb hab ↦ ⟨iceCreamConeFinThree.convex hx.1 hy.1 ha hb hab, by
      change 1 ≤ (a * x 2 + b * y 2) - (a * x 0 + b * y 0)
      nlinarith [hx.2, hy.2]⟩,
    fun h0 ↦ by
      have h1 : (1 : ℝ) ≤ 0 := by simpa using h0.2
      linarith,
    fun y hy r hr ↦ ⟨iceCreamConeFinThree.smul_mem hy.1 (by linarith), by
      change 1 ≤ r * y 2 - r * y 0
      nlinarith [hy.2]⟩⟩, ?_⟩
  ext w
  refine ⟨fun hw ↦ recessionCone_subset_cone_of_nonempty ⟨vec3 0 0 1, hp⟩ hsub hw, fun hw ↦ ?_⟩
  rw [Set.mem_recessionCone]
  intro y hy t ht
  refine ⟨iceCreamConeFinThree.add_mem hy.1 (iceCreamConeFinThree.smul_mem hw ht), ?_⟩
  have hw_sub : 0 ≤ w 2 - w 0 := sub_zero_nonneg_of_mem_iceCreamCone hw
  change 1 ≤ (y 2 + t * w 2) - (y 0 + t * w 0)
  nlinarith [hy.2]

/-- Boundary dual arc $u(s) = \frac{1}{\sqrt{2}}\left(\frac{1 - s^2}{1 + s^2},
\frac{2s}{1 + s^2}, -1\right) \in \partial C^\circ$. -/
noncomputable def iceCreamDualRaySeq (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![((1 - s ^ 2) / (1 + s ^ 2)) / Real.sqrt 2, ((2 * s) / (1 + s ^ 2)) / Real.sqrt 2,
      -(1 / Real.sqrt 2)]

/-- Definitional unfolding of `iceCreamDualRaySeq`. -/
theorem iceCreamDualRaySeq_def (s : ℝ) :
    iceCreamDualRaySeq s =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ![((1 - s ^ 2) / (1 + s ^ 2)) / Real.sqrt 2, ((2 * s) / (1 + s ^ 2)) / Real.sqrt 2,
          -(1 / Real.sqrt 2)] := by
  unfold iceCreamDualRaySeq
  rfl

/-- Limit boundary dual vector $u_0 = (1/\sqrt{2}, 0, -1/\sqrt{2}) \in \partial C^\circ$. -/
noncomputable def iceCreamDualRayLimit : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2)]

/-- Definitional unfolding of `iceCreamDualRayLimit`. -/
theorem iceCreamDualRayLimit_def :
    iceCreamDualRayLimit =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2)] := by
  unfold iceCreamDualRayLimit
  rfl

private lemma iceCreamDualRaySeq_circle_id (s : ℝ) :
    ((1 - s ^ 2) / (1 + s ^ 2)) ^ 2 + ((2 * s) / (1 + s ^ 2)) ^ 2 = 1 := by
  have hden : 1 + s ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Every point `iceCreamDualRaySeq s` lies in `polarCone iceCreamConeFinThree`. -/
theorem iceCreamDualRaySeq_mem_polarCone (s : ℝ) :
    iceCreamDualRaySeq s ∈ polarCone iceCreamConeFinThree := by
  rw [mem_polarCone_iceCreamConeFinThree]
  change Real.sqrt ((((1 - s ^ 2) / (1 + s ^ 2)) / Real.sqrt 2) ^ 2 +
      (((2 * s) / (1 + s ^ 2)) / Real.sqrt 2) ^ 2) ≤ -(-(1 / Real.sqrt 2))
  have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrew : (((1 - s ^ 2) / (1 + s ^ 2)) / Real.sqrt 2) ^ 2 +
      (((2 * s) / (1 + s ^ 2)) / Real.sqrt 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    have hc := iceCreamDualRaySeq_circle_id s
    calc (((1 - s ^ 2) / (1 + s ^ 2)) / Real.sqrt 2) ^ 2 +
          (((2 * s) / (1 + s ^ 2)) / Real.sqrt 2) ^ 2
        = (((1 - s ^ 2) / (1 + s ^ 2)) ^ 2 + ((2 * s) / (1 + s ^ 2)) ^ 2) /
            (Real.sqrt 2) ^ 2 := by ring
      _ = 1 / (Real.sqrt 2) ^ 2 := by rw [hc]
      _ = (1 / Real.sqrt 2) ^ 2 := by ring
  rw [hrew, Real.sqrt_sq (by positivity)]
  linarith

/-- The limit vector `iceCreamDualRayLimit` lies in `polarCone iceCreamConeFinThree`. -/
theorem iceCreamDualRayLimit_mem_polarCone :
    iceCreamDualRayLimit ∈ polarCone iceCreamConeFinThree := by
  rw [mem_polarCone_iceCreamConeFinThree]
  change Real.sqrt ((1 / Real.sqrt 2) ^ 2 + (0 : ℝ) ^ 2) ≤ -(-(1 / Real.sqrt 2))
  have hrew : (1 / Real.sqrt 2) ^ 2 + (0 : ℝ) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by ring
  rw [hrew, Real.sqrt_sq (by positivity)]
  linarith

/-- `iceCreamDualRaySeq s → iceCreamDualRayLimit` as $s \to 0^+$. -/
theorem tendsto_iceCreamDualRaySeq :
    Tendsto iceCreamDualRaySeq (nhdsWithin 0 (Set.Ioi 0)) (nhds iceCreamDualRayLimit) := by
  have hcont : Continuous iceCreamDualRaySeq := by
    unfold iceCreamDualRaySeq
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · dsimp
      refine Continuous.div_const (Continuous.div ?_ ?_ fun s ↦ by positivity) _ <;> fun_prop
    · dsimp
      refine Continuous.div_const (Continuous.div ?_ ?_ fun s ↦ by positivity) _ <;> fun_prop
    · exact continuous_const
  have h0 : iceCreamDualRaySeq 0 = iceCreamDualRayLimit := by
    ext i
    fin_cases i <;> simp [iceCreamDualRaySeq_def, iceCreamDualRayLimit_def]
  exact h0 ▸ hcont.continuousAt.continuousWithinAt

/-- At the limit direction `iceCreamDualRayLimit`, the support function of
`parabolicSliceIceCream` equals $-1/\sqrt{2}$. -/
theorem pseudoSupportFun_parabolicSliceIceCream_limit :
    pseudoSupportFun parabolicSliceIceCream iceCreamDualRayLimit = -(1 / Real.sqrt 2) := by
  have hK := isCPseudoCone_parabolicSliceIceCream
  have hinv_pos : 0 < 1 / Real.sqrt 2 := by positivity
  refine le_antisymm ?_ ?_
  · refine (pseudoSupportFun_le_iff hK.nonempty hK.subset
      iceCreamDualRayLimit_mem_polarCone).mpr fun y hy ↦ ?_
    have hlim_eq : iceCreamDualRayLimit = vec3 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)) := by
      rw [iceCreamDualRayLimit_def]
      rfl
    rw [hlim_eq, inner_vec3_left]
    have hsub : 1 ≤ y 2 - y 0 := hy.2
    nlinarith
  · have hp : vec3 0 1 1 ∈ parabolicSliceIceCream := by
      refine ⟨?_, ?_⟩
      · rw [mem_coe_iceCreamConeFinThree]
        simp
      · simp
    have hle := inner_le_pseudoSupportFun hK.subset iceCreamDualRayLimit_mem_polarCone hp
    have hlim_eq : iceCreamDualRayLimit = vec3 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)) := by
      rw [iceCreamDualRayLimit_def]
      rfl
    rw [hlim_eq, inner_vec3_left, vec3_zero, vec3_one, vec3_two, ← hlim_eq] at hle
    linarith

/-- For every $s > 0$, the support function of `parabolicSliceIceCream` at
`iceCreamDualRaySeq s` equals $0$. -/
theorem pseudoSupportFun_parabolicSliceIceCream_seq {s : ℝ} (hs0 : 0 < s) :
    pseudoSupportFun parabolicSliceIceCream (iceCreamDualRaySeq s) = 0 := by
  have hK := isCPseudoCone_parabolicSliceIceCream
  refine le_antisymm (pseudoSupportFun_nonpos hK.subset (iceCreamDualRaySeq_mem_polarCone s)) ?_
  set a : ℝ := (1 - s ^ 2) / (1 + s ^ 2)
  set b : ℝ := (2 * s) / (1 + s ^ 2)
  have ha_lt : a < 1 := by
    have hnum : 1 - s ^ 2 < 1 + s ^ 2 := by nlinarith [sq_pos_of_pos hs0]
    exact (div_lt_one (by positivity)).mpr hnum
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt
  set t : ℝ := (1 - a)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr h1a_pos
  set y : EuclideanSpace ℝ (Fin 3) := vec3 (t * a) (t * b) t
  have hy_mem : y ∈ parabolicSliceIceCream := by
    refine ⟨?_, ?_⟩
    · rw [mem_coe_iceCreamConeFinThree]
      change Real.sqrt ((t * a) ^ 2 + (t * b) ^ 2) ≤ t
      have hrew : (t * a) ^ 2 + (t * b) ^ 2 = t ^ 2 * (a ^ 2 + b ^ 2) := by ring
      rw [hrew, iceCreamDualRaySeq_circle_id s, mul_one, Real.sqrt_sq ht_pos.le]
    · change 1 ≤ t - t * a
      have hfac : t - t * a = t * (1 - a) := by ring
      rw [hfac, inv_mul_cancel₀ h1a_pos.ne']
  have hle := inner_le_pseudoSupportFun hK.subset (iceCreamDualRaySeq_mem_polarCone s) hy_mem
  have hinner_zero : ⟪iceCreamDualRaySeq s, y⟫ = 0 := by
    have hseq_eq : iceCreamDualRaySeq s =
        vec3 (a / Real.sqrt 2) (b / Real.sqrt 2) (-(1 / Real.sqrt 2)) := by
      rw [iceCreamDualRaySeq_def]
      rfl
    rw [hseq_eq, inner_vec3_left]
    change (a / Real.sqrt 2) * (t * a) + (b / Real.sqrt 2) * (t * b) +
      (-(1 / Real.sqrt 2)) * t = 0
    have hfac : (a / Real.sqrt 2) * (t * a) + (b / Real.sqrt 2) * (t * b) +
        (-(1 / Real.sqrt 2)) * t = (t / Real.sqrt 2) * ((a ^ 2 + b ^ 2) - 1) := by ring
    rw [hfac, iceCreamDualRaySeq_circle_id s]
    ring
  linarith

/-- **Counterexample 1**: `pseudoSupportFun parabolicSliceIceCream` is not continuous on
`polarCone iceCreamConeFinThree`. -/
theorem discontinuousOn_pseudoSupportFun_polarCone :
    ¬ ContinuousOn (pseudoSupportFun parabolicSliceIceCream)
      (polarCone iceCreamConeFinThree : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hcont
  have hlim_tendsto :
      Tendsto (fun s ↦ pseudoSupportFun parabolicSliceIceCream (iceCreamDualRaySeq s))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (pseudoSupportFun parabolicSliceIceCream iceCreamDualRayLimit)) :=
    (hcont iceCreamDualRayLimit iceCreamDualRayLimit_mem_polarCone).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_iceCreamDualRaySeq
        (Eventually.of_forall iceCreamDualRaySeq_mem_polarCone))
  have hev_zero :
      (fun s ↦ pseudoSupportFun parabolicSliceIceCream (iceCreamDualRaySeq s)) =ᶠ[nhdsWithin 0
        (Set.Ioi 0)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pseudoSupportFun_parabolicSliceIceCream_seq hs
  have hzero_tendsto :
      Tendsto (fun s ↦ pseudoSupportFun parabolicSliceIceCream (iceCreamDualRaySeq s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) :=
    tendsto_const_nhds.congr' hev_zero.symm
  have heq : pseudoSupportFun parabolicSliceIceCream iceCreamDualRayLimit = 0 :=
    tendsto_nhds_unique hlim_tendsto hzero_tendsto
  rw [pseudoSupportFun_parabolicSliceIceCream_limit] at heq
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  linarith

end CounterexampleOne

/-! ### Section 2: Counterexample 2 — Singular outer normal of a Wulff shape in $\mathbb{R}^2$ -/

section CounterexampleTwo

/-- The continuous weight function $f(u) = \max(-u_0, -u_1)$ on the unit circle in
$\mathbb{R}^2$. -/
def maxNegCoordFinTwo (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  max (-u.1 0) (-u.1 1)

/-- Definitional unfolding of `maxNegCoordFinTwo`. -/
theorem maxNegCoordFinTwo_def (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    maxNegCoordFinTwo u = max (-u.1 0) (-u.1 1) := by
  unfold maxNegCoordFinTwo
  rfl

@[simp]
theorem maxNegCoordFinTwo_apply (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    maxNegCoordFinTwo u = max (-u.1 0) (-u.1 1) := by
  unfold maxNegCoordFinTwo
  rfl

/-- `maxNegCoordFinTwo` is continuous on `closure (omegaDualCone nonnegQuadrantFinTwo)`. -/
theorem continuousOn_maxNegCoordFinTwo :
    ContinuousOn maxNegCoordFinTwo (closure (omegaDualCone nonnegQuadrantFinTwo)) := by
  have h0 : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ -u.1 0 :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).neg
  have h1 : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ -u.1 1 :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).neg
  exact (h0.max h1).continuousOn

private lemma mem_polarCone_nonnegQuadrantFinTwo {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ polarCone nonnegQuadrantFinTwo ↔ u 0 ≤ 0 ∧ u 1 ≤ 0 := by
  rw [mem_polarCone]
  refine ⟨fun hu ↦ ⟨?_, ?_⟩, fun hu y hy ↦ ?_⟩
  · have h := hu (vec2 1 0) ⟨by simp, by simp⟩
    rw [inner_vec2_right] at h
    linarith
  · have h := hu (vec2 0 1) ⟨by simp, by simp⟩
    rw [inner_vec2_right] at h
    linarith
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    have hy0 : 0 ≤ y 0 := hy.1
    have hy1 : 0 ≤ y 1 := hy.2
    nlinarith [hu.1, hu.2]

/-- `maxNegCoordFinTwo` is strictly positive on `closure (omegaDualCone nonnegQuadrantFinTwo)`. -/
theorem maxNegCoordFinTwo_pos_of_mem_closure_omegaDualCone
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hu : u ∈ closure (omegaDualCone nonnegQuadrantFinTwo)) :
    0 < maxNegCoordFinTwo u := by
  rw [closure_omegaDualCone_eq salient_nonnegQuadrantFinTwo, Set.mem_ofPred_eq,
    mem_polarCone_nonnegQuadrantFinTwo] at hu
  by_contra hle
  push Not at hle
  rw [maxNegCoordFinTwo_apply, max_le_iff] at hle
  have h0 : u.1 0 = 0 := by linarith [hu.1, hle.1]
  have h1 : u.1 1 = 0 := by linarith [hu.2, hle.2]
  have hu0 : u.1 = 0 := by
    ext i
    fin_cases i <;> assumption
  have hnorm := mem_sphere_zero_iff_norm.mp u.2
  simp [hu0] at hnorm

private noncomputable def negUnitZeroFinTwo : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨vec2 (-1) 0, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]⟩

private noncomputable def negUnitOneFinTwo : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨vec2 0 (-1), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]⟩

private lemma negUnitZeroFinTwo_mem_closure :
    negUnitZeroFinTwo ∈ closure (omegaDualCone nonnegQuadrantFinTwo) := by
  rw [closure_omegaDualCone_eq salient_nonnegQuadrantFinTwo, Set.mem_ofPred_eq,
    mem_polarCone_nonnegQuadrantFinTwo]
  simp [negUnitZeroFinTwo]

private lemma negUnitOneFinTwo_mem_closure :
    negUnitOneFinTwo ∈ closure (omegaDualCone nonnegQuadrantFinTwo) := by
  rw [closure_omegaDualCone_eq salient_nonnegQuadrantFinTwo, Set.mem_ofPred_eq,
    mem_polarCone_nonnegQuadrantFinTwo]
  simp [negUnitOneFinTwo]

/-- The Wulff shape of `maxNegCoordFinTwo` on `nonnegQuadrantFinTwo` is `shiftedQuadrantFinTwo`. -/
theorem closedWulffShape_maxNegCoordFinTwo_eq :
    closedWulffShape nonnegQuadrantFinTwo maxNegCoordFinTwo = shiftedQuadrantFinTwo := by
  ext y
  rw [mem_closedWulffShape, mem_shiftedQuadrantFinTwo]
  refine ⟨fun ⟨_, hbound⟩ ↦ ⟨?_, ?_⟩, fun ⟨hy0, hy1⟩ ↦
    ⟨⟨by linarith, by linarith⟩, fun u hu ↦ ?_⟩⟩
  · have h0 := hbound negUnitZeroFinTwo negUnitZeroFinTwo_mem_closure
    have hval : ⟪y, negUnitZeroFinTwo.1⟫ = -y 0 := by
      change ⟪y, vec2 (-1) 0⟫ = -y 0
      rw [inner_vec2_right]
      ring
    have hf : maxNegCoordFinTwo negUnitZeroFinTwo = 1 := by
      simp [maxNegCoordFinTwo_apply, negUnitZeroFinTwo]
    linarith
  · have h1 := hbound negUnitOneFinTwo negUnitOneFinTwo_mem_closure
    have hval : ⟪y, negUnitOneFinTwo.1⟫ = -y 1 := by
      change ⟪y, vec2 0 (-1)⟫ = -y 1
      rw [inner_vec2_right]
      ring
    have hf : maxNegCoordFinTwo negUnitOneFinTwo = 1 := by
      simp [maxNegCoordFinTwo_apply, negUnitOneFinTwo]
    linarith
  · rw [closure_omegaDualCone_eq salient_nonnegQuadrantFinTwo, Set.mem_ofPred_eq,
      mem_polarCone_nonnegQuadrantFinTwo] at hu
    rw [PiLp.inner_apply, Fin.sum_univ_two, maxNegCoordFinTwo_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hmax : max (-u.1 0) (-u.1 1) ≤ y 0 * (-u.1 0) + y 1 * (-u.1 1) :=
      max_le (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1, hu.2])
    linarith [mul_comm (u.1 0) (y 0), mul_comm (u.1 1) (y 1)]

/-- The diagonal unit vector $v_0 = (1/\sqrt{2}, 1/\sqrt{2})$ in $\mathbb{R}^2$. -/
noncomputable def diagUnitFinTwo : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change Real.sqrt (((Real.sqrt 2)⁻¹) ^ 2 + ((Real.sqrt 2)⁻¹) ^ 2) = 1
    rw [hsq]
    norm_num⟩

/-- Definitional unfolding of `diagUnitFinTwo`. -/
theorem diagUnitFinTwo_def :
    (diagUnitFinTwo : EuclideanSpace ℝ (Fin 2)) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] := by
  unfold diagUnitFinTwo
  rfl

/-- `diagUnitFinTwo` lies in `omegaCone nonnegQuadrantFinTwo`. -/
theorem diagUnitFinTwo_mem_omegaCone : diagUnitFinTwo ∈ omegaCone nonnegQuadrantFinTwo := by
  rw [mem_omegaCone]
  have hinv_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  refine mem_interior.mpr ⟨Metric.ball diagUnitFinTwo.1 ((Real.sqrt 2)⁻¹ / 2), fun x hx ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩
  have hc : ∀ i : Fin 2, |x i - diagUnitFinTwo.1 i| < (Real.sqrt 2)⁻¹ / 2 := fun i ↦
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - diagUnitFinTwo.1) i)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
  exact ⟨by linarith [(abs_lt.mp (hc 0)).1, show diagUnitFinTwo.1 0 = (Real.sqrt 2)⁻¹ from rfl],
    by linarith [(abs_lt.mp (hc 1)).1, show diagUnitFinTwo.1 1 = (Real.sqrt 2)⁻¹ from rfl]⟩

/-- The radial point of `shiftedQuadrantFinTwo` in direction `diagUnitFinTwo` is $(1, 1)$. -/
theorem pseudoRadialMap_shiftedQuadrantFinTwo_diagUnit :
    pseudoRadialMap shiftedQuadrantFinTwo diagUnitFinTwo =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1] := by
  have hinv_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hv_eq : diagUnitFinTwo.1 =
      (Real.sqrt 2)⁻¹ • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1] := by
    ext i
    fin_cases i <;> simp [diagUnitFinTwo_def]
  have hrad : pseudoRadialFun shiftedQuadrantFinTwo diagUnitFinTwo.1 = Real.sqrt 2 := by
    rw [hv_eq, pseudoRadialFun_smul_pos hinv_pos, pseudoRadialFun_shiftedQuadrantFinTwo_diag,
      inv_inv, mul_one]
  rw [pseudoRadialMap_def, hrad, hv_eq, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- `negDiagUnitFinTwo` is an outer unit normal of `shiftedQuadrantFinTwo` at
`pseudoRadialMap shiftedQuadrantFinTwo diagUnitFinTwo`. -/
theorem isPseudoOuterNormal_shiftedQuadrantFinTwo_negDiagUnit :
    IsPseudoOuterNormal shiftedQuadrantFinTwo
      (pseudoRadialMap shiftedQuadrantFinTwo diagUnitFinTwo) negDiagUnitFinTwo.1 := by
  rw [pseudoRadialMap_shiftedQuadrantFinTwo_diagUnit, isPseudoOuterNormal_iff]
  set p : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  have hp_mem : p ∈ shiftedQuadrantFinTwo := ⟨le_rfl, le_rfl⟩
  have hp_fr : p ∈ frontier shiftedQuadrantFinTwo := by
    refine ⟨subset_closure hp_mem, fun hp_int ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
    set q : EuclideanSpace ℝ (Fin 2) := vec2 (1 - r / 2) 1
    have hq_ball : q ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h0 : (q - p) 0 = -(r / 2) := by
        change (1 - r / 2) - 1 = -(r / 2)
        ring
      have h1 : (q - p) 1 = 0 := by
        change (1 : ℝ) - 1 = 0
        ring
      rw [h0, h1, neg_sq, zero_pow (by norm_num), add_zero, Real.sqrt_sq (by positivity)]
      linarith
    have hq0 : 1 ≤ q 0 := (hball hq_ball).1
    change (1 : ℝ) ≤ 1 - r / 2 at hq0
    linarith
  refine ⟨hp_fr, mem_sphere_zero_iff_norm.mp negDiagUnitFinTwo.2, fun z hz ↦ ?_⟩
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  have h0 : negDiagUnitFinTwo.1 0 = -(Real.sqrt 2)⁻¹ := rfl
  have h1 : negDiagUnitFinTwo.1 1 = -(Real.sqrt 2)⁻¹ := rfl
  have hp0 : p 0 = 1 := rfl
  have hp1 : p 1 = 1 := rfl
  rw [h0, h1, PiLp.sub_apply, PiLp.sub_apply, hp0, hp1]
  have hinv_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  nlinarith [hz.1, hz.2]

private lemma inv_sqrt_two_lt_sqrt_two : (Real.sqrt 2)⁻¹ < Real.sqrt 2 := by
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_lt : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
  linarith

/-- **Counterexample 2a**: `maxNegCoordFinTwo` fails
$f(u_*) = |\langle \varrho_{[f]}(v_0)v_0, u_* \rangle|$ at the singular outer unit normal
$u_* = \text{negDiagUnitFinTwo}$. -/
theorem maxNegCoordFinTwo_negDiagUnit_ne_abs_inner :
    maxNegCoordFinTwo negDiagUnitFinTwo ≠
      |⟪pseudoRadialMap shiftedQuadrantFinTwo diagUnitFinTwo, negDiagUnitFinTwo.1⟫| := by
  rw [pseudoRadialMap_shiftedQuadrantFinTwo_diagUnit]
  have hf : maxNegCoordFinTwo negDiagUnitFinTwo = (Real.sqrt 2)⁻¹ := by
    rw [maxNegCoordFinTwo_apply]
    change max (-(-(Real.sqrt 2)⁻¹)) (-(-(Real.sqrt 2)⁻¹)) = (Real.sqrt 2)⁻¹
    rw [neg_neg, max_self]
  have hinner :
      |⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1], negDiagUnitFinTwo.1⟫| = Real.sqrt 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    change |-(Real.sqrt 2)⁻¹ * 1 + -(Real.sqrt 2)⁻¹ * 1| = Real.sqrt 2
    have hval : -(Real.sqrt 2)⁻¹ * 1 + -(Real.sqrt 2)⁻¹ * 1 = -Real.sqrt 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [hval, abs_neg, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
  rw [hf, hinner]
  exact inv_sqrt_two_lt_sqrt_two.ne

/-- **Counterexample 2b**: `negDiagUnitFinTwo` fails to maximize
$u \mapsto f(u) / |\langle v_0, u \rangle|$ on $\mathrm{cl}\,\Omega_{C^\circ}$. -/
theorem not_isMaxOn_maxNegCoordFinTwo_div_inner_negDiagUnit :
    ¬ IsMaxOn (fun u ↦ maxNegCoordFinTwo u / |⟪diagUnitFinTwo.1, u.1⟫|)
      (closure (omegaDualCone nonnegQuadrantFinTwo)) negDiagUnitFinTwo := by
  intro hmax
  have hle : maxNegCoordFinTwo negUnitZeroFinTwo / |⟪diagUnitFinTwo.1, negUnitZeroFinTwo.1⟫| ≤
      maxNegCoordFinTwo negDiagUnitFinTwo / |⟪diagUnitFinTwo.1, negDiagUnitFinTwo.1⟫| :=
    hmax negUnitZeroFinTwo_mem_closure
  have hval_diag :
      maxNegCoordFinTwo negDiagUnitFinTwo / |⟪diagUnitFinTwo.1, negDiagUnitFinTwo.1⟫| =
        (Real.sqrt 2)⁻¹ := by
    have hf : maxNegCoordFinTwo negDiagUnitFinTwo = (Real.sqrt 2)⁻¹ := by
      rw [maxNegCoordFinTwo_apply]
      change max (-(-(Real.sqrt 2)⁻¹)) (-(-(Real.sqrt 2)⁻¹)) = (Real.sqrt 2)⁻¹
      rw [neg_neg, max_self]
    have hden : |⟪diagUnitFinTwo.1, negDiagUnitFinTwo.1⟫| = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      change |-(Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + -(Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹| = 1
      have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hprod : -(Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ +
          -(Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = -1 := by
        calc -(Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + -(Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹
            = -(((Real.sqrt 2)⁻¹) ^ 2 + ((Real.sqrt 2)⁻¹) ^ 2) := by ring
          _ = -1 := by rw [hsq]; norm_num
      rw [hprod, abs_neg, abs_one]
    rw [hf, hden, div_one]
  have hval_zero :
      maxNegCoordFinTwo negUnitZeroFinTwo / |⟪diagUnitFinTwo.1, negUnitZeroFinTwo.1⟫| =
        Real.sqrt 2 := by
    have hf : maxNegCoordFinTwo negUnitZeroFinTwo = 1 := by
      simp [maxNegCoordFinTwo_apply, negUnitZeroFinTwo]
    have hden : |⟪diagUnitFinTwo.1, negUnitZeroFinTwo.1⟫| = (Real.sqrt 2)⁻¹ := by
      change |⟪vec2 (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹, vec2 (-1) 0⟫| = (Real.sqrt 2)⁻¹
      rw [inner_vec2_left, vec2_zero, vec2_one]
      have hprod : (Real.sqrt 2)⁻¹ * (-1) + (Real.sqrt 2)⁻¹ * 0 = -(Real.sqrt 2)⁻¹ := by ring
      rw [hprod, abs_neg, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))]
    rw [hf, hden, one_div, inv_inv]
  rw [hval_diag, hval_zero] at hle
  linarith [inv_sqrt_two_lt_sqrt_two]

end CounterexampleTwo

/-! ### Section 3: Counterexample 3 — Failure of pointwise support convergence on
$\partial\Omega_{C^\circ}$ -/

section CounterexampleThree

/-- The limit parabolic slice $K_0 = \{x \in C \mid 1 \le x_2 - x_0\}$ on
`iceCreamConeFinThree`. -/
noncomputable def tiltedIceCreamLimit : Set (EuclideanSpace ℝ (Fin 3)) :=
  parabolicSliceIceCream

/-- Definitional unfolding of `tiltedIceCreamLimit`. -/
theorem tiltedIceCreamLimit_def :
    tiltedIceCreamLimit =
      {x ∈ (iceCreamConeFinThree : Set (EuclideanSpace ℝ (Fin 3))) | 1 ≤ x 2 - x 0} := by
  unfold tiltedIceCreamLimit parabolicSliceIceCream
  rfl

@[simp, grind =]
theorem mem_tiltedIceCreamLimit {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ tiltedIceCreamLimit ↔ x ∈ iceCreamConeFinThree ∧ 1 ≤ x 2 - x 0 := by
  unfold tiltedIceCreamLimit parabolicSliceIceCream
  rfl

/-- The approximating sequence of tilted slices
$K_i = \{x \in C \mid 1 - x_2 / (i + 1) \le x_2 - x_0\}$ on `iceCreamConeFinThree`. -/
noncomputable def tiltedIceCreamSeq (i : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ (iceCreamConeFinThree : Set (EuclideanSpace ℝ (Fin 3))) |
    1 - x 2 / ((i : ℝ) + 1) ≤ x 2 - x 0}

/-- Definitional unfolding of `tiltedIceCreamSeq`. -/
theorem tiltedIceCreamSeq_def (i : ℕ) :
    tiltedIceCreamSeq i =
      {x ∈ (iceCreamConeFinThree : Set (EuclideanSpace ℝ (Fin 3))) |
        1 - x 2 / ((i : ℝ) + 1) ≤ x 2 - x 0} := by
  unfold tiltedIceCreamSeq
  rfl

@[simp, grind =]
theorem mem_tiltedIceCreamSeq {i : ℕ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ tiltedIceCreamSeq i ↔
      x ∈ iceCreamConeFinThree ∧ 1 - x 2 / ((i : ℝ) + 1) ≤ x 2 - x 0 := by
  unfold tiltedIceCreamSeq
  rfl

/-- `tiltedIceCreamLimit` is an `iceCreamConeFinThree`-pseudo-cone. -/
theorem isCPseudoCone_tiltedIceCreamLimit :
    IsCPseudoCone iceCreamConeFinThree tiltedIceCreamLimit :=
  isCPseudoCone_parabolicSliceIceCream

/-- Every `tiltedIceCreamSeq i` is an `iceCreamConeFinThree`-pseudo-cone. -/
theorem isCPseudoCone_tiltedIceCreamSeq (i : ℕ) :
    IsCPseudoCone iceCreamConeFinThree (tiltedIceCreamSeq i) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hp : vec3 0 0 1 ∈ tiltedIceCreamSeq i := by
    refine ⟨?_, ?_⟩
    · rw [mem_coe_iceCreamConeFinThree]
      simp
    · simp only [vec3_zero, vec3_two, sub_zero]
      have hnonneg : 0 ≤ 1 / ((i : ℝ) + 1) := by positivity
      linarith
  have hsub : tiltedIceCreamSeq i ⊆ (iceCreamConeFinThree : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun _ hx ↦ hx.1
  refine ⟨⟨⟨vec3 0 0 1, hp⟩,
    iceCreamConeFinThree.isClosed.inter
      (isClosed_le
        (continuous_const.sub ((EuclideanSpace.proj (2 : Fin 3)).continuous.div_const _))
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.sub
          (EuclideanSpace.proj (0 : Fin 3)).continuous)),
    fun x hx y hy a b ha hb hab ↦ ⟨iceCreamConeFinThree.convex hx.1 hy.1 ha hb hab, by
      change 1 - (a * x 2 + b * y 2) / ((i : ℝ) + 1) ≤ (a * x 2 + b * y 2) - (a * x 0 + b * y 0)
      have hrew : (a * x 2 + b * y 2) / ((i : ℝ) + 1) =
          a * (x 2 / ((i : ℝ) + 1)) + b * (y 2 / ((i : ℝ) + 1)) := by ring
      rw [hrew]
      nlinarith [hx.2, hy.2]⟩,
    fun h0 ↦ by
      have h1 : (1 : ℝ) ≤ 0 := by simpa using h0.2
      linarith,
    fun y hy r hr ↦ ⟨iceCreamConeFinThree.smul_mem hy.1 (by linarith), by
      change 1 - (r * y 2) / ((i : ℝ) + 1) ≤ r * y 2 - r * y 0
      have hrew : (r * y 2) / ((i : ℝ) + 1) = r * (y 2 / ((i : ℝ) + 1)) := by ring
      rw [hrew]
      nlinarith [hy.2]⟩⟩, ?_⟩
  ext w
  refine ⟨fun hw ↦ recessionCone_subset_cone_of_nonempty ⟨vec3 0 0 1, hp⟩ hsub hw, fun hw ↦ ?_⟩
  rw [Set.mem_recessionCone]
  intro y hy t ht
  refine ⟨iceCreamConeFinThree.add_mem hy.1 (iceCreamConeFinThree.smul_mem hw ht), ?_⟩
  have hw_sub : 0 ≤ w 2 - w 0 := sub_zero_nonneg_of_mem_iceCreamCone hw
  have hw₂ : 0 ≤ w 2 := (Real.sqrt_nonneg _).trans hw
  change 1 - (y 2 + t * w 2) / ((i : ℝ) + 1) ≤ (y 2 + t * w 2) - (y 0 + t * w 0)
  have hrew : (y 2 + t * w 2) / ((i : ℝ) + 1) =
      y 2 / ((i : ℝ) + 1) + t * (w 2 / ((i : ℝ) + 1)) := by ring
  have hw_div : 0 ≤ w 2 / ((i : ℝ) + 1) := div_nonneg hw₂ hi_pos.le
  rw [hrew]
  nlinarith [hy.2]

/-- The vertical symmetry axis $e_2 = (0, 0, 1)$ of `iceCreamConeFinThree`. -/
noncomputable def iceCreamAxisFinThree : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1]

/-- Definitional unfolding of `iceCreamAxisFinThree`. -/
theorem iceCreamAxisFinThree_def :
    iceCreamAxisFinThree = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1] := by
  unfold iceCreamAxisFinThree
  rfl

/-- `-iceCreamAxisFinThree` lies in `interior (polarCone iceCreamConeFinThree)`. -/
theorem neg_iceCreamAxisFinThree_mem_interior_polarCone :
    -iceCreamAxisFinThree ∈
      interior (polarCone iceCreamConeFinThree : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [interior_polarCone_iff]
  intro y hy hy0
  have hax : iceCreamAxisFinThree = vec3 0 0 1 := by
    rw [iceCreamAxisFinThree_def]
    rfl
  rw [hax, inner_neg_left, inner_vec3_left]
  simp only [zero_mul, one_mul, zero_add]
  have hy₂_nonneg : 0 ≤ y 2 := (Real.sqrt_nonneg _).trans hy
  rcases eq_or_lt_of_le hy₂_nonneg with hy₂0 | hy₂_pos
  · exfalso
    apply hy0
    have hsq : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ≤ 0 := hy₂0 ▸ hy
    have h0 : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = 0 := le_antisymm hsq (Real.sqrt_nonneg _)
    have h1 := congrArg (· ^ 2) h0
    rw [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at h1
    have hy0' : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    have hy1' : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
    ext i
    fin_cases i
    · exact hy0'
    · exact hy1'
    · exact hy₂0.symm
  · linarith

/-- `tiltedIceCreamSeq` converges to `tiltedIceCreamLimit` as `iceCreamConeFinThree`-pseudo-cones
along `iceCreamAxisFinThree`. -/
theorem tendstoPseudoCone_tiltedIceCreamSeq :
    TendstoPseudoCone iceCreamConeFinThree iceCreamAxisFinThree
      tiltedIceCreamSeq tiltedIceCreamLimit := by
  have hax : iceCreamAxisFinThree = vec3 0 0 1 := by
    rw [iceCreamAxisFinThree_def]
    rfl
  have hp_cap : vec3 0 0 1 ∈ coneCap iceCreamConeFinThree iceCreamAxisFinThree 2 := by
    refine ⟨by rw [mem_coe_iceCreamConeFinThree]; simp, ?_⟩
    rw [hax, inner_vec3_right]
    simp
  have hp_lim : vec3 0 0 1 ∈ tiltedIceCreamLimit := by
    refine ⟨by rw [mem_coe_iceCreamConeFinThree]; simp, by simp⟩
  have hp_seq : ∀ i, vec3 0 0 1 ∈ tiltedIceCreamSeq i := fun i ↦ by
    refine ⟨by rw [mem_coe_iceCreamConeFinThree]; simp, ?_⟩
    simp only [vec3_zero, vec3_two, sub_zero]
    have hnonneg : 0 ≤ 1 / ((i : ℝ) + 1) := by positivity
    linarith
  refine ⟨2, by norm_num, fun i ↦ ⟨vec3 0 0 1, hp_seq i, hp_cap⟩,
    ⟨vec3 0 0 1, hp_lim, hp_cap⟩, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := by linarith
  have ht1_pos : 0 < t - 1 := by linarith
  set c : ℝ := t ^ 2 / (t - 1)
  have hc_pos : 0 < c := by positivity
  have hhd_le : ∀ i : ℕ,
      hausdorffDist (tiltedIceCreamSeq i ∩ coneCap iceCreamConeFinThree iceCreamAxisFinThree t)
        (tiltedIceCreamLimit ∩ coneCap iceCreamConeFinThree iceCreamAxisFinThree t) ≤
        3 * (c / ((i : ℝ) + 1)) := by
    intro i
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    set δ : ℝ := c / ((i : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    refine hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · intro x hx
      rcases hx with ⟨⟨hxC, hx_tilt⟩, ⟨_, hx_cap⟩⟩
      rw [hax, inner_vec3_right] at hx_cap
      simp only [mul_zero, mul_one, zero_add] at hx_cap
      have hx₂_nonneg : 0 ≤ x 2 := (Real.sqrt_nonneg _).trans hxC
      set w : EuclideanSpace ℝ (Fin 3) := x + δ • iceCreamAxisFinThree
      set r : ℝ := t / (t + δ)
      have hr_pos : 0 < r := by positivity
      have hr_lt_one : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      set z : EuclideanSpace ℝ (Fin 3) := r • w
      have hwC : w ∈ iceCreamConeFinThree :=
        iceCreamConeFinThree.add_mem hxC
          (iceCreamConeFinThree.smul_mem (by rw [hax, mem_iceCreamConeFinThree]; simp) hδ_pos.le)
      have hzC : z ∈ iceCreamConeFinThree := iceCreamConeFinThree.smul_mem hwC hr_pos.le
      have hw0 : w 0 = x 0 := by simp [w, hax]
      have hw2 : w 2 = x 2 + δ := by simp [w, hax]
      have hz_cap : z ∈ coneCap iceCreamConeFinThree iceCreamAxisFinThree t := by
        refine ⟨hzC, ?_⟩
        rw [hax, inner_vec3_right]
        simp only [mul_zero, mul_one, zero_add]
        change r * w 2 ≤ t
        rw [hw2]
        have hmul : r * (t + δ) = t := by
          dsimp [r]
          field_simp [(by positivity : t + δ ≠ 0)]
        nlinarith
      have hz_lim : z ∈ tiltedIceCreamLimit := by
        refine ⟨hzC, ?_⟩
        change 1 ≤ r * w 2 - r * w 0
        rw [hw0, hw2]
        have hx_div : x 2 / ((i : ℝ) + 1) ≤ t / ((i : ℝ) + 1) :=
          div_le_div_of_nonneg_right hx_cap hi_pos.le
        have hrel : (t - 1) * δ = t ^ 2 / ((i : ℝ) + 1) := by
          dsimp [δ, c]
          field_simp [ht1_pos.ne', hi_pos.ne']
        have hnum : t + δ ≤ t * ((x 2 + δ) - x 0) := by
          have h1 : 1 - t / ((i : ℝ) + 1) ≤ x 2 - x 0 := by linarith
          have h2 : t * (1 - t / ((i : ℝ) + 1)) ≤ t * (x 2 - x 0) :=
            mul_le_mul_of_nonneg_left h1 ht_pos.le
          have h3 : t * (1 - t / ((i : ℝ) + 1)) = t - t ^ 2 / ((i : ℝ) + 1) := by ring
          nlinarith
        have hmul : r * ((x 2 + δ) - x 0) = (t * ((x 2 + δ) - x 0)) / (t + δ) := by
          dsimp [r]
          ring
        rw [show r * (x 2 + δ) - r * x 0 = r * ((x 2 + δ) - x 0) by ring, hmul]
        exact (one_le_div (by positivity)).mpr hnum
      have hx_norm : ‖x‖ ≤ 2 * t := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]
        have hsqC : x 0 ^ 2 + x 1 ^ 2 ≤ x 2 ^ 2 := by
          rw [mem_coe_iceCreamConeFinThree, Real.sqrt_le_left hx₂_nonneg] at hxC
          exact hxC
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      have haxis_norm : ‖iceCreamAxisFinThree‖ = 1 := by
        rw [hax, EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp
      have h1r_le : 1 - r ≤ δ / t := by
        have hrew : 1 - r = δ / (t + δ) := by
          dsimp [r]
          field_simp [(by positivity : t + δ ≠ 0)]
          ring
        rw [hrew]
        exact div_le_div_of_nonneg_left hδ_pos.le ht_pos (by linarith)
      have hdist : dist x z ≤ 3 * δ := by
        rw [dist_eq_norm]
        have hdiff : x - z = (1 - r) • x - (r * δ) • iceCreamAxisFinThree := by
          dsimp [z, w]
          module
        rw [hdiff]
        calc ‖(1 - r) • x - (r * δ) • iceCreamAxisFinThree‖
            ≤ ‖(1 - r) • x‖ + ‖(r * δ) • iceCreamAxisFinThree‖ := norm_sub_le _ _
          _ = (1 - r) * ‖x‖ + (r * δ) * ‖iceCreamAxisFinThree‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg (by positivity)]
          _ ≤ (δ / t) * (2 * t) + (1 * δ) * 1 := by
              rw [haxis_norm]
              gcongr
          _ = 3 * δ := by
              field_simp [ht_pos.ne']
              ring
      exact ⟨z, ⟨hz_lim, hz_cap⟩, hdist⟩
    · intro y hy
      rcases hy with ⟨⟨hyC, hy_lim⟩, hy_cap⟩
      have hy₂_nonneg : 0 ≤ y 2 := (Real.sqrt_nonneg _).trans hyC
      have hy_seq : y ∈ tiltedIceCreamSeq i := by
        refine ⟨hyC, ?_⟩
        have hdiv : 0 ≤ y 2 / ((i : ℝ) + 1) := div_nonneg hy₂_nonneg hi_pos.le
        linarith
      exact ⟨y, ⟨hy_seq, hy_cap⟩, by simp only [dist_self]; positivity⟩
  have hlim_rhs : Tendsto (fun i : ℕ ↦ 3 * (c / ((i : ℝ) + 1))) atTop (nhds 0) := by
    have hinv : Tendsto (fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv, mul_assoc] using (hinv.const_mul c).const_mul (3 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun _ ↦ hausdorffDist_nonneg) hhd_le

/-- The boundary dual unit vector $u_0 = (1/\sqrt{2}, 0, -1/\sqrt{2}) \in
\partial\Omega_{C^\circ}$. -/
noncomputable def iceCreamDualRayLimitUnit : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨iceCreamDualRayLimit, by
    rw [mem_sphere_zero_iff_norm, iceCreamDualRayLimit_def, EuclideanSpace.norm_eq,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    change Real.sqrt ((1 / Real.sqrt 2) ^ 2 + 0 ^ 2 + (-(1 / Real.sqrt 2)) ^ 2) = 1
    have hsq : (1 / Real.sqrt 2) ^ 2 = (2 : ℝ)⁻¹ := by
      rw [one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [neg_sq, zero_pow (by norm_num), hsq]
    norm_num⟩

/-- Definitional unfolding of `iceCreamDualRayLimitUnit`. -/
theorem iceCreamDualRayLimitUnit_def :
    (iceCreamDualRayLimitUnit : EuclideanSpace ℝ (Fin 3)) = iceCreamDualRayLimit := by
  unfold iceCreamDualRayLimitUnit
  rfl

/-- `iceCreamDualRayLimitUnit` lies in `closure (omegaDualCone iceCreamConeFinThree)`. -/
theorem iceCreamDualRayLimitUnit_mem_closure_omegaDualCone :
    iceCreamDualRayLimitUnit ∈ closure (omegaDualCone iceCreamConeFinThree) := by
  rw [closure_omegaDualCone_eq salient_iceCreamConeFinThree]
  exact iceCreamDualRayLimit_mem_polarCone

/-- For the limit pseudo-cone `tiltedIceCreamLimit`, $\overline{h}_{K_0}(u_0) = 1/\sqrt{2}$. -/
theorem absPseudoSupportFun_tiltedIceCreamLimit_eq :
    absPseudoSupportFun tiltedIceCreamLimit iceCreamDualRayLimitUnit.1 = 1 / Real.sqrt 2 := by
  rw [absPseudoSupportFun_def, iceCreamDualRayLimitUnit_def, tiltedIceCreamLimit,
    pseudoSupportFun_parabolicSliceIceCream_limit, neg_neg]

/-- For every $i \in \mathbb{N}$, $\overline{h}_{K_i}(u_0) = 0$. -/
theorem absPseudoSupportFun_tiltedIceCreamSeq_eq_zero (i : ℕ) :
    absPseudoSupportFun (tiltedIceCreamSeq i) iceCreamDualRayLimitUnit.1 = 0 := by
  have hK := isCPseudoCone_tiltedIceCreamSeq i
  have huP : iceCreamDualRayLimitUnit.1 ∈ polarCone iceCreamConeFinThree :=
    iceCreamDualRayLimit_mem_polarCone
  have hsup_zero : pseudoSupportFun (tiltedIceCreamSeq i) iceCreamDualRayLimitUnit.1 = 0 := by
    refine le_antisymm (pseudoSupportFun_nonpos hK.subset huP) ?_
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    set y : EuclideanSpace ℝ (Fin 3) := vec3 ((i : ℝ) + 1) 0 ((i : ℝ) + 1)
    have hy_mem : y ∈ tiltedIceCreamSeq i := by
      refine ⟨?_, ?_⟩
      · rw [mem_coe_iceCreamConeFinThree]
        change Real.sqrt (((i : ℝ) + 1) ^ 2 + 0 ^ 2) ≤ (i : ℝ) + 1
        rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq hi_pos.le]
      · change 1 - ((i : ℝ) + 1) / ((i : ℝ) + 1) ≤ ((i : ℝ) + 1) - ((i : ℝ) + 1)
        rw [div_self hi_pos.ne']
        ring_nf
        rfl
    have hle := inner_le_pseudoSupportFun hK.subset huP hy_mem
    have hinner : ⟪iceCreamDualRayLimitUnit.1, y⟫ = 0 := by
      have hlim_eq : iceCreamDualRayLimitUnit.1 =
          vec3 (1 / Real.sqrt 2) 0 (-(1 / Real.sqrt 2)) := by
        rw [iceCreamDualRayLimitUnit_def, iceCreamDualRayLimit_def]
        rfl
      rw [hlim_eq, inner_vec3_left]
      change (1 / Real.sqrt 2) * ((i : ℝ) + 1) + 0 * 0 +
        (-(1 / Real.sqrt 2)) * ((i : ℝ) + 1) = 0
      ring
    rw [hinner] at hle
    exact hle
  rw [absPseudoSupportFun_def, hsup_zero, neg_zero]

/-- **Counterexample 3**: $\overline{h}_{K_i}(u_0) \not\to \overline{h}_{K_0}(u_0)$ as
$i \to \infty$ even though $K_i \to K_0$ as `iceCreamConeFinThree`-pseudo-cones. -/
theorem not_tendsto_absPseudoSupportFun_tiltedIceCreamSeq :
    ¬ Tendsto (fun i ↦ absPseudoSupportFun (tiltedIceCreamSeq i) iceCreamDualRayLimitUnit.1)
      atTop (nhds (absPseudoSupportFun tiltedIceCreamLimit iceCreamDualRayLimitUnit.1)) := by
  intro ht
  have hzero :
      Tendsto (fun i ↦ absPseudoSupportFun (tiltedIceCreamSeq i) iceCreamDualRayLimitUnit.1)
        atTop (nhds (0 : ℝ)) :=
    tendsto_const_nhds.congr fun i ↦ (absPseudoSupportFun_tiltedIceCreamSeq_eq_zero i).symm
  have heq : absPseudoSupportFun tiltedIceCreamLimit iceCreamDualRayLimitUnit.1 = 0 :=
    tendsto_nhds_unique ht hzero
  rw [absPseudoSupportFun_tiltedIceCreamLimit_eq] at heq
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  linarith

end CounterexampleThree

end Papers.arxiv_2601_06594
