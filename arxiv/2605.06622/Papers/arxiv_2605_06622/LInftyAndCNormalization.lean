module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Levchenko, Olesia Zavarzina, "On the
   plasticity of the unit spheres of $\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces",
   arXiv:2605.06622, https://arxiv.org/abs/2605.06622. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2605_06622.LInftyAndCOperators

/-!
# Normalization, Basis Permutation, and Coordinate Bounds on $S_{\ell_\infty}$ and $S_c$

This module formalizes the sign-reflection operators $T_a$, the normalized map
$F_1 = F \circ T_{F^{-1}(e)}$, Lemmas 4.4–4.5, Corollary 4.2, the coordinate permutation
$P_F(x^k) = (x^{\sigma_F(k)})$, the conjugate map $I_F = P_F \circ F_1$, and Lemmas 4.6–4.7 of
Section 4 of Maksym Levchenko and Olesia Zavarzina, *On the plasticity of the unit spheres of
$\ell_1$, $\ell_{\infty}$, $c$, and Hilbert spaces* (`arXiv:2605.06622`), uniformly for any
piecewise sequence subspace $X \subseteq \ell_\infty$ (`IsPiecewiseSeqSubspace X`) and
specialized to $S_{\ell_\infty}$ and $S_c$.

## Main declarations

- `Papers.arxiv_2605_06622.subSignMulSphereIsometry`,
  `Papers.arxiv_2605_06622.lInftySignMulSphereIsometry`,
  `Papers.arxiv_2605_06622.convergentSeqSignMulSphereIsometry`: sign-flip isometries $T_a$ on
  $S_X$, $S_{\ell_\infty}$, and $S_c$ for $a \in \mathrm{ext}(B_X)$.
- `Papers.arxiv_2605_06622.subNormalizedMap`: the normalized bijection
  $F_1 = F \circ T_{F^{-1}(e)}$ satisfying $F_1(e) = e$ and $F_1(-e) = -e$.
- `Papers.arxiv_2605_06622.sub_symm_normalizedMap_flipOne_mem`: Lemma 4.4,
  showing $F_1^{-1}(H) \subseteq H$ where $H = \{e - 2 e_k\}_{k \in \mathbb{N}}$.
- `Papers.arxiv_2605_06622.subBasisPerm`,
  `Papers.arxiv_2605_06622.sub_bijOn_pm_single`: Lemma 4.5 and Corollary 4.2,
  showing $F_1$ permutes $\{e_k\}_{k \in \mathbb{N}}$ via a bijection $\sigma_F : \mathbb{N} \simeq
  \mathbb{N}$ and $F$ bijects $E = \{\pm e_k\}_{k \in \mathbb{N}}$.
- `Papers.arxiv_2605_06622.subNormalizedConjMap`,
  `Papers.arxiv_2605_06622.lInftyNormalizedConjMap`,
  `Papers.arxiv_2605_06622.convergentSeqNormalizedConjMap`: the conjugate map $I_F = P_F \circ
  F_1$ fixing every element of $E$.
- `subNormalizedConjMap_eq_self_of_mem_extremePoints`: Lemma 4.6, showing $I_F$ fixes
  $\mathrm{ext}(B_X)$ pointwise.
- `Papers.arxiv_2605_06622.abs_apply_subNormalizedConjMap_le`,
  `Papers.arxiv_2605_06622.sign_mul_subNormalizedConjMap_nonneg`: Lemma 4.7,
  establishing $|(I_F(x))^k| \le |x^k|$ and $\mathrm{sgn}(x^k)\,\mathrm{sgn}((I_F(x))^k) \ge 0$.

## Source correspondence

- `SpheresPlasticity.tex`, Section 4:
  - Operators $T_a$ and $F_1$ (lines 292–295): `subSignMulSphereIsometry`,
    `lInftySignMulSphereIsometry`, `convergentSeqSignMulSphereIsometry`, `subNormalizedMap`.
  - `\label{linf4}` (lines 297–305): `sub_symm_normalizedMap_flipOne_mem`.
  - `\label{linf5}` and Corollary 4.2 (lines 307–317): `subBasisPerm`, `sub_bijOn_pm_single`.
  - Permutation isometry $P_F$ and conjugate map $I_F$ (lines 320–322): `subNormalizedConjMap`,
    `lInftyNormalizedConjMap`, `convergentSeqNormalizedConjMap`.
  - `\label{linf6}` (lines 324–330): `subNormalizedConjMap_eq_self_of_mem_extremePoints`.
  - `\label{linf7}` (lines 332–347): `abs_apply_subNormalizedConjMap_le`,
    `sign_mul_subNormalizedConjMap_nonneg`, `lInftyNormalizedConjMap_coord_le_and_sign`,
    `convergentSeqNormalizedConjMap_coord_le_and_sign`.

## Formalization Notes

- At line 294 of `SpheresPlasticity.tex`, the source writes $F_1 = T_{F^{-1}(e)} F$, which in
  general violates $F_1(e) = e$; here we define the repaired order $F_1 = F \circ T_{F^{-1}(e)}$.
- At line 321 of `SpheresPlasticity.tex`, the source defines $P_F(x^k) = (x^{\sigma_F^{-1}(k)})$
  for $F_1(e_k) = e_{\sigma_F(k)}$; the inverse permutation $(P_F(x))^k = x^{\sigma_F(k)}$
  (`lInftyPermute (subBasisPerm hX hbij hne).symm`) is required for $I_F = P_F \circ F_1$ to fix
  $E$.
- In the proof of `\label{linf7}` (line 346), choosing $p \in \mathrm{ext}(B_X)$ with
  $p^j = \mathrm{sgn}(x^j)$ on $\mathrm{supp}(x)$ can leave $p \notin c$; comparing against
  $\mathrm{sgn}(x^k) e_k \in E$ avoids this.
-/

public section

namespace Papers.arxiv_2605_06622

open Filter Function Set Metric
open scoped ENNReal NNReal Topology

/-! ### Generic Normalization, Permutation, and Conjugate Map on $S_X$ -/

section GenericNormalization

variable {X : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}

private lemma sphere_dist_eq_norm {x y : Metric.sphere (0 : X) 1} :
    dist x y = ‖x.1 - y.1‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]

private lemma abs_coord_le_one (x : Metric.sphere (0 : X) 1) (k : ℕ) :
    |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| ≤ 1 := by
  have hx : ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k
  rwa [Real.norm_eq_abs, hx] at h

private lemma abs_eq_one_of_mem_extremePoints (hX : IsPiecewiseSeqSubspace X) {a : X}
    (ha : a ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) (k : ℕ) :
    |(a : lp (fun _ : ℕ ↦ ℝ) ∞) k| = 1 := by
  rw [sub_extremePoints_closedBall hX] at ha
  exact ha k

private lemma subConstOneSphere_mem_extremePoints (hX : IsPiecewiseSeqSubspace X) :
    (subConstOneSphere hX).1 ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
  rw [sub_extremePoints_closedBall hX]
  intro k
  rw [coe_subConstOneSphere, lInftyConstOne_apply, abs_one]

private lemma norm_sub_subBasisSphere_le_one_of_nonneg (hX : IsPiecewiseSeqSubspace X)
    {x : Metric.sphere (0 : X) 1} {k : ℕ} (hxk : 0 ≤ (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k) :
    ‖x.1 - (subBasisSphere hX k).1‖ ≤ 1 := by
  change ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - (subBasisSphere hX k).1‖ ≤ 1
  rw [coe_subBasisSphere]
  refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_single, Pi.single_apply, Real.norm_eq_abs]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, abs_le]
    have hx1 := abs_coord_le_one x j
    rw [abs_le] at hx1
    exact ⟨by linarith, by linarith⟩
  · rw [ite_eq_right hjk, sub_zero]
    exact abs_coord_le_one x j

private lemma norm_sub_neg_subBasisSphere_le_one_of_nonpos (hX : IsPiecewiseSeqSubspace X)
    {x : Metric.sphere (0 : X) 1} {k : ℕ} (hxk : (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k ≤ 0) :
    ‖x.1 - (-subBasisSphere hX k).1‖ ≤ 1 := by
  change ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - ((-subBasisSphere hX k :
    Metric.sphere (0 : X) 1).1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ 1
  rw [coe_neg_sphere, Submodule.coe_neg, coe_subBasisSphere, sub_neg_eq_add]
  refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_single, Pi.single_apply, Real.norm_eq_abs]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl, abs_le]
    have hx1 := abs_coord_le_one x j
    rw [abs_le] at hx1
    exact ⟨by linarith, by linarith⟩
  · rw [ite_eq_right hjk, add_zero]
    exact abs_coord_le_one x j

private lemma abs_coord_sub_one_le_norm_sub_basis (hX : IsPiecewiseSeqSubspace X)
    (y : Metric.sphere (0 : X) 1) (k : ℕ) :
    |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k - 1| ≤ ‖y.1 - (subBasisSphere hX k).1‖ := by
  have hk := lp.norm_apply_le_norm ENNReal.top_ne_zero
    (((y.1 - (subBasisSphere hX k).1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞)) k
  have hcoord :
      (((y.1 - (subBasisSphere hX k).1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞) k) =
        (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k - 1 := by
    simp [coe_subBasisSphere]
  rwa [hcoord, Real.norm_eq_abs] at hk

private lemma abs_coord_add_one_le_norm_sub_neg_basis (hX : IsPiecewiseSeqSubspace X)
    (y : Metric.sphere (0 : X) 1) (k : ℕ) :
    |(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k + 1| ≤ ‖y.1 - (-subBasisSphere hX k).1‖ := by
  have hk := lp.norm_apply_le_norm ENNReal.top_ne_zero
    (((y.1 - (-subBasisSphere hX k).1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞)) k
  have hcoord :
      (((y.1 - (-subBasisSphere hX k).1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞) k) =
        (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k + 1 := by
    simp [coe_subBasisSphere]
  rwa [hcoord, Real.norm_eq_abs] at hk

/-- Pointwise sign-reflection map $T_a : S_X \to S_X$ given by $T_a(x)^k = a^k x^k$ for
$a \in \mathrm{ext}(B_X)$. -/
noncomputable def subSignMulSphereIsometry (hX : IsPiecewiseSeqSubspace X) {a : X}
    (ha : a ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ)
    (x : Metric.sphere (0 : X) 1) : Metric.sphere (0 : X) 1 :=
  ⟨⟨lInftyPointwiseMul a.1 x.1,
    ((isPiecewiseSeqSubspace_iff X).mp hX).2.2.1 a.1 x.1
      (abs_eq_one_of_mem_extremePoints hX ha) a.2 x.1.2⟩, by
    rw [mem_sphere_zero_iff_norm]
    change ‖lInftyPointwiseMul (a : lp (fun _ : ℕ ↦ ℝ) ∞) x.1‖ = 1
    rw [norm_lInftyPointwiseMul_eq_of_abs_eq_one (abs_eq_one_of_mem_extremePoints hX ha)]
    exact mem_sphere_zero_iff_norm.mp x.2⟩

lemma subSignMulSphereIsometry_def (hX : IsPiecewiseSeqSubspace X) {a : X}
    (ha : a ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) (x : Metric.sphere (0 : X) 1) :
    ((subSignMulSphereIsometry hX ha x).1 : lp (fun _ : ℕ ↦ ℝ) ∞) =
      lInftyPointwiseMul (a : lp (fun _ : ℕ ↦ ℝ) ∞) x.1 := (rfl)

@[simp, grind =]
lemma subSignMulSphereIsometry_apply (hX : IsPiecewiseSeqSubspace X) {a : X}
    (ha : a ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) (x : Metric.sphere (0 : X) 1)
    (k : ℕ) :
    ((subSignMulSphereIsometry hX ha x).1 : lp (fun _ : ℕ ↦ ℝ) ∞) k =
      (a : lp (fun _ : ℕ ↦ ℝ) ∞) k * (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k :=
  lInftyPointwiseMul_apply (a : lp (fun _ : ℕ ↦ ℝ) ∞) x.1 k

/-- The sign-reflection map $T_a : S_X \to S_X$ is an involution ($T_a(T_a(x)) = x$). -/
@[simp, grind =]
lemma subSignMulSphereIsometry_involutive (hX : IsPiecewiseSeqSubspace X) {a : X}
    (ha : a ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) (x : Metric.sphere (0 : X) 1) :
    subSignMulSphereIsometry hX ha (subSignMulSphereIsometry hX ha x) = x := by
  apply Subtype.ext; apply Subtype.ext; ext k
  rw [subSignMulSphereIsometry_apply, subSignMulSphereIsometry_apply, ← mul_assoc]
  have hsq : (a : lp (fun _ : ℕ ↦ ℝ) ∞) k * (a : lp (fun _ : ℕ ↦ ℝ) ∞) k = 1 := by
    nlinarith [sq_abs ((a : lp (fun _ : ℕ ↦ ℝ) ∞) k), abs_eq_one_of_mem_extremePoints hX ha k]
  rw [hsq, one_mul]

/-- The sign-reflection map $T_a : S_X \to S_X$ is bijective. -/
theorem bijective_subSignMulSphereIsometry (hX : IsPiecewiseSeqSubspace X) {a : X}
    (ha : a ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) :
    Function.Bijective (subSignMulSphereIsometry hX ha) :=
  Function.Involutive.bijective (fun x ↦ subSignMulSphereIsometry_involutive hX ha x)

/-- The sign-reflection map $T_a : S_X \to S_X$ is an isometry. -/
theorem isometry_subSignMulSphereIsometry (hX : IsPiecewiseSeqSubspace X) {a : X}
    (ha : a ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) :
    Isometry (subSignMulSphereIsometry hX ha) := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [sphere_dist_eq_norm, sphere_dist_eq_norm]
  change ‖lInftyPointwiseMul (a : lp (fun _ : ℕ ↦ ℝ) ∞) x.1 -
      lInftyPointwiseMul (a : lp (fun _ : ℕ ↦ ℝ) ∞) y.1‖ =
    ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - y.1‖
  have hdiff : lInftyPointwiseMul (a : lp (fun _ : ℕ ↦ ℝ) ∞) x.1 -
      lInftyPointwiseMul (a : lp (fun _ : ℕ ↦ ℝ) ∞) y.1 =
      lInftyPointwiseMul (a : lp (fun _ : ℕ ↦ ℝ) ∞) (x.1 - y.1) := by
    ext k
    simp [lInftyPointwiseMul_apply, mul_sub]
  rw [hdiff, norm_lInftyPointwiseMul_eq_of_abs_eq_one (abs_eq_one_of_mem_extremePoints hX ha)]

@[simp]
lemma subSignMulSphereIsometry_neg (hX : IsPiecewiseSeqSubspace X) {a : X}
    (ha : a ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) (x : Metric.sphere (0 : X) 1) :
    subSignMulSphereIsometry hX ha (-x) = -subSignMulSphereIsometry hX ha x := by
  apply Subtype.ext; apply Subtype.ext; ext k
  simp [subSignMulSphereIsometry_apply]

@[simp]
lemma subSignMulSphereIsometry_constOne (hX : IsPiecewiseSeqSubspace X) {a : X}
    (ha : a ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) :
    subSignMulSphereIsometry hX ha (subConstOneSphere hX) =
      ⟨a, mem_sphere_zero_iff_norm.mpr (by
        have ha_abs := abs_eq_one_of_mem_extremePoints hX ha
        change ‖(a : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1
        apply le_antisymm
        · exact lp.norm_le_of_forall_le zero_le_one fun k ↦ by rw [Real.norm_eq_abs, ha_abs k]
        · simpa [ha_abs 0] using lp.norm_apply_le_norm ENNReal.top_ne_zero
            (a : lp (fun _ : ℕ ↦ ℝ) ∞) 0)⟩ := by
  apply Subtype.ext; apply Subtype.ext; ext k
  simp [subSignMulSphereIsometry_apply, coe_subConstOneSphere]

private lemma subSignMulSphereIsometry_subBasisSphere (hX : IsPiecewiseSeqSubspace X) {a : X}
    (ha : a ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) (k : ℕ) :
    subSignMulSphereIsometry hX ha (subBasisSphere hX k) = subBasisSphere hX k ∨
      subSignMulSphereIsometry hX ha (subBasisSphere hX k) = -subBasisSphere hX k := by
  rcases eq_or_eq_neg_of_abs_eq (abs_eq_one_of_mem_extremePoints hX ha k) with h1 | hneg1
  · left; apply Subtype.ext; apply Subtype.ext; ext j
    by_cases hjk : j = k
    · subst hjk; simp [subSignMulSphereIsometry_apply, h1]
    · simp [subSignMulSphereIsometry_apply, coe_subBasisSphere, lp.single_apply,
        Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk]
  · right; apply Subtype.ext; apply Subtype.ext; ext j
    by_cases hjk : j = k
    · subst hjk; simp [subSignMulSphereIsometry_apply, hneg1]
    · simp [subSignMulSphereIsometry_apply, coe_subBasisSphere, lp.single_apply,
        Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk]

/-- The normalized non-expansive bijection $F_1 = F \circ T_{F^{-1}(e)} : S_X \to S_X$ fixing
$e$ and $-e$. -/
noncomputable def subNormalizedMap (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : X) 1) : Metric.sphere (0 : X) 1 :=
  let a := ((Equiv.ofBijective F hbij).symm (subConstOneSphere hX)).1
  have ha : a ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ :=
    (sub_symm_mem_extremePoints_and_neg hX hbij hne (subConstOneSphere_mem_extremePoints hX)).1
  F (subSignMulSphereIsometry hX ha x)

lemma subNormalizedMap_eq_of_symm_constOne (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (hsym : (Equiv.ofBijective F hbij).symm (subConstOneSphere hX) = subConstOneSphere hX)
    (x : Metric.sphere (0 : X) 1) :
    subNormalizedMap hX hbij hne x = F x := by
  dsimp only [subNormalizedMap]
  congr 1
  apply Subtype.ext; apply Subtype.ext; ext k
  rw [subSignMulSphereIsometry_apply, hsym, coe_subConstOneSphere, lInftyConstOne_apply, one_mul]

/-- The normalized map $F_1$ is bijective. -/
theorem bijective_subNormalizedMap (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    Function.Bijective (subNormalizedMap hX hbij hne) :=
  hbij.comp (bijective_subSignMulSphereIsometry hX _)

/-- The normalized map $F_1$ is non-expansive. -/
theorem dist_subNormalizedMap_le (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x y : Metric.sphere (0 : X) 1) :
    dist (subNormalizedMap hX hbij hne x) (subNormalizedMap hX hbij hne y) ≤ dist x y :=
  (hne _ _).trans_eq ((isometry_subSignMulSphereIsometry hX _).dist_eq x y)

/-- The normalized map $F_1$ fixes the constant-one vector $e = (1, 1, \dots)$. -/
@[simp]
theorem subNormalizedMap_constOne (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    subNormalizedMap hX hbij hne (subConstOneSphere hX) = subConstOneSphere hX := by
  dsimp only [subNormalizedMap]
  rw [subSignMulSphereIsometry_constOne]
  exact (Equiv.ofBijective F hbij).apply_symm_apply (subConstOneSphere hX)

/-- The normalized map $F_1$ fixes $-e$. -/
@[simp]
theorem subNormalizedMap_neg_constOne (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    subNormalizedMap hX hbij hne (-subConstOneSphere hX) = -subConstOneSphere hX := by
  dsimp only [subNormalizedMap]
  rw [subSignMulSphereIsometry_neg, subSignMulSphereIsometry_constOne]
  have hneg := (sub_symm_mem_extremePoints_and_neg hX hbij hne
    (subConstOneSphere_mem_extremePoints hX)).2
  have heq :
      -(⟨((Equiv.ofBijective F hbij).symm (subConstOneSphere hX)).1,
        ((Equiv.ofBijective F hbij).symm (subConstOneSphere hX)).2⟩ :
        Metric.sphere (0 : X) 1) =
        (Equiv.ofBijective F hbij).symm (-subConstOneSphere hX) := by
    rw [hneg]
  rw [heq]
  exact (Equiv.ofBijective F hbij).apply_symm_apply (-subConstOneSphere hX)

private lemma sub_norm_subFlipOneSphere_add_subBasisSphere_le (hX : IsPiecewiseSeqSubspace X)
    (k j : ℕ) :
    ‖(subFlipOneSphere hX k).1 + (subBasisSphere hX j).1‖ ≤ 1 ↔ j = k := by
  constructor
  · intro hle
    by_contra hjk
    have hk := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (((subFlipOneSphere hX k).1 + (subBasisSphere hX j).1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞) j
    have hj_val :
        (((subFlipOneSphere hX k).1 + (subBasisSphere hX j).1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞) j =
          2 := by
      rw [Submodule.coe_add, coe_subFlipOneSphere, coe_subBasisSphere, lp.coeFn_add, Pi.add_apply,
        lInftyFlipOne_apply, ite_eq_right hjk, lp.coeFn_single, Pi.single_eq_same]
      norm_num
    rw [hj_val, Real.norm_of_nonneg (by positivity)] at hk
    change ‖(subFlipOneSphere hX k).1 + (subBasisSphere hX j).1‖ ≥ 2 at hk
    linarith
  · rintro rfl
    change ‖((subFlipOneSphere hX j).1 : lp (fun _ : ℕ ↦ ℝ) ∞) + (subBasisSphere hX j).1‖ ≤ 1
    rw [coe_subFlipOneSphere, coe_subBasisSphere]
    refine lp.norm_le_of_forall_le zero_le_one fun m ↦ ?_
    rw [lp.coeFn_add, Pi.add_apply, lInftyFlipOne_apply, lp.coeFn_single, Pi.single_apply,
      Real.norm_eq_abs]
    by_cases hmj : m = j
    · subst hmj; simp
    · simp [hmj]

private lemma sub_norm_subConstOne_sub_pm_basis (hX : IsPiecewiseSeqSubspace X) (k : ℕ) :
    ‖(subConstOneSphere hX).1 - (subBasisSphere hX k).1‖ ≤ 1 ∧
      ‖(subConstOneSphere hX).1 - (-subBasisSphere hX k).1‖ = 2 := by
  constructor
  · change ‖((subConstOneSphere hX).1 : lp (fun _ : ℕ ↦ ℝ) ∞) - (subBasisSphere hX k).1‖ ≤ 1
    rw [coe_subConstOneSphere, coe_subBasisSphere]
    refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, lInftyConstOne_apply, lp.coeFn_single, Pi.single_apply,
      Real.norm_eq_abs]
    split_ifs <;> norm_num
  · change ‖((subConstOneSphere hX).1 : lp (fun _ : ℕ ↦ ℝ) ∞) -
        ((-subBasisSphere hX k : Metric.sphere (0 : X) 1).1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 2
    rw [coe_subConstOneSphere, coe_neg_sphere, Submodule.coe_neg, coe_subBasisSphere,
      sub_neg_eq_add]
    apply le_antisymm
    · refine lp.norm_le_of_forall_le (by positivity) fun j ↦ ?_
      rw [lp.coeFn_add, Pi.add_apply, lInftyConstOne_apply, lp.coeFn_single, Pi.single_apply,
        Real.norm_eq_abs]
      split_ifs <;> norm_num
    · have hk := lp.norm_apply_le_norm ENNReal.top_ne_zero
        (lInftyConstOne + lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1) k
      have hk_val : (lInftyConstOne + lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1) k = 2 := by
        simp [lInftyConstOne_apply, lp.single_apply]; norm_num
      rwa [hk_val, Real.norm_of_nonneg (by positivity)] at hk

private lemma exists_subNormalizedMap_neg_basis (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) (k : ℕ) :
    ∃ m : ℕ, subNormalizedMap hX hbij hne (-subBasisSphere hX k) = -subBasisSphere hX m := by
  have hF1_bij := bijective_subNormalizedMap hX hbij hne
  have hF1_ne := dist_subNormalizedMap_le hX hbij hne
  have hmap := sub_map_mem_pm_single_and_neg hX hF1_bij hF1_ne ⟨k, Or.inr rfl⟩
  rcases hmap.1 with ⟨m, hm_pos | hm_neg⟩
  · exfalso
    have hdist := hF1_ne (-subConstOneSphere hX) (-subBasisSphere hX k)
    rw [subNormalizedMap_neg_constOne hX hbij hne, hm_pos, sphere_dist_eq_norm, sphere_dist_eq_norm,
      coe_neg_sphere, coe_neg_sphere, neg_sub_neg] at hdist
    have hpos : ‖(subConstOneSphere hX).1 - (subBasisSphere hX k).1‖ ≤ 1 :=
      (sub_norm_subConstOne_sub_pm_basis hX k).1
    have hneg : ‖(subBasisSphere hX m).1 - -(subConstOneSphere hX).1‖ = 2 := by
      rw [sub_neg_eq_add, add_comm, ← sub_neg_eq_add, ← coe_neg_sphere]
      exact (sub_norm_subConstOne_sub_pm_basis hX m).2
    rw [norm_sub_rev (subConstOneSphere hX).1] at hpos
    rw [norm_sub_rev] at hneg
    linarith
  · exact ⟨m, hm_neg⟩

/-- The inverse of the normalized map $F_1$ maps $H = \{e - 2 e_k\}_{k \in \mathbb{N}}$ into
$H$. -/
theorem sub_symm_normalizedMap_flipOne_mem (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) (k : ℕ) :
    ∃ j : ℕ, (Equiv.ofBijective (subNormalizedMap hX hbij hne)
        (bijective_subNormalizedMap hX hbij hne)).symm (subFlipOneSphere hX k) =
      subFlipOneSphere hX j := by
  have hF1_bij := bijective_subNormalizedMap hX hbij hne
  have hF1_ne := dist_subNormalizedMap_le hX hbij hne
  let e1 := Equiv.ofBijective (subNormalizedMap hX hbij hne) hF1_bij
  let y := e1.symm (subFlipOneSphere hX k)
  have hFy : subNormalizedMap hX hbij hne y = subFlipOneSphere hX k := e1.apply_symm_apply _
  have hflip_ext : (subFlipOneSphere hX k).1 ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
    rw [sub_extremePoints_closedBall hX]
    intro m
    rw [coe_subFlipOneSphere, lInftyFlipOne_apply]
    split_ifs <;> norm_num
  have hy_ext : y.1 ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ :=
    (sub_symm_mem_extremePoints_and_neg hX hF1_bij hF1_ne hflip_ext).1
  rw [sub_extremePoints_closedBall hX] at hy_ext
  have hy_atmost_one : ∀ i j : ℕ, i ≠ j →
      ¬ ((y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i ≤ 0 ∧ (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j ≤ 0) := by
    intro i j hij ⟨hyi, hyj⟩
    have hyi_neg1 : (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i = -1 := by
      rcases eq_or_eq_neg_of_abs_eq (hy_ext i) with h1 | h1 <;> linarith
    have hyj_neg1 : (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) j = -1 := by
      rcases eq_or_eq_neg_of_abs_eq (hy_ext j) with h1 | h1 <;> linarith
    have hnorm_le : ∀ m : ℕ, (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) m = -1 →
        ‖y.1 + (subBasisSphere hX m).1‖ ≤ 1 := fun m hm ↦ by
      change ‖(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) + (subBasisSphere hX m).1‖ ≤ 1
      rw [coe_subBasisSphere]
      refine lp.norm_le_of_forall_le zero_le_one fun t ↦ ?_
      rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_single, Pi.single_apply, Real.norm_eq_abs]
      by_cases htm : t = m
      · subst htm; simp [hm]
      · simp [htm, abs_coord_le_one y t]
    obtain ⟨ki, hki⟩ := exists_subNormalizedMap_neg_basis hX hbij hne i
    obtain ⟨kj, hkj⟩ := exists_subNormalizedMap_neg_basis hX hbij hne j
    have hki_ne : ki ≠ kj := by
      intro heq
      rw [heq] at hki
      have hneg_eq : (-subBasisSphere hX i : Metric.sphere (0 : X) 1) = -subBasisSphere hX j :=
        hF1_bij.injective (hki.trans hkj.symm)
      have hsub_eq : subBasisSphere hX i = subBasisSphere hX j := neg_inj.mp hneg_eq
      have hc := congrArg (fun v : Metric.sphere (0 : X) 1 ↦ (v.1 : lp (fun _ : ℕ ↦ ℝ) ∞) i)
        hsub_eq
      simp [coe_subBasisSphere, lp.single_apply, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hij] at hc
    have hFk_i : ‖(subFlipOneSphere hX k).1 + (subBasisSphere hX ki).1‖ ≤ 1 := by
      have hdi := hF1_ne y (-subBasisSphere hX i)
      rw [hFy, hki, sphere_dist_eq_norm, sphere_dist_eq_norm, coe_neg_sphere, sub_neg_eq_add,
        coe_neg_sphere, sub_neg_eq_add] at hdi
      exact hdi.trans (hnorm_le i hyi_neg1)
    have hFk_j : ‖(subFlipOneSphere hX k).1 + (subBasisSphere hX kj).1‖ ≤ 1 := by
      have hdj := hF1_ne y (-subBasisSphere hX j)
      rw [hFy, hkj, sphere_dist_eq_norm, sphere_dist_eq_norm, coe_neg_sphere, sub_neg_eq_add,
        coe_neg_sphere, sub_neg_eq_add] at hdj
      exact hdj.trans (hnorm_le j hyj_neg1)
    rw [sub_norm_subFlipOneSphere_add_subBasisSphere_le] at hFk_i hFk_j
    exact hki_ne (hFk_i.trans hFk_j.symm)
  by_cases hpos : ∀ m : ℕ, 0 < (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) m
  · exfalso
    have hy_one : y = subConstOneSphere hX := by
      apply Subtype.ext; apply Subtype.ext; ext m
      rw [coe_subConstOneSphere, lInftyConstOne_apply]
      rcases eq_or_eq_neg_of_abs_eq (hy_ext m) with h1 | h1
      · exact h1
      · linarith [hpos m]
    rw [hy_one, subNormalizedMap_constOne] at hFy
    have hc := congrArg (fun v : Metric.sphere (0 : X) 1 ↦ (v.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k) hFy
    simp [coe_subConstOneSphere, coe_subFlipOneSphere] at hc
    norm_num at hc
  · push Not at hpos
    obtain ⟨j, hj⟩ := hpos
    refine ⟨j, ?_⟩
    apply Subtype.ext; apply Subtype.ext; ext m
    rw [coe_subFlipOneSphere, lInftyFlipOne_apply]
    by_cases hmj : m = j
    · subst hmj
      rw [ite_eq_left rfl]
      rcases eq_or_eq_neg_of_abs_eq (hy_ext m) with h1 | h1 <;> linarith
    · rw [ite_eq_right hmj]
      have hm_pos : ¬ (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) m ≤ 0 := fun hm ↦
        hy_atmost_one m j hmj ⟨hm, hj⟩
      rcases eq_or_eq_neg_of_abs_eq (hy_ext m) with h1 | h1
      · exact h1
      · linarith

private lemma sub_norm_subBasisSphere_sub_subFlipOneSphere (hX : IsPiecewiseSeqSubspace X)
    (k j : ℕ) :
    ‖(subBasisSphere hX k).1 - (subFlipOneSphere hX j).1‖ = if j = k then 2 else 1 := by
  change ‖((subBasisSphere hX k).1 : lp (fun _ : ℕ ↦ ℝ) ∞) - (subFlipOneSphere hX j).1‖ = _
  rw [coe_subBasisSphere, coe_subFlipOneSphere]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left rfl]
    apply le_antisymm
    · refine lp.norm_le_of_forall_le (by positivity) fun m ↦ ?_
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_single, Pi.single_apply, lInftyFlipOne_apply,
        Real.norm_eq_abs]
      split_ifs <;> norm_num
    · have hk := lp.norm_apply_le_norm ENNReal.top_ne_zero
        (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ j 1 - lInftyFlipOne j) j
      have hv : (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ j 1 - lInftyFlipOne j) j = 2 := by
        simp [lp.single_apply]; norm_num
      rwa [hv, Real.norm_of_nonneg (by positivity)] at hk
  · rw [ite_eq_right hjk]
    apply le_antisymm
    · refine lp.norm_le_of_forall_le zero_le_one fun m ↦ ?_
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_single, Pi.single_apply, lInftyFlipOne_apply,
        Real.norm_eq_abs]
      by_cases hmk : m = k
      · subst hmk; simp [Ne.symm hjk]
      · by_cases hmj : m = j
        · subst hmj; simp [hjk]
        · simp [hmk, hmj]
    · have hj := lp.norm_apply_le_norm ENNReal.top_ne_zero
        (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1 - lInftyFlipOne j) j
      have hv : (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1 - lInftyFlipOne j) j = 1 := by
        simp [lp.single_apply, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk]
      rwa [hv, norm_one] at hj

private lemma exists_subNormalizedMap_basis (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) (k : ℕ) :
    ∃ m : ℕ, subNormalizedMap hX hbij hne (subBasisSphere hX k) = subBasisSphere hX m := by
  have hF1_bij := bijective_subNormalizedMap hX hbij hne
  have hF1_ne := dist_subNormalizedMap_le hX hbij hne
  rcases (sub_map_mem_pm_single_and_neg hX hF1_bij hF1_ne ⟨k, Or.inl rfl⟩).1 with
      ⟨m, hm_pos | hm_neg⟩
  · exact ⟨m, hm_pos⟩
  · exfalso
    have hd := hF1_ne (subConstOneSphere hX) (subBasisSphere hX k)
    rw [subNormalizedMap_constOne hX hbij hne, hm_neg, sphere_dist_eq_norm,
      sphere_dist_eq_norm, (sub_norm_subConstOne_sub_pm_basis hX m).2] at hd
    linarith [(sub_norm_subConstOne_sub_pm_basis hX k).1]

private noncomputable def subBasisMap (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) (k : ℕ) : ℕ :=
  Classical.choose (exists_subNormalizedMap_basis hX hbij hne k)

private lemma bijective_subBasisMap (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    Function.Bijective (subBasisMap hX hbij hne) := by
  have hF1_bij := bijective_subNormalizedMap hX hbij hne
  have hF1_ne := dist_subNormalizedMap_le hX hbij hne
  let σ : ℕ → ℕ := subBasisMap hX hbij hne
  have hσ_spec : ∀ k : ℕ,
      subNormalizedMap hX hbij hne (subBasisSphere hX k) = subBasisSphere hX (σ k) :=
    fun k ↦ Classical.choose_spec (exists_subNormalizedMap_basis hX hbij hne k)
  have hσ_inj : Function.Injective σ := by
    intro k₁ k₂ heq
    have hk : subNormalizedMap hX hbij hne (subBasisSphere hX k₁) =
        subNormalizedMap hX hbij hne (subBasisSphere hX k₂) := by
      rw [hσ_spec k₁, hσ_spec k₂, heq]
    have hsb := hF1_bij.injective hk
    by_contra hne_k
    have hc := congrArg (fun v : Metric.sphere (0 : X) 1 ↦ (v.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k₁) hsb
    simp [coe_subBasisSphere, lp.single_apply, Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hne_k] at hc
  have hflip_fix : ∀ k : ℕ,
      (Equiv.ofBijective (subNormalizedMap hX hbij hne) hF1_bij).symm
          (subFlipOneSphere hX (σ k)) = subFlipOneSphere hX k := by
    intro k
    obtain ⟨j, hj⟩ := sub_symm_normalizedMap_flipOne_mem hX hbij hne (σ k)
    let e1 := Equiv.ofBijective (subNormalizedMap hX hbij hne) hF1_bij
    have hd := hF1_ne (subBasisSphere hX k) (e1.symm (subFlipOneSphere hX (σ k)))
    have hF1_flip : subNormalizedMap hX hbij hne (e1.symm (subFlipOneSphere hX (σ k))) =
        subFlipOneSphere hX (σ k) := e1.apply_symm_apply _
    have hjk_eq : j = k := by
      by_contra hne_jk
      rw [hF1_flip, hσ_spec k, hj, sphere_dist_eq_norm, sphere_dist_eq_norm,
        sub_norm_subBasisSphere_sub_subFlipOneSphere hX (σ k) (σ k),
        sub_norm_subBasisSphere_sub_subFlipOneSphere hX k j, ite_eq_left rfl,
        ite_eq_right hne_jk] at hd
      linarith
    exact hj.trans (by rw [hjk_eq])
  refine ⟨hσ_inj, fun m ↦ ?_⟩
  obtain ⟨j, hj⟩ := sub_symm_normalizedMap_flipOne_mem hX hbij hne m
  let e1 := Equiv.ofBijective (subNormalizedMap hX hbij hne) hF1_bij
  have heq_flip : subFlipOneSphere hX m = subFlipOneSphere hX (σ j) := by
    have h1 : e1 (e1.symm (subFlipOneSphere hX m)) = subFlipOneSphere hX m :=
      e1.apply_symm_apply _
    have h2 : e1 (e1.symm (subFlipOneSphere hX (σ j))) = subFlipOneSphere hX (σ j) :=
      e1.apply_symm_apply _
    change subNormalizedMap hX hbij hne (e1.symm (subFlipOneSphere hX m)) =
      subFlipOneSphere hX m at h1
    change subNormalizedMap hX hbij hne (e1.symm (subFlipOneSphere hX (σ j))) =
      subFlipOneSphere hX (σ j) at h2
    rw [hj] at h1
    rw [hflip_fix j] at h2
    exact h1.symm.trans h2
  refine ⟨j, ?_⟩
  by_contra hne_jm
  have hm_ne : m ≠ σ j := Ne.symm hne_jm
  have hc := congrArg (fun v : Metric.sphere (0 : X) 1 ↦ (v.1 : lp (fun _ : ℕ ↦ ℝ) ∞) m)
    heq_flip
  rw [coe_subFlipOneSphere, coe_subFlipOneSphere, lInftyFlipOne_apply, lInftyFlipOne_apply,
    ite_eq_left rfl, ite_eq_right hm_ne] at hc
  norm_num at hc

/-- The coordinate permutation $\sigma_F : \mathbb{N} \simeq \mathbb{N}$ induced by the action of
$F_1$ on the standard coordinate vectors $\{e_k\}_{k \in \mathbb{N}}$. -/
noncomputable def subBasisPerm (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    Equiv.Perm ℕ :=
  Equiv.ofBijective (subBasisMap hX hbij hne) (bijective_subBasisMap hX hbij hne)

/-- $F_1$ maps each $e_k$ to $e_{\sigma_F(k)}$. -/
@[simp]
theorem subNormalizedMap_basis (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) (k : ℕ) :
    subNormalizedMap hX hbij hne (subBasisSphere hX k) =
      subBasisSphere hX (subBasisPerm hX hbij hne k) :=
  Classical.choose_spec (exists_subNormalizedMap_basis hX hbij hne k)

/-- $F_1$ maps each $-e_k$ to $-e_{\sigma_F(k)}$. -/
@[simp]
theorem subNormalizedMap_neg_basis (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) (k : ℕ) :
    subNormalizedMap hX hbij hne (-subBasisSphere hX k) =
      -subBasisSphere hX (subBasisPerm hX hbij hne k) := by
  have hmap := sub_map_mem_pm_single_and_neg hX (bijective_subNormalizedMap hX hbij hne)
    (dist_subNormalizedMap_le hX hbij hne) ⟨k, Or.inl rfl⟩
  rw [hmap.2, subNormalizedMap_basis]

/-- Any non-expansive bijection $F : S_X \to S_X$ maps
$E = \{\pm e_k\}_{k \in \mathbb{N}}$ bijectively onto itself. -/
theorem sub_bijOn_pm_single (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    Set.BijOn F
      {x : Metric.sphere (0 : X) 1 | ∃ k : ℕ, x = subBasisSphere hX k ∨ x = -subBasisSphere hX k}
      {x : Metric.sphere (0 : X) 1 |
        ∃ k : ℕ, x = subBasisSphere hX k ∨ x = -subBasisSphere hX k} := by
  let a := ((Equiv.ofBijective F hbij).symm (subConstOneSphere hX)).1
  have ha : a ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ :=
    (sub_symm_mem_extremePoints_and_neg hX hbij hne (subConstOneSphere_mem_extremePoints hX)).1
  refine ⟨fun x hx ↦ (sub_map_mem_pm_single_and_neg hX hbij hne hx).1,
    fun x _ y _ hxy ↦ hbij.injective hxy, fun y hy ↦ ?_⟩
  rcases hy with ⟨m, rfl | rfl⟩
  · let k := (subBasisPerm hX hbij hne).symm m
    refine ⟨subSignMulSphereIsometry hX ha (subBasisSphere hX k), ?_, ?_⟩
    · exact ⟨k, subSignMulSphereIsometry_subBasisSphere hX ha k⟩
    · change subNormalizedMap hX hbij hne (subBasisSphere hX k) = subBasisSphere hX m
      rw [subNormalizedMap_basis, (subBasisPerm hX hbij hne).apply_symm_apply]
  · let k := (subBasisPerm hX hbij hne).symm m
    refine ⟨subSignMulSphereIsometry hX ha (-subBasisSphere hX k), ?_, ?_⟩
    · rw [subSignMulSphereIsometry_neg]
      rcases subSignMulSphereIsometry_subBasisSphere hX ha k with hpos | hneg
      · exact ⟨k, Or.inr (congrArg Neg.neg hpos)⟩
      · exact ⟨k, Or.inl (by rw [hneg, neg_neg])⟩
    · change subNormalizedMap hX hbij hne (-subBasisSphere hX k) = -subBasisSphere hX m
      rw [subNormalizedMap_neg_basis, (subBasisPerm hX hbij hne).apply_symm_apply]

private noncomputable def subPermuteSphereIsometry (hX : IsPiecewiseSeqSubspace X)
    (σ : Equiv.Perm ℕ) (x : Metric.sphere (0 : X) 1) : Metric.sphere (0 : X) 1 :=
  ⟨⟨lInftyPermute σ x.1,
    ((isPiecewiseSeqSubspace_iff X).mp hX).2.2.2.1 σ x.1 x.1.2⟩, by
    rw [mem_sphere_zero_iff_norm]
    change ‖lInftyPermute σ (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ = 1
    rw [norm_lInftyPermute]
    exact mem_sphere_zero_iff_norm.mp x.2⟩

private lemma isometry_subPermuteSphereIsometry (hX : IsPiecewiseSeqSubspace X)
    (σ : Equiv.Perm ℕ) : Isometry (subPermuteSphereIsometry hX σ) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [sphere_dist_eq_norm, sphere_dist_eq_norm]
    change ‖lInftyPermute σ (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - lInftyPermute σ y.1‖ =
      ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - y.1‖
    have hdiff : lInftyPermute σ (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - lInftyPermute σ y.1 =
        lInftyPermute σ ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - y.1) := by
      ext k; simp [lInftyPermute_apply]
    rw [hdiff, norm_lInftyPermute]

private lemma bijective_subPermuteSphereIsometry (hX : IsPiecewiseSeqSubspace X)
    (σ : Equiv.Perm ℕ) : Function.Bijective (subPermuteSphereIsometry hX σ) :=
  ⟨(isometry_subPermuteSphereIsometry hX σ).injective, fun y ↦ by
    refine ⟨subPermuteSphereIsometry hX σ.symm y, ?_⟩
    apply Subtype.ext; apply Subtype.ext; ext k
    simp [subPermuteSphereIsometry, lInftyPermute_apply]⟩

/-- The conjugate non-expansive bijection $I_F = P_F \circ F_1 : S_X \to S_X$ fixing every
element of $E = \{\pm e_k\}_{k \in \mathbb{N}}$, where $(P_F(x))^k = x^{\sigma_F(k)}$. -/
noncomputable def subNormalizedConjMap (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : X) 1) : Metric.sphere (0 : X) 1 :=
  subPermuteSphereIsometry hX (subBasisPerm hX hbij hne).symm (subNormalizedMap hX hbij hne x)

/-- The conjugate map $I_F$ is bijective. -/
theorem bijective_subNormalizedConjMap (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    Function.Bijective (subNormalizedConjMap hX hbij hne) :=
  (bijective_subPermuteSphereIsometry hX _).comp (bijective_subNormalizedMap hX hbij hne)

/-- The conjugate map $I_F$ is non-expansive. -/
theorem dist_subNormalizedConjMap_le (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x y : Metric.sphere (0 : X) 1) :
    dist (subNormalizedConjMap hX hbij hne x) (subNormalizedConjMap hX hbij hne y) ≤ dist x y := by
  dsimp only [subNormalizedConjMap]
  rw [(isometry_subPermuteSphereIsometry hX _).dist_eq]
  exact dist_subNormalizedMap_le hX hbij hne x y

/-- The conjugate map $I_F$ fixes every $e_k$ and $-e_k$. -/
@[simp]
theorem subNormalizedConjMap_basis (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) (k : ℕ) :
    subNormalizedConjMap hX hbij hne (subBasisSphere hX k) = subBasisSphere hX k := by
  dsimp only [subNormalizedConjMap]
  rw [subNormalizedMap_basis]
  apply Subtype.ext; apply Subtype.ext; ext j
  simp [subPermuteSphereIsometry, lInftyPermute_apply, coe_subBasisSphere, lp.single_apply,
    Pi.single_apply]

/-- The conjugate map $I_F$ fixes every $-e_k$. -/
@[simp]
theorem subNormalizedConjMap_neg_basis (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) (k : ℕ) :
    subNormalizedConjMap hX hbij hne (-subBasisSphere hX k) = -subBasisSphere hX k := by
  dsimp only [subNormalizedConjMap]
  rw [subNormalizedMap_neg_basis]
  apply Subtype.ext; apply Subtype.ext; ext j
  simp [subPermuteSphereIsometry, lInftyPermute_apply, coe_subBasisSphere, lp.single_apply,
    Pi.single_apply]

/-- Every extreme point $x \in \mathrm{ext}(B_X)$ on the unit sphere $S_X$ is fixed by the
conjugate map $I_F$. -/
theorem subNormalizedConjMap_eq_self_of_mem_extremePoints (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    {x : Metric.sphere (0 : X) 1}
    (hx : x.1 ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ) :
    subNormalizedConjMap hX hbij hne x = x := by
  have hIF_bij := bijective_subNormalizedConjMap hX hbij hne
  have hIF_ne := dist_subNormalizedConjMap_le hX hbij hne
  let eIF := Equiv.ofBijective (subNormalizedConjMap hX hbij hne) hIF_bij
  let y := eIF.symm x
  have hFy : subNormalizedConjMap hX hbij hne y = x := eIF.apply_symm_apply x
  have hy_ext : y.1 ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ :=
    (sub_symm_mem_extremePoints_and_neg hX hIF_bij hIF_ne hx).1
  rw [sub_extremePoints_closedBall hX] at hx hy_ext
  have hy_eq : y = x := by
    apply Subtype.ext; apply Subtype.ext; ext k
    by_contra hne_coord
    have hy_neg : (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k = -(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k := by
      rcases eq_or_eq_neg_of_abs_eq (hx k) with h1 | h1 <;>
        rcases eq_or_eq_neg_of_abs_eq (hy_ext k) with h2 | h2
      · exact (hne_coord (h2.trans h1.symm)).elim
      · rw [h1, h2]
      · rw [h1, h2, neg_neg]
      · exact (hne_coord (h2.trans h1.symm)).elim
    let ek_sign : Metric.sphere (0 : X) 1 :=
      if (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k = 1 then subBasisSphere hX k else -subBasisSphere hX k
    have hek_fix : subNormalizedConjMap hX hbij hne ek_sign = ek_sign := by
      dsimp only [ek_sign]
      split_ifs
      · exact subNormalizedConjMap_basis hX hbij hne k
      · exact subNormalizedConjMap_neg_basis hX hbij hne k
    have hd := hIF_ne y ek_sign
    rw [hFy, hek_fix, sphere_dist_eq_norm, sphere_dist_eq_norm] at hd
    have hy_dist : ‖y.1 - ek_sign.1‖ ≤ 1 := by
      change ‖(y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - ek_sign.1‖ ≤ 1
      refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
      rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
      by_cases hjk : j = k
      · subst hjk
        dsimp only [ek_sign]
        split_ifs with hyk
        · simp [hyk]
        · rcases eq_or_eq_neg_of_abs_eq (hy_ext j) with h1 | h1
          · exact (hyk h1).elim
          · simp [h1]
      · dsimp only [ek_sign]
        split_ifs <;>
          simp [coe_subBasisSphere, lp.single_apply,
            Pi.single_eq_of_ne (M := fun _ : ℕ ↦ ℝ) hjk, hy_ext j]
    have hx_dist : ‖x.1 - ek_sign.1‖ = 2 := by
      have hk := lp.norm_apply_le_norm ENNReal.top_ne_zero
        (((x.1 - ek_sign.1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞)) k
      have hk_val :
          |(((x.1 - ek_sign.1 : X) : lp (fun _ : ℕ ↦ ℝ) ∞) k)| = 2 := by
        dsimp only [ek_sign]
        split_ifs with hyk
        · have hxk : (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k = -1 := by linarith
          simp [hxk]; norm_num
        · have hyk' : (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k = -1 := by
            rcases eq_or_eq_neg_of_abs_eq (hy_ext k) with h1 | h1
            · exact (hyk h1).elim
            · exact h1
          have hxk : (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k = 1 := by linarith
          simp [hxk]; norm_num
      rw [Real.norm_eq_abs, hk_val] at hk
      exact le_antisymm (by linarith [norm_sub_le x.1 ek_sign.1,
        mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp ek_sign.2]) hk
    linarith
  calc subNormalizedConjMap hX hbij hne x
      = subNormalizedConjMap hX hbij hne y := by rw [hy_eq]
    _ = x := hFy

/-- For all $x \in S_X$ and $k \in \mathbb{N}$, the conjugate map $I_F$ is coordinatewise
contractive in absolute value: $|(I_F(x))^k| \le |x^k|$. -/
theorem abs_apply_subNormalizedConjMap_le (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : X) 1) (k : ℕ) :
    |((subNormalizedConjMap hX hbij hne x).1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| ≤
      |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| := by
  let y := subNormalizedConjMap hX hbij hne x
  have hdist_pos : ‖y.1 - (subBasisSphere hX k).1‖ ≤ ‖x.1 - (subBasisSphere hX k).1‖ := by
    have hd := dist_subNormalizedConjMap_le hX hbij hne x (subBasisSphere hX k)
    rwa [subNormalizedConjMap_basis, sphere_dist_eq_norm, sphere_dist_eq_norm] at hd
  have hdist_neg : ‖y.1 - (-subBasisSphere hX k).1‖ ≤ ‖x.1 - (-subBasisSphere hX k).1‖ := by
    have hd := dist_subNormalizedConjMap_le hX hbij hne x (-subBasisSphere hX k)
    rwa [subNormalizedConjMap_neg_basis, sphere_dist_eq_norm, sphere_dist_eq_norm] at hd
  rcases le_total 0 ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k) with hxk | hxk
  · have hnorm_sub := norm_sub_subBasisSphere_le_one_of_nonneg hX hxk
    have hy_nonneg : 0 ≤ (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k := by
      have hk := (abs_coord_sub_one_le_norm_sub_basis hX y k).trans (hdist_pos.trans hnorm_sub)
      rw [abs_le] at hk
      linarith
    have hnorm_add : ‖x.1 - (-subBasisSphere hX k).1‖ ≤ 1 + (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k := by
      change ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - ((-subBasisSphere hX k :
        Metric.sphere (0 : X) 1).1 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ ≤ 1 + (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k
      rw [coe_neg_sphere, Submodule.coe_neg, coe_subBasisSphere, sub_neg_eq_add]
      refine lp.norm_le_of_forall_le (by linarith) fun j ↦ ?_
      rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_single, Pi.single_apply, Real.norm_eq_abs]
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left rfl, abs_of_nonneg (by linarith)]; linarith
      · rw [ite_eq_right hjk, add_zero]; linarith [abs_coord_le_one x j]
    have hk := (abs_coord_add_one_le_norm_sub_neg_basis hX y k).trans (hdist_neg.trans hnorm_add)
    rw [abs_of_nonneg (by linarith)] at hk
    rw [abs_of_nonneg hy_nonneg, abs_of_nonneg hxk]
    linarith
  · have hnorm_add := norm_sub_neg_subBasisSphere_le_one_of_nonpos hX hxk
    have hy_nonpos : (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k ≤ 0 := by
      have hk := (abs_coord_add_one_le_norm_sub_neg_basis hX y k).trans (hdist_neg.trans hnorm_add)
      rw [abs_le] at hk
      linarith
    have hnorm_sub :
        ‖x.1 - (subBasisSphere hX k).1‖ ≤ 1 - (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k := by
      change ‖(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - (subBasisSphere hX k).1‖ ≤
        1 - (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k
      rw [coe_subBasisSphere]
      refine lp.norm_le_of_forall_le (by linarith) fun j ↦ ?_
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_single, Pi.single_apply, Real.norm_eq_abs]
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left rfl, abs_of_nonpos (by linarith)]; linarith
      · rw [ite_eq_right hjk, sub_zero]; linarith [abs_coord_le_one x j]
    have hk := (abs_coord_sub_one_le_norm_sub_basis hX y k).trans (hdist_pos.trans hnorm_sub)
    rw [abs_of_nonpos (by linarith)] at hk
    rw [abs_of_nonpos hy_nonpos, abs_of_nonpos hxk]
    linarith

/-- For all $x \in S_X$ and $k \in \mathbb{N}$, the conjugate map $I_F$ preserves coordinate sign
weakly: $\mathrm{sgn}(x^k)\,\mathrm{sgn}((I_F(x))^k) \ge 0$. -/
theorem sign_mul_subNormalizedConjMap_nonneg (hX : IsPiecewiseSeqSubspace X)
    {F : Metric.sphere (0 : X) 1 → Metric.sphere (0 : X) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : X) 1) (k : ℕ) :
    0 ≤ Real.sign ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k) *
      Real.sign (((subNormalizedConjMap hX hbij hne x).1 : lp (fun _ : ℕ ↦ ℝ) ∞) k) := by
  let y := subNormalizedConjMap hX hbij hne x
  rcases lt_trichotomy ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k) 0 with hneg | hzero | hpos
  · have hy_nonpos : (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k ≤ 0 := by
      have hdist : ‖y.1 - (-subBasisSphere hX k).1‖ ≤ ‖x.1 - (-subBasisSphere hX k).1‖ := by
        have hd := dist_subNormalizedConjMap_le hX hbij hne x (-subBasisSphere hX k)
        rwa [subNormalizedConjMap_neg_basis, sphere_dist_eq_norm, sphere_dist_eq_norm] at hd
      have hk := (abs_coord_add_one_le_norm_sub_neg_basis hX y k).trans
        (hdist.trans (norm_sub_neg_subBasisSphere_le_one_of_nonpos hX hneg.le))
      rw [abs_le] at hk
      linarith
    rw [Real.sign_of_neg hneg]
    rcases eq_or_lt_of_le hy_nonpos with hy0 | hyneg
    · have hy0' :
          ((subNormalizedConjMap hX hbij hne x).1 : lp (fun _ : ℕ ↦ ℝ) ∞) k = 0 := hy0
      rw [hy0', Real.sign_zero, mul_zero]
    · rw [Real.sign_of_neg hyneg]; norm_num
  · simp [hzero]
  · have hy_nonneg : 0 ≤ (y.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k := by
      have hdist : ‖y.1 - (subBasisSphere hX k).1‖ ≤ ‖x.1 - (subBasisSphere hX k).1‖ := by
        have hd := dist_subNormalizedConjMap_le hX hbij hne x (subBasisSphere hX k)
        rwa [subNormalizedConjMap_basis, sphere_dist_eq_norm, sphere_dist_eq_norm] at hd
      have hk := (abs_coord_sub_one_le_norm_sub_basis hX y k).trans
        (hdist.trans (norm_sub_subBasisSphere_le_one_of_nonneg hX hpos.le))
      rw [abs_le] at hk
      linarith
    rw [Real.sign_of_pos hpos]
    rcases eq_or_lt_of_le hy_nonneg with hy0 | hypos
    · have hy0' :
          ((subNormalizedConjMap hX hbij hne x).1 : lp (fun _ : ℕ ↦ ℝ) ∞) k = 0 := hy0.symm
      rw [hy0', Real.sign_zero, mul_zero]
    · rw [Real.sign_of_pos hypos]; norm_num

end GenericNormalization

/-! ### Instantiations on $S_{\ell_\infty}$ and $S_c$ -/

section ConcreteNormalizations

/-- Transfer a self-map of $S_{\ell_\infty}$ across `topSphereIsometryEquiv` to the unit sphere
of `(⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))`. -/
noncomputable def conjTopMap
    (F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :
    Metric.sphere (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1 →
      Metric.sphere (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1 :=
  fun x ↦ topSphereIsometryEquiv.symm (F (topSphereIsometryEquiv x))

lemma conjTopMap_bijective
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hbij : Function.Bijective F) : Function.Bijective (conjTopMap F) :=
  topSphereIsometryEquiv.symm.bijective.comp (hbij.comp topSphereIsometryEquiv.bijective)

lemma conjTopMap_nonexp
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    ∀ x y, dist (conjTopMap F x) (conjTopMap F y) ≤ dist x y := fun x y ↦ by
  dsimp only [conjTopMap]
  rw [topSphereIsometryEquiv.symm.dist_eq, ← topSphereIsometryEquiv.dist_eq x y]
  exact hne _ _

/-- Pointwise sign-reflection isometry $T_a : S_{\ell_\infty} \to S_{\ell_\infty}$ for
$a \in \mathrm{ext}(B_{\ell_\infty})$. -/
noncomputable def lInftySignMulSphereIsometry {a : lp (fun _ : ℕ ↦ ℝ) ∞}
    (ha : a ∈ (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1).extremePoints ℝ)
    (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :
    Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 :=
  have ha_abs : ∀ k : ℕ, |a k| = 1 := by
    rw [extremePoints_closedBall_lInfty] at ha; exact ha
  ⟨lInftyPointwiseMul a x.1, by
    rw [mem_sphere_zero_iff_norm, norm_lInftyPointwiseMul_eq_of_abs_eq_one ha_abs]
    exact mem_sphere_zero_iff_norm.mp x.2⟩

@[simp]
lemma lInftySignMulSphereIsometry_apply {a : lp (fun _ : ℕ ↦ ℝ) ∞}
    (ha : a ∈ (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1).extremePoints ℝ)
    (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) (k : ℕ) :
    (lInftySignMulSphereIsometry ha x : lp (fun _ : ℕ ↦ ℝ) ∞) k =
      a k * (x : lp (fun _ : ℕ ↦ ℝ) ∞) k :=
  lInftyPointwiseMul_apply a x.1 k

/-- Pointwise sign-reflection isometry $T_a : S_c \to S_c$ for $a \in \mathrm{ext}(B_c)$. -/
noncomputable def convergentSeqSignMulSphereIsometry {a : SequenceSpace.ConvergentSeq ℝ}
    (ha : a ∈ (Metric.closedBall (0 : SequenceSpace.ConvergentSeq ℝ) 1).extremePoints ℝ)
    (x : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1) :
    Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 :=
  subSignMulSphereIsometry isPiecewiseSeqSubspace_convergentSeq ha x

@[simp]
lemma convergentSeqSignMulSphereIsometry_apply {a : SequenceSpace.ConvergentSeq ℝ}
    (ha : a ∈ (Metric.closedBall (0 : SequenceSpace.ConvergentSeq ℝ) 1).extremePoints ℝ)
    (x : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1) (k : ℕ) :
    ((convergentSeqSignMulSphereIsometry ha x).1 : lp (fun _ : ℕ ↦ ℝ) ∞) k =
      (a : lp (fun _ : ℕ ↦ ℝ) ∞) k * (x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k :=
  subSignMulSphereIsometry_apply isPiecewiseSeqSubspace_convergentSeq ha x k

/-- The conjugate map $I_F : S_{\ell_\infty} \to S_{\ell_\infty}$ associated with a non-expansive
bijection $F : S_{\ell_\infty} \to S_{\ell_\infty}$, obtained via `topSphereIsometryEquiv`. -/
noncomputable def lInftyNormalizedConjMap
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) :
    Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 :=
  topSphereIsometryEquiv
    (subNormalizedConjMap isPiecewiseSeqSubspace_top
      (conjTopMap_bijective hbij) (conjTopMap_nonexp hne)
      (topSphereIsometryEquiv.symm x))

/-- The conjugate map $I_F : S_c \to S_c$ associated with a non-expansive bijection
$F : S_c \to S_c$. -/
noncomputable def convergentSeqNormalizedConjMap
    {F : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 →
      Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1) :
    Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 :=
  subNormalizedConjMap isPiecewiseSeqSubspace_convergentSeq hbij hne x

lemma lInftyNormalizedConjMap_def
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    lInftyNormalizedConjMap hbij hne = fun x ↦
      topSphereIsometryEquiv
        (subNormalizedConjMap isPiecewiseSeqSubspace_top
          (conjTopMap_bijective hbij) (conjTopMap_nonexp hne)
          (topSphereIsometryEquiv.symm x)) := (rfl)

lemma convergentSeqNormalizedConjMap_def
    {F : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 →
      Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y) :
    convergentSeqNormalizedConjMap hbij hne =
      subNormalizedConjMap isPiecewiseSeqSubspace_convergentSeq hbij hne := (rfl)

/-- If $I_F = \mathrm{id}$ on $S_{\ell_\infty}$, then $F$ is an isometry. -/
theorem isometry_of_lInftyNormalizedConjMap_eq_id
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (hid : ∀ x : Metric.sphere (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1,
      subNormalizedConjMap isPiecewiseSeqSubspace_top
        (conjTopMap_bijective hbij) (conjTopMap_nonexp hne) x = x) :
    Isometry F := by
  let G := conjTopMap F
  have hG_bij := conjTopMap_bijective hbij
  have hG_ne := conjTopMap_nonexp hne
  let a := ((Equiv.ofBijective G hG_bij).symm (subConstOneSphere isPiecewiseSeqSubspace_top)).1
  have ha : a ∈ (Metric.closedBall (0 : (⊤ : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))) 1).extremePoints
      ℝ :=
    (sub_symm_mem_extremePoints_and_neg isPiecewiseSeqSubspace_top hG_bij hG_ne
      (subConstOneSphere_mem_extremePoints isPiecewiseSeqSubspace_top)).1
  let σ := subBasisPerm isPiecewiseSeqSubspace_top hG_bij hG_ne
  let T := subSignMulSphereIsometry isPiecewiseSeqSubspace_top ha
  let P := subPermuteSphereIsometry isPiecewiseSeqSubspace_top σ.symm
  have hT_iso : Isometry T := isometry_subSignMulSphereIsometry isPiecewiseSeqSubspace_top ha
  have hP_iso : Isometry P := isometry_subPermuteSphereIsometry isPiecewiseSeqSubspace_top σ.symm
  have hG_iso : Isometry G := Isometry.of_dist_eq fun u v ↦ by
    obtain ⟨x, hx⟩ :=
      (bijective_subSignMulSphereIsometry isPiecewiseSeqSubspace_top ha).surjective u
    obtain ⟨y, hy⟩ :=
      (bijective_subSignMulSphereIsometry isPiecewiseSeqSubspace_top ha).surjective v
    have hPx : P (G u) = x := by
      simpa only [P, T, hx, subNormalizedConjMap, subNormalizedMap] using hid x
    have hPy : P (G v) = y := by
      simpa only [P, T, hy, subNormalizedConjMap, subNormalizedMap] using hid y
    calc dist (G u) (G v)
        = dist (P (G u)) (P (G v)) := (hP_iso.dist_eq _ _).symm
      _ = dist x y := by rw [hPx, hPy]
      _ = dist (T x) (T y) := (hT_iso.dist_eq x y).symm
      _ = dist u v := by dsimp only [T]; rw [hx, hy]
  refine Isometry.of_dist_eq fun x y ↦ ?_
  have h1 := hG_iso.dist_eq (topSphereIsometryEquiv.symm x) (topSphereIsometryEquiv.symm y)
  dsimp only [G, conjTopMap] at h1
  rwa [topSphereIsometryEquiv.symm.dist_eq, topSphereIsometryEquiv.apply_symm_apply,
    topSphereIsometryEquiv.apply_symm_apply, topSphereIsometryEquiv.symm.dist_eq] at h1

/-- If $I_F = \mathrm{id}$ on $S_c$, then $F$ is an isometry. -/
theorem isometry_of_convergentSeqNormalizedConjMap_eq_id
    {F : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 →
      Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (hid : ∀ x, convergentSeqNormalizedConjMap hbij hne x = x) :
    Isometry F := by
  let a := ((Equiv.ofBijective F hbij).symm
    (subConstOneSphere isPiecewiseSeqSubspace_convergentSeq)).1
  have ha : a ∈ (Metric.closedBall (0 : SequenceSpace.ConvergentSeq ℝ) 1).extremePoints ℝ :=
    (sub_symm_mem_extremePoints_and_neg isPiecewiseSeqSubspace_convergentSeq hbij hne
      (subConstOneSphere_mem_extremePoints isPiecewiseSeqSubspace_convergentSeq)).1
  let σ := subBasisPerm isPiecewiseSeqSubspace_convergentSeq hbij hne
  let T := subSignMulSphereIsometry isPiecewiseSeqSubspace_convergentSeq ha
  let P := subPermuteSphereIsometry isPiecewiseSeqSubspace_convergentSeq σ.symm
  have hT_iso : Isometry T :=
    isometry_subSignMulSphereIsometry isPiecewiseSeqSubspace_convergentSeq ha
  have hP_iso : Isometry P :=
    isometry_subPermuteSphereIsometry isPiecewiseSeqSubspace_convergentSeq σ.symm
  refine Isometry.of_dist_eq fun u v ↦ ?_
  obtain ⟨x, hx⟩ :=
    (bijective_subSignMulSphereIsometry isPiecewiseSeqSubspace_convergentSeq ha).surjective u
  obtain ⟨y, hy⟩ :=
    (bijective_subSignMulSphereIsometry isPiecewiseSeqSubspace_convergentSeq ha).surjective v
  have hPx : P (F u) = x := by
    simpa only [P, T, hx, convergentSeqNormalizedConjMap, subNormalizedConjMap,
      subNormalizedMap] using hid x
  have hPy : P (F v) = y := by
    simpa only [P, T, hy, convergentSeqNormalizedConjMap, subNormalizedConjMap,
      subNormalizedMap] using hid y
  calc dist (F u) (F v)
      = dist (P (F u)) (P (F v)) := (hP_iso.dist_eq _ _).symm
    _ = dist x y := by rw [hPx, hPy]
    _ = dist (T x) (T y) := (hT_iso.dist_eq x y).symm
    _ = dist u v := by dsimp only [T]; rw [hx, hy]

/-- On $S_{\ell_\infty}$, the conjugate map $I_F$ satisfies $|(I_F(x))^k| \le |x^k|$ and
$\mathrm{sgn}(x^k)\,\mathrm{sgn}((I_F(x))^k) \ge 0$ for every $x \in S_{\ell_\infty}$ and
$k \in \mathbb{N}$. -/
theorem lInftyNormalizedConjMap_coord_le_and_sign
    {F : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1 →
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) ∞) 1) (k : ℕ) :
    |((lInftyNormalizedConjMap hbij hne x : lp (fun _ : ℕ ↦ ℝ) ∞) k)| ≤
        |(x : lp (fun _ : ℕ ↦ ℝ) ∞) k| ∧
      0 ≤ Real.sign ((x : lp (fun _ : ℕ ↦ ℝ) ∞) k) *
        Real.sign ((lInftyNormalizedConjMap hbij hne x : lp (fun _ : ℕ ↦ ℝ) ∞) k) := by
  refine ⟨?_, ?_⟩
  · simpa only [lInftyNormalizedConjMap, coe_topSphereIsometryEquiv,
      coe_topSphereIsometryEquiv_symm] using
      abs_apply_subNormalizedConjMap_le isPiecewiseSeqSubspace_top
        (conjTopMap_bijective hbij) (conjTopMap_nonexp hne) (topSphereIsometryEquiv.symm x) k
  · simpa only [lInftyNormalizedConjMap, coe_topSphereIsometryEquiv,
      coe_topSphereIsometryEquiv_symm] using
      sign_mul_subNormalizedConjMap_nonneg isPiecewiseSeqSubspace_top
        (conjTopMap_bijective hbij) (conjTopMap_nonexp hne) (topSphereIsometryEquiv.symm x) k

/-- On $S_c$, the conjugate map $I_F$ satisfies $|(I_F(x))^k| \le |x^k|$ and
$\mathrm{sgn}(x^k)\,\mathrm{sgn}((I_F(x))^k) \ge 0$ for every $x \in S_c$ and $k \in \mathbb{N}$.
-/
theorem convergentSeqNormalizedConjMap_coord_le_and_sign
    {F : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1 →
      Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1}
    (hbij : Function.Bijective F) (hne : ∀ x y, dist (F x) (F y) ≤ dist x y)
    (x : Metric.sphere (0 : SequenceSpace.ConvergentSeq ℝ) 1) (k : ℕ) :
    |(((convergentSeqNormalizedConjMap hbij hne x).1 : lp (fun _ : ℕ ↦ ℝ) ∞) k)| ≤
        |(x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k| ∧
      0 ≤ Real.sign ((x.1 : lp (fun _ : ℕ ↦ ℝ) ∞) k) *
        Real.sign (((convergentSeqNormalizedConjMap hbij hne x).1 :
          lp (fun _ : ℕ ↦ ℝ) ∞) k) :=
  ⟨abs_apply_subNormalizedConjMap_le isPiecewiseSeqSubspace_convergentSeq hbij hne x k,
    sign_mul_subNormalizedConjMap_nonneg isPiecewiseSeqSubspace_convergentSeq hbij hne x k⟩

end ConcreteNormalizations

end Papers.arxiv_2605_06622
