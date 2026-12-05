module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K R Tyada, "Curvature Preserving Fractal
   Interpolation Functions: A Hybrid Geometric Approach", arXiv:2602.01707 (v1),
   https://arxiv.org/abs/2602.01707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Smoothness
public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# General Framework of Fractal Interpolation Functions (`arXiv:2602.01707v1`, Section 2)

Formalizes Section 2 of K. R. Tyada, *Curvature Preserving Fractal Interpolation
Functions: A Hybrid Geometric Approach* (`arXiv:2602.01707v1`), using standard Lean axioms only:

1. **General contractive partition homeomorphisms and Barnsley's Proposition**:
   for strictly increasing nodes $x_0 < x_1 < \cdots < x_M$ ($M \ge 1$ subintervals), contractive
   homeomorphisms $L_s : [x_0, x_M] \to [x_s, x_{s+1}]$ with inverses $L_s^{-1}$ and factors
   $0 < l_s < 1$, and vertically contractive continuous maps
   $F_s : [x_0, x_M] \times \mathbb{R} \to \mathbb{R}$ satisfying $F_s(x_0, y_0) = y_s$ and
   $F_s(x_M, y_M) = y_{s+1}$, the Read--Bajraktarević operator is a strict Banach contraction on
   the closed interpolation subspace of $C([x_0, x_M], \mathbb{R})$ with factor
   $\max_s |\lambda_s| < 1$, yielding a unique continuous interpolant $\psi^*$ whose graph is the
   unique nonempty compact invariant attractor $G^* \subseteq [x_0, x_M] \times \mathbb{R}$ of the
   skew-product IFS $w_s(t, u) = (L_s(t), F_s(t, u))$.
2. **Affine specialization and Barnsley--Harrington $C^p$ differentiability (Theorem 2.1)**:
   specialization to $L_s(t) = a_s t + b_s$ and $F_s(t, u) = \lambda_s u + H_s(t)$ via
   `Dynamics.univariateFIF` and `Dynamics.contDiffOn_univariateFIF`, including the planar IFS
   attractor characterization and unconditional non-degenerate non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2602_01707.IsContractivePartitionMaps`,
  `Papers.arxiv_2602_01707.isContractivePartitionMaps_fifSubMap`
- `Papers.arxiv_2602_01707.IsNonlinearVerticalFIF`
- `Papers.arxiv_2602_01707.nonlinearRBBranch`,
  `Papers.arxiv_2602_01707.nonlinearRBOperator`,
  `Papers.arxiv_2602_01707.nonlinearRBRestrictedOp`
- `Papers.arxiv_2602_01707.barnsley_nonlinear_fif_existence`
- `Papers.arxiv_2602_01707.affine_fif_existence_and_attractor`
- `Papers.arxiv_2602_01707.barnsley_harrington_theorem_2_1`
- `Papers.arxiv_2602_01707.barnsley_nonlinear_fif_nonvacuity`,
  `Papers.arxiv_2602_01707.barnsley_harrington_theorem_2_1_nonvacuity`

## Source correspondence

- `ICMC_2026_paper_ID-55.tex` (`arXiv:2602.01707v1`):
  - Equations (1)--(6): `IsContractivePartitionMaps`, `IsNonlinearVerticalFIF`,
    `nonlinearRBBranch`, `nonlinearRBOperator`, `nonlinearRBRestrictedOp`
  - Section 2 Proposition (Barnsley, lines 87--89): `barnsley_nonlinear_fif_existence`
  - Equation (7) (affine specialization, line 110): `isContractivePartitionMaps_fifSubMap`,
    `affine_fif_existence_and_attractor`
  - Theorem 2.1 (`\label{theorem1}`, lines 116--119): `barnsley_harrington_theorem_2_1`

## Formalization notes

- Section 2 (line 73) prints $I = [u_1, u_M]$ for the domain interval $[x_1, x_M]$ partitioned by
  $x_1 < x_2 < \cdots < x_M$, and line 88 prints $\psi^*(x_t) = u_u$ for $\psi^*(x_t) = u_t$.
- Theorem 2.1 (`\label{theorem1}`, line 117) prints $a_M^m - \lambda_M$ instead of
  $a_{M-1}^m - \lambda_{M-1}$ in the right-endpoint derivative denominator $f_n^{(m)}$, and calls
  the affine-vertical interpolant $F_s(x, u) = \lambda_s u + H_s(x)$ a "rational fractal
  interpolation function" on line 118.
-/

public section

namespace Papers.arxiv_2602_01707

open Set BoundedContinuousFunction Dynamics Filter
open scoped NNReal Topology

section GeneralFramework

variable {M : ℕ}

/-- Contractive partition homeomorphisms $L_s : [x_0, x_M] \to [x_s, x_{s+1}]$ with inverses
$L_s^{-1}$ and contraction factors $0 < l_s < 1$, matching Equations (1)--(2) of Section 2. -/
@[expose] def IsContractivePartitionMaps (x : Fin (M + 1) → ℝ) (l : Fin M → ℝ)
    (L Linv : Fin M → ℝ → ℝ) : Prop :=
  (∀ s : Fin M, 0 < l s ∧ l s < 1) ∧
    (∀ s : Fin M, L s (x 0) = x s.castSucc) ∧
    (∀ s : Fin M, L s (x (Fin.last M)) = x s.succ) ∧
    (∀ s : Fin M, ContinuousOn (L s) (Icc (x 0) (x (Fin.last M)))) ∧
    (∀ s : Fin M, ContinuousOn (Linv s) (Icc (x s.castSucc) (x s.succ))) ∧
    (∀ s : Fin M, MapsTo (L s) (Icc (x 0) (x (Fin.last M))) (Icc (x s.castSucc) (x s.succ))) ∧
    (∀ s : Fin M, MapsTo (Linv s) (Icc (x s.castSucc) (x s.succ)) (Icc (x 0) (x (Fin.last M)))) ∧
    (∀ s : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), Linv s (L s t) = t) ∧
    (∀ s : Fin M, ∀ u ∈ Icc (x s.castSucc) (x s.succ), L s (Linv s u) = u) ∧
    (∀ s : Fin M, ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
      |L s t₁ - L s t₂| ≤ l s * |t₁ - t₂|)

lemma isContractivePartitionMaps_def (x : Fin (M + 1) → ℝ) (l : Fin M → ℝ)
    (L Linv : Fin M → ℝ → ℝ) :
    IsContractivePartitionMaps x l L Linv =
      ((∀ s : Fin M, 0 < l s ∧ l s < 1) ∧
        (∀ s : Fin M, L s (x 0) = x s.castSucc) ∧
        (∀ s : Fin M, L s (x (Fin.last M)) = x s.succ) ∧
        (∀ s : Fin M, ContinuousOn (L s) (Icc (x 0) (x (Fin.last M)))) ∧
        (∀ s : Fin M, ContinuousOn (Linv s) (Icc (x s.castSucc) (x s.succ))) ∧
        (∀ s : Fin M, MapsTo (L s) (Icc (x 0) (x (Fin.last M)))
          (Icc (x s.castSucc) (x s.succ))) ∧
        (∀ s : Fin M, MapsTo (Linv s) (Icc (x s.castSucc) (x s.succ))
          (Icc (x 0) (x (Fin.last M)))) ∧
        (∀ s : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), Linv s (L s t) = t) ∧
        (∀ s : Fin M, ∀ u ∈ Icc (x s.castSucc) (x s.succ), L s (Linv s u) = u) ∧
        (∀ s : Fin M, ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
          |L s t₁ - L s t₂| ≤ l s * |t₁ - t₂|)) := rfl

@[simp, grind =]
lemma isContractivePartitionMaps_iff {x : Fin (M + 1) → ℝ} {l : Fin M → ℝ}
    {L Linv : Fin M → ℝ → ℝ} :
    IsContractivePartitionMaps x l L Linv ↔
      (∀ s : Fin M, 0 < l s ∧ l s < 1) ∧
      (∀ s : Fin M, L s (x 0) = x s.castSucc) ∧
      (∀ s : Fin M, L s (x (Fin.last M)) = x s.succ) ∧
      (∀ s : Fin M, ContinuousOn (L s) (Icc (x 0) (x (Fin.last M)))) ∧
      (∀ s : Fin M, ContinuousOn (Linv s) (Icc (x s.castSucc) (x s.succ))) ∧
      (∀ s : Fin M, MapsTo (L s) (Icc (x 0) (x (Fin.last M)))
        (Icc (x s.castSucc) (x s.succ))) ∧
      (∀ s : Fin M, MapsTo (Linv s) (Icc (x s.castSucc) (x s.succ))
        (Icc (x 0) (x (Fin.last M)))) ∧
      (∀ s : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), Linv s (L s t) = t) ∧
      (∀ s : Fin M, ∀ u ∈ Icc (x s.castSucc) (x s.succ), L s (Linv s u) = u) ∧
      (∀ s : Fin M, ∀ t₁ ∈ Icc (x 0) (x (Fin.last M)), ∀ t₂ ∈ Icc (x 0) (x (Fin.last M)),
        |L s t₁ - L s t₂| ≤ l s * |t₁ - t₂|) := Iff.rfl

/-- For strictly increasing nodes with at least two subintervals ($M \ge 2$), the affine maps
`Dynamics.fifSubMap x` and `Dynamics.fifSubInvMap x` satisfy `IsContractivePartitionMaps` with
scaling factors `Dynamics.fifScaleCoeff x`. -/
theorem isContractivePartitionMaps_fifSubMap {x : Fin (M + 1) → ℝ} (hM : 2 ≤ M)
    (hx : StrictMono x) :
    IsContractivePartitionMaps x (fifScaleCoeff x) (fifSubMap x) (fifSubInvMap x) := by
  refine ⟨fun s ↦ ⟨fifScaleCoeff_pos hx s, ?_⟩, fun s ↦ fifSubMap_zero x s,
    fun s ↦ fifSubMap_last hx s, fun s ↦ (continuous_fifSubMap x s).continuousOn,
    fun s ↦ (continuous_fifSubInvMap x s).continuousOn,
    fun s t ht ↦ image_fifSubMap_Icc hx s ▸ mem_image_of_mem _ ht,
    fun s t ht ↦ ?_, fun s t _ ↦ fifSubInvMap_fifSubMap hx s t,
    fun s u _ ↦ fifSubMap_fifSubInvMap hx s u, fun s t₁ _ t₂ _ ↦ ?_⟩
  · have hden : 0 < x (Fin.last M) - x 0 :=
      sub_pos.mpr (hx (Fin.lt_def.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_two hM)))
    rw [fifScaleCoeff_apply, div_lt_one hden]
    by_cases hs : s.val = 0
    · have hlt : s.succ < Fin.last M := by
        rw [Fin.lt_def, Fin.val_succ, Fin.val_last]; omega
      linarith [hx hlt, hx.monotone (Fin.zero_le s.castSucc)]
    · have hlt : (0 : Fin (M + 1)) < s.castSucc := by
        rw [Fin.lt_def, Fin.val_zero, Fin.val_castSucc]; omega
      linarith [hx hlt, hx.monotone (Fin.le_last s.succ)]
  · have ha : 0 ≤ fifScaleCoeff x s := (fifScaleCoeff_pos hx s).le
    have hdiv : (t - x s.castSucc) / fifScaleCoeff x s ≤
        (x s.succ - x s.castSucc) / fifScaleCoeff x s :=
      div_le_div_of_nonneg_right (by linarith [ht.2]) ha
    refine ⟨by rw [fifSubInvMap_apply]; linarith [div_nonneg (sub_nonneg.mpr ht.1) ha], ?_⟩
    exact (show fifSubInvMap x s t ≤ fifSubInvMap x s (x s.succ) by
      rw [fifSubInvMap_apply, fifSubInvMap_apply]; linarith).trans_eq (fifSubInvMap_succ hx s)
  · have ha : 0 < fifScaleCoeff x s := fifScaleCoeff_pos hx s
    have hsub : fifSubMap x s t₁ - fifSubMap x s t₂ = fifScaleCoeff x s * (t₁ - t₂) := by
      rw [fifSubMap_apply, fifSubMap_apply]; ring
    rw [hsub, abs_mul, abs_of_pos ha]

/-- Compatibility and vertical contractivity conditions (Equations (3)--(4) of Section 2) for a
family of nonlinear vertical IFS maps $F_s : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ over
nodes $x_0 < x_1 < \cdots < x_M$ and values $y_0, \dots, y_M$. -/
@[expose] def IsNonlinearVerticalFIF (x y : Fin (M + 1) → ℝ) (lam : Fin M → ℝ)
    (F : Fin M → ℝ → ℝ → ℝ) : Prop :=
  IsRBVerticallyContractive lam ∧
    (∀ s : Fin M, ContinuousOn (fun p : ℝ × ℝ ↦ F s p.1 p.2)
      (Icc (x 0) (x (Fin.last M)) ×ˢ univ)) ∧
    (∀ s : Fin M, F s (x 0) (y 0) = y s.castSucc) ∧
    (∀ s : Fin M, F s (x (Fin.last M)) (y (Fin.last M)) = y s.succ) ∧
    (∀ s : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), ∀ u v : ℝ,
      |F s t u - F s t v| ≤ |lam s| * |u - v|)

lemma isNonlinearVerticalFIF_def (x y : Fin (M + 1) → ℝ) (lam : Fin M → ℝ)
    (F : Fin M → ℝ → ℝ → ℝ) :
    IsNonlinearVerticalFIF x y lam F =
      (IsRBVerticallyContractive lam ∧
        (∀ s : Fin M, ContinuousOn (fun p : ℝ × ℝ ↦ F s p.1 p.2)
          (Icc (x 0) (x (Fin.last M)) ×ˢ univ)) ∧
        (∀ s : Fin M, F s (x 0) (y 0) = y s.castSucc) ∧
        (∀ s : Fin M, F s (x (Fin.last M)) (y (Fin.last M)) = y s.succ) ∧
        (∀ s : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), ∀ u v : ℝ,
          |F s t u - F s t v| ≤ |lam s| * |u - v|)) := rfl

@[simp, grind =]
lemma isNonlinearVerticalFIF_iff {x y : Fin (M + 1) → ℝ} {lam : Fin M → ℝ}
    {F : Fin M → ℝ → ℝ → ℝ} :
    IsNonlinearVerticalFIF x y lam F ↔
      IsRBVerticallyContractive lam ∧
      (∀ s : Fin M, ContinuousOn (fun p : ℝ × ℝ ↦ F s p.1 p.2)
        (Icc (x 0) (x (Fin.last M)) ×ˢ univ)) ∧
      (∀ s : Fin M, F s (x 0) (y 0) = y s.castSucc) ∧
      (∀ s : Fin M, F s (x (Fin.last M)) (y (Fin.last M)) = y s.succ) ∧
      (∀ s : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)), ∀ u v : ℝ,
        |F s t u - F s t v| ≤ |lam s| * |u - v|) := Iff.rfl

/-- Local Read--Bajraktarević branch $t \mapsto F_s(L_s^{-1}(t), g(L_s^{-1}(t)))$ on subinterval
$[x_s, x_{s+1}]$. -/
@[expose] def nonlinearRBBranch (Linv : Fin M → ℝ → ℝ) (F : Fin M → ℝ → ℝ → ℝ)
    (s : Fin M) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  F s (Linv s t) (g (Linv s t))

lemma nonlinearRBBranch_def (Linv : Fin M → ℝ → ℝ) (F : Fin M → ℝ → ℝ → ℝ)
    (s : Fin M) (g : ℝ → ℝ) :
    nonlinearRBBranch Linv F s g = fun t ↦ F s (Linv s t) (g (Linv s t)) := rfl

@[simp, grind =]
lemma nonlinearRBBranch_apply (Linv : Fin M → ℝ → ℝ) (F : Fin M → ℝ → ℝ → ℝ)
    (s : Fin M) (g : ℝ → ℝ) (t : ℝ) :
    nonlinearRBBranch Linv F s g t = F s (Linv s t) (g (Linv s t)) := rfl

/-- Global Read--Bajraktarević operator $\Upsilon g$ (Equation (5) of Section 2) gluing the
nonlinear branches `nonlinearRBBranch Linv F s g` across the subintervals $[x_s, x_{s+1}]$. -/
@[expose] noncomputable def nonlinearRBOperator (x : Fin (M + 1) → ℝ)
    (Linv : Fin M → ℝ → ℝ) (F : Fin M → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Set.piecewiseCover (fun s : Fin M ↦ Icc (x s.castSucc) (x s.succ))
    (fun s ↦ nonlinearRBBranch Linv F s g) g t

lemma nonlinearRBOperator_def (x : Fin (M + 1) → ℝ) (Linv : Fin M → ℝ → ℝ)
    (F : Fin M → ℝ → ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ) :
    nonlinearRBOperator x Linv F g t =
      Set.piecewiseCover (fun s : Fin M ↦ Icc (x s.castSucc) (x s.succ))
        (fun s ↦ nonlinearRBBranch Linv F s g) g t := rfl

variable [NeZero M]

omit [NeZero M] in
private lemma contractivePartition_inv_castSucc {x : Fin (M + 1) → ℝ} {l : Fin M → ℝ}
    {L Linv : Fin M → ℝ → ℝ} (hx : StrictMono x) (hL : IsContractivePartitionMaps x l L Linv)
    (s : Fin M) : Linv s (x s.castSucc) = x 0 := by
  rw [← hL.2.1 s]
  exact hL.2.2.2.2.2.2.2.1 s (x 0) (left_mem_Icc.mpr (hx.monotone (Fin.zero_le _)))

omit [NeZero M] in
private lemma contractivePartition_inv_succ {x : Fin (M + 1) → ℝ} {l : Fin M → ℝ}
    {L Linv : Fin M → ℝ → ℝ} (hx : StrictMono x) (hL : IsContractivePartitionMaps x l L Linv)
    (s : Fin M) : Linv s (x s.succ) = x (Fin.last M) := by
  rw [← hL.2.2.1 s]
  exact hL.2.2.2.2.2.2.2.1 s (x (Fin.last M)) (right_mem_Icc.mpr (hx.monotone (Fin.zero_le _)))

omit [NeZero M] in
private lemma nonlinearRBBranch_overlap {x y : Fin (M + 1) → ℝ} {l lam : Fin M → ℝ}
    {L Linv : Fin M → ℝ → ℝ} {F : Fin M → ℝ → ℝ → ℝ} (hx : StrictMono x)
    (hL : IsContractivePartitionMaps x l L Linv) (hF : IsNonlinearVerticalFIF x y lam F)
    {g : ℝ → ℝ} (hg0 : g (x 0) = y 0) (hgM : g (x (Fin.last M)) = y (Fin.last M))
    {s₁ s₂ : Fin M} {t : ℝ} (ht₁ : t ∈ Icc (x s₁.castSucc) (x s₁.succ))
    (ht₂ : t ∈ Icc (x s₂.castSucc) (x s₂.succ)) :
    nonlinearRBBranch Linv F s₁ g t = nonlinearRBBranch Linv F s₂ g t := by
  have hlt : ∀ {a b : Fin M}, a < b → t ∈ Icc (x a.castSucc) (x a.succ) →
      t ∈ Icc (x b.castSucc) (x b.succ) →
      nonlinearRBBranch Linv F a g t = nonlinearRBBranch Linv F b g t := by
    intro a b hab ha hb
    have hxa_le : x a.succ ≤ x b.castSucc := hx.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; exact hab
    have hta : t = x a.succ := le_antisymm ha.2 (hxa_le.trans hb.1)
    have htb : t = x b.castSucc := le_antisymm (ha.2.trans hxa_le) hb.1
    have hnode : y a.succ = y b.castSucc := congrArg y (hx.injective (hta.symm.trans htb))
    calc
      nonlinearRBBranch Linv F a g t = nonlinearRBBranch Linv F a g (x a.succ) := by rw [hta]
      _ = y a.succ := by
        rw [nonlinearRBBranch_apply, contractivePartition_inv_succ hx hL a, hgM, hF.2.2.2.1 a]
      _ = y b.castSucc := hnode
      _ = nonlinearRBBranch Linv F b g (x b.castSucc) := by
        rw [nonlinearRBBranch_apply, contractivePartition_inv_castSucc hx hL b, hg0, hF.2.2.1 b]
      _ = nonlinearRBBranch Linv F b g t := by rw [← htb]
  rcases lt_trichotomy s₁ s₂ with h12 | rfl | h21
  · exact hlt h12 ht₁ ht₂
  · rfl
  · exact (hlt h21 ht₂ ht₁).symm

/-- Restricted nonlinear Read--Bajraktarević operator on the complete metric interpolation space
$\mathcal{G} = \{g \in C([x_0, x_M], \mathbb{R}) \mid g(x_0) = y_0,\, g(x_M) = y_M\}$. -/
@[expose] noncomputable def nonlinearRBRestrictedOp {x y : Fin (M + 1) → ℝ} {l lam : Fin M → ℝ}
    {L Linv : Fin M → ℝ → ℝ} {F : Fin M → ℝ → ℝ → ℝ} (hx : StrictMono x)
    (hL : IsContractivePartitionMaps x l L Linv) (hF : IsNonlinearVerticalFIF x y lam F)
    (g : rbInterpSpace (Icc (x 0) (x (Fin.last M))) {x 0, x (Fin.last M)}
      (fifBoundaryInterp x y)) :
    rbInterpSpace (Icc (x 0) (x (Fin.last M))) {x 0, x (Fin.last M)}
      (fifBoundaryInterp x y) :=
  let D := Icc (x 0) (x (Fin.last M))
  let z₀ := fifBoundaryInterp x y
  let gExt := rbExtendInterp D z₀ g
  have hle : x 0 ≤ x (Fin.last M) := hx.monotone (Fin.zero_le _)
  have hg0 : gExt (x 0) = y 0 :=
    (rbExtendInterp_of_mem g (left_mem_Icc.mpr hle)).trans
      ((g.2 ⟨x 0, left_mem_Icc.mpr hle⟩ (Or.inl rfl)).trans (fifBoundaryInterp_zero x y))
  have hgM : gExt (x (Fin.last M)) = y (Fin.last M) :=
    (rbExtendInterp_of_mem g (right_mem_Icc.mpr hle)).trans
      ((g.2 ⟨x (Fin.last M), right_mem_Icc.mpr hle⟩ (Or.inr rfl)).trans
        (fifBoundaryInterp_last hx y))
  have hcont_gExt : ContinuousOn gExt D := continuousOn_rbExtendInterp g
  have hcov : ContinuousOn (nonlinearRBOperator x Linv F gExt) D := by
    change ContinuousOn
      (fun t ↦ Set.piecewiseCover (fun s : Fin M ↦ Icc (x s.castSucc) (x s.succ))
        (fun s ↦ nonlinearRBBranch Linv F s gExt) gExt t)
      (Icc (x 0) (x (Fin.last M)))
    rw [← iUnion_Icc_eq_Icc hx.monotone]
    refine Set.continuousOn_piecewiseCover_iUnion
      (fun _ ↦ isClosed_Icc)
      (fun _ _ _ hm hn ↦ nonlinearRBBranch_overlap hx hL hF hg0 hgM hm hn) fun s ↦ ?_
    have hinv_maps := hL.2.2.2.2.2.2.1 s
    have hinv_cont := hL.2.2.2.2.1 s
    have hpair : ContinuousOn (fun t ↦ (Linv s t, gExt (Linv s t)))
        (Icc (x s.castSucc) (x s.succ)) :=
      hinv_cont.prodMk (hcont_gExt.comp hinv_cont hinv_maps)
    exact (hF.2.1 s).comp hpair fun t ht ↦ ⟨hinv_maps ht, mem_univ _⟩
  ⟨BoundedContinuousFunction.mkOfCompact
    ⟨fun t : D ↦ nonlinearRBOperator x Linv F gExt t.1, hcov.domRestrict⟩,
    fun p hp ↦ by
      change nonlinearRBOperator x Linv F gExt p.1 = fifBoundaryInterp x y p.1
      rcases hp with h0 | hM
      · have hp0 : p.1 = x 0 := h0
        let s₀ : Fin M := ⟨0, NeZero.pos M⟩
        have hs₀ : s₀.castSucc = 0 := rfl
        have hmem : x 0 ∈ Icc (x s₀.castSucc) (x s₀.succ) :=
          ⟨le_rfl, hx.monotone (Fin.zero_le _)⟩
        have hpeq : nonlinearRBOperator x Linv F gExt (x 0) =
            nonlinearRBBranch Linv F s₀ gExt (x 0) :=
          Set.piecewiseCover_of_mem (S := fun s : Fin M ↦ Icc (x s.castSucc) (x s.succ))
            (g := fun s ↦ nonlinearRBBranch Linv F s gExt)
            (fun _ _ _ hm hn ↦ nonlinearRBBranch_overlap hx hL hF hg0 hgM hm hn) hmem
        rw [hp0, hpeq, nonlinearRBBranch_apply, ← hs₀,
          contractivePartition_inv_castSucc hx hL s₀, hg0, hs₀, fifBoundaryInterp_zero]
        exact hF.2.2.1 s₀
      · have hpM : p.1 = x (Fin.last M) := hM
        let sL : Fin M := ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.zero_lt_one⟩
        have hsL : sL.succ = Fin.last M := Fin.ext (Nat.sub_add_cancel (NeZero.pos M))
        have hmem : x (Fin.last M) ∈ Icc (x sL.castSucc) (x sL.succ) := by
          rw [← hsL]; exact ⟨(hx sL.castSucc_lt_succ).le, le_rfl⟩
        have hpeq : nonlinearRBOperator x Linv F gExt (x (Fin.last M)) =
            nonlinearRBBranch Linv F sL gExt (x (Fin.last M)) :=
          Set.piecewiseCover_of_mem (S := fun s : Fin M ↦ Icc (x s.castSucc) (x s.succ))
            (g := fun s ↦ nonlinearRBBranch Linv F s gExt)
            (fun _ _ _ hm hn ↦ nonlinearRBBranch_overlap hx hL hF hg0 hgM hm hn) hmem
        rw [hpM, hpeq, nonlinearRBBranch_apply, ← hsL,
          contractivePartition_inv_succ hx hL sL, hgM, hsL, fifBoundaryInterp_last hx y]
        exact hsL ▸ hF.2.2.2.1 sL⟩

private lemma nonlinearRBRestrictedOp_apply_of_mem {x y : Fin (M + 1) → ℝ} {l lam : Fin M → ℝ}
    {L Linv : Fin M → ℝ → ℝ} {F : Fin M → ℝ → ℝ → ℝ} (hx : StrictMono x)
    (hL : IsContractivePartitionMaps x l L Linv) (hF : IsNonlinearVerticalFIF x y lam F)
    (g : rbInterpSpace (Icc (x 0) (x (Fin.last M))) {x 0, x (Fin.last M)}
      (fifBoundaryInterp x y))
    {s : Fin M} {p : Icc (x 0) (x (Fin.last M))} (hs : p.1 ∈ Icc (x s.castSucc) (x s.succ)) :
    (nonlinearRBRestrictedOp hx hL hF g).1 p =
      F s (Linv s p.1) (g.1 ⟨Linv s p.1, hL.2.2.2.2.2.2.1 s hs⟩) := by
  let D := Icc (x 0) (x (Fin.last M))
  let z₀ := fifBoundaryInterp x y
  have hle : x 0 ≤ x (Fin.last M) := hx.monotone (Fin.zero_le _)
  have hg0 : rbExtendInterp D z₀ g (x 0) = y 0 :=
    (rbExtendInterp_of_mem g (left_mem_Icc.mpr hle)).trans
      ((g.2 ⟨x 0, left_mem_Icc.mpr hle⟩ (Or.inl rfl)).trans (fifBoundaryInterp_zero x y))
  have hgM : rbExtendInterp D z₀ g (x (Fin.last M)) = y (Fin.last M) :=
    (rbExtendInterp_of_mem g (right_mem_Icc.mpr hle)).trans
      ((g.2 ⟨x (Fin.last M), right_mem_Icc.mpr hle⟩ (Or.inr rfl)).trans
        (fifBoundaryInterp_last hx y))
  have hbr : (nonlinearRBRestrictedOp hx hL hF g).1 p =
      nonlinearRBBranch Linv F s (rbExtendInterp D z₀ g) p.1 :=
    Set.piecewiseCover_of_mem (S := fun s : Fin M ↦ Icc (x s.castSucc) (x s.succ))
      (g := fun s ↦ nonlinearRBBranch Linv F s (rbExtendInterp D z₀ g))
      (fun _ _ _ hm hn ↦ nonlinearRBBranch_overlap hx hL hF hg0 hgM hm hn) hs
  rw [hbr, nonlinearRBBranch_apply, rbExtendInterp_of_mem g (hL.2.2.2.2.2.2.1 s hs)]

private lemma barnsley_attractor_iff {x y : Fin (M + 1) → ℝ} {l lam : Fin M → ℝ}
    {L Linv : Fin M → ℝ → ℝ} {F : Fin M → ℝ → ℝ → ℝ} (hx : StrictMono x)
    (hL : IsContractivePartitionMaps x l L Linv) (hF : IsNonlinearVerticalFIF x y lam F)
    {ψ : Icc (x 0) (x (Fin.last M)) → ℝ} (hψ_cont : Continuous ψ)
    (hψ_func : ∀ s : Fin M, ∀ u : Icc (x 0) (x (Fin.last M)),
      ψ ⟨L s u.1,
        (hL.2.2.2.2.2.1 s u.2).1.trans' (hx.monotone (Fin.zero_le _)),
        (hL.2.2.2.2.2.1 s u.2).2.trans (hx.monotone (Fin.le_last _))⟩ = F s u.1 (ψ u))
    (G : Set (ℝ × ℝ)) :
    (G.Nonempty ∧ IsCompact G ∧ G ⊆ Icc (x 0) (x (Fin.last M)) ×ˢ univ ∧
      (⋃ s : Fin M, (fun p : ℝ × ℝ ↦ (L s p.1, F s p.1 p.2)) '' G) = G) ↔
    G = (fun u : Icc (x 0) (x (Fin.last M)) ↦ (u.1, ψ u)) '' univ := by
  let D := Icc (x 0) (x (Fin.last M))
  let w : Fin M → ℝ × ℝ → ℝ × ℝ := fun s p ↦ (L s p.1, F s p.1 p.2)
  let GStar : Set (ℝ × ℝ) := (fun u : D ↦ (u.1, ψ u)) '' univ
  have hle : x 0 ≤ x (Fin.last M) := hx.monotone (Fin.zero_le _)
  have hGStar_ne : GStar.Nonempty :=
    ⟨(x 0, ψ ⟨x 0, left_mem_Icc.mpr hle⟩), ⟨⟨x 0, left_mem_Icc.mpr hle⟩, mem_univ _, rfl⟩⟩
  have hGStar_comp : IsCompact GStar :=
    isCompact_univ.image (continuous_subtype_val.prodMk hψ_cont)
  have hGStar_sub : GStar ⊆ D ×ˢ univ := by rintro _ ⟨u, -, rfl⟩; exact ⟨u.2, mem_univ _⟩
  have hGStar_inv : (⋃ s : Fin M, w s '' GStar) = GStar := by
    ext p
    constructor
    · intro hp
      obtain ⟨s, q, ⟨u, -, rfl⟩, rfl⟩ := mem_iUnion.mp hp
      refine ⟨⟨L s u.1, (hL.2.2.2.2.2.1 s u.2).1.trans' (hx.monotone (Fin.zero_le _)),
        (hL.2.2.2.2.2.1 s u.2).2.trans (hx.monotone (Fin.le_last _))⟩, mem_univ _,
        Prod.ext rfl (hψ_func s u)⟩
    · rintro ⟨v, -, rfl⟩
      have hv_mem : v.1 ∈ ⋃ s : Fin M, Icc (x s.castSucc) (x s.succ) := by
        rw [iUnion_Icc_eq_Icc hx.monotone]; exact v.2
      obtain ⟨s, hs⟩ := mem_iUnion.mp hv_mem
      let u : D := ⟨Linv s v.1, hL.2.2.2.2.2.2.1 s hs⟩
      have hLu : L s u.1 = v.1 := hL.2.2.2.2.2.2.2.2.1 s v.1 hs
      refine mem_iUnion.mpr ⟨s, (u.1, ψ u), ⟨u, mem_univ _, rfl⟩, Prod.ext hLu ?_⟩
      have hsub : (⟨L s u.1, (hL.2.2.2.2.2.1 s u.2).1.trans' (hx.monotone (Fin.zero_le _)),
          (hL.2.2.2.2.2.1 s u.2).2.trans (hx.monotone (Fin.le_last _))⟩ : D) = v :=
        Subtype.ext hLu
      simpa [hsub] using (hψ_func s u).symm
  constructor
  · rintro ⟨hG_ne, hG_comp, hG_sub, hG_inv⟩
    let clamp : ℝ → D := fun t ↦
      ⟨min (max t (x 0)) (x (Fin.last M)), le_min (le_max_right _ _) hle, min_le_right _ _⟩
    have hclamp_cont : Continuous clamp :=
      Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const) _
    have hclamp_eq : ∀ {t : ℝ} (ht : t ∈ D), clamp t = ⟨t, ht⟩ := fun ht ↦
      Subtype.ext (by dsimp only [clamp]; rw [max_eq_left ht.1, min_eq_left ht.2])
    let err : ℝ × ℝ → ℝ := fun p ↦ |p.2 - ψ (clamp p.1)|
    have herr_cont : Continuous err :=
      (continuous_snd.sub (hψ_cont.comp (hclamp_cont.comp continuous_fst))).abs
    obtain ⟨p₀, hp₀G, hp₀_max⟩ := hG_comp.exists_isMaxOn hG_ne herr_cont.continuousOn
    obtain ⟨s₀, p₁, hp₁G, hp₀_eq⟩ := mem_iUnion.mp (hG_inv.symm ▸ hp₀G)
    have hp₁D : p₁.1 ∈ D := (hG_sub hp₁G).1
    have hp₀D : p₀.1 ∈ D := (hG_sub hp₀G).1
    have hψ_p₀ : ψ (clamp p₀.1) = F s₀ p₁.1 (ψ (clamp p₁.1)) := by
      rw [hclamp_eq hp₀D, hclamp_eq hp₁D]
      have hsub : (⟨L s₀ p₁.1,
          (hL.2.2.2.2.2.1 s₀ hp₁D).1.trans' (hx.monotone (Fin.zero_le _)),
          (hL.2.2.2.2.2.1 s₀ hp₁D).2.trans (hx.monotone (Fin.le_last _))⟩ : D) = ⟨p₀.1, hp₀D⟩ :=
        Subtype.ext (congrArg Prod.fst hp₀_eq)
      simpa [hsub] using hψ_func s₀ ⟨p₁.1, hp₁D⟩
    have herr_p₀_le : err p₀ ≤ (rbMaxScale lam : ℝ) * err p₀ := by
      have hstep : err p₀ ≤ |lam s₀| * err p₁ := by
        dsimp only [err]; rw [(congrArg Prod.snd hp₀_eq).symm, hψ_p₀]
        exact hF.2.2.2.2 s₀ p₁.1 hp₁D p₁.2 _
      exact hstep.trans
        ((mul_le_mul_of_nonneg_right (abs_le_rbMaxScale lam s₀) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hp₀_max hp₁G) (rbMaxScale lam).coe_nonneg))
    have herr_p₀_zero : err p₀ = 0 := by
      have hlam_lt : (rbMaxScale lam : ℝ) < 1 := rbMaxScale_lt_one hF.1
      have hnn : 0 ≤ err p₀ := abs_nonneg _
      nlinarith
    have hG_sub_GStar : G ⊆ GStar := fun p hpG ↦ by
      have hpD : p.1 ∈ D := (hG_sub hpG).1
      have hp_err : err p = 0 := le_antisymm ((hp₀_max hpG).trans_eq herr_p₀_zero) (abs_nonneg _)
      have hp2 : p.2 = ψ ⟨p.1, hpD⟩ := by
        have hsub0 : p.2 - ψ (clamp p.1) = 0 := abs_eq_zero.mp hp_err
        rw [hclamp_eq hpD] at hsub0; linarith
      exact ⟨⟨p.1, hpD⟩, mem_univ _, Prod.ext rfl hp2.symm⟩
    have hl_contr : IsRBVerticallyContractive l := fun s ↦ by
      rw [abs_of_pos (hL.1 s).1]; exact (hL.1 s).2
    let r : ℝ := rbMaxScale l
    have hr_ge : ∀ s : Fin M, l s ≤ r := fun s ↦ (le_abs_self _).trans (abs_le_rbMaxScale l s)
    have hr_nonneg : 0 ≤ r := (rbMaxScale l).coe_nonneg
    have hr_lt : r < 1 := rbMaxScale_lt_one hl_contr
    obtain ⟨pInit, hpInitG⟩ := hG_ne
    have happrox : ∀ n : ℕ, ∀ t ∈ D, ∃ p ∈ G, |t - p.1| ≤ r ^ n * (x (Fin.last M) - x 0) := by
      intro n
      induction n with
      | zero =>
        intro t ht
        have hpInitD : pInit.1 ∈ D := (hG_sub hpInitG).1
        refine ⟨pInit, hpInitG, ?_⟩
        rw [pow_zero, one_mul, abs_le]
        exact ⟨by linarith [ht.1, hpInitD.2], by linarith [ht.2, hpInitD.1]⟩
      | succ n ih =>
        intro t ht
        obtain ⟨s, hs⟩ := mem_iUnion.mp (by rwa [iUnion_Icc_eq_Icc hx.monotone])
        have ht'_D : Linv s t ∈ D := hL.2.2.2.2.2.2.1 s hs
        obtain ⟨p', hp'G, hp'_dist⟩ := ih (Linv s t) ht'_D
        have hp'D : p'.1 ∈ D := (hG_sub hp'G).1
        refine ⟨w s p', hG_inv ▸ mem_iUnion.mpr ⟨s, p', hp'G, rfl⟩, ?_⟩
        calc
          |t - (w s p').1| = |L s (Linv s t) - L s p'.1| := by
            rw [hL.2.2.2.2.2.2.2.2.1 s t hs]
          _ ≤ l s * |Linv s t - p'.1| := hL.2.2.2.2.2.2.2.2.2 s _ ht'_D _ hp'D
          _ ≤ r * |Linv s t - p'.1| := mul_le_mul_of_nonneg_right (hr_ge s) (abs_nonneg _)
          _ ≤ r * (r ^ n * (x (Fin.last M) - x 0)) := mul_le_mul_of_nonneg_left hp'_dist hr_nonneg
          _ = r ^ (n + 1) * (x (Fin.last M) - x 0) := by ring
    refine Subset.antisymm hG_sub_GStar ?_
    rintro _ ⟨u, -, rfl⟩
    have hseq : ∀ n : ℕ, ∃ a ∈ Prod.fst '' G, |u.1 - a| ≤ r ^ n * (x (Fin.last M) - x 0) := fun n ↦
      let ⟨p, hpG, hd⟩ := happrox n u.1 u.2; ⟨p.1, ⟨p, hpG, rfl⟩, hd⟩
    choose seq hseq_mem hseq_dist using hseq
    have htend : Tendsto seq atTop (𝓝 u.1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hzero : Tendsto (fun n : ℕ ↦ r ^ n * (x (Fin.last M) - x 0)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).mul_const
          (x (Fin.last M) - x 0)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h2 : r ^ n * (x (Fin.last M) - x 0) < ε :=
        (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn)
      rw [Real.dist_eq, abs_sub_comm]; exact (hseq_dist n).trans_lt h2
    obtain ⟨p, hpG, hp1⟩ :=
      (hG_comp.image continuous_fst).isClosed.mem_of_tendsto htend (Eventually.of_forall hseq_mem)
    obtain ⟨v, -, hpv⟩ := hG_sub_GStar hpG
    have hvu : v = u := Subtype.ext ((congrArg Prod.fst hpv).trans hp1)
    rwa [← hvu, hpv]
  · rintro rfl
    exact ⟨hGStar_ne, hGStar_comp, hGStar_sub, hGStar_inv⟩

/-- **Section 2 Proposition (Barnsley, 1986; Equations (1)--(6))**: for general contractive
partition homeomorphisms $L_s : [x_0, x_M] \to [x_s, x_{s+1}]$ and vertically contractive
continuous maps $F_s$, the nonlinear Read--Bajraktarević operator is a strict Banach contraction
with factor $\max_s |\lambda_s| < 1$ on $\mathcal{G}$, yielding a unique continuous interpolant
$\psi^* \in C([x_0, x_M], \mathbb{R})$ solving $\psi^*(L_s(t)) = F_s(t, \psi^*(t))$ and
interpolating $\psi^*(x_t) = y_t$, whose graph is the unique nonempty compact invariant attractor
of the skew-product IFS $w_s(t, u) = (L_s(t), F_s(t, u))$ in $[x_0, x_M] \times \mathbb{R}$. -/
theorem barnsley_nonlinear_fif_existence {x y : Fin (M + 1) → ℝ} {l lam : Fin M → ℝ}
    {L Linv : Fin M → ℝ → ℝ} {F : Fin M → ℝ → ℝ → ℝ} (hx : StrictMono x)
    (hL : IsContractivePartitionMaps x l L Linv) (hF : IsNonlinearVerticalFIF x y lam F) :
    ContractingWith (rbMaxScale lam) (nonlinearRBRestrictedOp hx hL hF) ∧
      ∃ ψ : Icc (x 0) (x (Fin.last M)) → ℝ,
        (Continuous ψ ∧
          (∀ t : Fin (M + 1),
            ψ ⟨x t, hx.monotone (Fin.zero_le t), hx.monotone (Fin.le_last t)⟩ = y t) ∧
          (∀ s : Fin M, ∀ u : Icc (x 0) (x (Fin.last M)),
            ψ ⟨L s u.1,
              (hL.2.2.2.2.2.1 s u.2).1.trans' (hx.monotone (Fin.zero_le _)),
              (hL.2.2.2.2.2.1 s u.2).2.trans (hx.monotone (Fin.le_last _))⟩ =
              F s u.1 (ψ u))) ∧
        (∀ φ : Icc (x 0) (x (Fin.last M)) → ℝ,
          Continuous φ →
          (∀ t : Fin (M + 1),
            φ ⟨x t, hx.monotone (Fin.zero_le t), hx.monotone (Fin.le_last t)⟩ = y t) →
          (∀ s : Fin M, ∀ u : Icc (x 0) (x (Fin.last M)),
            φ ⟨L s u.1,
              (hL.2.2.2.2.2.1 s u.2).1.trans' (hx.monotone (Fin.zero_le _)),
              (hL.2.2.2.2.2.1 s u.2).2.trans (hx.monotone (Fin.le_last _))⟩ =
              F s u.1 (φ u)) →
          φ = ψ) ∧
        (∀ G : Set (ℝ × ℝ),
          (G.Nonempty ∧ IsCompact G ∧ G ⊆ Icc (x 0) (x (Fin.last M)) ×ˢ univ ∧
            (⋃ s : Fin M, (fun p : ℝ × ℝ ↦ (L s p.1, F s p.1 p.2)) '' G) = G) ↔
          G = (fun u : Icc (x 0) (x (Fin.last M)) ↦ (u.1, ψ u)) '' univ) := by
  let D := Icc (x 0) (x (Fin.last M))
  let R : Set ℝ := {x 0, x (Fin.last M)}
  let z₀ := fifBoundaryInterp x y
  have hle : x 0 ≤ x (Fin.last M) := hx.monotone (Fin.zero_le _)
  have hne : Nonempty (rbInterpSpace D R z₀) :=
    ⟨⟨BoundedContinuousFunction.mkOfCompact
      ⟨fun p : D ↦ z₀ p.1, (continuous_fifBoundaryInterp x y).continuousOn.domRestrict⟩,
      fun _ _ ↦ rfl⟩⟩
  have hlip : LipschitzWith (rbMaxScale lam) (nonlinearRBRestrictedOp hx hL hF) := by
    refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
    rw [Subtype.dist_eq, Subtype.dist_eq]
    refine (BoundedContinuousFunction.dist_le
      (mul_nonneg (rbMaxScale lam).coe_nonneg dist_nonneg)).mpr fun p ↦ ?_
    obtain ⟨s, hs⟩ := mem_iUnion.mp (by rw [iUnion_Icc_eq_Icc hx.monotone]; exact p.2)
    rw [nonlinearRBRestrictedOp_apply_of_mem hx hL hF g₁ hs,
      nonlinearRBRestrictedOp_apply_of_mem hx hL hF g₂ hs, Real.dist_eq]
    have hinv_mem : Linv s p.1 ∈ D := hL.2.2.2.2.2.2.1 s hs
    have hdist_pt :
        |g₁.1 ⟨Linv s p.1, hinv_mem⟩ - g₂.1 ⟨Linv s p.1, hinv_mem⟩| ≤ dist g₁.1 g₂.1 := by
      rw [← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist (⟨Linv s p.1, hinv_mem⟩ : D)
    exact (hF.2.2.2.2 s _ hinv_mem _ _).trans
      ((mul_le_mul_of_nonneg_left hdist_pt (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (abs_le_rbMaxScale lam s) dist_nonneg))
  have hcontr : ContractingWith (rbMaxScale lam) (nonlinearRBRestrictedOp hx hL hF) :=
    ⟨rbMaxScale_lt_one hF.1, hlip⟩
  refine ⟨hcontr, ?_⟩
  let gStar := ContractingWith.fixedPoint (nonlinearRBRestrictedOp hx hL hF) hcontr
  have hfix : nonlinearRBRestrictedOp hx hL hF gStar = gStar :=
    ContractingWith.fixedPoint_isFixedPt hcontr
  have hgStar_func : ∀ s : Fin M, ∀ u : D,
      gStar.1 ⟨L s u.1,
        (hL.2.2.2.2.2.1 s u.2).1.trans' (hx.monotone (Fin.zero_le _)),
        (hL.2.2.2.2.2.1 s u.2).2.trans (hx.monotone (Fin.le_last _))⟩ = F s u.1 (gStar.1 u) := by
    intro s u
    let v : D := ⟨L s u.1, (hL.2.2.2.2.2.1 s u.2).1.trans' (hx.monotone (Fin.zero_le _)),
      (hL.2.2.2.2.2.1 s u.2).2.trans (hx.monotone (Fin.le_last _))⟩
    have hval : (nonlinearRBRestrictedOp hx hL hF gStar).1 v = gStar.1 v :=
      congrArg (fun q : rbInterpSpace D R z₀ ↦ q.1 v) hfix
    rw [← hval, nonlinearRBRestrictedOp_apply_of_mem hx hL hF gStar (hL.2.2.2.2.2.1 s u.2)]
    have hinv : (⟨Linv s v.1, hL.2.2.2.2.2.2.1 s (hL.2.2.2.2.2.1 s u.2)⟩ : D) = u :=
      Subtype.ext (hL.2.2.2.2.2.2.2.1 s u.1 u.2)
    rw [hinv, hL.2.2.2.2.2.2.2.1 s u.1 u.2]
  have hgStar_nodes : ∀ t : Fin (M + 1),
      gStar.1 ⟨x t, hx.monotone (Fin.zero_le t), hx.monotone (Fin.le_last t)⟩ = y t := fun t ↦ by
    refine t.lastCases ?_ fun s ↦ ?_
    · exact (gStar.2 ⟨x (Fin.last M), right_mem_Icc.mpr hle⟩ (Or.inr rfl)).trans
        (fifBoundaryInterp_last hx y)
    · have heq := hgStar_func s ⟨x 0, left_mem_Icc.mpr hle⟩
      have h0 : gStar.1 ⟨x 0, left_mem_Icc.mpr hle⟩ = y 0 :=
        (gStar.2 ⟨x 0, left_mem_Icc.mpr hle⟩ (Or.inl rfl)).trans (fifBoundaryInterp_zero x y)
      have hsub_eq :
          (⟨L s (x 0),
            (hL.2.2.2.2.2.1 s (left_mem_Icc.mpr hle)).1.trans' (hx.monotone (Fin.zero_le _)),
            (hL.2.2.2.2.2.1 s (left_mem_Icc.mpr hle)).2.trans (hx.monotone (Fin.le_last _))⟩ : D) =
          ⟨x s.castSucc, hx.monotone (Fin.zero_le _), hx.monotone (Fin.le_last _)⟩ :=
        Subtype.ext (hL.2.1 s)
      rw [hsub_eq, h0] at heq
      exact heq.trans (hF.2.2.1 s)
  refine ⟨gStar.1, ⟨gStar.1.continuous, hgStar_nodes, hgStar_func⟩, ?_,
    barnsley_attractor_iff hx hL hF gStar.1.continuous hgStar_func⟩
  intro φ hφ_cont hφ_nodes hφ_func
  let gφ : rbInterpSpace D R z₀ :=
    ⟨BoundedContinuousFunction.mkOfCompact ⟨φ, hφ_cont⟩, fun p hp ↦ by
      dsimp only [z₀]
      rcases hp with h0 | hM
      · have hp0 : p = ⟨x 0, left_mem_Icc.mpr hle⟩ := Subtype.ext h0
        rw [hp0, fifBoundaryInterp_zero]; exact hφ_nodes 0
      · have hpM : p = ⟨x (Fin.last M), right_mem_Icc.mpr hle⟩ := Subtype.ext hM
        rw [hpM, fifBoundaryInterp_last hx y]; exact hφ_nodes (Fin.last M)⟩
  have hgφ_fix : nonlinearRBRestrictedOp hx hL hF gφ = gφ := by
    ext v
    obtain ⟨s, hs⟩ := mem_iUnion.mp (by rw [iUnion_Icc_eq_Icc hx.monotone]; exact v.2)
    rw [nonlinearRBRestrictedOp_apply_of_mem hx hL hF gφ hs]
    have hinv_mem : Linv s v.1 ∈ D := hL.2.2.2.2.2.2.1 s hs
    have hsub_v :
        (⟨L s (Linv s v.1),
          (hL.2.2.2.2.2.1 s hinv_mem).1.trans' (hx.monotone (Fin.zero_le _)),
          (hL.2.2.2.2.2.1 s hinv_mem).2.trans (hx.monotone (Fin.le_last _))⟩ : D) = v :=
      Subtype.ext (hL.2.2.2.2.2.2.2.2.1 s v.1 hs)
    have hf_step := hφ_func s ⟨Linv s v.1, hinv_mem⟩
    rw [hsub_v] at hf_step
    exact hf_step.symm
  exact congrArg (fun q : rbInterpSpace D R z₀ ↦ (q.1 : D → ℝ))
    (ContractingWith.fixedPoint_unique hcontr hgφ_fix)

/-- **Affine FIF specialization (Equation (7) of Section 2)**: for $L_s(t) = a_s t + b_s$ and
$F_s(t, u) = \lambda_s u + H_s(t)$ with $|\lambda_s| < 1$ and endpoint join-up
$\lambda_s y_0 + H_s(x_0) = y_s$, $\lambda_s y_M + H_s(x_M) = y_{s+1}$, `Dynamics.univariateFIF`
interpolates $(x_t, y_t)$, solves $F(L_s(t)) = \lambda_s F(t) + H_s(t)$ on $[x_0, x_M]$, and its
planar graph is invariant under the skew-product IFS and equals the attractor of any hyperbolic
IFS agreeing with $(L_s(t), \lambda_s u + H_s(t))$. -/
theorem affine_fif_existence_and_attractor {x y : Fin (M + 1) → ℝ} {lam : Fin M → ℝ}
    {H : Fin M → ℝ → ℝ} (hx : StrictMono x) (hlam : IsRBVerticallyContractive lam)
    (hH : ∀ s : Fin M, ContinuousOn (H s) (Icc (x 0) (x (Fin.last M))))
    (hjoin : IsFIFEndpointJoined x y lam H) :
    Continuous (univariateFIF hx hlam hH hjoin) ∧
      (∀ t : Fin (M + 1), univariateFIF hx hlam hH hjoin (x t) = y t) ∧
      (∀ s : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)),
        univariateFIF hx hlam hH hjoin (fifSubMap x s t) =
          lam s * univariateFIF hx hlam hH hjoin t + H s t) ∧
      (⋃ s : Fin M, rbSkewMap (fifSubMap x s) (lam s) (H s) ''
        univariateFIFGraph hx hlam hH hjoin) = univariateFIFGraph hx hlam hH hjoin ∧
      (∀ hw : IsHyperbolicIFS (fun s ↦ rbSkewMap (fifSubMap x s) (lam s) (H s)),
        hw.attractor = univariateGraphCompacts hx hlam hH hjoin) :=
  ⟨continuous_univariateFIF hx hlam hH hjoin,
    univariateFIF_node hx hlam hH hjoin,
    fun s _ ht ↦ univariateFIF_fifSubMap_eq hx hlam hH hjoin s ht,
    iUnion_rbSkewMap_univariateFIFGraph_eq hx hlam hH hjoin,
    fun hw ↦ attractor_univariateFIF_eq hx hlam hH hjoin hw⟩

/-- **Theorem 2.1 (Barnsley--Harrington $C^p$ Smoothness)**: if $|\lambda_s| <
a_s^p$, each $H_s$ is $C^p$ on $[x_0, x_M]$, and the derivative join-up conditions hold up to
order $p$, then the affine FIF $F$ belongs to $C^p([x_0, x_M])$, interpolates $F(x_k) = y_k$,
satisfies $F(L_s(t)) = \lambda_s F(t) + H_s(t)$, and for every $m \le p$ its $m$-th
within-interval derivative $D_{[x_0, x_M]}^m F$ coincides on $[x_0, x_M]$ with the univariate FIF
of the $m$-th differentiated IFS $\{L_s, F_s^{(m)}\}$. -/
theorem barnsley_harrington_theorem_2_1 {p : ℕ} {x y : Fin (M + 1) → ℝ} {lam : Fin M → ℝ}
    {H : Fin M → ℝ → ℝ} (hx : StrictMono x) (hlam : IsFIFSmoothScale p x lam)
    (hH : ∀ s : Fin M, ContDiffOn ℝ p (H s) (Icc (x 0) (x (Fin.last M))))
    (hjoin : IsFIFSmoothJoined p x y lam H) :
    let F := univariateFIF hx (isRBVerticallyContractive_fifDerivScale hx hlam (Nat.zero_le p))
      (continuousOn_fifDerivVertical hx hH (Nat.zero_le p))
      (isFIFEndpointJoined_fifDeriv hx hlam hjoin (Nat.zero_le p))
    ContDiffOn ℝ p F (Icc (x 0) (x (Fin.last M))) ∧
      (∀ k : Fin (M + 1), F (x k) = y k) ∧
      (∀ s : Fin M, ∀ t ∈ Icc (x 0) (x (Fin.last M)),
        F (fifSubMap x s t) = lam s * F t + H s t) ∧
      (∀ m : ℕ, (hm : m ≤ p) →
        EqOn (iteratedDerivWithin m F (Icc (x 0) (x (Fin.last M))))
          (univariateFIF hx (isRBVerticallyContractive_fifDerivScale hx hlam hm)
            (continuousOn_fifDerivVertical hx hH hm)
            (isFIFEndpointJoined_fifDeriv hx hlam hjoin hm))
          (Icc (x 0) (x (Fin.last M)))) :=
  ⟨contDiffOn_univariateFIF hx hlam hH hjoin,
    fun k ↦ by simp [fifDerivNode_zero],
    fun s _ ht ↦ by
      simpa [fifDerivScale_zero, fifDerivVertical_apply] using univariateFIF_fifSubMap_eq hx
        (isRBVerticallyContractive_fifDerivScale hx hlam (Nat.zero_le p))
        (continuousOn_fifDerivVertical hx hH (Nat.zero_le p))
        (isFIFEndpointJoined_fifDeriv hx hlam hjoin (Nat.zero_le p)) s ht,
    fun _ hm ↦ iteratedDerivWithin_univariateFIF_eq hx hlam hH hjoin hm⟩

/-- Unconditional non-degenerate non-vacuity witness for `barnsley_nonlinear_fif_existence`:
non-collinear nodes $(0, 0), (1, 1), (2, 0)$ with scaling $\lambda_s = 1/4 \ne 0$, contractive
partition maps, and a genuinely nonlinear vertical map $F_s(t, u)$ involving $\sin u$. -/
theorem barnsley_nonlinear_fif_nonvacuity :
    ∃ (x y : Fin 3 → ℝ) (l lam : Fin 2 → ℝ) (L Linv : Fin 2 → ℝ → ℝ)
      (F : Fin 2 → ℝ → ℝ → ℝ),
      StrictMono x ∧ IsContractivePartitionMaps x l L Linv ∧
        IsNonlinearVerticalFIF x y lam F ∧ (∀ s : Fin 2, lam s ≠ 0) ∧
        y 1 ≠ (y 0 + y 2) / 2 ∧ (∀ a b : ℝ, ¬ ∀ u : ℝ, F 0 (x 0) u = a * u + b) := by
  let x : Fin 3 → ℝ := ![0, 1, 2]
  let y : Fin 3 → ℝ := ![0, 1, 0]
  let lam : Fin 2 → ℝ := fun _ ↦ (1 / 4 : ℝ)
  let F : Fin 2 → ℝ → ℝ → ℝ :=
    fun s t u ↦ (1 / 4 : ℝ) * Real.sin u + if s = 0 then t / 2 else (2 - t) / 2
  have hx : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hL : IsContractivePartitionMaps x (fifScaleCoeff x) (fifSubMap x) (fifSubInvMap x) :=
    isContractivePartitionMaps_fifSubMap (by omega) hx
  have hF : IsNonlinearVerticalFIF x y lam F := by
    refine ⟨fun _ ↦ by norm_num [lam], fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s t _ u v ↦ ?_⟩
    · dsimp only [F]
      split_ifs <;> fun_prop
    · fin_cases s <;> simp [F, x, y]
    · fin_cases s <;> norm_num [F, x, y, Fin.last]
    · have hsub : F s t u - F s t v = (1 / 4 : ℝ) * (Real.sin u - Real.sin v) := by
        dsimp only [F]; split_ifs <;> ring
      rw [hsub, abs_mul]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le u v) (abs_nonneg _)
  refine ⟨x, y, fifScaleCoeff x, lam, fifSubMap x, fifSubInvMap x, F, hx, hL, hF,
    fun _ ↦ by norm_num [lam], by norm_num [y], fun a b haff ↦ ?_⟩
  have h0 : (0 : ℝ) = b := by simpa [F, x] using haff 0
  have hpi : (0 : ℝ) = a * Real.pi + b := by simpa [F, x, Real.sin_pi] using haff Real.pi
  have hpi2 : (1 / 4 : ℝ) = a * (Real.pi / 2) + b := by
    simpa [F, x, Real.sin_pi_div_two] using haff (Real.pi / 2)
  have ha : a = 0 := by
    have : a * Real.pi = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right Real.pi_ne_zero
  linarith

/-- Unconditional non-degenerate non-vacuity witness for `barnsley_harrington_theorem_2_1` at
smoothness order $p = 2$ with nonzero vertical scaling $\lambda_s = 1/8$. -/
theorem barnsley_harrington_theorem_2_1_nonvacuity :
    ∃ (x y : Fin 3 → ℝ) (lam : Fin 2 → ℝ) (H : Fin 2 → ℝ → ℝ),
      StrictMono x ∧ IsFIFSmoothScale 2 x lam ∧ (∀ s : Fin 2, lam s ≠ 0) ∧
        (∀ s : Fin 2, ContDiffOn ℝ 2 (H s) (Icc (x 0) (x (Fin.last 2)))) ∧
        IsFIFSmoothJoined 2 x y lam H ∧
        ∃ F : ℝ → ℝ, ContDiffOn ℝ 2 F (Icc (x 0) (x (Fin.last 2))) ∧
          (∀ k : Fin 3, F (x k) = y k) ∧
          (∀ s : Fin 2, ∀ t ∈ Icc (x 0) (x (Fin.last 2)),
            F (fifSubMap x s t) = lam s * F t + H s t) := by
  let x : Fin 3 → ℝ := fun k ↦ (k : ℝ)
  let y : Fin 3 → ℝ := fun k ↦ (k : ℝ)
  let lam : Fin 2 → ℝ := fun _ ↦ (1 / 8 : ℝ)
  let H : Fin 2 → ℝ → ℝ := fun i t ↦ (3 / 8 : ℝ) * t + (i : ℝ)
  have hx : StrictMono x := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  have hlam : IsFIFSmoothScale 2 x lam := isFIFSmoothScale_linearWitness
  have hH : ∀ s : Fin 2, ContDiffOn ℝ 2 (H s) (Icc (x 0) (x (Fin.last 2))) := fun _ ↦ by
    dsimp only [H]; fun_prop
  have hjoin : IsFIFSmoothJoined 2 x y lam H := isFIFSmoothJoined_linearWitness
  obtain ⟨hC2, hnodes, hfunc, -⟩ := barnsley_harrington_theorem_2_1 hx hlam hH hjoin
  exact ⟨x, y, lam, H, hx, hlam, fun _ ↦ by norm_num [lam], hH, hjoin, _, hC2, hnodes, hfunc⟩

end GeneralFramework

end Papers.arxiv_2602_01707
