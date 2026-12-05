module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiswarya T, Srijanani Anurag Prasad,
   "Construction and Box-counting Dimension of the Edelstein Hidden Variable Fractal
   Interpolation Function", arXiv:2601.15658, https://arxiv.org/abs/2601.15658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Univariate
public import PaperLib.Topology.FixedPoint.Edelstein
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.ContinuousMap.Compact

import TauCeti.Data.Fin.Basic

/-!
# Setup and Carriers for Edelstein Hidden Variable Fractal Interpolation Functions

Core carrier definitions, Lipschitz and Manhattan-metric estimates, join-up shift constructions,
complete function spaces, and the Read–Bajraktarević operator for Section 3 of
*Construction and Box-counting Dimension of the Edelstein Hidden Variable Fractal Interpolation
Function* (`arXiv:2601.15658v1`) by Aiswarya T and Srijanani Anurag Prasad.

## Main declarations

- `Papers.arxiv_2601_15658.fifScaleCoeff_lt_one_of_two_le`,
  `Papers.arxiv_2601_15658.abs_fifSubMap_sub`, `Papers.arxiv_2601_15658.dist_fifSubMap_eq`,
  `Papers.arxiv_2601_15658.fifSubMap_mapsTo_Icc`,
  `Papers.arxiv_2601_15658.fifSubInvMap_mapsTo_Icc`,
  `Papers.arxiv_2601_15658.lipschitzWith_fifSubMap`,
  `Papers.arxiv_2601_15658.contractingWith_fifSubMap`,
  `Papers.arxiv_2601_15658.contractingWith_fifSubMap_Icc`,
  `Papers.arxiv_2601_15658.fifScaleCoeff_eq_one_of_one`,
  `Papers.arxiv_2601_15658.fifSubMap_eq_id_of_one`: contraction bounds for affine subinterval
  maps when $N \ge 2$ and the $N = 1$ boundary check.
- `Papers.arxiv_2601_15658.supNormOn`, `Papers.arxiv_2601_15658.supNormOn_nonneg`,
  `Papers.arxiv_2601_15658.abs_le_supNormOn`, `Papers.arxiv_2601_15658.supNormOn_le_iff`,
  `Papers.arxiv_2601_15658.supNormOn_le_of_forall_abs_le`,
  `Papers.arxiv_2601_15658.exists_mem_abs_eq_supNormOn`: supremum norm of real functions on
  subsets of $\mathbb{R}$.
- `Papers.arxiv_2601_15658.ehvfifMatrix`, `Papers.arxiv_2601_15658.ehvfifScaleVec`,
  `Papers.arxiv_2601_15658.ehvfifShiftVec`, `Papers.arxiv_2601_15658.ehvfifVerticalMap`,
  `Papers.arxiv_2601_15658.IsWeakColumnBounded`,
  `Papers.arxiv_2601_15658.IsNonvanishingColumnBounded`,
  `Papers.arxiv_2601_15658.IsStrictColumnBounded`,
  `Papers.arxiv_2601_15658.dist_ehvfifVerticalMap_le_column_sum`,
  `Papers.arxiv_2601_15658.isEdelsteinContractive_ehvfifVerticalMap`,
  `Papers.arxiv_2601_15658.dist_ehvfifVerticalMap_t_le`: matrix vertical maps, column-sum
  bounds, Manhattan Edelstein contractivity, and spatial Lipschitz estimates.
- `Papers.arxiv_2601_15658.IsEHVFIFJoined`, `Papers.arxiv_2601_15658.ehvfifJoinP`,
  `Papers.arxiv_2601_15658.ehvfifJoinQ`, `Papers.arxiv_2601_15658.lipschitzWith_ehvfifJoinP`,
  `Papers.arxiv_2601_15658.lipschitzOnWith_ehvfifJoinP`,
  `Papers.arxiv_2601_15658.lipschitzWith_ehvfifJoinQ`,
  `Papers.arxiv_2601_15658.lipschitzOnWith_ehvfifJoinQ`,
  `Papers.arxiv_2601_15658.isEHVFIFJoined_ehvfifJoin`, `Papers.arxiv_2601_15658.ehvfifIFSMap`:
  join-up conditions, canonical affine shift functions, and skew-product IFS maps.
- `Papers.arxiv_2601_15658.ehvfifEndpointSpace`, `Papers.arxiv_2601_15658.ehvfifInterpSpace`,
  `Papers.arxiv_2601_15658.ehvfifInterpSpace_subset_endpointSpace`,
  `Papers.arxiv_2601_15658.isClosed_ehvfifEndpointSpace`,
  `Papers.arxiv_2601_15658.isClosed_ehvfifInterpSpace`,
  `Papers.arxiv_2601_15658.completeSpace_ehvfifEndpointSpace`,
  `Papers.arxiv_2601_15658.completeSpace_ehvfifInterpSpace`,
  `Papers.arxiv_2601_15658.nonempty_ehvfifInterpSpace`,
  `Papers.arxiv_2601_15658.nonempty_ehvfifEndpointSpace`: complete function spaces $C_e(I)$ and
  $C_d(I)$ under the Manhattan supremum metric.
- `Papers.arxiv_2601_15658.ehvfifExtend`, `Papers.arxiv_2601_15658.ehvfifRBFun`,
  `Papers.arxiv_2601_15658.ehvfifRBFun_eq_branch`,
  `Papers.arxiv_2601_15658.ehvfifRBFun_fifSubMap`, `Papers.arxiv_2601_15658.ehvfifRBFun_node`,
  `Papers.arxiv_2601_15658.continuousOn_ehvfifRBFun`, `Papers.arxiv_2601_15658.ehvfifRBOp`,
  `Papers.arxiv_2601_15658.ehvfifRBOp_mem_interpSpace`,
  `Papers.arxiv_2601_15658.ehvfifRBOp_mem_endpointSpace`: the Read–Bajraktarević operator
  $\mathcal{R}$ and node interpolation preservation $\mathcal{R}(C_e(I)) \subseteq C_d(I)$.

## Source correspondence

- `main.tex` (`arXiv:2601.15658v1`, Section `\ref{constrn}`,
  lines 131–181):
  - Eq. (3.1) and lines 132–140: `Papers.arxiv_2601_15658.fifScaleCoeff_lt_one_of_two_le`,
    `Papers.arxiv_2601_15658.contractingWith_fifSubMap`, `Papers.arxiv_2601_15658.supNormOn`,
    `Papers.arxiv_2601_15658.IsWeakColumnBounded`,
    `Papers.arxiv_2601_15658.IsNonvanishingColumnBounded`,
    `Papers.arxiv_2601_15658.IsStrictColumnBounded`.
  - `\eqref{fidefn}`, `\eqref{fidefnexpn}` (lines 141–164):
    `Papers.arxiv_2601_15658.ehvfifMatrix`, `Papers.arxiv_2601_15658.ehvfifScaleVec`,
    `Papers.arxiv_2601_15658.ehvfifShiftVec`, `Papers.arxiv_2601_15658.ehvfifVerticalMap`,
    `Papers.arxiv_2601_15658.dist_ehvfifVerticalMap_le_column_sum`,
    `Papers.arxiv_2601_15658.isEdelsteinContractive_ehvfifVerticalMap`,
    `Papers.arxiv_2601_15658.dist_ehvfifVerticalMap_t_le`,
    `Papers.arxiv_2601_15658.IsEHVFIFJoined`, `Papers.arxiv_2601_15658.ehvfifJoinP`,
    `Papers.arxiv_2601_15658.ehvfifJoinQ`, `Papers.arxiv_2601_15658.isEHVFIFJoined_ehvfifJoin`.
  - `\eqref{defw_i}` (lines 164–167): `Papers.arxiv_2601_15658.ehvfifIFSMap`.
  - Lines 168–172 (`\eqref{RBdefn}`): `Papers.arxiv_2601_15658.ehvfifEndpointSpace`,
    `Papers.arxiv_2601_15658.ehvfifInterpSpace`,
    `Papers.arxiv_2601_15658.completeSpace_ehvfifEndpointSpace`,
    `Papers.arxiv_2601_15658.completeSpace_ehvfifInterpSpace`,
    `Papers.arxiv_2601_15658.nonempty_ehvfifInterpSpace`,
    `Papers.arxiv_2601_15658.ehvfifRBFun`, `Papers.arxiv_2601_15658.ehvfifRBOp`.
  - `\ref{thrbfp}` (lines 173–175, Part 1): `Papers.arxiv_2601_15658.ehvfifRBOp_mem_interpSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_15658

open Dynamics

section AffineSubintervalContraction

open Set
open scoped NNReal

/-- For $N \ge 2$ and strictly increasing nodes $t_0 < \dots < t_N$, every subinterval scaling
coefficient `Dynamics.fifScaleCoeff t j` satisfies $a_j < 1$. -/
theorem fifScaleCoeff_lt_one_of_two_le {N : ℕ} (hN : 2 ≤ N) {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) (j : Fin N) : fifScaleCoeff t j < 1 := by
  rw [fifScaleCoeff_apply]
  have hden : 0 < t (Fin.last N) - t 0 := sub_pos.mpr (ht (Fin.lt_def.mpr j.pos))
  refine (div_lt_one hden).mpr ?_
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · have hcast : j.castSucc = 0 := Fin.ext hj0
    have hsucc_lt : j.succ < Fin.last N := by
      rw [Fin.lt_def, Fin.val_succ, Fin.val_last, hj0]
      exact hN
    linarith [ht hsucc_lt, congrArg t hcast]
  · have h0_lt : (0 : Fin (N + 1)) < j.castSucc := Fin.lt_def.mpr hjpos
    have hsucc_le : j.succ ≤ Fin.last N := Fin.le_last j.succ
    linarith [ht h0_lt, ht.monotone hsucc_le]

/-- For strictly increasing nodes $t_0 < \dots < t_N$, the affine subinterval map
`Dynamics.fifSubMap t j` scales absolute differences by `Dynamics.fifScaleCoeff t j`. -/
theorem abs_fifSubMap_sub {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (j : Fin N)
    (x y : ℝ) : |fifSubMap t j x - fifSubMap t j y| = fifScaleCoeff t j * |x - y| := by
  rw [fifSubMap_apply, fifSubMap_apply]
  have hsub : (fifScaleCoeff t j * x + fifShiftCoeff t j) -
      (fifScaleCoeff t j * y + fifShiftCoeff t j) = fifScaleCoeff t j * (x - y) := by ring
  rw [hsub, abs_mul, abs_of_pos (fifScaleCoeff_pos ht j)]

/-- For strictly increasing nodes $t_0 < \dots < t_N$, the affine subinterval map
`Dynamics.fifSubMap t j` scales real distances by `Dynamics.fifScaleCoeff t j`. -/
theorem dist_fifSubMap_eq {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (j : Fin N)
    (x y : ℝ) : dist (fifSubMap t j x) (fifSubMap t j y) = fifScaleCoeff t j * dist x y := by
  simpa only [Real.dist_eq] using abs_fifSubMap_sub ht j x y

/-- Under `StrictMono t`, `Dynamics.fifSubMap t j` maps $[t_0, t_N]$ into $[t_0, t_N]$. -/
theorem fifSubMap_mapsTo_Icc {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (j : Fin N) :
    MapsTo (fifSubMap t j) (Icc (t 0) (t (Fin.last N))) (Icc (t 0) (t (Fin.last N))) := by
  intro x hx
  have hmem : fifSubMap t j x ∈ Icc (t j.castSucc) (t j.succ) :=
    image_fifSubMap_Icc ht j ▸ mem_image_of_mem (fifSubMap t j) hx
  exact Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _)) hmem

/-- Under `StrictMono t`, `Dynamics.fifSubInvMap t j` maps $[t_j, t_{j+1}]$ into $[t_0, t_N]$. -/
theorem fifSubInvMap_mapsTo_Icc {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (j : Fin N) :
    MapsTo (fifSubInvMap t j) (Icc (t j.castSucc) (t j.succ)) (Icc (t 0) (t (Fin.last N))) := by
  intro x hx
  have hx_img : x ∈ fifSubMap t j '' Icc (t 0) (t (Fin.last N)) :=
    (image_fifSubMap_Icc ht j).symm ▸ hx
  rcases hx_img with ⟨u, hu, rfl⟩
  rwa [fifSubInvMap_fifSubMap ht j u]

/-- Under `StrictMono t`, `Dynamics.fifSubMap t j` is Lipschitz with constant
`Dynamics.fifScaleCoeff t j`. -/
theorem lipschitzWith_fifSubMap {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (j : Fin N) :
    LipschitzWith ⟨fifScaleCoeff t j, (fifScaleCoeff_pos ht j).le⟩ (fifSubMap t j) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ (dist_fifSubMap_eq ht j x y).le

/-- When $N \ge 2$ and `StrictMono t`, `Dynamics.fifSubMap t j` is a strict contraction on
$\mathbb{R}$ with constant `Dynamics.fifScaleCoeff t j`. -/
theorem contractingWith_fifSubMap {N : ℕ} (hN : 2 ≤ N) {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (j : Fin N) :
    ContractingWith ⟨fifScaleCoeff t j, (fifScaleCoeff_pos ht j).le⟩ (fifSubMap t j) :=
  ⟨Subtype.mk_lt_mk.mpr (fifScaleCoeff_lt_one_of_two_le hN ht j), lipschitzWith_fifSubMap ht j⟩

/-- When $N \ge 2$ and `StrictMono t`, the restriction of `Dynamics.fifSubMap t j` to
$[t_0, t_N]$ is a strict self-contraction with constant `Dynamics.fifScaleCoeff t j`. -/
theorem contractingWith_fifSubMap_Icc {N : ℕ} (hN : 2 ≤ N) {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) (j : Fin N) :
    ContractingWith ⟨fifScaleCoeff t j, (fifScaleCoeff_pos ht j).le⟩
      ((fifSubMap_mapsTo_Icc ht j).restrict (fifSubMap t j) _ _) :=
  ⟨Subtype.mk_lt_mk.mpr (fifScaleCoeff_lt_one_of_two_le hN ht j),
    LipschitzWith.of_dist_le_mul fun x y ↦ (lipschitzWith_fifSubMap ht j).dist_le_mul x.1 y.1⟩

/-- Boundary case $N = 1$: for strictly increasing nodes $t_0 < t_1$, the unique subinterval
scaling coefficient satisfies $a_0 = 1$. -/
theorem fifScaleCoeff_eq_one_of_one {t : Fin 2 → ℝ} (ht : StrictMono t) (j : Fin 1) :
    fifScaleCoeff t j = 1 := by
  have hj : j = 0 := Fin.eq_zero j
  subst hj
  have hne : t 1 - t 0 ≠ 0 := (sub_pos.mpr (ht (by decide : (0 : Fin 2) < 1))).ne'
  rw [fifScaleCoeff_apply]
  change (t 1 - t 0) / (t 1 - t 0) = 1
  exact div_self hne

/-- Boundary case $N = 1$: for strictly increasing nodes $t_0 < t_1$, the unique subinterval
map `Dynamics.fifSubMap t j` equals the identity map on $\mathbb{R}$. -/
theorem fifSubMap_eq_id_of_one {t : Fin 2 → ℝ} (ht : StrictMono t) (j : Fin 1) :
    fifSubMap t j = id := by
  have hscale : fifScaleCoeff t j = 1 := fifScaleCoeff_eq_one_of_one ht j
  have hj : j = 0 := Fin.eq_zero j
  subst hj
  funext x
  rw [fifSubMap_apply, fifShiftCoeff_apply, hscale]
  change 1 * x + (t 0 - 1 * t 0) = x
  ring

end AffineSubintervalContraction

section ManhattanAndSupNorm

open Set

private lemma dist_L1_eq_abs (u v : WithLp 1 (ℝ × ℝ)) :
    dist u v = |u.fst - v.fst| + |u.snd - v.snd| := by
  rw [WithLp.prod_dist_eq_of_L1, Real.dist_eq, Real.dist_eq]

private lemma toLp_ext_iff {u v : WithLp 1 (ℝ × ℝ)} :
    u = v ↔ u.fst = v.fst ∧ u.snd = v.snd := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  apply WithLp.equiv 1 (ℝ × ℝ) |>.injective
  exact Prod.ext h1 h2

/-- Supremum norm $\|g\|_\infty = \sup_{x \in I} |g(x)|$ of a real-valued function $g$ on
$I \subseteq \mathbb{R}$. -/
noncomputable def supNormOn (I : Set ℝ) (g : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |g x|) '' I)

/-- Definitional unfolding of `supNormOn`. -/
lemma supNormOn_def (I : Set ℝ) (g : ℝ → ℝ) :
    supNormOn I g = sSup ((fun x ↦ |g x|) '' I) :=
  rfl

/-- Nonnegativity of `supNormOn I g`. -/
theorem supNormOn_nonneg (I : Set ℝ) (g : ℝ → ℝ) : 0 ≤ supNormOn I g := by
  rw [supNormOn_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact abs_nonneg (g x)

private lemma bddAbove_abs_image_of_isCompact {I : Set ℝ} {g : ℝ → ℝ} (hI : IsCompact I)
    (hg : ContinuousOn g I) : BddAbove ((fun x ↦ |g x|) '' I) :=
  (hI.image_of_continuousOn hg.abs).bddAbove

/-- Pointwise bound $|g(x)| \le \|g\|_\infty$ for $x \in I$ when $I$ is compact and $g$ is
continuous on $I$. -/
theorem abs_le_supNormOn {I : Set ℝ} {g : ℝ → ℝ} (hI : IsCompact I) (hg : ContinuousOn g I)
    {x : ℝ} (hx : x ∈ I) : |g x| ≤ supNormOn I g := by
  rw [supNormOn_def]
  exact le_csSup (bddAbove_abs_image_of_isCompact hI hg) (mem_image_of_mem _ hx)

/-- Upper-bound characterization $\|g\|_\infty \le C \iff \forall x \in I,\, |g(x)| \le C$ on a
nonempty compact subset $I \subseteq \mathbb{R}$ for $g$ continuous on $I$. -/
theorem supNormOn_le_iff {I : Set ℝ} {g : ℝ → ℝ} (hI : IsCompact I) (hIne : I.Nonempty)
    (hg : ContinuousOn g I) {C : ℝ} : supNormOn I g ≤ C ↔ ∀ x ∈ I, |g x| ≤ C := by
  rw [supNormOn_def, csSup_le_iff (bddAbove_abs_image_of_isCompact hI hg) (hIne.image _)]
  simp

/-- Sufficient condition for $\|g\|_\infty \le C$ without compactness or nonemptiness when
$0 \le C$. -/
theorem supNormOn_le_of_forall_abs_le {I : Set ℝ} {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ I, |g x| ≤ C) : supNormOn I g ≤ C := by
  rw [supNormOn_def]
  refine Real.sSup_le ?_ hC
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- On a nonempty compact subset $I \subseteq \mathbb{R}$, a continuous function $g$ attains
`supNormOn I g` at some point $x_0 \in I$. -/
theorem exists_mem_abs_eq_supNormOn {I : Set ℝ} {g : ℝ → ℝ} (hI : IsCompact I) (hIne : I.Nonempty)
    (hg : ContinuousOn g I) : ∃ x₀ ∈ I, |g x₀| = supNormOn I g := by
  obtain ⟨x₀, hx₀, hmax⟩ := hI.exists_isMaxOn hIne hg.abs
  refine ⟨x₀, hx₀, le_antisymm (abs_le_supNormOn hI hg hx₀) ?_⟩
  exact (supNormOn_le_iff hI hIne hg).mpr fun x hx ↦ hmax hx

end ManhattanAndSupNorm

section VerticalMapAndColumnBounds

open Set
open scoped NNReal

variable {N : ℕ}

/-- $2 \times 2$ vertical scaling matrix $D_j(x) = \begin{bmatrix} b_j(x) & c_j(x) \\
d_j(x) & e_j(x) \end{bmatrix}$. -/
def ehvfifMatrix (b c d e : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![b j x, c j x], ![d j x, e j x]]

/-- Definitional unfolding of `ehvfifMatrix`. -/
lemma ehvfifMatrix_def (b c d e : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ) :
    ehvfifMatrix b c d e j x = Matrix.of ![![b j x, c j x], ![d j x, e j x]] :=
  rfl

@[simp, grind =]
lemma ehvfifMatrix_zero_zero (b c d e : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ) :
    ehvfifMatrix b c d e j x 0 0 = b j x :=
  rfl

@[simp, grind =]
lemma ehvfifMatrix_zero_one (b c d e : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ) :
    ehvfifMatrix b c d e j x 0 1 = c j x :=
  rfl

@[simp, grind =]
lemma ehvfifMatrix_one_zero (b c d e : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ) :
    ehvfifMatrix b c d e j x 1 0 = d j x :=
  rfl

@[simp, grind =]
lemma ehvfifMatrix_one_one (b c d e : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ) :
    ehvfifMatrix b c d e j x 1 1 = e j x :=
  rfl

/-- Nonlinear contraction vector $S_j(v, w) = (s_j(v), r_j(w))^\top$ in $\mathbb{R}^2$. -/
def ehvfifScaleVec (s r : Fin N → ℝ → ℝ) (j : Fin N) (vw : WithLp 1 (ℝ × ℝ)) : Fin 2 → ℝ :=
  ![s j vw.fst, r j vw.snd]

/-- Definitional unfolding of `ehvfifScaleVec`. -/
lemma ehvfifScaleVec_def (s r : Fin N → ℝ → ℝ) (j : Fin N) (vw : WithLp 1 (ℝ × ℝ)) :
    ehvfifScaleVec s r j vw = ![s j vw.fst, r j vw.snd] :=
  rfl

@[simp, grind =]
lemma ehvfifScaleVec_zero (s r : Fin N → ℝ → ℝ) (j : Fin N) (vw : WithLp 1 (ℝ × ℝ)) :
    ehvfifScaleVec s r j vw 0 = s j vw.fst :=
  rfl

@[simp, grind =]
lemma ehvfifScaleVec_one (s r : Fin N → ℝ → ℝ) (j : Fin N) (vw : WithLp 1 (ℝ × ℝ)) :
    ehvfifScaleVec s r j vw 1 = r j vw.snd :=
  rfl

/-- Vertical shift vector $Q_j(x) = (p_j(x), q_j(x))^\top$ in $\mathbb{R}^2$. -/
def ehvfifShiftVec (p q : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ) : Fin 2 → ℝ :=
  ![p j x, q j x]

/-- Definitional unfolding of `ehvfifShiftVec`. -/
lemma ehvfifShiftVec_def (p q : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ) :
    ehvfifShiftVec p q j x = ![p j x, q j x] :=
  rfl

@[simp, grind =]
lemma ehvfifShiftVec_zero (p q : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ) :
    ehvfifShiftVec p q j x 0 = p j x :=
  rfl

@[simp, grind =]
lemma ehvfifShiftVec_one (p q : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ) :
    ehvfifShiftVec p q j x 1 = q j x :=
  rfl

/-- Vertical map $F_j(x, v, w) = D_j(x) S_j(v, w) + Q_j(x)$ taking values in the Manhattan
plane `WithLp 1 (ℝ × ℝ)`. -/
def ehvfifVerticalMap (b c d e s r p q : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ)
    (vw : WithLp 1 (ℝ × ℝ)) : WithLp 1 (ℝ × ℝ) :=
  let vec := (ehvfifMatrix b c d e j x).mulVec (ehvfifScaleVec s r j vw) +
    ehvfifShiftVec p q j x
  WithLp.toLp 1 (vec 0, vec 1)

/-- Definitional unfolding of `ehvfifVerticalMap`. -/
lemma ehvfifVerticalMap_def (b c d e s r p q : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ)
    (vw : WithLp 1 (ℝ × ℝ)) :
    ehvfifVerticalMap b c d e s r p q j x vw =
      let vec := (ehvfifMatrix b c d e j x).mulVec (ehvfifScaleVec s r j vw) +
        ehvfifShiftVec p q j x
      WithLp.toLp 1 (vec 0, vec 1) :=
  rfl

@[simp, grind =]
lemma ehvfifVerticalMap_fst (b c d e s r p q : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ)
    (vw : WithLp 1 (ℝ × ℝ)) :
    (ehvfifVerticalMap b c d e s r p q j x vw).fst =
      b j x * s j vw.fst + c j x * r j vw.snd + p j x := by
  rw [ehvfifVerticalMap_def]
  simp only [WithLp.toLp_fst, Pi.add_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
    ehvfifMatrix_zero_zero, ehvfifMatrix_zero_one, ehvfifScaleVec_zero, ehvfifScaleVec_one,
    ehvfifShiftVec_zero]

@[simp, grind =]
lemma ehvfifVerticalMap_snd (b c d e s r p q : Fin N → ℝ → ℝ) (j : Fin N) (x : ℝ)
    (vw : WithLp 1 (ℝ × ℝ)) :
    (ehvfifVerticalMap b c d e s r p q j x vw).snd =
      d j x * s j vw.fst + e j x * r j vw.snd + q j x := by
  rw [ehvfifVerticalMap_def]
  simp only [WithLp.toLp_snd, Pi.add_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
    ehvfifMatrix_one_zero, ehvfifMatrix_one_one, ehvfifScaleVec_zero, ehvfifScaleVec_one,
    ehvfifShiftVec_one]

/-- Continuity of the composition $x \mapsto F_j(f(x), g(x))$ on $S \subseteq \mathbb{R}$ when
$f$ maps $S$ continuously into $I$, $g$ is continuous on $S$, the entries of $D_j, Q_j$ are
continuous on $I$, and $s_j, r_j$ are continuous. -/
lemma continuousOn_ehvfifVerticalMap_comp {I S : Set ℝ} {b c d e s r p q : Fin N → ℝ → ℝ}
    {j : Fin N} (hb : ContinuousOn (b j) I) (hc : ContinuousOn (c j) I)
    (hd : ContinuousOn (d j) I) (he : ContinuousOn (e j) I) (hs : Continuous (s j))
    (hr : Continuous (r j)) (hp : ContinuousOn (p j) I) (hq : ContinuousOn (q j) I)
    {f : ℝ → ℝ} (hf : ContinuousOn f S) (hmaps : MapsTo f S I)
    {g : ℝ → WithLp 1 (ℝ × ℝ)} (hg : ContinuousOn g S) :
    ContinuousOn (fun x ↦ ehvfifVerticalMap b c d e s r p q j (f x) (g x)) S := by
  have heq : (fun x ↦ ehvfifVerticalMap b c d e s r p q j (f x) (g x)) =
      fun x ↦ WithLp.toLp 1
        (b j (f x) * s j (g x).fst + c j (f x) * r j (g x).snd + p j (f x),
         d j (f x) * s j (g x).fst + e j (f x) * r j (g x).snd + q j (f x)) := by
    funext x
    rw [toLp_ext_iff]
    simp
  rw [heq]
  have hfst : ContinuousOn (fun x ↦ (g x).fst) S :=
    (WithLp.continuous_fst 1 ℝ ℝ).comp_continuousOn hg
  have hsnd : ContinuousOn (fun x ↦ (g x).snd) S :=
    (WithLp.continuous_snd 1 ℝ ℝ).comp_continuousOn hg
  have hs_comp : ContinuousOn (fun x ↦ s j (g x).fst) S := hs.comp_continuousOn hfst
  have hr_comp : ContinuousOn (fun x ↦ r j (g x).snd) S := hr.comp_continuousOn hsnd
  have hc1 : ContinuousOn
      (fun x ↦ b j (f x) * s j (g x).fst + c j (f x) * r j (g x).snd + p j (f x)) S :=
    (((hb.comp hf hmaps).mul hs_comp).add ((hc.comp hf hmaps).mul hr_comp)).add
      (hp.comp hf hmaps)
  have hc2 : ContinuousOn
      (fun x ↦ d j (f x) * s j (g x).fst + e j (f x) * r j (g x).snd + q j (f x)) S :=
    (((hd.comp hf hmaps).mul hs_comp).add ((he.comp hf hmaps).mul hr_comp)).add
      (hq.comp hf hmaps)
  exact (WithLp.prod_continuous_toLp 1 ℝ ℝ).comp_continuousOn (hc1.prodMk hc2)

/-- Weak column-sum condition $\|b_j\|_\infty + \|d_j\|_\infty \le 1$ and
$\|c_j\|_\infty + \|e_j\|_\infty \le 1$ on $I$ for all $j \in \mathrm{Fin}\,N$. -/
def IsWeakColumnBounded (I : Set ℝ) (b c d e : Fin N → ℝ → ℝ) : Prop :=
  ∀ j : Fin N, supNormOn I (b j) + supNormOn I (d j) ≤ 1 ∧
    supNormOn I (c j) + supNormOn I (e j) ≤ 1

/-- Definitional unfolding of `IsWeakColumnBounded`. -/
lemma isWeakColumnBounded_def (I : Set ℝ) (b c d e : Fin N → ℝ → ℝ) :
    IsWeakColumnBounded I b c d e =
      ∀ j : Fin N, supNormOn I (b j) + supNormOn I (d j) ≤ 1 ∧
        supNormOn I (c j) + supNormOn I (e j) ≤ 1 :=
  rfl

@[simp, grind =]
lemma isWeakColumnBounded_iff {I : Set ℝ} {b c d e : Fin N → ℝ → ℝ} :
    IsWeakColumnBounded I b c d e ↔
      ∀ j : Fin N, supNormOn I (b j) + supNormOn I (d j) ≤ 1 ∧
        supNormOn I (c j) + supNormOn I (e j) ≤ 1 :=
  Iff.rfl

/-- Pointwise column-sum condition $|b_j(x)| + |d_j(x)| \le 1$ and $|c_j(x)| + |e_j(x)| \le 1$
together with nonvanishing columns $(b_j(x) \ne 0 \lor d_j(x) \ne 0)$ and
$(c_j(x) \ne 0 \lor e_j(x) \ne 0)$ for all $x \in I$ and $j \in \mathrm{Fin}\,N$. -/
def IsNonvanishingColumnBounded (I : Set ℝ) (b c d e : Fin N → ℝ → ℝ) : Prop :=
  ∀ j : Fin N, (∀ x ∈ I, |b j x| + |d j x| ≤ 1 ∧ |c j x| + |e j x| ≤ 1) ∧
    ∀ x ∈ I, (b j x ≠ 0 ∨ d j x ≠ 0) ∧ (c j x ≠ 0 ∨ e j x ≠ 0)

/-- Definitional unfolding of `IsNonvanishingColumnBounded`. -/
lemma isNonvanishingColumnBounded_def (I : Set ℝ) (b c d e : Fin N → ℝ → ℝ) :
    IsNonvanishingColumnBounded I b c d e =
      ∀ j : Fin N, (∀ x ∈ I, |b j x| + |d j x| ≤ 1 ∧ |c j x| + |e j x| ≤ 1) ∧
        ∀ x ∈ I, (b j x ≠ 0 ∨ d j x ≠ 0) ∧ (c j x ≠ 0 ∨ e j x ≠ 0) :=
  rfl

@[simp, grind =]
lemma isNonvanishingColumnBounded_iff {I : Set ℝ} {b c d e : Fin N → ℝ → ℝ} :
    IsNonvanishingColumnBounded I b c d e ↔
      ∀ j : Fin N, (∀ x ∈ I, |b j x| + |d j x| ≤ 1 ∧ |c j x| + |e j x| ≤ 1) ∧
        ∀ x ∈ I, (b j x ≠ 0 ∨ d j x ≠ 0) ∧ (c j x ≠ 0 ∨ e j x ≠ 0) :=
  Iff.rfl

/-- Strict column-sum condition $\|b_j\|_\infty + \|d_j\|_\infty < 1$ and
$\|c_j\|_\infty + \|e_j\|_\infty < 1$ on $I$ for all $j \in \mathrm{Fin}\,N$. -/
def IsStrictColumnBounded (I : Set ℝ) (b c d e : Fin N → ℝ → ℝ) : Prop :=
  ∀ j : Fin N, supNormOn I (b j) + supNormOn I (d j) < 1 ∧
    supNormOn I (c j) + supNormOn I (e j) < 1

/-- Definitional unfolding of `IsStrictColumnBounded`. -/
lemma isStrictColumnBounded_def (I : Set ℝ) (b c d e : Fin N → ℝ → ℝ) :
    IsStrictColumnBounded I b c d e =
      ∀ j : Fin N, supNormOn I (b j) + supNormOn I (d j) < 1 ∧
        supNormOn I (c j) + supNormOn I (e j) < 1 :=
  rfl

@[simp, grind =]
lemma isStrictColumnBounded_iff {I : Set ℝ} {b c d e : Fin N → ℝ → ℝ} :
    IsStrictColumnBounded I b c d e ↔
      ∀ j : Fin N, supNormOn I (b j) + supNormOn I (d j) < 1 ∧
        supNormOn I (c j) + supNormOn I (e j) < 1 :=
  Iff.rfl

/-- Strict column boundedness implies weak column boundedness. -/
theorem IsStrictColumnBounded.isWeakColumnBounded {I : Set ℝ} {b c d e : Fin N → ℝ → ℝ}
    (h : IsStrictColumnBounded I b c d e) : IsWeakColumnBounded I b c d e :=
  fun j ↦ ⟨(h j).1.le, (h j).2.le⟩

/-- On a compact interval $I$, `IsWeakColumnBounded` yields pointwise column-sum bounds
$|b_j(x)| + |d_j(x)| \le 1$ and $|c_j(x)| + |e_j(x)| \le 1$ for continuous entries. -/
theorem IsWeakColumnBounded.abs_add_le_one {I : Set ℝ} {b c d e : Fin N → ℝ → ℝ}
    (h : IsWeakColumnBounded I b c d e) (hI : IsCompact I)
    (hb : ∀ j, ContinuousOn (b j) I) (hc : ∀ j, ContinuousOn (c j) I)
    (hd : ∀ j, ContinuousOn (d j) I) (he : ∀ j, ContinuousOn (e j) I)
    (j : Fin N) {x : ℝ} (hx : x ∈ I) :
    |b j x| + |d j x| ≤ 1 ∧ |c j x| + |e j x| ≤ 1 :=
  ⟨(add_le_add (abs_le_supNormOn hI (hb j) hx) (abs_le_supNormOn hI (hd j) hx)).trans (h j).1,
   (add_le_add (abs_le_supNormOn hI (hc j) hx) (abs_le_supNormOn hI (he j) hx)).trans (h j).2⟩

/-- Pointwise column-sum extraction from `IsNonvanishingColumnBounded`. -/
lemma IsNonvanishingColumnBounded.abs_add_le_one {I : Set ℝ} {b c d e : Fin N → ℝ → ℝ}
    (h : IsNonvanishingColumnBounded I b c d e) (j : Fin N) {x : ℝ} (hx : x ∈ I) :
    |b j x| + |d j x| ≤ 1 ∧ |c j x| + |e j x| ≤ 1 :=
  (h j).1 x hx

/-- Manhattan vertical distance estimate:
$d_1(F_j(x, u), F_j(x, u')) \le (|b_j(x)| + |d_j(x)|)\,|s_j(u_1) - s_j(u'_1)| +
(|c_j(x)| + |e_j(x)|)\,|r_j(u_2) - r_j(u'_2)|$. -/
theorem dist_ehvfifVerticalMap_le_column_sum (b c d e s r p q : Fin N → ℝ → ℝ) (j : Fin N)
    (x : ℝ) (u u' : WithLp 1 (ℝ × ℝ)) :
    dist (ehvfifVerticalMap b c d e s r p q j x u)
        (ehvfifVerticalMap b c d e s r p q j x u') ≤
      (|b j x| + |d j x|) * |s j u.fst - s j u'.fst| +
        (|c j x| + |e j x|) * |r j u.snd - r j u'.snd| := by
  rw [dist_L1_eq_abs, ehvfifVerticalMap_fst, ehvfifVerticalMap_fst, ehvfifVerticalMap_snd,
    ehvfifVerticalMap_snd]
  have h1 : (b j x * s j u.fst + c j x * r j u.snd + p j x) -
      (b j x * s j u'.fst + c j x * r j u'.snd + p j x) =
      b j x * (s j u.fst - s j u'.fst) + c j x * (r j u.snd - r j u'.snd) := by ring
  have h2 : (d j x * s j u.fst + e j x * r j u.snd + q j x) -
      (d j x * s j u'.fst + e j x * r j u'.snd + q j x) =
      d j x * (s j u.fst - s j u'.fst) + e j x * (r j u.snd - r j u'.snd) := by ring
  rw [h1, h2]
  have ha1 : |b j x * (s j u.fst - s j u'.fst) + c j x * (r j u.snd - r j u'.snd)| ≤
      |b j x| * |s j u.fst - s j u'.fst| + |c j x| * |r j u.snd - r j u'.snd| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  have ha2 : |d j x * (s j u.fst - s j u'.fst) + e j x * (r j u.snd - r j u'.snd)| ≤
      |d j x| * |s j u.fst - s j u'.fst| + |e j x| * |r j u.snd - r j u'.snd| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  linarith

/-- If $s_j, r_j$ are Edelstein contractions and the columns at $x$ satisfy
$|b_j(x)| + |d_j(x)| \le 1$ and $|c_j(x)| + |e_j(x)| \le 1$, then $F_j(x, \cdot)$ is Edelstein
contractive with respect to the Manhattan metric on `WithLp 1 (ℝ × ℝ)`. -/
theorem isEdelsteinContractive_ehvfifVerticalMap {b c d e s r p q : Fin N → ℝ → ℝ} {j : Fin N}
    {x : ℝ} (hs : IsEdelsteinContractive (s j)) (hr : IsEdelsteinContractive (r j))
    (hbd : |b j x| + |d j x| ≤ 1) (hce : |c j x| + |e j x| ≤ 1) :
    IsEdelsteinContractive (ehvfifVerticalMap b c d e s r p q j x) := by
  intro u u' hu
  have hmain := dist_ehvfifVerticalMap_le_column_sum b c d e s r p q j x u u'
  have hbd_mul : (|b j x| + |d j x|) * |s j u.fst - s j u'.fst| ≤ |s j u.fst - s j u'.fst| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  have hce_mul : (|c j x| + |e j x|) * |r j u.snd - r j u'.snd| ≤ |r j u.snd - r j u'.snd| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hce (abs_nonneg _)
  have hs_le : |s j u.fst - s j u'.fst| ≤ |u.fst - u'.fst| := by
    simpa only [Real.dist_eq] using hs.dist_le u.fst u'.fst
  have hr_le : |r j u.snd - r j u'.snd| ≤ |u.snd - u'.snd| := by
    simpa only [Real.dist_eq] using hr.dist_le u.snd u'.snd
  rw [dist_L1_eq_abs u u']
  rcases ne_or_eq u.fst u'.fst with hfst | hfst
  · have hs_lt : |s j u.fst - s j u'.fst| < |u.fst - u'.fst| := by
      simpa only [Real.dist_eq] using hs.dist_lt hfst
    linarith
  · have hsnd : u.snd ≠ u'.snd := fun h ↦ hu (toLp_ext_iff.mpr ⟨hfst, h⟩)
    have hr_lt : |r j u.snd - r j u'.snd| < |u.snd - u'.snd| := by
      simpa only [Real.dist_eq] using hr.dist_lt hsnd
    linarith

/-- On a compact interval $I$, `Papers.arxiv_2601_15658.IsWeakColumnBounded` with continuous
matrix entries and Edelstein-contractive $s_j, r_j$ implies that $F_j(x, \cdot)$ is Edelstein
contractive for every $x \in I$. -/
theorem IsWeakColumnBounded.isEdelsteinContractive_ehvfifVerticalMap {I : Set ℝ}
    {b c d e s r p q : Fin N → ℝ → ℝ} (hcol : IsWeakColumnBounded I b c d e)
    (hI : IsCompact I) (hb : ∀ j, ContinuousOn (b j) I) (hc : ∀ j, ContinuousOn (c j) I)
    (hd : ∀ j, ContinuousOn (d j) I) (he : ∀ j, ContinuousOn (e j) I)
    (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
    (j : Fin N) {x : ℝ} (hx : x ∈ I) :
    IsEdelsteinContractive (ehvfifVerticalMap b c d e s r p q j x) :=
  have hpt := hcol.abs_add_le_one hI hb hc hd he j hx
  Papers.arxiv_2601_15658.isEdelsteinContractive_ehvfifVerticalMap (hs j) (hr j) hpt.1 hpt.2

/-- Under `Papers.arxiv_2601_15658.IsNonvanishingColumnBounded` and Edelstein-contractive
$s_j, r_j$, $F_j(x, \cdot)$ is Edelstein contractive for every $x \in I$. -/
theorem IsNonvanishingColumnBounded.isEdelsteinContractive_ehvfifVerticalMap {I : Set ℝ}
    {b c d e s r p q : Fin N → ℝ → ℝ} (hcol : IsNonvanishingColumnBounded I b c d e)
    (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
    (j : Fin N) {x : ℝ} (hx : x ∈ I) :
    IsEdelsteinContractive (ehvfifVerticalMap b c d e s r p q j x) :=
  have hpt := hcol.abs_add_le_one j hx
  Papers.arxiv_2601_15658.isEdelsteinContractive_ehvfifVerticalMap (hs j) (hr j) hpt.1 hpt.2

/-- Spatial Lipschitz bound in $x, x' \in I$ for fixed $vw \in K$ when $K$ is compact,
$s_j, r_j$ are continuous, and $b_j, c_j, d_j, e_j, p_j, q_j$ are Lipschitz on $I$. -/
theorem dist_ehvfifVerticalMap_t_le {I : Set ℝ} {K : Set (WithLp 1 (ℝ × ℝ))}
    {b c d e s r p q : Fin N → ℝ → ℝ} {j : Fin N} {Kb Kc Kd Ke Kp Kq : ℝ≥0}
    (hK : IsCompact K) (hs : Continuous (s j)) (hr : Continuous (r j))
    (hb : LipschitzOnWith Kb (b j) I) (hc : LipschitzOnWith Kc (c j) I)
    (hd : LipschitzOnWith Kd (d j) I) (he : LipschitzOnWith Ke (e j) I)
    (hp : LipschitzOnWith Kp (p j) I) (hq : LipschitzOnWith Kq (q j) I) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ I, ∀ x' ∈ I, ∀ vw ∈ K,
      dist (ehvfifVerticalMap b c d e s r p q j x vw)
          (ehvfifVerticalMap b c d e s r p q j x' vw) ≤ M * dist x x' := by
  have hs_bdd : BddAbove ((fun vw : WithLp 1 (ℝ × ℝ) ↦ |s j vw.fst|) '' K) :=
    (hK.image ((continuous_abs.comp hs).comp (WithLp.continuous_fst 1 ℝ ℝ))).bddAbove
  have hr_bdd : BddAbove ((fun vw : WithLp 1 (ℝ × ℝ) ↦ |r j vw.snd|) '' K) :=
    (hK.image ((continuous_abs.comp hr).comp (WithLp.continuous_snd 1 ℝ ℝ))).bddAbove
  obtain ⟨S₀_raw, hS₀_raw⟩ := hs_bdd
  obtain ⟨R₀_raw, hR₀_raw⟩ := hr_bdd
  let S₀ : ℝ := max S₀_raw 0
  let R₀ : ℝ := max R₀_raw 0
  have hS₀_nonneg : 0 ≤ S₀ := le_max_right _ _
  have hR₀_nonneg : 0 ≤ R₀ := le_max_right _ _
  have hS₀ : ∀ vw ∈ K, |s j vw.fst| ≤ S₀ := fun vw hvw ↦
    (hS₀_raw (mem_image_of_mem _ hvw)).trans (le_max_left _ _)
  have hR₀ : ∀ vw ∈ K, |r j vw.snd| ≤ R₀ := fun vw hvw ↦
    (hR₀_raw (mem_image_of_mem _ hvw)).trans (le_max_left _ _)
  let M : ℝ := ((Kb : ℝ) + Kd) * S₀ + ((Kc : ℝ) + Ke) * R₀ + Kp + Kq
  have hM : 0 ≤ M := by
    have hb_nn : (0 : ℝ) ≤ Kb := Kb.coe_nonneg
    have kc_nn : (0 : ℝ) ≤ Kc := Kc.coe_nonneg
    have kd_nn : (0 : ℝ) ≤ Kd := Kd.coe_nonneg
    have ke_nn : (0 : ℝ) ≤ Ke := Ke.coe_nonneg
    have kp_nn : (0 : ℝ) ≤ Kp := Kp.coe_nonneg
    have kq_nn : (0 : ℝ) ≤ Kq := Kq.coe_nonneg
    positivity
  refine ⟨M, hM, fun x hx x' hx' vw hvw ↦ ?_⟩
  rw [dist_L1_eq_abs, ehvfifVerticalMap_fst, ehvfifVerticalMap_fst, ehvfifVerticalMap_snd,
    ehvfifVerticalMap_snd]
  have h1 : (b j x * s j vw.fst + c j x * r j vw.snd + p j x) -
      (b j x' * s j vw.fst + c j x' * r j vw.snd + p j x') =
      (b j x - b j x') * s j vw.fst + (c j x - c j x') * r j vw.snd + (p j x - p j x') := by ring
  have h2 : (d j x * s j vw.fst + e j x * r j vw.snd + q j x) -
      (d j x' * s j vw.fst + e j x' * r j vw.snd + q j x') =
      (d j x - d j x') * s j vw.fst + (e j x - e j x') * r j vw.snd + (q j x - q j x') := by ring
  rw [h1, h2]
  have ha1 : |(b j x - b j x') * s j vw.fst + (c j x - c j x') * r j vw.snd + (p j x - p j x')| ≤
      |b j x - b j x'| * |s j vw.fst| + |c j x - c j x'| * |r j vw.snd| + |p j x - p j x'| := by
    have htri := abs_add_le ((b j x - b j x') * s j vw.fst + (c j x - c j x') * r j vw.snd)
      (p j x - p j x')
    have htri' := abs_add_le ((b j x - b j x') * s j vw.fst) ((c j x - c j x') * r j vw.snd)
    rw [abs_mul, abs_mul] at htri'
    linarith
  have ha2 : |(d j x - d j x') * s j vw.fst + (e j x - e j x') * r j vw.snd + (q j x - q j x')| ≤
      |d j x - d j x'| * |s j vw.fst| + |e j x - e j x'| * |r j vw.snd| + |q j x - q j x'| := by
    have htri := abs_add_le ((d j x - d j x') * s j vw.fst + (e j x - e j x') * r j vw.snd)
      (q j x - q j x')
    have htri' := abs_add_le ((d j x - d j x') * s j vw.fst) ((e j x - e j x') * r j vw.snd)
    rw [abs_mul, abs_mul] at htri'
    linarith
  have hb_d : |b j x - b j x'| ≤ (Kb : ℝ) * dist x x' := by
    simpa only [Real.dist_eq] using hb.dist_le_mul x hx x' hx'
  have hc_d : |c j x - c j x'| ≤ (Kc : ℝ) * dist x x' := by
    simpa only [Real.dist_eq] using hc.dist_le_mul x hx x' hx'
  have hd_d : |d j x - d j x'| ≤ (Kd : ℝ) * dist x x' := by
    simpa only [Real.dist_eq] using hd.dist_le_mul x hx x' hx'
  have he_d : |e j x - e j x'| ≤ (Ke : ℝ) * dist x x' := by
    simpa only [Real.dist_eq] using he.dist_le_mul x hx x' hx'
  have hp_d : |p j x - p j x'| ≤ (Kp : ℝ) * dist x x' := by
    simpa only [Real.dist_eq] using hp.dist_le_mul x hx x' hx'
  have hq_d : |q j x - q j x'| ≤ (Kq : ℝ) * dist x x' := by
    simpa only [Real.dist_eq] using hq.dist_le_mul x hx x' hx'
  have hm1 : (|b j x - b j x'| + |d j x - d j x'|) * |s j vw.fst| ≤
      ((Kb : ℝ) + Kd) * dist x x' * S₀ :=
    mul_le_mul ((add_le_add hb_d hd_d).trans_eq (by ring)) (hS₀ vw hvw) (abs_nonneg _)
      (mul_nonneg (add_nonneg Kb.coe_nonneg Kd.coe_nonneg) dist_nonneg)
  have hm2 : (|c j x - c j x'| + |e j x - e j x'|) * |r j vw.snd| ≤
      ((Kc : ℝ) + Ke) * dist x x' * R₀ :=
    mul_le_mul ((add_le_add hc_d he_d).trans_eq (by ring)) (hR₀ vw hvw) (abs_nonneg _)
      (mul_nonneg (add_nonneg Kc.coe_nonneg Ke.coe_nonneg) dist_nonneg)
  have hsum :
      (|b j x - b j x'| + |d j x - d j x'|) * |s j vw.fst| +
        (|c j x - c j x'| + |e j x - e j x'|) * |r j vw.snd| +
        |p j x - p j x'| + |q j x - q j x'| ≤
      M * dist x x' := by
    dsimp only [M]
    linarith
  linarith

end VerticalMapAndColumnBounds

section JoinUpAndIFS

open Set
open scoped NNReal

variable {N : ℕ}

/-- Join-up condition $F_j(t_0, v_0, w_0) = (v_j, w_j)$ and
$F_j(t_N, v_N, w_N) = (v_{j+1}, w_{j+1})$ for all $j \in \mathrm{Fin}\,N$. -/
def IsEHVFIFJoined (t v w : Fin (N + 1) → ℝ) (b c d e s r p q : Fin N → ℝ → ℝ) : Prop :=
  (∀ j : Fin N, ehvfifVerticalMap b c d e s r p q j (t 0) (WithLp.toLp 1 (v 0, w 0)) =
      WithLp.toLp 1 (v j.castSucc, w j.castSucc)) ∧
  (∀ j : Fin N, ehvfifVerticalMap b c d e s r p q j (t (Fin.last N))
      (WithLp.toLp 1 (v (Fin.last N), w (Fin.last N))) = WithLp.toLp 1 (v j.succ, w j.succ))

/-- Definitional unfolding of `IsEHVFIFJoined`. -/
lemma isEHVFIFJoined_def (t v w : Fin (N + 1) → ℝ) (b c d e s r p q : Fin N → ℝ → ℝ) :
    IsEHVFIFJoined t v w b c d e s r p q =
      ((∀ j : Fin N, ehvfifVerticalMap b c d e s r p q j (t 0) (WithLp.toLp 1 (v 0, w 0)) =
          WithLp.toLp 1 (v j.castSucc, w j.castSucc)) ∧
       (∀ j : Fin N, ehvfifVerticalMap b c d e s r p q j (t (Fin.last N))
          (WithLp.toLp 1 (v (Fin.last N), w (Fin.last N))) =
          WithLp.toLp 1 (v j.succ, w j.succ))) :=
  rfl

@[simp, grind =]
lemma isEHVFIFJoined_iff {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ} :
    IsEHVFIFJoined t v w b c d e s r p q ↔
      (∀ j : Fin N, ehvfifVerticalMap b c d e s r p q j (t 0) (WithLp.toLp 1 (v 0, w 0)) =
          WithLp.toLp 1 (v j.castSucc, w j.castSucc)) ∧
      (∀ j : Fin N, ehvfifVerticalMap b c d e s r p q j (t (Fin.last N))
          (WithLp.toLp 1 (v (Fin.last N), w (Fin.last N))) =
          WithLp.toLp 1 (v j.succ, w j.succ)) :=
  Iff.rfl

/-- Left join-up identity $F_j(t_0, v_0, w_0) = (v_j, w_j)$. -/
lemma IsEHVFIFJoined.left_eq {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ}
    (h : IsEHVFIFJoined t v w b c d e s r p q) (j : Fin N) :
    ehvfifVerticalMap b c d e s r p q j (t 0) (WithLp.toLp 1 (v 0, w 0)) =
      WithLp.toLp 1 (v j.castSucc, w j.castSucc) :=
  h.1 j

/-- Right join-up identity $F_j(t_N, v_N, w_N) = (v_{j+1}, w_{j+1})$. -/
lemma IsEHVFIFJoined.right_eq {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ}
    (h : IsEHVFIFJoined t v w b c d e s r p q) (j : Fin N) :
    ehvfifVerticalMap b c d e s r p q j (t (Fin.last N))
        (WithLp.toLp 1 (v (Fin.last N), w (Fin.last N))) =
      WithLp.toLp 1 (v j.succ, w j.succ) :=
  h.2 j

/-- Canonical affine first-component shift function $p_j(x)$ linearly interpolating the required
join-up values at $t_0$ and $t_N$. -/
noncomputable def ehvfifJoinP (t v w : Fin (N + 1) → ℝ) (b c s r : Fin N → ℝ → ℝ) (j : Fin N)
    (x : ℝ) : ℝ :=
  let p0 := v j.castSucc - (b j (t 0) * s j (v 0) + c j (t 0) * r j (w 0))
  let pN := v j.succ -
    (b j (t (Fin.last N)) * s j (v (Fin.last N)) + c j (t (Fin.last N)) * r j (w (Fin.last N)))
  p0 + (pN - p0) / (t (Fin.last N) - t 0) * (x - t 0)

/-- Definitional unfolding of `ehvfifJoinP`. -/
lemma ehvfifJoinP_def (t v w : Fin (N + 1) → ℝ) (b c s r : Fin N → ℝ → ℝ) (j : Fin N) :
    ehvfifJoinP t v w b c s r j = fun x ↦
      let p0 := v j.castSucc - (b j (t 0) * s j (v 0) + c j (t 0) * r j (w 0))
      let pN := v j.succ -
        (b j (t (Fin.last N)) * s j (v (Fin.last N)) + c j (t (Fin.last N)) * r j (w (Fin.last N)))
      p0 + (pN - p0) / (t (Fin.last N) - t 0) * (x - t 0) :=
  rfl

lemma ehvfifJoinP_apply (t v w : Fin (N + 1) → ℝ) (b c s r : Fin N → ℝ → ℝ) (j : Fin N)
    (x : ℝ) :
    ehvfifJoinP t v w b c s r j x =
      (v j.castSucc - (b j (t 0) * s j (v 0) + c j (t 0) * r j (w 0))) +
        ((v j.succ - (b j (t (Fin.last N)) * s j (v (Fin.last N)) +
            c j (t (Fin.last N)) * r j (w (Fin.last N)))) -
          (v j.castSucc - (b j (t 0) * s j (v 0) + c j (t 0) * r j (w 0)))) /
          (t (Fin.last N) - t 0) * (x - t 0) :=
  rfl

/-- Canonical affine second-component shift function $q_j(x)$ linearly interpolating the required
join-up values at $t_0$ and $t_N$. -/
noncomputable def ehvfifJoinQ (t v w : Fin (N + 1) → ℝ) (d e s r : Fin N → ℝ → ℝ) (j : Fin N)
    (x : ℝ) : ℝ :=
  let q0 := w j.castSucc - (d j (t 0) * s j (v 0) + e j (t 0) * r j (w 0))
  let qN := w j.succ -
    (d j (t (Fin.last N)) * s j (v (Fin.last N)) + e j (t (Fin.last N)) * r j (w (Fin.last N)))
  q0 + (qN - q0) / (t (Fin.last N) - t 0) * (x - t 0)

/-- Definitional unfolding of `ehvfifJoinQ`. -/
lemma ehvfifJoinQ_def (t v w : Fin (N + 1) → ℝ) (d e s r : Fin N → ℝ → ℝ) (j : Fin N) :
    ehvfifJoinQ t v w d e s r j = fun x ↦
      let q0 := w j.castSucc - (d j (t 0) * s j (v 0) + e j (t 0) * r j (w 0))
      let qN := w j.succ -
        (d j (t (Fin.last N)) * s j (v (Fin.last N)) + e j (t (Fin.last N)) * r j (w (Fin.last N)))
      q0 + (qN - q0) / (t (Fin.last N) - t 0) * (x - t 0) :=
  rfl

lemma ehvfifJoinQ_apply (t v w : Fin (N + 1) → ℝ) (d e s r : Fin N → ℝ → ℝ) (j : Fin N)
    (x : ℝ) :
    ehvfifJoinQ t v w d e s r j x =
      (w j.castSucc - (d j (t 0) * s j (v 0) + e j (t 0) * r j (w 0))) +
        ((w j.succ - (d j (t (Fin.last N)) * s j (v (Fin.last N)) +
            e j (t (Fin.last N)) * r j (w (Fin.last N)))) -
          (w j.castSucc - (d j (t 0) * s j (v 0) + e j (t 0) * r j (w 0)))) /
          (t (Fin.last N) - t 0) * (x - t 0) :=
  rfl

@[simp, grind =]
lemma ehvfifJoinP_zero (t v w : Fin (N + 1) → ℝ) (b c s r : Fin N → ℝ → ℝ) (j : Fin N) :
    ehvfifJoinP t v w b c s r j (t 0) =
      v j.castSucc - (b j (t 0) * s j (v 0) + c j (t 0) * r j (w 0)) := by
  simp [ehvfifJoinP_apply]

lemma ehvfifJoinP_last [NeZero N] {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (v w : Fin (N + 1) → ℝ) (b c s r : Fin N → ℝ → ℝ) (j : Fin N) :
    ehvfifJoinP t v w b c s r j (t (Fin.last N)) =
      v j.succ - (b j (t (Fin.last N)) * s j (v (Fin.last N)) +
        c j (t (Fin.last N)) * r j (w (Fin.last N))) := by
  have hne : t (Fin.last N) - t 0 ≠ 0 :=
    (sub_pos.mpr (ht (Fin.lt_def.mpr (NeZero.pos N)))).ne'
  rw [ehvfifJoinP_apply, div_mul_cancel₀ _ hne]
  ring

@[simp, grind =]
lemma ehvfifJoinQ_zero (t v w : Fin (N + 1) → ℝ) (d e s r : Fin N → ℝ → ℝ) (j : Fin N) :
    ehvfifJoinQ t v w d e s r j (t 0) =
      w j.castSucc - (d j (t 0) * s j (v 0) + e j (t 0) * r j (w 0)) := by
  simp [ehvfifJoinQ_apply]

lemma ehvfifJoinQ_last [NeZero N] {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (v w : Fin (N + 1) → ℝ) (d e s r : Fin N → ℝ → ℝ) (j : Fin N) :
    ehvfifJoinQ t v w d e s r j (t (Fin.last N)) =
      w j.succ - (d j (t (Fin.last N)) * s j (v (Fin.last N)) +
        e j (t (Fin.last N)) * r j (w (Fin.last N))) := by
  have hne : t (Fin.last N) - t 0 ≠ 0 :=
    (sub_pos.mpr (ht (Fin.lt_def.mpr (NeZero.pos N)))).ne'
  rw [ehvfifJoinQ_apply, div_mul_cancel₀ _ hne]
  ring

private lemma lipschitzWith_affine (a m t₀ : ℝ) :
    LipschitzWith ‖m‖₊ (fun x : ℝ ↦ a + m * (x - t₀)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
  have hsub : (a + m * (x - t₀)) - (a + m * (y - t₀)) = m * (x - y) := by ring
  rw [hsub, abs_mul]

/-- Global Lipschitz continuity of `ehvfifJoinP`. -/
theorem lipschitzWith_ehvfifJoinP (t v w : Fin (N + 1) → ℝ) (b c s r : Fin N → ℝ → ℝ)
    (j : Fin N) :
    ∃ K : ℝ≥0, LipschitzWith K (ehvfifJoinP t v w b c s r j) :=
  ⟨_, by simpa only [ehvfifJoinP_def] using lipschitzWith_affine _ _ _⟩

/-- `ehvfifJoinP` is `LipschitzOnWith` on $[t_0, t_N]$. -/
theorem lipschitzOnWith_ehvfifJoinP (t v w : Fin (N + 1) → ℝ) (b c s r : Fin N → ℝ → ℝ)
    (j : Fin N) :
    ∃ K : ℝ≥0, LipschitzOnWith K (ehvfifJoinP t v w b c s r j) (Icc (t 0) (t (Fin.last N))) :=
  let ⟨K, hK⟩ := lipschitzWith_ehvfifJoinP t v w b c s r j
  ⟨K, hK.lipschitzOnWith⟩

/-- Global continuity of `ehvfifJoinP`. -/
@[fun_prop]
theorem continuous_ehvfifJoinP (t v w : Fin (N + 1) → ℝ) (b c s r : Fin N → ℝ → ℝ)
    (j : Fin N) : Continuous (ehvfifJoinP t v w b c s r j) :=
  let ⟨_, hK⟩ := lipschitzWith_ehvfifJoinP t v w b c s r j
  hK.continuous

/-- Global Lipschitz continuity of `ehvfifJoinQ`. -/
theorem lipschitzWith_ehvfifJoinQ (t v w : Fin (N + 1) → ℝ) (d e s r : Fin N → ℝ → ℝ)
    (j : Fin N) :
    ∃ K : ℝ≥0, LipschitzWith K (ehvfifJoinQ t v w d e s r j) :=
  ⟨_, by simpa only [ehvfifJoinQ_def] using lipschitzWith_affine _ _ _⟩

/-- `ehvfifJoinQ` is `LipschitzOnWith` on $[t_0, t_N]$. -/
theorem lipschitzOnWith_ehvfifJoinQ (t v w : Fin (N + 1) → ℝ) (d e s r : Fin N → ℝ → ℝ)
    (j : Fin N) :
    ∃ K : ℝ≥0, LipschitzOnWith K (ehvfifJoinQ t v w d e s r j) (Icc (t 0) (t (Fin.last N))) :=
  let ⟨K, hK⟩ := lipschitzWith_ehvfifJoinQ t v w d e s r j
  ⟨K, hK.lipschitzOnWith⟩

/-- Global continuity of `ehvfifJoinQ`. -/
@[fun_prop]
theorem continuous_ehvfifJoinQ (t v w : Fin (N + 1) → ℝ) (d e s r : Fin N → ℝ → ℝ)
    (j : Fin N) : Continuous (ehvfifJoinQ t v w d e s r j) :=
  let ⟨_, hK⟩ := lipschitzWith_ehvfifJoinQ t v w d e s r j
  hK.continuous

/-- Under `StrictMono t` and $1 \le N$, the canonical affine shift functions
`ehvfifJoinP` and `ehvfifJoinQ` satisfy `IsEHVFIFJoined`. -/
theorem isEHVFIFJoined_ehvfifJoin [NeZero N] {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (v w : Fin (N + 1) → ℝ) (b c d e s r : Fin N → ℝ → ℝ) :
    IsEHVFIFJoined t v w b c d e s r (ehvfifJoinP t v w b c s r) (ehvfifJoinQ t v w d e s r) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [toLp_ext_iff]
    simp only [ehvfifVerticalMap_fst, ehvfifVerticalMap_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      ehvfifJoinP_zero, ehvfifJoinQ_zero]
    exact ⟨by ring, by ring⟩
  · rw [toLp_ext_iff]
    simp only [ehvfifVerticalMap_fst, ehvfifVerticalMap_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      ehvfifJoinP_last ht, ehvfifJoinQ_last ht]
    exact ⟨by ring, by ring⟩

/-- Skew-product IFS map $g_j(t, v, w) = (L_j(t), F_j(t, v, w))$ on
$\mathbb{R} \times \mathrm{WithLp}\,1\,(\mathbb{R} \times \mathbb{R})$. -/
noncomputable def ehvfifIFSMap (t : Fin (N + 1) → ℝ) (b c d e s r p q : Fin N → ℝ → ℝ)
    (j : Fin N) (z : ℝ × WithLp 1 (ℝ × ℝ)) : ℝ × WithLp 1 (ℝ × ℝ) :=
  (fifSubMap t j z.1, ehvfifVerticalMap b c d e s r p q j z.1 z.2)

/-- Definitional unfolding of `ehvfifIFSMap`. -/
lemma ehvfifIFSMap_def (t : Fin (N + 1) → ℝ) (b c d e s r p q : Fin N → ℝ → ℝ) (j : Fin N) :
    ehvfifIFSMap t b c d e s r p q j = fun z ↦
      (fifSubMap t j z.1, ehvfifVerticalMap b c d e s r p q j z.1 z.2) :=
  rfl

@[simp, grind =]
lemma ehvfifIFSMap_apply (t : Fin (N + 1) → ℝ) (b c d e s r p q : Fin N → ℝ → ℝ) (j : Fin N)
    (z : ℝ × WithLp 1 (ℝ × ℝ)) :
    ehvfifIFSMap t b c d e s r p q j z =
      (fifSubMap t j z.1, ehvfifVerticalMap b c d e s r p q j z.1 z.2) :=
  rfl

end JoinUpAndIFS

section FunctionSpaces

open Set

variable {N : ℕ}

/-- Endpoint-interpolating subspace $C_e(I) \subseteq C(I, \mathbb{R}^2)$ of continuous paths
matching $(v_0, w_0)$ at $t_0$ and $(v_N, w_N)$ at $t_N$. -/
def ehvfifEndpointSpace (t v w : Fin (N + 1) → ℝ) :
    Set C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)) :=
  {h | (∀ hx0 : t 0 ∈ Set.Icc (t 0) (t (Fin.last N)),
        h ⟨t 0, hx0⟩ = WithLp.toLp 1 (v 0, w 0)) ∧
       (∀ hxN : t (Fin.last N) ∈ Set.Icc (t 0) (t (Fin.last N)),
        h ⟨t (Fin.last N), hxN⟩ = WithLp.toLp 1 (v (Fin.last N), w (Fin.last N)))}

/-- Definitional unfolding of `ehvfifEndpointSpace`. -/
lemma ehvfifEndpointSpace_def (t v w : Fin (N + 1) → ℝ) :
    ehvfifEndpointSpace t v w =
      {h | (∀ hx0 : t 0 ∈ Set.Icc (t 0) (t (Fin.last N)),
            h ⟨t 0, hx0⟩ = WithLp.toLp 1 (v 0, w 0)) ∧
           (∀ hxN : t (Fin.last N) ∈ Set.Icc (t 0) (t (Fin.last N)),
            h ⟨t (Fin.last N), hxN⟩ = WithLp.toLp 1 (v (Fin.last N), w (Fin.last N)))} :=
  rfl

@[simp, grind =]
lemma mem_ehvfifEndpointSpace_iff {t v w : Fin (N + 1) → ℝ}
    {h : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))} :
    h ∈ ehvfifEndpointSpace t v w ↔
      (∀ hx0 : t 0 ∈ Set.Icc (t 0) (t (Fin.last N)),
        h ⟨t 0, hx0⟩ = WithLp.toLp 1 (v 0, w 0)) ∧
      (∀ hxN : t (Fin.last N) ∈ Set.Icc (t 0) (t (Fin.last N)),
        h ⟨t (Fin.last N), hxN⟩ = WithLp.toLp 1 (v (Fin.last N), w (Fin.last N))) :=
  Iff.rfl

/-- Node-interpolating subspace $C_d(I) \subseteq C(I, \mathbb{R}^2)$ of continuous paths
matching $(v_j, w_j)$ at every node $t_j$ ($j \in \mathrm{Fin}\,(N + 1)$). -/
def ehvfifInterpSpace (t v w : Fin (N + 1) → ℝ) :
    Set C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)) :=
  {h | ∀ (j : Fin (N + 1)) (hx : t j ∈ Set.Icc (t 0) (t (Fin.last N))),
    h ⟨t j, hx⟩ = WithLp.toLp 1 (v j, w j)}

/-- Definitional unfolding of `ehvfifInterpSpace`. -/
lemma ehvfifInterpSpace_def (t v w : Fin (N + 1) → ℝ) :
    ehvfifInterpSpace t v w =
      {h | ∀ (j : Fin (N + 1)) (hx : t j ∈ Set.Icc (t 0) (t (Fin.last N))),
        h ⟨t j, hx⟩ = WithLp.toLp 1 (v j, w j)} :=
  rfl

@[simp, grind =]
lemma mem_ehvfifInterpSpace_iff {t v w : Fin (N + 1) → ℝ}
    {h : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))} :
    h ∈ ehvfifInterpSpace t v w ↔
      ∀ (j : Fin (N + 1)) (hx : t j ∈ Set.Icc (t 0) (t (Fin.last N))),
        h ⟨t j, hx⟩ = WithLp.toLp 1 (v j, w j) :=
  Iff.rfl

/-- Inclusion $C_d(I) \subseteq C_e(I)$ between node-interpolating and endpoint-interpolating
continuous functions. -/
theorem ehvfifInterpSpace_subset_endpointSpace (t v w : Fin (N + 1) → ℝ) :
    ehvfifInterpSpace t v w ⊆ ehvfifEndpointSpace t v w :=
  fun _ hh ↦ ⟨fun hx0 ↦ hh 0 hx0, fun hxN ↦ hh (Fin.last N) hxN⟩

/-- `ehvfifEndpointSpace t v w` is closed in $C(I, \mathbb{R}^2)$. -/
theorem isClosed_ehvfifEndpointSpace (t v w : Fin (N + 1) → ℝ) :
    IsClosed (ehvfifEndpointSpace t v w) := by
  have heq : ehvfifEndpointSpace t v w =
      (⋂ hx0 : t 0 ∈ Icc (t 0) (t (Fin.last N)),
        {h : C(Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)) |
          h ⟨t 0, hx0⟩ = WithLp.toLp 1 (v 0, w 0)}) ∩
      (⋂ hxN : t (Fin.last N) ∈ Icc (t 0) (t (Fin.last N)),
        {h : C(Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)) |
          h ⟨t (Fin.last N), hxN⟩ = WithLp.toLp 1 (v (Fin.last N), w (Fin.last N))}) := by
    ext h
    simp [mem_ehvfifEndpointSpace_iff]
  rw [heq]
  exact (isClosed_iInter fun hx0 ↦
      isClosed_eq (continuous_eval_const (F := C(Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)))
        ⟨t 0, hx0⟩) continuous_const).inter
    (isClosed_iInter fun hxN ↦
      isClosed_eq (continuous_eval_const (F := C(Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)))
        ⟨t (Fin.last N), hxN⟩) continuous_const)

/-- `ehvfifInterpSpace t v w` is closed in $C(I, \mathbb{R}^2)$. -/
theorem isClosed_ehvfifInterpSpace (t v w : Fin (N + 1) → ℝ) :
    IsClosed (ehvfifInterpSpace t v w) := by
  have heq : ehvfifInterpSpace t v w =
      ⋂ (j : Fin (N + 1)) (hx : t j ∈ Icc (t 0) (t (Fin.last N))),
        {h : C(Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)) |
          h ⟨t j, hx⟩ = WithLp.toLp 1 (v j, w j)} := by
    ext h
    simp [mem_ehvfifInterpSpace_iff]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun hx ↦
    isClosed_eq (continuous_eval_const (F := C(Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)))
      ⟨t j, hx⟩) continuous_const

/-- Completeness of `ehvfifEndpointSpace t v w` under the Manhattan supremum metric. -/
instance completeSpace_ehvfifEndpointSpace (t v w : Fin (N + 1) → ℝ) :
    CompleteSpace (ehvfifEndpointSpace t v w) :=
  (isClosed_ehvfifEndpointSpace t v w).completeSpace_coe

/-- Completeness of `ehvfifInterpSpace t v w` under the Manhattan supremum metric. -/
instance completeSpace_ehvfifInterpSpace (t v w : Fin (N + 1) → ℝ) :
    CompleteSpace (ehvfifInterpSpace t v w) :=
  (isClosed_ehvfifInterpSpace t v w).completeSpace_coe

private noncomputable def ehvfifPiecewiseSeg (t v w : Fin (N + 1) → ℝ) (j : Fin N) (x : ℝ) :
    WithLp 1 (ℝ × ℝ) :=
  let θ := (x - t j.castSucc) / (t j.succ - t j.castSucc)
  WithLp.toLp 1 ((1 - θ) * v j.castSucc + θ * v j.succ,
    (1 - θ) * w j.castSucc + θ * w j.succ)

private lemma ehvfifPiecewiseSeg_castSucc (t v w : Fin (N + 1) → ℝ) (j : Fin N) :
    ehvfifPiecewiseSeg t v w j (t j.castSucc) = WithLp.toLp 1 (v j.castSucc, w j.castSucc) := by
  simp [ehvfifPiecewiseSeg]

private lemma ehvfifPiecewiseSeg_succ {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (v w : Fin (N + 1) → ℝ) (j : Fin N) :
    ehvfifPiecewiseSeg t v w j (t j.succ) = WithLp.toLp 1 (v j.succ, w j.succ) := by
  have hne : t j.succ - t j.castSucc ≠ 0 := (sub_pos.mpr (ht j.castSucc_lt_succ)).ne'
  simp [ehvfifPiecewiseSeg, div_self hne]

private lemma ehvfifPiecewiseSeg_overlap {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (v w : Fin (N + 1) → ℝ) {i j : Fin N} {x : ℝ}
    (hi : x ∈ Icc (t i.castSucc) (t i.succ)) (hj : x ∈ Icc (t j.castSucc) (t j.succ)) :
    ehvfifPiecewiseSeg t v w i x = ehvfifPiecewiseSeg t v w j x := by
  have hlt : ∀ {a b : Fin N}, a < b → x ∈ Icc (t a.castSucc) (t a.succ) →
      x ∈ Icc (t b.castSucc) (t b.succ) →
      ehvfifPiecewiseSeg t v w a x = ehvfifPiecewiseSeg t v w b x := by
    intro a b hab ha hb
    have hle : t a.succ ≤ t b.castSucc := ht.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact hab
    have hxa : x = t a.succ := le_antisymm ha.2 (hle.trans hb.1)
    have hxb : x = t b.castSucc := le_antisymm (ha.2.trans hle) hb.1
    rw [hxa, ehvfifPiecewiseSeg_succ ht v w a, ht.injective (hxa.symm.trans hxb), ← hxb, hxb,
      ehvfifPiecewiseSeg_castSucc]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij hi hj
  · rfl
  · exact (hlt hji hj hi).symm

/-- Nonemptiness of `ehvfifInterpSpace t v w` for strictly increasing nodes $t$,
witnessed by piecewise linear interpolation across the nodes $(t_j, v_j, w_j)$. -/
theorem nonempty_ehvfifInterpSpace {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (v w : Fin (N + 1) → ℝ) : Nonempty (ehvfifInterpSpace t v w) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · refine ⟨⟨ContinuousMap.const _ (WithLp.toLp 1 (v 0, w 0)), fun j _ ↦ ?_⟩⟩
    obtain rfl : j = 0 := Fin.eq_zero j
    rfl
  · have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
    let S : Fin N → Set ℝ := fun j ↦ Icc (t j.castSucc) (t j.succ)
    let f : ℝ → WithLp 1 (ℝ × ℝ) :=
      Set.piecewiseCover S (ehvfifPiecewiseSeg t v w) (fun _ ↦ 0)
    have hcov : (⋃ j : Fin N, S j) = Icc (t 0) (t (Fin.last N)) :=
      iUnion_Icc_eq_Icc ht.monotone
    have hover : ∀ ⦃i j : Fin N⦄ ⦃x : ℝ⦄, x ∈ S i → x ∈ S j →
        ehvfifPiecewiseSeg t v w i x = ehvfifPiecewiseSeg t v w j x :=
      fun _ _ _ hi hj ↦ ehvfifPiecewiseSeg_overlap ht v w hi hj
    have hcont_seg : ∀ j : Fin N, ContinuousOn (ehvfifPiecewiseSeg t v w j) (S j) := by
      intro j
      refine ((WithLp.prod_continuous_toLp 1 ℝ ℝ).comp ?_).continuousOn
      have hθ : Continuous (fun x : ℝ ↦ (x - t j.castSucc) / (t j.succ - t j.castSucc)) := by
        fun_prop
      exact Continuous.prodMk
        (((continuous_const.sub hθ).mul continuous_const).add (hθ.mul continuous_const))
        (((continuous_const.sub hθ).mul continuous_const).add (hθ.mul continuous_const))
    have hcont : ContinuousOn f (Icc (t 0) (t (Fin.last N))) := by
      rw [← hcov]
      exact Set.continuousOn_piecewiseCover_iUnion (fun _ ↦ isClosed_Icc) hover hcont_seg
    refine ⟨⟨⟨fun x ↦ f x.1, hcont.domRestrict⟩, fun k _ ↦ ?_⟩⟩
    change f (t k) = WithLp.toLp 1 (v k, w k)
    refine k.lastCases ?_ fun i ↦ ?_
    · let iLast : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩
      have hi_succ : iLast.succ = Fin.last N := Fin.ext (Nat.sub_add_cancel (NeZero.pos N))
      have hmem : t (Fin.last N) ∈ S iLast := by
        rw [← hi_succ]
        exact ⟨(ht iLast.castSucc_lt_succ).le, le_rfl⟩
      dsimp only [f]
      rw [Set.piecewiseCover_of_mem hover hmem, ← hi_succ, ehvfifPiecewiseSeg_succ ht v w iLast]
    · have hmem : t i.castSucc ∈ S i := ⟨le_rfl, (ht i.castSucc_lt_succ).le⟩
      dsimp only [f]
      rw [Set.piecewiseCover_of_mem hover hmem, ehvfifPiecewiseSeg_castSucc]

/-- Nonemptiness of `ehvfifEndpointSpace t v w` for strictly increasing nodes $t$. -/
theorem nonempty_ehvfifEndpointSpace {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (v w : Fin (N + 1) → ℝ) : Nonempty (ehvfifEndpointSpace t v w) :=
  let ⟨h⟩ := nonempty_ehvfifInterpSpace ht v w
  ⟨⟨h.1, ehvfifInterpSpace_subset_endpointSpace t v w h.2⟩⟩

end FunctionSpaces

section ReadBajraktarevicOperator

open Set

variable {N : ℕ}

/-- Extension of $h \in C([t_0, t_N], \mathbb{R}^2)$ to $\mathbb{R} \to \mathbb{R}^2$ by $0$
outside $[t_0, t_N]$. -/
noncomputable def ehvfifExtend (t : Fin (N + 1) → ℝ)
    (h : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))) (x : ℝ) : WithLp 1 (ℝ × ℝ) :=
  @dite (WithLp 1 (ℝ × ℝ)) (x ∈ Set.Icc (t 0) (t (Fin.last N)))
    (Classical.propDecidable _) (fun hx ↦ h ⟨x, hx⟩) (fun _ ↦ 0)

/-- Definitional unfolding of `ehvfifExtend`. -/
lemma ehvfifExtend_def (t : Fin (N + 1) → ℝ)
    (h : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))) (x : ℝ) :
    ehvfifExtend t h x =
      @dite (WithLp 1 (ℝ × ℝ)) (x ∈ Set.Icc (t 0) (t (Fin.last N)))
        (Classical.propDecidable _) (fun hx ↦ h ⟨x, hx⟩) (fun _ ↦ 0) :=
  rfl

@[simp]
lemma ehvfifExtend_of_mem (t : Fin (N + 1) → ℝ)
    (h : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))) {x : ℝ}
    (hx : x ∈ Set.Icc (t 0) (t (Fin.last N))) :
    ehvfifExtend t h x = h ⟨x, hx⟩ := by
  dsimp only [ehvfifExtend]
  exact dite_eq_left hx

@[simp]
lemma ehvfifExtend_of_notMem (t : Fin (N + 1) → ℝ)
    (h : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))) {x : ℝ}
    (hx : x ∉ Set.Icc (t 0) (t (Fin.last N))) :
    ehvfifExtend t h x = 0 := by
  dsimp only [ehvfifExtend]
  exact dite_eq_right hx

/-- On $[t_0, t_N]$, `ehvfifExtend t h` is continuous. -/
lemma continuousOn_ehvfifExtend (t : Fin (N + 1) → ℝ)
    (h : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))) :
    ContinuousOn (ehvfifExtend t h) (Set.Icc (t 0) (t (Fin.last N))) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h_eq : (Set.Icc (t 0) (t (Fin.last N))).domRestrict (ehvfifExtend t h) = fun x ↦ h x :=
    funext fun x ↦ ehvfifExtend_of_mem t h x.2
  exact h_eq ▸ h.continuous

/-- Raw Read–Bajraktarević operator on $\mathbb{R} \to \mathrm{WithLp}\,1\,(\mathbb{R} \times
\mathbb{R})$ gluing the local branches $x \mapsto F_j(L_j^{-1}(x), h(L_j^{-1}(x)))$ across
$[t_j, t_{j+1}]$ via `Set.piecewiseCover`. -/
noncomputable def ehvfifRBFun (t : Fin (N + 1) → ℝ) (b c d e s r p q : Fin N → ℝ → ℝ)
    (h : ℝ → WithLp 1 (ℝ × ℝ)) (x : ℝ) : WithLp 1 (ℝ × ℝ) :=
  Set.piecewiseCover (fun j : Fin N ↦ Set.Icc (t j.castSucc) (t j.succ))
    (fun j x ↦ ehvfifVerticalMap b c d e s r p q j (fifSubInvMap t j x) (h (fifSubInvMap t j x)))
    h x

/-- Definitional unfolding of `ehvfifRBFun` as a function. -/
lemma ehvfifRBFun_def (t : Fin (N + 1) → ℝ) (b c d e s r p q : Fin N → ℝ → ℝ)
    (h : ℝ → WithLp 1 (ℝ × ℝ)) :
    ehvfifRBFun t b c d e s r p q h =
      Set.piecewiseCover (fun j : Fin N ↦ Set.Icc (t j.castSucc) (t j.succ))
        (fun j x ↦ ehvfifVerticalMap b c d e s r p q j (fifSubInvMap t j x)
          (h (fifSubInvMap t j x))) h :=
  rfl

lemma ehvfifRBFun_apply (t : Fin (N + 1) → ℝ) (b c d e s r p q : Fin N → ℝ → ℝ)
    (h : ℝ → WithLp 1 (ℝ × ℝ)) (x : ℝ) :
    ehvfifRBFun t b c d e s r p q h x =
      Set.piecewiseCover (fun j : Fin N ↦ Set.Icc (t j.castSucc) (t j.succ))
        (fun j x ↦ ehvfifVerticalMap b c d e s r p q j (fifSubInvMap t j x)
          (h (fifSubInvMap t j x))) h x :=
  rfl

private lemma ehvfifRBBranch_castSucc {t v w : Fin (N + 1) → ℝ}
    {b c d e s r p q : Fin N → ℝ → ℝ} (hjoin : IsEHVFIFJoined t v w b c d e s r p q)
    {h : ℝ → WithLp 1 (ℝ × ℝ)} (h0 : h (t 0) = WithLp.toLp 1 (v 0, w 0)) (j : Fin N) :
    ehvfifVerticalMap b c d e s r p q j (fifSubInvMap t j (t j.castSucc))
        (h (fifSubInvMap t j (t j.castSucc))) =
      WithLp.toLp 1 (v j.castSucc, w j.castSucc) := by
  rw [fifSubInvMap_castSucc, h0]
  exact hjoin.left_eq j

private lemma ehvfifRBBranch_succ {t v w : Fin (N + 1) → ℝ}
    {b c d e s r p q : Fin N → ℝ → ℝ} (ht : StrictMono t)
    (hjoin : IsEHVFIFJoined t v w b c d e s r p q) {h : ℝ → WithLp 1 (ℝ × ℝ)}
    (hN : h (t (Fin.last N)) = WithLp.toLp 1 (v (Fin.last N), w (Fin.last N))) (j : Fin N) :
    ehvfifVerticalMap b c d e s r p q j (fifSubInvMap t j (t j.succ))
        (h (fifSubInvMap t j (t j.succ))) =
      WithLp.toLp 1 (v j.succ, w j.succ) := by
  rw [fifSubInvMap_succ ht j, hN]
  exact hjoin.right_eq j

/-- Pairwise overlap agreement of Read–Bajraktarević branches on
$[t_i, t_{i+1}] \cap [t_j, t_{j+1}]$ under `StrictMono t`, `IsEHVFIFJoined`, and the
endpoint conditions at $t_0$ and $t_N$. -/
theorem ehvfifRBFun_branch_overlap {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ}
    (ht : StrictMono t) (hjoin : IsEHVFIFJoined t v w b c d e s r p q)
    {h : ℝ → WithLp 1 (ℝ × ℝ)} (h0 : h (t 0) = WithLp.toLp 1 (v 0, w 0))
    (hN : h (t (Fin.last N)) = WithLp.toLp 1 (v (Fin.last N), w (Fin.last N)))
    {i j : Fin N} {x : ℝ} (hi : x ∈ Icc (t i.castSucc) (t i.succ))
    (hj : x ∈ Icc (t j.castSucc) (t j.succ)) :
    ehvfifVerticalMap b c d e s r p q i (fifSubInvMap t i x) (h (fifSubInvMap t i x)) =
      ehvfifVerticalMap b c d e s r p q j (fifSubInvMap t j x) (h (fifSubInvMap t j x)) := by
  have hlt : ∀ {a b' : Fin N}, a < b' → x ∈ Icc (t a.castSucc) (t a.succ) →
      x ∈ Icc (t b'.castSucc) (t b'.succ) →
      ehvfifVerticalMap b c d e s r p q a (fifSubInvMap t a x) (h (fifSubInvMap t a x)) =
        ehvfifVerticalMap b c d e s r p q b' (fifSubInvMap t b' x) (h (fifSubInvMap t b' x)) := by
    intro a b' hab ha hb
    have hle : t a.succ ≤ t b'.castSucc := ht.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact hab
    have hxa : x = t a.succ := le_antisymm ha.2 (hle.trans hb.1)
    have hxb : x = t b'.castSucc := le_antisymm (ha.2.trans hle) hb.1
    rw [hxa, ehvfifRBBranch_succ ht hjoin hN a, ht.injective (hxa.symm.trans hxb), ← hxb, hxb,
      ehvfifRBBranch_castSucc hjoin h0 b']
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij hi hj
  · rfl
  · exact (hlt hji hj hi).symm

/-- On $[t_j, t_{j+1}]$, `ehvfifRBFun` evaluates to the $j$-th branch under
`StrictMono t`, `IsEHVFIFJoined`, and the endpoint conditions at $t_0$ and $t_N$. -/
theorem ehvfifRBFun_eq_branch {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ}
    (ht : StrictMono t) (hjoin : IsEHVFIFJoined t v w b c d e s r p q)
    {h : ℝ → WithLp 1 (ℝ × ℝ)} (h0 : h (t 0) = WithLp.toLp 1 (v 0, w 0))
    (hN : h (t (Fin.last N)) = WithLp.toLp 1 (v (Fin.last N), w (Fin.last N)))
    {j : Fin N} {x : ℝ} (hx : x ∈ Icc (t j.castSucc) (t j.succ)) :
    ehvfifRBFun t b c d e s r p q h x =
      ehvfifVerticalMap b c d e s r p q j (fifSubInvMap t j x) (h (fifSubInvMap t j x)) := by
  rw [ehvfifRBFun_apply]
  exact Set.piecewiseCover_of_mem
    (fun _ _ _ hi hj ↦ ehvfifRBFun_branch_overlap ht hjoin h0 hN hi hj) hx

/-- Evaluating `ehvfifRBFun` at $L_j(u)$ for $u \in [t_0, t_N]$ yields $F_j(u, h(u))$
under `StrictMono t`, `IsEHVFIFJoined`, and the endpoint conditions at $t_0$ and
$t_N$. -/
theorem ehvfifRBFun_fifSubMap {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ}
    (ht : StrictMono t) (hjoin : IsEHVFIFJoined t v w b c d e s r p q)
    {h : ℝ → WithLp 1 (ℝ × ℝ)} (h0 : h (t 0) = WithLp.toLp 1 (v 0, w 0))
    (hN : h (t (Fin.last N)) = WithLp.toLp 1 (v (Fin.last N), w (Fin.last N)))
    (j : Fin N) {u : ℝ} (hu : u ∈ Icc (t 0) (t (Fin.last N))) :
    ehvfifRBFun t b c d e s r p q h (fifSubMap t j u) =
      ehvfifVerticalMap b c d e s r p q j u (h u) := by
  have hmem : fifSubMap t j u ∈ Icc (t j.castSucc) (t j.succ) :=
    image_fifSubMap_Icc ht j ▸ mem_image_of_mem (fifSubMap t j) hu
  rw [ehvfifRBFun_eq_branch ht hjoin h0 hN hmem, fifSubInvMap_fifSubMap ht j u]

/-- Node interpolation: for $N \ge 1$, `ehvfifRBFun` maps $t_k$ to $(v_k, w_k)$ for
every $k \in \mathrm{Fin}\,(N + 1)$. -/
theorem ehvfifRBFun_node [NeZero N] {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ}
    (ht : StrictMono t) (hjoin : IsEHVFIFJoined t v w b c d e s r p q)
    {h : ℝ → WithLp 1 (ℝ × ℝ)} (h0 : h (t 0) = WithLp.toLp 1 (v 0, w 0))
    (hN : h (t (Fin.last N)) = WithLp.toLp 1 (v (Fin.last N), w (Fin.last N)))
    (k : Fin (N + 1)) :
    ehvfifRBFun t b c d e s r p q h (t k) = WithLp.toLp 1 (v k, w k) := by
  refine k.lastCases ?_ fun i ↦ ?_
  · let iLast : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩
    have hi_succ : iLast.succ = Fin.last N := Fin.ext (Nat.sub_add_cancel (NeZero.pos N))
    have hmem : t (Fin.last N) ∈ Icc (t iLast.castSucc) (t iLast.succ) := by
      rw [← hi_succ]
      exact ⟨(ht iLast.castSucc_lt_succ).le, le_rfl⟩
    rw [ehvfifRBFun_eq_branch ht hjoin h0 hN hmem, ← hi_succ,
      ehvfifRBBranch_succ ht hjoin hN iLast]
  · rw [ehvfifRBFun_eq_branch ht hjoin h0 hN ⟨le_rfl, (ht i.castSucc_lt_succ).le⟩,
      ehvfifRBBranch_castSucc hjoin h0 i]

/-- Continuity of `ehvfifRBFun` on $[t_0, t_N]$ when $N \ge 1$, `StrictMono t`,
`IsEHVFIFJoined`, $b_j, c_j, d_j, e_j, p_j, q_j$ and $h$ are continuous on $[t_0, t_N]$,
$s_j, r_j$ are continuous, and $h$ satisfies the endpoint conditions. -/
theorem continuousOn_ehvfifRBFun [NeZero N] {t v w : Fin (N + 1) → ℝ}
    {b c d e s r p q : Fin N → ℝ → ℝ} (ht : StrictMono t)
    (hb : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last N))))
    (hc : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last N))))
    (hd : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last N))))
    (he : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last N))))
    (hs : ∀ j, Continuous (s j)) (hr : ∀ j, Continuous (r j))
    (hp : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last N))))
    (hq : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last N))))
    (hjoin : IsEHVFIFJoined t v w b c d e s r p q)
    {h : ℝ → WithLp 1 (ℝ × ℝ)} (hh_cont : ContinuousOn h (Icc (t 0) (t (Fin.last N))))
    (h0 : h (t 0) = WithLp.toLp 1 (v 0, w 0))
    (hN : h (t (Fin.last N)) = WithLp.toLp 1 (v (Fin.last N), w (Fin.last N))) :
    ContinuousOn (ehvfifRBFun t b c d e s r p q h) (Icc (t 0) (t (Fin.last N))) := by
  rw [ehvfifRBFun_def, ← iUnion_Icc_eq_Icc ht.monotone]
  refine Set.continuousOn_piecewiseCover_iUnion (fun _ ↦ isClosed_Icc)
    (fun _ _ _ hi hj ↦ ehvfifRBFun_branch_overlap ht hjoin h0 hN hi hj) fun j ↦ ?_
  have hmaps : MapsTo (fifSubInvMap t j) (Icc (t j.castSucc) (t j.succ))
      (Icc (t 0) (t (Fin.last N))) := fifSubInvMap_mapsTo_Icc ht j
  have hinv_cont : ContinuousOn (fifSubInvMap t j) (Icc (t j.castSucc) (t j.succ)) :=
    (continuous_fifSubInvMap t j).continuousOn
  exact continuousOn_ehvfifVerticalMap_comp (hb j) (hc j) (hd j) (he j) (hs j) (hr j)
    (hp j) (hq j) hinv_cont hmaps (hh_cont.comp hinv_cont hmaps)

/-- On $[t_0, t_N]$, `ehvfifExtend t h` evaluates to $(v_0, w_0)$ at $t_0$ when
$h \in C_e(I)$ and `StrictMono t`. -/
lemma ehvfifExtend_zero_of_mem {t v w : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (h : ehvfifEndpointSpace t v w) :
    ehvfifExtend t h.1 (t 0) = WithLp.toLp 1 (v 0, w 0) := by
  have hx0 : t 0 ∈ Icc (t 0) (t (Fin.last N)) :=
    left_mem_Icc.mpr (ht.monotone (Fin.zero_le _))
  rw [ehvfifExtend_of_mem t h.1 hx0]
  exact h.2.1 hx0

/-- On $[t_0, t_N]$, `ehvfifExtend t h` evaluates to $(v_N, w_N)$ at $t_N$ when
$h \in C_e(I)$ and `StrictMono t`. -/
lemma ehvfifExtend_last_of_mem {t v w : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (h : ehvfifEndpointSpace t v w) :
    ehvfifExtend t h.1 (t (Fin.last N)) = WithLp.toLp 1 (v (Fin.last N), w (Fin.last N)) := by
  have hxN : t (Fin.last N) ∈ Icc (t 0) (t (Fin.last N)) :=
    right_mem_Icc.mpr (ht.monotone (Fin.zero_le _))
  rw [ehvfifExtend_of_mem t h.1 hxN]
  exact h.2.2 hxN

section BundledRBOp

variable [NeZero N] {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ}
  (ht : StrictMono t)
  (hb : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last N))))
  (hc : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last N))))
  (hd : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last N))))
  (he : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last N))))
  (hs : ∀ j, Continuous (s j)) (hr : ∀ j, Continuous (r j))
  (hp : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last N))))
  (hq : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last N))))
  (hjoin : IsEHVFIFJoined t v w b c d e s r p q)

/-- Read–Bajraktarević operator $\mathcal{R} : C_e(I) \to C(I)$ mapping an endpoint-interpolating
continuous path $h$ to the glued continuous path $t \mapsto F_j(L_j^{-1}(t), h(L_j^{-1}(t)))$ on
each subinterval $I_j$. -/
noncomputable def ehvfifRBOp (h : ehvfifEndpointSpace t v w) :
    C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)) :=
  ⟨fun x ↦ ehvfifRBFun t b c d e s r p q (ehvfifExtend t h.1) x.1,
    (continuousOn_ehvfifRBFun ht hb hc hd he hs hr hp hq hjoin
      (continuousOn_ehvfifExtend t h.1)
      (ehvfifExtend_zero_of_mem ht h) (ehvfifExtend_last_of_mem ht h)).domRestrict⟩

/-- Definitional unfolding of `ehvfifRBOp`. -/
lemma ehvfifRBOp_def (h : ehvfifEndpointSpace t v w) :
    ehvfifRBOp ht hb hc hd he hs hr hp hq hjoin h =
      ⟨fun x ↦ ehvfifRBFun t b c d e s r p q (ehvfifExtend t h.1) x.1,
        (continuousOn_ehvfifRBFun ht hb hc hd he hs hr hp hq hjoin
          (continuousOn_ehvfifExtend t h.1)
          (ehvfifExtend_zero_of_mem ht h) (ehvfifExtend_last_of_mem ht h)).domRestrict⟩ :=
  rfl

@[simp, grind =]
lemma ehvfifRBOp_apply (h : ehvfifEndpointSpace t v w) (x : Set.Icc (t 0) (t (Fin.last N))) :
    ehvfifRBOp ht hb hc hd he hs hr hp hq hjoin h x =
      ehvfifRBFun t b c d e s r p q (ehvfifExtend t h.1) x.1 :=
  rfl

/-- Branch evaluation of `ehvfifRBOp` on $I_j = [t_j, t_{j+1}]$. -/
theorem ehvfifRBOp_eq_branch (h : ehvfifEndpointSpace t v w) {j : Fin N}
    {x : Set.Icc (t 0) (t (Fin.last N))} (hx : x.1 ∈ Icc (t j.castSucc) (t j.succ)) :
    ehvfifRBOp ht hb hc hd he hs hr hp hq hjoin h x =
      ehvfifVerticalMap b c d e s r p q j (fifSubInvMap t j x.1)
        (h.1 ⟨fifSubInvMap t j x.1, fifSubInvMap_mapsTo_Icc ht j hx⟩) := by
  rw [ehvfifRBOp_apply,
    ehvfifRBFun_eq_branch ht hjoin (ehvfifExtend_zero_of_mem ht h)
      (ehvfifExtend_last_of_mem ht h) hx,
    ehvfifExtend_of_mem t h.1 (fifSubInvMap_mapsTo_Icc ht j hx)]

/-- Node interpolation property of `ehvfifRBOp`: for every $k \in \mathrm{Fin}\,(N + 1)$,
$(\mathcal{R}h)(t_k) = (v_k, w_k)$. -/
theorem ehvfifRBOp_node (h : ehvfifEndpointSpace t v w) (k : Fin (N + 1))
    (hk : t k ∈ Icc (t 0) (t (Fin.last N))) :
    ehvfifRBOp ht hb hc hd he hs hr hp hq hjoin h ⟨t k, hk⟩ = WithLp.toLp 1 (v k, w k) := by
  rw [ehvfifRBOp_apply]
  exact ehvfifRBFun_node ht hjoin (ehvfifExtend_zero_of_mem ht h)
    (ehvfifExtend_last_of_mem ht h) k

/-- For any $h \in C_e(I)$, the Read–Bajraktarević image $\mathcal{R}h$ belongs to the
node-interpolating space $C_d(I)$. -/
theorem ehvfifRBOp_mem_interpSpace (h : ehvfifEndpointSpace t v w) :
    ehvfifRBOp ht hb hc hd he hs hr hp hq hjoin h ∈ ehvfifInterpSpace t v w :=
  fun k hk ↦ ehvfifRBOp_node ht hb hc hd he hs hr hp hq hjoin h k hk

/-- For any $h \in C_e(I)$, $\mathcal{R}h$ belongs to $C_e(I)$. -/
theorem ehvfifRBOp_mem_endpointSpace (h : ehvfifEndpointSpace t v w) :
    ehvfifRBOp ht hb hc hd he hs hr hp hq hjoin h ∈ ehvfifEndpointSpace t v w :=
  ehvfifInterpSpace_subset_endpointSpace t v w
    (ehvfifRBOp_mem_interpSpace ht hb hc hd he hs hr hp hq hjoin h)

end BundledRBOp

end ReadBajraktarevicOperator

section SetupWitnesses

open Set

/-- Concrete two-subinterval ($N = 2$) witness on $[0, 2]$ exhibiting strict column boundedness,
nonvanishing column boundedness, Edelstein contractivity of $s_j, r_j$, join-up via
`ehvfifJoinP` and `ehvfifJoinQ`, nonemptiness of $C_e(I)$, and membership of
the Read–Bajraktarević image in $C_d(I)$. -/
theorem exists_ehvfifSetup_witness :
    ∃ (t v w : Fin 3 → ℝ) (b c d e s r p q : Fin 2 → ℝ → ℝ)
      (ht : StrictMono t)
      (hb : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last 2))))
      (hc : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last 2))))
      (hd : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last 2))))
      (he : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last 2))))
      (hs : ∀ j, Continuous (s j)) (hr : ∀ j, Continuous (r j))
      (hp : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last 2))))
      (hq : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last 2))))
      (hjoin : IsEHVFIFJoined t v w b c d e s r p q),
      IsStrictColumnBounded (Icc (t 0) (t (Fin.last 2))) b c d e ∧
      IsNonvanishingColumnBounded (Icc (t 0) (t (Fin.last 2))) b c d e ∧
      (∀ j : Fin 2, IsEdelsteinContractive (s j) ∧ IsEdelsteinContractive (r j)) ∧
      ∃ h : ehvfifEndpointSpace t v w,
        ehvfifRBOp ht hb hc hd he hs hr hp hq hjoin h ∈ ehvfifInterpSpace t v w := by
  let t : Fin 3 → ℝ := fun k ↦ (k : ℝ)
  let v : Fin 3 → ℝ := fun k ↦ (k : ℝ)
  let w : Fin 3 → ℝ := fun k ↦ (k : ℝ)
  let b : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1 / 4
  let c : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1 / 4
  let d : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1 / 4
  let e : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1 / 4
  let s : Fin 2 → ℝ → ℝ := fun _ x ↦ x / 2
  let r : Fin 2 → ℝ → ℝ := fun _ x ↦ x / 2
  let p := ehvfifJoinP t v w b c s r
  let q := ehvfifJoinQ t v w d e s r
  have ht : StrictMono t := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  have hI_compact : IsCompact (Icc (t 0) (t (Fin.last 2))) := isCompact_Icc
  have hI_ne : (Icc (t 0) (t (Fin.last 2))).Nonempty :=
    ⟨t 0, left_mem_Icc.mpr (ht.monotone (Fin.zero_le _))⟩
  have hb_cont : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last 2))) := fun _ ↦ continuousOn_const
  have hc_cont : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last 2))) := fun _ ↦ continuousOn_const
  have hd_cont : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last 2))) := fun _ ↦ continuousOn_const
  have he_cont : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last 2))) := fun _ ↦ continuousOn_const
  have hs_cont : ∀ j, Continuous (s j) := fun _ ↦ continuous_id.div_const 2
  have hr_cont : ∀ j, Continuous (r j) := fun _ ↦ continuous_id.div_const 2
  have hp_cont : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last 2))) := fun j ↦
    (continuous_ehvfifJoinP t v w b c s r j).continuousOn
  have hq_cont : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last 2))) := fun j ↦
    (continuous_ehvfifJoinQ t v w d e s r j).continuousOn
  have hjoin := isEHVFIFJoined_ehvfifJoin ht v w b c d e s r
  have hsup_quarter : ∀ (g : ℝ → ℝ), (∀ x, g x = 1 / 4) →
      supNormOn (Icc (t 0) (t (Fin.last 2))) g ≤ 1 / 4 := fun g hg ↦
    (supNormOn_le_iff hI_compact hI_ne
      (by simpa only [funext hg] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 / 4 : ℝ))
          (Icc (t 0) (t (Fin.last 2)))))).mpr
      fun x _ ↦ by rw [hg x]; norm_num
  have hstrict : IsStrictColumnBounded (Icc (t 0) (t (Fin.last 2))) b c d e := by
    intro j
    have hb_le : supNormOn (Icc (t 0) (t (Fin.last 2))) (b j) ≤ 1 / 4 :=
      hsup_quarter _ (fun _ ↦ rfl)
    have hc_le : supNormOn (Icc (t 0) (t (Fin.last 2))) (c j) ≤ 1 / 4 :=
      hsup_quarter _ (fun _ ↦ rfl)
    have hd_le : supNormOn (Icc (t 0) (t (Fin.last 2))) (d j) ≤ 1 / 4 :=
      hsup_quarter _ (fun _ ↦ rfl)
    have he_le : supNormOn (Icc (t 0) (t (Fin.last 2))) (e j) ≤ 1 / 4 :=
      hsup_quarter _ (fun _ ↦ rfl)
    exact ⟨by linarith, by linarith⟩
  have hnonvan : IsNonvanishingColumnBounded (Icc (t 0) (t (Fin.last 2))) b c d e := by
    intro j
    refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · dsimp only [b, c, d, e]; norm_num
    · dsimp only [b, c, d, e]; exact ⟨Or.inl (by norm_num), Or.inl (by norm_num)⟩
  obtain ⟨h₀⟩ := nonempty_ehvfifEndpointSpace ht v w
  refine ⟨t, v, w, b, c, d, e, s, r, p, q, ht, hb_cont, hc_cont, hd_cont, he_cont,
    hs_cont, hr_cont, hp_cont, hq_cont, hjoin, hstrict, hnonvan,
    fun _ ↦ ⟨isEdelsteinContractive_half, isEdelsteinContractive_half⟩, h₀,
    ehvfifRBOp_mem_interpSpace ht hb_cont hc_cont hd_cont he_cont hs_cont hr_cont hp_cont hq_cont
      hjoin h₀⟩

/-- Separation check for $N = 1$: when $N = 1$ and $t_0 < t_1$, `Dynamics.fifSubMap t 0` equals
the identity on $\mathbb{R}$, hence is not a strict contraction on $\mathbb{R}$ and not Edelstein
contractive. -/
theorem not_isEdelsteinContractive_fifSubMap_one {t : Fin 2 → ℝ} (ht : StrictMono t) (j : Fin 1) :
    ¬ IsEdelsteinContractive (fifSubMap t j) := by
  rw [fifSubMap_eq_id_of_one ht j]
  exact not_isEdelsteinContractive_id

end SetupWitnesses

end Papers.arxiv_2601_15658

end
