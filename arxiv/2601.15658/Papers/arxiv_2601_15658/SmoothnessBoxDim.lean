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

public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2601_15658.Preliminaries
public import Papers.arxiv_2601_15658.Setup
public import Papers.arxiv_2601_15658.WeightedIFS
public import Papers.arxiv_2601_15658.Construction

/-!
# Smoothness and Box-Counting Dimension of the Edelstein Hidden Variable FIF

Formalization of Section 4 (, lines 182–188) and Section 5
(, lines 189–193) of Aiswarya T and Srijanani Anurag Prasad,
*Construction and Box-counting Dimension of the Edelstein Hidden Variable Fractal Interpolation
Function* (`arXiv:2601.15658v1`).

We establish:
1. First-component extraction (`Papers.arxiv_2601_15658.ehvfifFirstComp`) for continuous
   Manhattan-plane paths on $I = [t_0, t_N]$, together with the Read–Bajraktarević functional
   equation satisfied by any fixed point of `Papers.arxiv_2601_15658.ehvfifRBOp`
   (`Papers.arxiv_2601_15658.ehvfifRBOp_fixedPt_fifSubMap`).
2. Quantitative and qualitative Hölder regularity on $I = [t_0, t_N]$ for solutions of the
   Read–Bajraktarević functional equation and fixed points of
   `Papers.arxiv_2601_15658.ehvfifRBOp` under strict column-sum bounds
   `Papers.arxiv_2601_15658.IsStrictColumnBounded`:
   - `Papers.arxiv_2601_15658.holderOnWith_of_ehvfifFunctionalEq`: explicit `HolderOnWith`
     regularity for any exponent $\alpha \in (0, 1]$ satisfying
     $\|b_j\|_\infty + \|d_j\|_\infty < a_j^\alpha$ and
     $\|c_j\|_\infty + \|e_j\|_\infty < a_j^\alpha$ across all branches $j$.
   - `Papers.arxiv_2601_15658.exists_holder_exponent_of_isStrictColumnBounded`: existence of
     $\alpha \in (0, 1]$ meeting the branchwise scaling threshold whenever
     `Papers.arxiv_2601_15658.IsStrictColumnBounded` holds.
   - `Papers.arxiv_2601_15658.exists_holder_ehvfifFirstComp_of_isFixedPt` and
     `Papers.arxiv_2601_15658.exists_holder_ehvfifFunction`: sharp $\le$ Hölder bound on all
     pairs $x, x' \in I$ alongside the strict $<$ Hölder bound on all distinct pairs $x \ne x'$ in
     $I$, both for general fixed points of `Papers.arxiv_2601_15658.ehvfifRBOp` and directly for
     the constructed EHVFIF `Papers.arxiv_2601_15658.ehvfifFunction` /
     `Papers.arxiv_2601_15658.ehvfifRealFun`.
   - `Papers.arxiv_2601_15658.not_forall_lt_holder_diag`: diagonal obstruction showing that the
     literal strict inequality $|g(t) - g(t')| < K |t - t'|^\alpha$ fails at $t = t'$ for
     $\alpha > 0$.
3. Upper box-counting dimension bounds $\overline{\dim}_{\mathrm{B}}(G(f_1)) \le 2 - \alpha$ for
   graphs of $\alpha$-Hölder functions ($\alpha \in (0, 1]$) on compact intervals, in both the
   metric formulation (`Papers.arxiv_2601_15658.realUpperBoxDim_graphOn_Icc_le`) and the
   $\varepsilon$-mesh square formulation
   (`Papers.arxiv_2601_15658.meshUpperBoxDim_planarGraphVec_Icc_le`), specialized to EHVFIF fixed
   points (`Papers.arxiv_2601_15658.meshUpperBoxDim_ehvfifFirstComp_le`,
   `Papers.arxiv_2601_15658.realUpperBoxDim_ehvfifFirstComp_le`,
   `Papers.arxiv_2601_15658.exists_holder_and_meshUpperBoxDim_ehvfifFirstComp`) and directly to
   the constructed `Papers.arxiv_2601_15658.ehvfifFunction` /
   `Papers.arxiv_2601_15658.ehvfifRealFun`
   (`Papers.arxiv_2601_15658.meshUpperBoxDim_ehvfifRealFun_le`,
   `Papers.arxiv_2601_15658.exists_holder_and_meshUpperBoxDim_ehvfifFunction`), together with
   concrete non-Banach nonlinear witnesses in both the strict ($< 1$) and critical ($= 1$)
   column-sum regimes.

## Main declarations

- `Papers.arxiv_2601_15658.ehvfifFirstComp`, `Papers.arxiv_2601_15658.ehvfifFirstComp_def`,
  `Papers.arxiv_2601_15658.ehvfifFirstComp_of_mem`,
  `Papers.arxiv_2601_15658.ehvfifFirstComp_of_notMem`,
  `Papers.arxiv_2601_15658.continuousOn_ehvfifFirstComp`,
  `Papers.arxiv_2601_15658.ehvfifFirstComp_node`,
  `Papers.arxiv_2601_15658.ehvfifRBOp_fixedPt_fifSubMap`: first-component EHVFIF projection and
  fixed-point functional equation.
- `Papers.arxiv_2601_15658.holderOnWith_of_ehvfifFunctionalEq`,
  `Papers.arxiv_2601_15658.exists_holder_exponent_of_isStrictColumnBounded`,
  `Papers.arxiv_2601_15658.exists_holder_ehvfifFirstComp_of_isFixedPt`,
  `Papers.arxiv_2601_15658.exists_holder_ehvfifFunction`,
  `Papers.arxiv_2601_15658.not_forall_lt_holder_diag`: quantitative and existential Hölder
  smoothness for EHVFIF fixed points, `Papers.arxiv_2601_15658.ehvfifFunction`, and diagonal
  strict-inequality check.
- `Papers.arxiv_2601_15658.hasFiniteUpperBoxDim_graphOn_Icc_of_holder`,
  `Papers.arxiv_2601_15658.realUpperBoxDim_graphOn_Icc_le`,
  `Papers.arxiv_2601_15658.meshUpperBoxDim_planarGraphVec_Icc_le`,
  `Papers.arxiv_2601_15658.meshUpperBoxDim_planarGraphVec_Icc_le_of_strict_holder`,
  `Papers.arxiv_2601_15658.exists_holder_not_meshUpperBoxDim_le_two_sub_of_one_lt`,
  `Papers.arxiv_2601_15658.meshUpperBoxDim_ehvfifFirstComp_le`,
  `Papers.arxiv_2601_15658.meshUpperBoxDim_ehvfifFirstComp_le_of_strict_holder`,
  `Papers.arxiv_2601_15658.realUpperBoxDim_ehvfifFirstComp_le`,
  `Papers.arxiv_2601_15658.exists_holder_and_meshUpperBoxDim_ehvfifFirstComp`,
  `Papers.arxiv_2601_15658.meshUpperBoxDim_ehvfifRealFun_le`,
  `Papers.arxiv_2601_15658.exists_holder_and_meshUpperBoxDim_ehvfifFunction`,
  `Papers.arxiv_2601_15658.exists_nonconstant_ehvfif_smoothness_boxDim_witness`,
  `Papers.arxiv_2601_15658.exists_nonlinear_nonBanach_ehvfif_witness`,
  `Papers.arxiv_2601_15658.exists_critical_weakColumnBounded_ehvfif_witness`: planar Hölder graph
  upper box-counting dimension bounds $\le 2 - \alpha$, sharpness of $\alpha \le 1$, direct EHVFIF
  corollaries, and non-Banach nonlinear witnesses.

## Source correspondence

- `main.tex` (`arXiv:2601.15658v1`):
  - Definition 6 (lines 179–181): `Papers.arxiv_2601_15658.ehvfifFirstComp`,
    `Papers.arxiv_2601_15658.ehvfifFirstComp_node`,
    `Papers.arxiv_2601_15658.exists_nonlinear_nonBanach_ehvfif_witness`,
    `Papers.arxiv_2601_15658.exists_critical_weakColumnBounded_ehvfif_witness`.
  - Section 4 (, lines 182–188, , `\eqref{holderf_1}`):
    `Papers.arxiv_2601_15658.holderOnWith_of_ehvfifFunctionalEq`,
    `Papers.arxiv_2601_15658.exists_holder_exponent_of_isStrictColumnBounded`,
    `Papers.arxiv_2601_15658.exists_holder_ehvfifFirstComp_of_isFixedPt`,
    `Papers.arxiv_2601_15658.exists_holder_ehvfifFunction`,
    `Papers.arxiv_2601_15658.not_forall_lt_holder_diag`.
  - Section 5 (, lines 189–193):
    `Papers.arxiv_2601_15658.realUpperBoxDim_graphOn_Icc_le`,
    `Papers.arxiv_2601_15658.meshUpperBoxDim_planarGraphVec_Icc_le`,
    `Papers.arxiv_2601_15658.meshUpperBoxDim_planarGraphVec_Icc_le_of_strict_holder`,
    `Papers.arxiv_2601_15658.exists_holder_not_meshUpperBoxDim_le_two_sub_of_one_lt`,
    `Papers.arxiv_2601_15658.meshUpperBoxDim_ehvfifFirstComp_le`,
    `Papers.arxiv_2601_15658.meshUpperBoxDim_ehvfifFirstComp_le_of_strict_holder`,
    `Papers.arxiv_2601_15658.realUpperBoxDim_ehvfifFirstComp_le`,
    `Papers.arxiv_2601_15658.exists_holder_and_meshUpperBoxDim_ehvfifFirstComp`,
    `Papers.arxiv_2601_15658.meshUpperBoxDim_ehvfifRealFun_le`,
    `Papers.arxiv_2601_15658.exists_holder_and_meshUpperBoxDim_ehvfifFunction`.

## Formalization Notes

- In `arXiv:2601.15658v1`, Section 4, Equation `\eqref{holderf_1}` (line 186) writes the strict
  inequality $|f_1(t) - f_1(t')| < K |t - t'|^\alpha$ quantified over all $t, t' \in I$. At
  $t = t'$ with $\alpha > 0$, both $|f_1(t) - f_1(t)|$ and $K |t - t|^\alpha$ vanish, yielding
  $0 < 0$ (`Papers.arxiv_2601_15658.not_forall_lt_holder_diag`). In addition, the phrase
  "appropriate choices of entries in $D_j$" is made explicit via the strict column-sum condition
  `Papers.arxiv_2601_15658.IsStrictColumnBounded` ($\|b_j\|_\infty + \|d_j\|_\infty < 1$ and
  $\|c_j\|_\infty + \|e_j\|_\infty < 1$ for all $j$), under which
  `Papers.arxiv_2601_15658.exists_holder_ehvfifFirstComp_of_isFixedPt` establishes both the
  non-strict bound $|f_1(t) - f_1(t')| \le K |t - t'|^\alpha$ for all $t, t' \in I$ and the strict
  bound $|f_1(t) - f_1(t')| < K |t - t'|^\alpha$ for all distinct $t \ne t'$ in $I$, with
  $\alpha \in (0, 1]$.
-/

@[expose] public section

namespace Papers.arxiv_2601_15658

open Dynamics

section FirstComponentAndFixedPointEq

open Set

variable {N : ℕ}

/-- First scalar component $f_1 : \mathbb{R} \to \mathbb{R}$ of a continuous Manhattan-plane path
$f \in C([t_0, t_N], \mathrm{WithLp}\,1\,(\mathbb{R} \times \mathbb{R}))$, extended by $0$ outside
$[t_0, t_N]$ via `ehvfifExtend`. -/
noncomputable def ehvfifFirstComp (t : Fin (N + 1) → ℝ)
    (f : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))) (x : ℝ) : ℝ :=
  (ehvfifExtend t f x).fst

/-- Definitional equality for `ehvfifFirstComp`. -/
lemma ehvfifFirstComp_def (t : Fin (N + 1) → ℝ)
    (f : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))) (x : ℝ) :
    ehvfifFirstComp t f x = (ehvfifExtend t f x).fst :=
  rfl

@[simp, grind =]
lemma ehvfifFirstComp_of_mem (t : Fin (N + 1) → ℝ)
    (f : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)))
    {x : ℝ} (hx : x ∈ Set.Icc (t 0) (t (Fin.last N))) :
    ehvfifFirstComp t f x = (f ⟨x, hx⟩).fst := by
  rw [ehvfifFirstComp_def, ehvfifExtend_of_mem t f hx]

@[simp, grind =]
lemma ehvfifFirstComp_of_notMem (t : Fin (N + 1) → ℝ)
    (f : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ)))
    {x : ℝ} (hx : x ∉ Set.Icc (t 0) (t (Fin.last N))) :
    ehvfifFirstComp t f x = 0 := by
  rw [ehvfifFirstComp_def, ehvfifExtend_of_notMem t f hx, WithLp.zero_fst]

/-- Continuity of `ehvfifFirstComp t f` on $[t_0, t_N]$. -/
theorem continuousOn_ehvfifFirstComp (t : Fin (N + 1) → ℝ)
    (f : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))) :
    ContinuousOn (ehvfifFirstComp t f) (Set.Icc (t 0) (t (Fin.last N))) :=
  (WithLp.continuous_fst 1 ℝ ℝ).comp_continuousOn (continuousOn_ehvfifExtend t f)

/-- Node interpolation for `ehvfifFirstComp`: if $f \in C_d(I)$ and $t$ is monotone, then
$f_1(t_k) = v_k$ for all $k \in \mathrm{Fin}\,(N + 1)$. -/
theorem ehvfifFirstComp_node {t v w : Fin (N + 1) → ℝ} (ht : Monotone t)
    {f : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))}
    (hf : f ∈ ehvfifInterpSpace t v w) (k : Fin (N + 1)) :
    ehvfifFirstComp t f (t k) = v k := by
  have hk : t k ∈ Icc (t 0) (t (Fin.last N)) := ⟨ht (Fin.zero_le k), ht (Fin.le_last k)⟩
  rw [ehvfifFirstComp_of_mem t f hk, mem_ehvfifInterpSpace_iff.mp hf k hk, WithLp.toLp_fst]

/-- Any fixed point $f \in C_e(I)$ of `ehvfifRBOp` satisfies the Read–Bajraktarević
functional equation $f(L_j(x)) = F_j(x, f(x))$ for every $j \in \mathrm{Fin}\,N$ and
$x \in [t_0, t_N]$. -/
theorem ehvfifRBOp_fixedPt_fifSubMap [NeZero N] {t v w : Fin (N + 1) → ℝ}
    {b c d e s r p q : Fin N → ℝ → ℝ} (ht : StrictMono t)
    {hb : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last N)))}
    {hc : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last N)))}
    {hd : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last N)))}
    {he : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last N)))}
    {hs : ∀ j, Continuous (s j)} {hr : ∀ j, Continuous (r j)}
    {hp : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last N)))}
    {hq : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last N)))}
    (hjoin : IsEHVFIFJoined t v w b c d e s r p q) {f : ehvfifEndpointSpace t v w}
    (hfix : ehvfifRBOp ht hb hc hd he hs hr hp hq hjoin f = f.1)
    (j : Fin N) {x : ℝ} (hx : x ∈ Icc (t 0) (t (Fin.last N))) :
    ehvfifExtend t f.1 (fifSubMap t j x) =
      ehvfifVerticalMap b c d e s r p q j x (ehvfifExtend t f.1 x) := by
  have hsub_I : fifSubMap t j x ∈ Icc (t 0) (t (Fin.last N)) := fifSubMap_mapsTo_Icc ht j hx
  rw [ehvfifExtend_of_mem t f.1 hsub_I, ← DFunLike.congr_fun hfix ⟨fifSubMap t j x, hsub_I⟩,
    ehvfifRBOp_apply, ehvfifRBFun_fifSubMap ht hjoin (ehvfifExtend_zero_of_mem ht f)
      (ehvfifExtend_last_of_mem ht f) j hx]

end FirstComponentAndFixedPointEq

/-! ### Hölder Smoothness of Read–Bajraktarević Fixed Points -/

section HolderRegularity

open Bornology Filter Set
open scoped NNReal ENNReal Topology

private noncomputable def wordMap {N : ℕ} (t : Fin (N + 1) → ℝ) : List (Fin N) → ℝ → ℝ
  | [], x => x
  | j :: w, x => fifSubMap t j (wordMap t w x)

private noncomputable def wordScale {N : ℕ} (t : Fin (N + 1) → ℝ) : List (Fin N) → ℝ
  | [] => 1
  | j :: w => fifScaleCoeff t j * wordScale t w

private lemma wordMap_append_singleton {N : ℕ} (t : Fin (N + 1) → ℝ) (w : List (Fin N))
    (j : Fin N) (x : ℝ) :
    wordMap t (w ++ [j]) x = wordMap t w (fifSubMap t j x) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append, wordMap, ih]

private lemma wordScale_append_singleton {N : ℕ} (t : Fin (N + 1) → ℝ) (w : List (Fin N))
    (j : Fin N) :
    wordScale t (w ++ [j]) = wordScale t w * fifScaleCoeff t j := by
  induction w with
  | nil => simp [wordScale]
  | cons i w ih => simp only [List.cons_append, wordScale, ih, mul_assoc]

private lemma wordScale_pos {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) :
    ∀ w : List (Fin N), 0 < wordScale t w
  | [] => zero_lt_one
  | j :: w => mul_pos (fifScaleCoeff_pos ht j) (wordScale_pos ht w)

private lemma wordScale_le_one {N : ℕ} (hN : 2 ≤ N) {t : Fin (N + 1) → ℝ} (ht : StrictMono t) :
    ∀ w : List (Fin N), wordScale t w ≤ 1
  | [] => le_rfl
  | j :: w =>
      (mul_le_mul (fifScaleCoeff_lt_one_of_two_le hN ht j).le (wordScale_le_one hN ht w)
        (wordScale_pos ht w).le zero_le_one).trans_eq (one_mul 1)

private lemma wordMap_mapsTo_Icc {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) :
    ∀ (w : List (Fin N)) {x : ℝ},
      x ∈ Icc (t 0) (t (Fin.last N)) → wordMap t w x ∈ Icc (t 0) (t (Fin.last N))
  | [], _, hx => hx
  | j :: w, _, hx => fifSubMap_mapsTo_Icc ht j (wordMap_mapsTo_Icc ht w hx)

private lemma wordMap_sub {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t) :
    ∀ (w : List (Fin N)) (x y : ℝ),
      wordMap t w x - wordMap t w y = wordScale t w * (x - y)
  | [], x, y => by simp [wordMap, wordScale]
  | j :: w, x, y => by
      simp only [wordMap, wordScale]
      rw [fifSubMap_apply, fifSubMap_apply]
      have hlin : (fifScaleCoeff t j * wordMap t w x + fifShiftCoeff t j) -
          (fifScaleCoeff t j * wordMap t w y + fifShiftCoeff t j) =
          fifScaleCoeff t j * (wordMap t w x - wordMap t w y) := by ring
      rw [hlin, wordMap_sub ht w x y, mul_assoc]

private lemma wordMap_monotone {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (w : List (Fin N)) : Monotone (wordMap t w) := fun x y hxy ↦ by
  have hsub : 0 ≤ wordMap t w y - wordMap t w x := by
    rw [wordMap_sub ht w y x]
    exact mul_nonneg (wordScale_pos ht w).le (sub_nonneg.mpr hxy)
  linarith

private lemma mem_Icc_wordMap_iff {N : ℕ} {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    (w : List (Fin N)) {z : ℝ} (hz : z ∈ Icc (wordMap t w (t 0)) (wordMap t w (t (Fin.last N)))) :
    ∃ y ∈ Icc (t 0) (t (Fin.last N)), wordMap t w y = z := by
  let y : ℝ := t 0 + (z - wordMap t w (t 0)) / wordScale t w
  have hsc : 0 < wordScale t w := wordScale_pos ht w
  have hy_eq : wordMap t w y = z := by
    have hdiff := wordMap_sub ht w y (t 0)
    have hy_sub : y - t 0 = (z - wordMap t w (t 0)) / wordScale t w := by ring
    rw [hy_sub, mul_div_cancel₀ _ hsc.ne'] at hdiff
    linarith
  have hlen : wordMap t w (t (Fin.last N)) - wordMap t w (t 0) =
      wordScale t w * (t (Fin.last N) - t 0) := wordMap_sub ht w _ _
  have hy0 : t 0 ≤ y := by
    dsimp only [y]
    linarith [div_nonneg (sub_nonneg.mpr hz.1) hsc.le]
  have hyN : y ≤ t (Fin.last N) := by
    dsimp only [y]
    have hle : (z - wordMap t w (t 0)) / wordScale t w ≤ t (Fin.last N) - t 0 :=
      (div_le_iff₀ hsc).mpr (by linarith [hz.2, hlen])
    linarith
  exact ⟨y, ⟨hy0, hyN⟩, hy_eq⟩

/-- Single-step oscillation estimate on $I = [t_0, t_N]$ along branch $j$:
$\mathrm{dist}(f(L_j(y)), f(L_j(y'))) \le M |y - y'| + \gamma_j\,\mathrm{dist}(f(y), f(y'))$. -/
private lemma exists_branch_step_bound {N : ℕ} [NeZero N] {t : Fin (N + 1) → ℝ}
    {b c d e s r p q : Fin N → ℝ → ℝ}
    (hb : ∀ j, ∃ K, LipschitzOnWith K (b j) (Icc (t 0) (t (Fin.last N))))
    (hc : ∀ j, ∃ K, LipschitzOnWith K (c j) (Icc (t 0) (t (Fin.last N))))
    (hd : ∀ j, ∃ K, LipschitzOnWith K (d j) (Icc (t 0) (t (Fin.last N))))
    (he : ∀ j, ∃ K, LipschitzOnWith K (e j) (Icc (t 0) (t (Fin.last N))))
    (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
    (hp : ∀ j, ∃ K, LipschitzOnWith K (p j) (Icc (t 0) (t (Fin.last N))))
    (hq : ∀ j, ∃ K, LipschitzOnWith K (q j) (Icc (t 0) (t (Fin.last N))))
    {f : ℝ → WithLp 1 (ℝ × ℝ)} (hf_cont : ContinuousOn f (Icc (t 0) (t (Fin.last N))))
    (hfeq : ∀ j : Fin N, ∀ y ∈ Icc (t 0) (t (Fin.last N)),
      f (fifSubMap t j y) = ehvfifVerticalMap b c d e s r p q j y (f y)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j : Fin N, ∀ y ∈ Icc (t 0) (t (Fin.last N)),
      ∀ y' ∈ Icc (t 0) (t (Fin.last N)),
        dist (f (fifSubMap t j y)) (f (fifSubMap t j y')) ≤
          M * |y - y'| +
            max (supNormOn (Icc (t 0) (t (Fin.last N))) (b j) +
                  supNormOn (Icc (t 0) (t (Fin.last N))) (d j))
                (supNormOn (Icc (t 0) (t (Fin.last N))) (c j) +
                  supNormOn (Icc (t 0) (t (Fin.last N))) (e j)) *
              dist (f y) (f y') := by
  let I : Set ℝ := Icc (t 0) (t (Fin.last N))
  have hI_cpct : IsCompact I := isCompact_Icc
  have hK_cpct : IsCompact (f '' I) := hI_cpct.image_of_continuousOn hf_cont
  have hex : ∀ j : Fin N, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ y ∈ I, ∀ y' ∈ I, ∀ vw ∈ f '' I,
      dist (ehvfifVerticalMap b c d e s r p q j y vw)
        (ehvfifVerticalMap b c d e s r p q j y' vw) ≤ Mj * dist y y' := fun j ↦
    dist_ehvfifVerticalMap_t_le hK_cpct (hs j).continuous (hr j).continuous
      (hb j).choose_spec (hc j).choose_spec (hd j).choose_spec (he j).choose_spec
      (hp j).choose_spec (hq j).choose_spec
  choose Mf hMf_nn hMf using hex
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty Mf
  refine ⟨M, (hMf_nn 0).trans (Finset.le_sup' Mf (Finset.mem_univ 0)), fun j y hy y' hy' ↦ ?_⟩
  rw [hfeq j y hy, hfeq j y' hy']
  have htri := dist_triangle (ehvfifVerticalMap b c d e s r p q j y (f y))
    (ehvfifVerticalMap b c d e s r p q j y' (f y))
    (ehvfifVerticalMap b c d e s r p q j y' (f y'))
  have h1 : dist (ehvfifVerticalMap b c d e s r p q j y (f y))
      (ehvfifVerticalMap b c d e s r p q j y' (f y)) ≤ M * |y - y'| :=
    (hMf j y hy y' hy' (f y) (mem_image_of_mem f hy)).trans
      ((mul_le_mul_of_nonneg_right (Finset.le_sup' Mf (Finset.mem_univ j)) dist_nonneg).trans_eq
        (by rw [Real.dist_eq]))
  have hbd_le : |b j y'| + |d j y'| ≤ supNormOn I (b j) + supNormOn I (d j) :=
    add_le_add (abs_le_supNormOn hI_cpct (hb j).choose_spec.continuousOn hy')
      (abs_le_supNormOn hI_cpct (hd j).choose_spec.continuousOn hy')
  have hce_le : |c j y'| + |e j y'| ≤ supNormOn I (c j) + supNormOn I (e j) :=
    add_le_add (abs_le_supNormOn hI_cpct (hc j).choose_spec.continuousOn hy')
      (abs_le_supNormOn hI_cpct (he j).choose_spec.continuousOn hy')
  let γj : ℝ := max (supNormOn I (b j) + supNormOn I (d j))
    (supNormOn I (c j) + supNormOn I (e j))
  have hγj_nn : 0 ≤ γj :=
    (add_nonneg (supNormOn_nonneg I (b j)) (supNormOn_nonneg I (d j))).trans (le_max_left _ _)
  have hs_le : |s j (f y).fst - s j (f y').fst| ≤ |(f y).fst - (f y').fst| := by
    simpa only [Real.dist_eq] using (hs j).dist_le (f y).fst (f y').fst
  have hr_le : |r j (f y).snd - r j (f y').snd| ≤ |(f y).snd - (f y').snd| := by
    simpa only [Real.dist_eq] using (hr j).dist_le (f y).snd (f y').snd
  have h2 : dist (ehvfifVerticalMap b c d e s r p q j y' (f y))
      (ehvfifVerticalMap b c d e s r p q j y' (f y')) ≤ γj * dist (f y) (f y') := by
    calc dist (ehvfifVerticalMap b c d e s r p q j y' (f y))
          (ehvfifVerticalMap b c d e s r p q j y' (f y'))
      _ ≤ (|b j y'| + |d j y'|) * |s j (f y).fst - s j (f y').fst| +
            (|c j y'| + |e j y'|) * |r j (f y).snd - r j (f y').snd| :=
          dist_ehvfifVerticalMap_le_column_sum b c d e s r p q j y' (f y) (f y')
      _ ≤ γj * |(f y).fst - (f y').fst| + γj * |(f y).snd - (f y').snd| :=
          add_le_add
            (mul_le_mul (hbd_le.trans (le_max_left _ _)) hs_le (abs_nonneg _) hγj_nn)
            (mul_le_mul (hce_le.trans (le_max_right _ _)) hr_le (abs_nonneg _) hγj_nn)
      _ = γj * dist (f y) (f y') := by
          rw [WithLp.prod_dist_eq_of_L1, Real.dist_eq, Real.dist_eq, mul_add]
  linarith

/-- Uniform oscillation bound
$\mathrm{dist}(f(L_w(y)), f(L_w(y'))) \le C_{\mathrm{osc}}\,a_w^\alpha$ across all finite words
$w \in (\mathrm{Fin}\,N)^*$. -/
private lemma exists_word_osc_bound {N : ℕ} (hN : 2 ≤ N) {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    {γ : Fin N → ℝ} (hγ_nn : ∀ j, 0 ≤ γ j) {α : ℝ} (hα₁ : α ≤ 1)
    (hγ_lt : ∀ j : Fin N, γ j < fifScaleCoeff t j ^ α)
    {M : ℝ} (hM : 0 ≤ M) {f : ℝ → WithLp 1 (ℝ × ℝ)}
    (hf_cont : ContinuousOn f (Icc (t 0) (t (Fin.last N))))
    (hstep : ∀ j : Fin N, ∀ y ∈ Icc (t 0) (t (Fin.last N)),
      ∀ y' ∈ Icc (t 0) (t (Fin.last N)),
        dist (f (fifSubMap t j y)) (f (fifSubMap t j y')) ≤
          M * |y - y'| + γ j * dist (f y) (f y')) :
    ∃ Cosc : ℝ, 0 ≤ Cosc ∧ ∀ (w : List (Fin N)),
      ∀ y ∈ Icc (t 0) (t (Fin.last N)), ∀ y' ∈ Icc (t 0) (t (Fin.last N)),
        dist (f (wordMap t w y)) (f (wordMap t w y')) ≤ Cosc * wordScale t w ^ α := by
  have : NeZero N := ⟨by omega⟩
  let I : Set ℝ := Icc (t 0) (t (Fin.last N))
  have hI_len : 0 < t (Fin.last N) - t 0 := sub_pos.mpr (ht (Fin.lt_def.mpr (NeZero.pos N)))
  have hbdd : IsBounded (f '' I) :=
    (isCompact_Icc.image_of_continuousOn hf_cont).isBounded
  let D₀ : ℝ := Metric.diam (f '' I)
  have hD₀_nn : 0 ≤ D₀ := Metric.diam_nonneg
  let ratio : Fin N → ℝ := fun j ↦ γ j / fifScaleCoeff t j ^ α
  let ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty ratio
  have hρ_lt : ρ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦
    (div_lt_one (Real.rpow_pos_of_pos (fifScaleCoeff_pos ht j) α)).mpr (hγ_lt j)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  let invPow : Fin N → ℝ := fun j ↦ (fifScaleCoeff t j ^ α)⁻¹
  let Ainv : ℝ := Finset.univ.sup' Finset.univ_nonempty invPow
  let Cosc : ℝ := max D₀ (M * (t (Fin.last N) - t 0) * Ainv / (1 - ρ))
  have hCosc_nn : 0 ≤ Cosc := hD₀_nn.trans (le_max_left _ _)
  refine ⟨Cosc, hCosc_nn, fun w ↦ ?_⟩
  induction w with
  | nil =>
      intro y hy y' hy'
      simp only [wordMap, wordScale, Real.one_rpow, mul_one]
      exact (Metric.dist_le_diam_of_mem hbdd (mem_image_of_mem f hy)
        (mem_image_of_mem f hy')).trans (le_max_left _ _)
  | cons j w ih =>
      intro y hy y' hy'
      have hwy : wordMap t w y ∈ I := wordMap_mapsTo_Icc ht w hy
      have hwy' : wordMap t w y' ∈ I := wordMap_mapsTo_Icc ht w hy'
      have hsc_pos : 0 < wordScale t w := wordScale_pos ht w
      have hsc_le : wordScale t w ≤ 1 := wordScale_le_one hN ht w
      have haj_pos : 0 < fifScaleCoeff t j := fifScaleCoeff_pos ht j
      have haj_rpow_pos : 0 < fifScaleCoeff t j ^ α := Real.rpow_pos_of_pos haj_pos α
      have hjw_rpow_nn : 0 ≤ wordScale t (j :: w) ^ α :=
        Real.rpow_nonneg (wordScale_pos ht (j :: w)).le α
      have hdiff_le : |wordMap t w y - wordMap t w y'| ≤
          wordScale t w * (t (Fin.last N) - t 0) := by
        rw [wordMap_sub ht w y y', abs_mul, abs_of_pos hsc_pos]
        refine mul_le_mul_of_nonneg_left ?_ hsc_pos.le
        rw [abs_sub_le_iff]
        exact ⟨by linarith [hy.2, hy'.1], by linarith [hy'.2, hy.1]⟩
      have hsc_rpow : wordScale t w ≤ wordScale t w ^ α := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hsc_pos hsc_le hα₁
      have hmul_rpow : wordScale t (j :: w) ^ α = fifScaleCoeff t j ^ α * wordScale t w ^ α := by
        dsimp only [wordScale]
        exact Real.mul_rpow haj_pos.le hsc_pos.le
      have hterm1 : M * |wordMap t w y - wordMap t w y'| ≤
          (1 - ρ) * Cosc * wordScale t (j :: w) ^ α := by
        have hC_ge : M * (t (Fin.last N) - t 0) * Ainv ≤ (1 - ρ) * Cosc := by
          have hle : M * (t (Fin.last N) - t 0) * Ainv / (1 - ρ) ≤ Cosc := le_max_right _ _
          have h := (div_le_iff₀ h1ρ).mp hle
          linarith
        have hinv_le : (fifScaleCoeff t j ^ α)⁻¹ ≤ Ainv :=
          Finset.le_sup' invPow (Finset.mem_univ j)
        calc M * |wordMap t w y - wordMap t w y'|
          _ ≤ M * (wordScale t w * (t (Fin.last N) - t 0)) :=
              mul_le_mul_of_nonneg_left hdiff_le hM
          _ ≤ M * (wordScale t w ^ α * (t (Fin.last N) - t 0)) := by gcongr
          _ = (M * (t (Fin.last N) - t 0) * (fifScaleCoeff t j ^ α)⁻¹) *
                (fifScaleCoeff t j ^ α * wordScale t w ^ α) := by
              field_simp [haj_rpow_pos.ne']
          _ ≤ (M * (t (Fin.last N) - t 0) * Ainv) * wordScale t (j :: w) ^ α := by
              rw [hmul_rpow]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hM hI_len.le))
                (mul_nonneg haj_rpow_pos.le (Real.rpow_nonneg hsc_pos.le α))
          _ ≤ (1 - ρ) * Cosc * wordScale t (j :: w) ^ α :=
              mul_le_mul_of_nonneg_right hC_ge hjw_rpow_nn
      have hterm2 : γ j * dist (f (wordMap t w y)) (f (wordMap t w y')) ≤
          ρ * Cosc * wordScale t (j :: w) ^ α := by
        have hγ_le : γ j ≤ ρ * fifScaleCoeff t j ^ α := by
          have hle : γ j / fifScaleCoeff t j ^ α ≤ ρ :=
            Finset.le_sup' ratio (Finset.mem_univ j)
          exact (div_le_iff₀ haj_rpow_pos).mp hle
        calc γ j * dist (f (wordMap t w y)) (f (wordMap t w y'))
          _ ≤ (ρ * fifScaleCoeff t j ^ α) * (Cosc * wordScale t w ^ α) :=
              mul_le_mul hγ_le (ih y hy y' hy') dist_nonneg
                ((hγ_nn j).trans hγ_le)
          _ = ρ * Cosc * wordScale t (j :: w) ^ α := by rw [hmul_rpow]; ring
      calc dist (f (wordMap t (j :: w) y)) (f (wordMap t (j :: w) y'))
        _ = dist (f (fifSubMap t j (wordMap t w y))) (f (fifSubMap t j (wordMap t w y'))) := rfl
        _ ≤ M * |wordMap t w y - wordMap t w y'| +
              γ j * dist (f (wordMap t w y)) (f (wordMap t w y')) :=
            hstep j _ hwy _ hwy'
        _ ≤ (1 - ρ) * Cosc * wordScale t (j :: w) ^ α +
              ρ * Cosc * wordScale t (j :: w) ^ α := add_le_add hterm1 hterm2
        _ = Cosc * wordScale t (j :: w) ^ α := by ring

/-- Contiguous finite interval chains with uniform minimum cell length `lenMin` and uniform cell
oscillation `osc`. -/
private inductive IsCellChain (lenMin osc : ℝ) (f : ℝ → WithLp 1 (ℝ × ℝ)) : ℝ → ℝ → Prop
  | single {a b : ℝ} (hab : a ≤ b) (hlen : lenMin ≤ b - a)
      (hosc : ∀ y ∈ Icc a b, ∀ y' ∈ Icc a b, dist (f y) (f y') ≤ osc) :
      IsCellChain lenMin osc f a b
  | cons {a m b : ℝ} (ham : a ≤ m) (hlen : lenMin ≤ m - a)
      (hosc : ∀ y ∈ Icc a m, ∀ y' ∈ Icc a m, dist (f y) (f y') ≤ osc)
      (hrest : IsCellChain lenMin osc f m b) :
      IsCellChain lenMin osc f a b

private lemma IsCellChain.append {lenMin osc : ℝ} {f : ℝ → WithLp 1 (ℝ × ℝ)} {a m b : ℝ}
    (h1 : IsCellChain lenMin osc f a m) (h2 : IsCellChain lenMin osc f m b) :
    IsCellChain lenMin osc f a b := by
  induction h1 with
  | single hab hlen hosc => exact .cons hab hlen hosc h2
  | cons ham hlen hosc _ ih => exact .cons ham hlen hosc (ih h2)

private lemma IsCellChain.of_fin {lenMin osc : ℝ} {f : ℝ → WithLp 1 (ℝ × ℝ)} :
    ∀ {M : ℕ} [NeZero M] (s : Fin (M + 1) → ℝ),
      (∀ j : Fin M, IsCellChain lenMin osc f (s j.castSucc) (s j.succ)) →
      IsCellChain lenMin osc f (s 0) (s (Fin.last M))
  | 0, h0, _, _ => absurd rfl h0.ne
  | 1, _, s, h => h 0
  | M + 2, _, s, h => by
      have : NeZero (M + 1) := ⟨Nat.succ_ne_zero M⟩
      have hinit : IsCellChain lenMin osc f (s (0 : Fin (M + 2)).castSucc)
          (s (Fin.last (M + 1)).castSucc) :=
        IsCellChain.of_fin (fun k : Fin (M + 2) ↦ s k.castSucc) (fun j ↦ h j.castSucc)
      exact hinit.append (h (Fin.last (M + 1)))

private lemma IsCellChain.dist_left_le {lenMin osc : ℝ} (hlen_pos : 0 < lenMin) (hosc_nn : 0 ≤ osc)
    {f : ℝ → WithLp 1 (ℝ × ℝ)} {a b : ℝ} (h : IsCellChain lenMin osc f a b) :
    ∀ {x : ℝ}, x ∈ Icc a b → dist (f a) (f x) ≤ ((x - a) / lenMin + 1) * osc := by
  induction h with
  | @single a b hab _ hosc =>
      intro x hx
      have h1 : 1 ≤ (x - a) / lenMin + 1 :=
        le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hx.1) hlen_pos.le)
      exact (hosc a ⟨le_rfl, hab⟩ x hx).trans
        (by simpa using mul_le_mul_of_nonneg_right h1 hosc_nn)
  | @cons a m b ham hlen hosc _ ih =>
      intro x hx
      rcases le_or_gt x m with hxm | hmx
      · have h1 : 1 ≤ (x - a) / lenMin + 1 :=
          le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hx.1) hlen_pos.le)
        exact (hosc a ⟨le_rfl, ham⟩ x ⟨hx.1, hxm⟩).trans
          (by simpa using mul_le_mul_of_nonneg_right h1 hosc_nn)
      · have h1 : 1 ≤ (m - a) / lenMin := (one_le_div hlen_pos).mpr hlen
        have hcoef : 1 + ((x - m) / lenMin + 1) ≤ (x - a) / lenMin + 1 := by
          have hsplit : (x - a) / lenMin = (m - a) / lenMin + (x - m) / lenMin := by
            rw [← add_div]; ring_nf
          linarith
        calc dist (f a) (f x)
          _ ≤ dist (f a) (f m) + dist (f m) (f x) := dist_triangle _ _ _
          _ ≤ osc + ((x - m) / lenMin + 1) * osc :=
              add_le_add (hosc a ⟨le_rfl, ham⟩ m ⟨ham, le_rfl⟩) (ih ⟨hmx.le, hx.2⟩)
          _ = (1 + ((x - m) / lenMin + 1)) * osc := by ring
          _ ≤ ((x - a) / lenMin + 1) * osc := mul_le_mul_of_nonneg_right hcoef hosc_nn

private lemma IsCellChain.dist_pair_le {lenMin osc : ℝ} (hlen_pos : 0 < lenMin) (hosc_nn : 0 ≤ osc)
    {f : ℝ → WithLp 1 (ℝ × ℝ)} {a b : ℝ} (h : IsCellChain lenMin osc f a b) :
    ∀ {x x' : ℝ}, x ∈ Icc a b → x' ∈ Icc a b → x ≤ x' →
      dist (f x) (f x') ≤ ((x' - x) / lenMin + 2) * osc := by
  induction h with
  | single _ _ hosc =>
      intro x x' hx hx' hxx'
      have h1 : 1 ≤ (x' - x) / lenMin + 2 := by
        linarith [div_nonneg (sub_nonneg.mpr hxx') hlen_pos.le]
      exact (hosc x hx x' hx').trans (by simpa using mul_le_mul_of_nonneg_right h1 hosc_nn)
  | @cons a m b ham _ hosc hrest ih =>
      intro x x' hx hx' hxx'
      rcases le_or_gt x' m with hx'm | hmx'
      · have h1 : 1 ≤ (x' - x) / lenMin + 2 := by
          linarith [div_nonneg (sub_nonneg.mpr hxx') hlen_pos.le]
        exact (hosc x ⟨hx.1, hxx'.trans hx'm⟩ x' ⟨hx.1.trans hxx', hx'm⟩).trans
          (by simpa using mul_le_mul_of_nonneg_right h1 hosc_nn)
      · rcases le_or_gt m x with hmx | hxm
        · exact ih ⟨hmx, hx.2⟩ ⟨hmx'.le, hx'.2⟩ hxx'
        · have hsub : (x' - m) / lenMin ≤ (x' - x) / lenMin :=
            div_le_div_of_nonneg_right (by linarith) hlen_pos.le
          calc dist (f x) (f x')
            _ ≤ dist (f x) (f m) + dist (f m) (f x') := dist_triangle _ _ _
            _ ≤ osc + ((x' - m) / lenMin + 1) * osc :=
                add_le_add (hosc x ⟨hx.1, hxm.le⟩ m ⟨ham, le_rfl⟩)
                  (hrest.dist_left_le hlen_pos hosc_nn ⟨hmx'.le, hx'.2⟩)
            _ = ((x' - m) / lenMin + 2) * osc := by ring
            _ ≤ ((x' - x) / lenMin + 2) * osc :=
                mul_le_mul_of_nonneg_right (by linarith) hosc_nn

private lemma isCellChain_wordMap {N : ℕ} [NeZero N] {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    {amin amax Cosc α δ : ℝ} (hα₀ : 0 < α) (hCosc : 0 ≤ Cosc)
    (hamin : ∀ j : Fin N, amin ≤ fifScaleCoeff t j)
    (hamax : ∀ j : Fin N, fifScaleCoeff t j ≤ amax) (hamax_nn : 0 ≤ amax)
    {f : ℝ → WithLp 1 (ℝ × ℝ)}
    (hwosc : ∀ (w : List (Fin N)),
      ∀ y ∈ Icc (t 0) (t (Fin.last N)), ∀ y' ∈ Icc (t 0) (t (Fin.last N)),
        dist (f (wordMap t w y)) (f (wordMap t w y')) ≤ Cosc * wordScale t w ^ α) :
    ∀ (k : ℕ) (w : List (Fin N)),
      δ < wordScale t w * (t (Fin.last N) - t 0) →
      wordScale t w * amax ^ k * (t (Fin.last N) - t 0) ≤ δ →
      IsCellChain (amin * δ) (Cosc * (δ / (t (Fin.last N) - t 0)) ^ α) f
        (wordMap t w (t 0)) (wordMap t w (t (Fin.last N)))
  | 0, w, hgt, hle => by
      simp only [pow_zero, mul_one] at hle
      linarith
  | k + 1, w, hgt, hle => by
      have hI_pos : 0 < t (Fin.last N) - t 0 :=
        sub_pos.mpr (ht (Fin.lt_def.mpr (NeZero.pos N)))
      refine IsCellChain.of_fin (fun m : Fin (N + 1) ↦ wordMap t w (t m)) fun j ↦ ?_
      have hleft : wordMap t (w ++ [j]) (t 0) = wordMap t w (t j.castSucc) := by
        rw [wordMap_append_singleton, fifSubMap_zero]
      have hright : wordMap t (w ++ [j]) (t (Fin.last N)) = wordMap t w (t j.succ) := by
        rw [wordMap_append_singleton, fifSubMap_last ht]
      rw [← hleft, ← hright]
      rcases le_or_gt (wordScale t (w ++ [j]) * (t (Fin.last N) - t 0)) δ with hstop | hsplit
      · refine IsCellChain.single
          (wordMap_monotone ht (w ++ [j]) (ht.monotone (Fin.zero_le _))) ?_ ?_
        · rw [wordMap_sub ht (w ++ [j]), wordScale_append_singleton]
          have haj : 0 < fifScaleCoeff t j := fifScaleCoeff_pos ht j
          calc amin * δ
            _ ≤ fifScaleCoeff t j * δ :=
                mul_le_mul_of_nonneg_right (hamin j)
                  ((mul_pos (wordScale_pos ht (w ++ [j])) hI_pos).le.trans hstop)
            _ ≤ fifScaleCoeff t j * (wordScale t w * (t (Fin.last N) - t 0)) :=
                mul_le_mul_of_nonneg_left hgt.le haj.le
            _ = wordScale t w * fifScaleCoeff t j * (t (Fin.last N) - t 0) := by ring
        · intro z hz z' hz'
          obtain ⟨y, hy, rfl⟩ := mem_Icc_wordMap_iff ht (w ++ [j]) hz
          obtain ⟨y', hy', rfl⟩ := mem_Icc_wordMap_iff ht (w ++ [j]) hz'
          have hsc_le : wordScale t (w ++ [j]) ≤ δ / (t (Fin.last N) - t 0) :=
            (le_div_iff₀ hI_pos).mpr hstop
          exact (hwosc (w ++ [j]) y hy y' hy').trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (wordScale_pos ht _).le hsc_le hα₀.le) hCosc)
      · refine isCellChain_wordMap ht hα₀ hCosc hamin hamax hamax_nn hwosc k (w ++ [j]) hsplit ?_
        rw [wordScale_append_singleton]
        have h1 : fifScaleCoeff t j * amax ^ k ≤ amax ^ (k + 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right (hamax j) (pow_nonneg hamax_nn k)
        have hle_amax : wordScale t w * fifScaleCoeff t j * amax ^ k *
            (t (Fin.last N) - t 0) ≤ wordScale t w * amax ^ (k + 1) * (t (Fin.last N) - t 0) := by
          rw [mul_assoc (wordScale t w) (fifScaleCoeff t j)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (wordScale_pos ht w).le) hI_pos.le
        exact hle_amax.trans hle

/-- Quantitative Hölder regularity for solutions of the EHVFIF Read–Bajraktarević functional
equation: for any $\alpha \in (0, 1]$ satisfying
$\|b_j\|_\infty + \|d_j\|_\infty < a_j^\alpha$ and
$\|c_j\|_\infty + \|e_j\|_\infty < a_j^\alpha$ for all $j \in \mathrm{Fin}\,N$, any continuous
solution $f : \mathbb{R} \to \mathrm{WithLp}\,1\,(\mathbb{R} \times \mathbb{R})$ on $[t_0, t_N]$
(along with its first component) is $\alpha$-Hölder continuous on $[t_0, t_N]$. -/
theorem holderOnWith_of_ehvfifFunctionalEq {N : ℕ} (hN : 2 ≤ N) {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t) {b c d e s r p q : Fin N → ℝ → ℝ}
    (hb : ∀ j, ∃ K, LipschitzOnWith K (b j) (Icc (t 0) (t (Fin.last N))))
    (hc : ∀ j, ∃ K, LipschitzOnWith K (c j) (Icc (t 0) (t (Fin.last N))))
    (hd : ∀ j, ∃ K, LipschitzOnWith K (d j) (Icc (t 0) (t (Fin.last N))))
    (he : ∀ j, ∃ K, LipschitzOnWith K (e j) (Icc (t 0) (t (Fin.last N))))
    (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
    (hp : ∀ j, ∃ K, LipschitzOnWith K (p j) (Icc (t 0) (t (Fin.last N))))
    (hq : ∀ j, ∃ K, LipschitzOnWith K (q j) (Icc (t 0) (t (Fin.last N))))
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hscale : ∀ j : Fin N,
      supNormOn (Icc (t 0) (t (Fin.last N))) (b j) +
          supNormOn (Icc (t 0) (t (Fin.last N))) (d j) < fifScaleCoeff t j ^ α ∧
        supNormOn (Icc (t 0) (t (Fin.last N))) (c j) +
          supNormOn (Icc (t 0) (t (Fin.last N))) (e j) < fifScaleCoeff t j ^ α)
    {f : ℝ → WithLp 1 (ℝ × ℝ)} (hf_cont : ContinuousOn f (Icc (t 0) (t (Fin.last N))))
    (hfeq : ∀ j : Fin N, ∀ y ∈ Icc (t 0) (t (Fin.last N)),
      f (fifSubMap t j y) = ehvfifVerticalMap b c d e s r p q j y (f y)) :
    ∃ C : ℝ≥0, 0 < C ∧
      HolderOnWith C ⟨α, hα₀.le⟩ f (Icc (t 0) (t (Fin.last N))) ∧
      HolderOnWith C ⟨α, hα₀.le⟩ (fun x ↦ (f x).fst) (Icc (t 0) (t (Fin.last N))) := by
  have : NeZero N := ⟨by omega⟩
  let I : Set ℝ := Icc (t 0) (t (Fin.last N))
  have hI_pos : 0 < t (Fin.last N) - t 0 := sub_pos.mpr (ht (Fin.lt_def.mpr (NeZero.pos N)))
  obtain ⟨M, hM, hstep⟩ := exists_branch_step_bound hb hc hd he hs hr hp hq hf_cont hfeq
  let γ : Fin N → ℝ := fun j ↦ max (supNormOn I (b j) + supNormOn I (d j))
    (supNormOn I (c j) + supNormOn I (e j))
  have hγ_nn : ∀ j, 0 ≤ γ j := fun j ↦
    (add_nonneg (supNormOn_nonneg I (b j)) (supNormOn_nonneg I (d j))).trans (le_max_left _ _)
  have hγ_lt : ∀ j, γ j < fifScaleCoeff t j ^ α := fun j ↦
    max_lt (hscale j).1 (hscale j).2
  obtain ⟨Cosc, hCosc, hwosc⟩ := exists_word_osc_bound hN ht hγ_nn hα₁ hγ_lt hM hf_cont hstep
  let amin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fifScaleCoeff t)
  let amax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fifScaleCoeff t)
  have hamin_pos : 0 < amin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ fifScaleCoeff_pos ht j
  have hamax_pos : 0 < amax :=
    (fifScaleCoeff_pos ht 0).trans_le (Finset.le_sup' (fifScaleCoeff t) (Finset.mem_univ 0))
  have hamax_lt : amax < 1 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ fifScaleCoeff_lt_one_of_two_le hN ht j
  let Kraw : ℝ := (1 / amin + 2) * Cosc * ((t (Fin.last N) - t 0) ^ α)⁻¹ + 1
  have hKraw_pos : 0 < Kraw := by
    have hrp : 0 < (t (Fin.last N) - t 0) ^ α := Real.rpow_pos_of_pos hI_pos α
    positivity
  let C : ℝ≥0 := ⟨Kraw, hKraw_pos.le⟩
  have hC_coe : (C : ℝ) = Kraw := rfl
  have hdist_f : ∀ x ∈ I, ∀ x' ∈ I, dist (f x) (f x') ≤ (C : ℝ) * dist x x' ^ α := by
    intro x hx x' hx'
    wlog hle : x ≤ x' generalizing x x'
    · rw [dist_comm (f x) (f x'), dist_comm x x']
      exact this x' hx' x hx (le_of_not_ge hle)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp [Real.zero_rpow hα₀.ne']
    · let δ : ℝ := x' - x
      have hδ_pos : 0 < δ := sub_pos.mpr hlt
      have hδ_le : δ ≤ t (Fin.last N) - t 0 := by linarith [hx.1, hx'.2]
      have hdist_eq : dist x x' = δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos hδ_pos]
      rw [hdist_eq]
      rcases eq_or_lt_of_le hδ_le with hδ_eq | hδ_lt
      · have h1 : dist (f x) (f x') ≤ Cosc := by
          simpa [wordMap, wordScale] using hwosc [] x hx x' hx'
        have h2 : Cosc = Cosc * ((t (Fin.last N) - t 0) ^ α)⁻¹ * δ ^ α := by
          rw [hδ_eq, inv_mul_cancel_right₀ (Real.rpow_pos_of_pos hI_pos α).ne']
        have hcoef : 1 ≤ 1 / amin + 2 := by linarith [div_pos zero_lt_one hamin_pos]
        calc dist (f x) (f x')
          _ ≤ Cosc * ((t (Fin.last N) - t 0) ^ α)⁻¹ * δ ^ α := h1.trans_eq h2
          _ ≤ (1 / amin + 2) * Cosc * ((t (Fin.last N) - t 0) ^ α)⁻¹ * δ ^ α := by
              have hprod_nn : 0 ≤ Cosc * ((t (Fin.last N) - t 0) ^ α)⁻¹ * δ ^ α :=
                mul_nonneg (mul_nonneg hCosc (inv_nonneg.mpr (Real.rpow_pos_of_pos hI_pos α).le))
                  (Real.rpow_pos_of_pos hδ_pos α).le
              simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hprod_nn
          _ ≤ (C : ℝ) * δ ^ α := by
              rw [hC_coe]
              dsimp only [Kraw]
              linarith [Real.rpow_pos_of_pos hδ_pos α]
      · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hI_pos) hamax_lt
        have hk_le : wordScale t [] * amax ^ k * (t (Fin.last N) - t 0) ≤ δ := by
          simp only [wordScale, one_mul]
          exact ((lt_div_iff₀ hI_pos).mp hk).le
        have hgt : δ < wordScale t [] * (t (Fin.last N) - t 0) := by
          simpa only [wordScale, one_mul] using hδ_lt
        have hchain := isCellChain_wordMap (amin := amin) (amax := amax) ht hα₀ hCosc
          (fun j ↦ Finset.inf'_le (fifScaleCoeff t) (Finset.mem_univ j))
          (fun j ↦ Finset.le_sup' (fifScaleCoeff t) (Finset.mem_univ j))
          hamax_pos.le hwosc k [] hgt hk_le
        simp only [wordMap] at hchain
        have hosc_nn : 0 ≤ Cosc * (δ / (t (Fin.last N) - t 0)) ^ α :=
          mul_nonneg hCosc (Real.rpow_nonneg (div_nonneg hδ_pos.le hI_pos.le) α)
        have hpair := hchain.dist_pair_le (mul_pos hamin_pos hδ_pos) hosc_nn hx hx' hle
        have hdiv_eq : δ / (amin * δ) = 1 / amin := by
          field_simp [hamin_pos.ne', hδ_pos.ne']
        have hrpow_div : (δ / (t (Fin.last N) - t 0)) ^ α =
            ((t (Fin.last N) - t 0) ^ α)⁻¹ * δ ^ α := by
          rw [Real.div_rpow hδ_pos.le hI_pos.le, div_eq_inv_mul]
        calc dist (f x) (f x')
          _ ≤ ((x' - x) / (amin * δ) + 2) * (Cosc * (δ / (t (Fin.last N) - t 0)) ^ α) := hpair
          _ = (1 / amin + 2) * Cosc * ((t (Fin.last N) - t 0) ^ α)⁻¹ * δ ^ α := by
              change (δ / (amin * δ) + 2) * _ = _
              rw [hdiv_eq, hrpow_div]
              ring
          _ ≤ (C : ℝ) * δ ^ α := by
              rw [hC_coe]
              dsimp only [Kraw]
              linarith [Real.rpow_pos_of_pos hδ_pos α]
  let r_nn : ℝ≥0 := ⟨α, hα₀.le⟩
  have hr_coe : (r_nn : ℝ) = α := rfl
  have hhold_f : HolderOnWith C r_nn f I := by
    intro x hx x' hx'
    rw [edist_dist, edist_dist, hr_coe, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα₀.le,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (hdist_f x hx x' hx')
  have hhold_f1 : HolderOnWith C r_nn (fun x ↦ (f x).fst) I := by
    intro x hx x' hx'
    have hfst_le : dist (f x).fst (f x').fst ≤ dist (f x) (f x') := by
      rw [WithLp.prod_dist_eq_of_L1]
      exact le_add_of_nonneg_right dist_nonneg
    calc edist (f x).fst (f x').fst
      _ = ENNReal.ofReal (dist (f x).fst (f x').fst) := edist_dist _ _
      _ ≤ ENNReal.ofReal (dist (f x) (f x')) := ENNReal.ofReal_le_ofReal hfst_le
      _ = edist (f x) (f x') := (edist_dist _ _).symm
      _ ≤ (C : ℝ≥0∞) * edist x x' ^ (r_nn : ℝ) := hhold_f x hx x' hx'
  exact ⟨C, Subtype.mk_lt_mk.mpr hKraw_pos, hhold_f, hhold_f1⟩

/-- Under `IsStrictColumnBounded`, there exists an exponent $\alpha \in (0, 1]$ such that
$\|b_j\|_\infty + \|d_j\|_\infty < a_j^\alpha$ and
$\|c_j\|_\infty + \|e_j\|_\infty < a_j^\alpha$ for all $j \in \mathrm{Fin}\,N$. -/
theorem exists_holder_exponent_of_isStrictColumnBounded {N : ℕ}
    {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {b c d e : Fin N → ℝ → ℝ}
    (hcol : IsStrictColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ j : Fin N,
      supNormOn (Icc (t 0) (t (Fin.last N))) (b j) +
          supNormOn (Icc (t 0) (t (Fin.last N))) (d j) < fifScaleCoeff t j ^ α ∧
        supNormOn (Icc (t 0) (t (Fin.last N))) (c j) +
          supNormOn (Icc (t 0) (t (Fin.last N))) (e j) < fifScaleCoeff t j ^ α := by
  let I : Set ℝ := Icc (t 0) (t (Fin.last N))
  have hev_j : ∀ j : Fin N, ∀ᶠ α : ℝ in 𝓝 0,
      supNormOn I (b j) + supNormOn I (d j) < fifScaleCoeff t j ^ α ∧
      supNormOn I (c j) + supNormOn I (e j) < fifScaleCoeff t j ^ α := fun j ↦ by
    have hcont : ContinuousAt (fun α : ℝ ↦ fifScaleCoeff t j ^ α) 0 :=
      (Real.continuous_const_rpow (fifScaleCoeff_pos ht j).ne').continuousAt
    have hbd := (hcol j).1
    have hce := (hcol j).2
    rw [← Real.rpow_zero (fifScaleCoeff t j)] at hbd hce
    exact (hcont.eventually (Ioi_mem_nhds hbd)).and (hcont.eventually (Ioi_mem_nhds hce))
  have hev_all : ∀ᶠ α : ℝ in 𝓝 0, ∀ j : Fin N,
      supNormOn I (b j) + supNormOn I (d j) < fifScaleCoeff t j ^ α ∧
      supNormOn I (c j) + supNormOn I (e j) < fifScaleCoeff t j ^ α :=
    Filter.eventually_all.mpr hev_j
  have hmem : Ioo (0 : ℝ) 1 ∩
      {α : ℝ | ∀ j : Fin N,
        supNormOn I (b j) + supNormOn I (d j) < fifScaleCoeff t j ^ α ∧
        supNormOn I (c j) + supNormOn I (e j) < fifScaleCoeff t j ^ α} ∈ 𝓝[>] (0 : ℝ) :=
    Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one) (mem_nhdsWithin_of_mem_nhds hev_all)
  obtain ⟨α, ⟨hα₀, hα₁⟩, hα_scale⟩ := Filter.nonempty_of_mem hmem
  exact ⟨α, hα₀, hα₁.le, hα_scale⟩

/-- Hölder smoothness of the first component $f_1$ of any fixed point $f \in C_e(I)$ of
`ehvfifRBOp` under `IsStrictColumnBounded`: there exist $K > 0$ and
$\alpha \in (0, 1]$ satisfying both $|f_1(x) - f_1(x')| \le K |x - x'|^\alpha$ for all
$x, x' \in [t_0, t_N]$ and the strict inequality $|f_1(x) - f_1(x')| < K |x - x'|^\alpha$ for all
distinct $x \ne x'$ in $[t_0, t_N]$. -/
theorem exists_holder_ehvfifFirstComp_of_isFixedPt {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ} (ht : StrictMono t)
    (hb : ∀ j, ∃ K, LipschitzOnWith K (b j) (Icc (t 0) (t (Fin.last N))))
    (hc : ∀ j, ∃ K, LipschitzOnWith K (c j) (Icc (t 0) (t (Fin.last N))))
    (hd : ∀ j, ∃ K, LipschitzOnWith K (d j) (Icc (t 0) (t (Fin.last N))))
    (he : ∀ j, ∃ K, LipschitzOnWith K (e j) (Icc (t 0) (t (Fin.last N))))
    (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
    (hp : ∀ j, ∃ K, LipschitzOnWith K (p j) (Icc (t 0) (t (Fin.last N))))
    (hq : ∀ j, ∃ K, LipschitzOnWith K (q j) (Icc (t 0) (t (Fin.last N))))
    {hb_cont : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last N)))}
    {hc_cont : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last N)))}
    {hd_cont : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last N)))}
    {he_cont : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last N)))}
    {hs_cont : ∀ j, Continuous (s j)} {hr_cont : ∀ j, Continuous (r j)}
    {hp_cont : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last N)))}
    {hq_cont : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last N)))}
    (hjoin : IsEHVFIFJoined t v w b c d e s r p q)
    (hcol : IsStrictColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e)
    {f : ehvfifEndpointSpace t v w}
    (hfix : ehvfifRBOp ht hb_cont hc_cont hd_cont he_cont hs_cont hr_cont hp_cont hq_cont
      hjoin f = f.1) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ α ≤ 1 ∧
      (∀ x ∈ Icc (t 0) (t (Fin.last N)), ∀ x' ∈ Icc (t 0) (t (Fin.last N)),
        |ehvfifFirstComp t f.1 x - ehvfifFirstComp t f.1 x'| ≤ K * |x - x'| ^ α) ∧
      (∀ x ∈ Icc (t 0) (t (Fin.last N)), ∀ x' ∈ Icc (t 0) (t (Fin.last N)), x ≠ x' →
        |ehvfifFirstComp t f.1 x - ehvfifFirstComp t f.1 x'| < K * |x - x'| ^ α) := by
  obtain ⟨α, hα₀, hα₁, hscale⟩ := exists_holder_exponent_of_isStrictColumnBounded ht hcol
  obtain ⟨C, _, _, hhold1⟩ := holderOnWith_of_ehvfifFunctionalEq hN ht hb hc hd he hs hr
    hp hq hα₀ hα₁ hscale (continuousOn_ehvfifExtend t f.1)
    (fun j _ hy ↦ ehvfifRBOp_fixedPt_fifSubMap ht hjoin hfix j hy)
  refine ⟨(C : ℝ) + 1, α, by positivity, hα₀, hα₁, fun x hx x' hx' ↦ ?_,
    fun x hx x' hx' hne ↦ ?_⟩
  · have hle := hhold1.dist_le hx hx'
    rw [Real.dist_eq, Real.dist_eq, ← ehvfifFirstComp_def, ← ehvfifFirstComp_def] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) α))
  · have hle := hhold1.dist_le hx hx'
    rw [Real.dist_eq, Real.dist_eq, ← ehvfifFirstComp_def, ← ehvfifFirstComp_def] at hle
    exact hle.trans_lt (mul_lt_mul_of_pos_right (by linarith)
      (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) α))

/-- Diagonal obstruction for the literal strict inequality $|g(x) - g(x')| < K |x - x'|^\alpha$:
for any nonempty set $I \subseteq \mathbb{R}$, function $g : \mathbb{R} \to \mathbb{R}$, constant
$K \in \mathbb{R}$, and positive exponent $\alpha > 0$, evaluating at $x = x'$ refutes the
unrestricted strict inequality. -/
theorem not_forall_lt_holder_diag {I : Set ℝ} (hI : I.Nonempty) (g : ℝ → ℝ) (K : ℝ)
    {α : ℝ} (hα : 0 < α) :
    ¬ ∀ x ∈ I, ∀ x' ∈ I, |g x - g x'| < K * |x - x'| ^ α := by
  rintro hall; obtain ⟨x₀, hx₀⟩ := hI
  have hdiag := hall x₀ hx₀ x₀ hx₀; simp [Real.zero_rpow hα.ne'] at hdiag

end HolderRegularity

/-! ### Upper Box-Counting Dimension of Planar Hölder Graphs -/

section HolderGraphBoxDimension

open Bornology Metric Set

private lemma exists_hasDiamCover_graphOn_Icc_of_holder {a b K α : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, ∀ x' ∈ Icc a b, |f x - f x'| ≤ K * |x - x'| ^ α)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ m : ℕ, HasDiamCover ε (Set.graphOn f (Icc a b)) m ∧
      (m : ℝ) ≤ (b - a + 1) * (2 * K + 1) * ε ^ (-(2 - α)) := by
  let m₁ : ℕ := ⌊(b - a) / ε⌋₊ + 1
  let m₂ : ℕ := ⌊2 * K * ε ^ α / ε⌋₊ + 1
  let xPt : Fin m₁ → ℝ := fun i ↦ a + (i.1 : ℝ) * ε
  let yBase : Fin m₁ → ℝ := fun i ↦ f (xPt i) - K * ε ^ α
  let boxSet : Fin m₁ × Fin m₂ → Set (ℝ × ℝ) := fun ⟨i, k⟩ ↦
    Icc (xPt i) (xPt i + ε) ×ˢ Icc (yBase i + (k.1 : ℝ) * ε) (yBase i + ((k.1 : ℝ) + 1) * ε)
  refine ⟨m₁ * m₂, ⟨fun p ↦ boxSet (finProdFinEquiv.symm p), ?_, fun p ↦ ?_⟩, ?_⟩
  · rintro _ ⟨x, hx_mem, rfl⟩
    let i_nat : ℕ := ⌊(x - a) / ε⌋₊
    have hi_lt : i_nat < m₁ := by
      dsimp only [i_nat, m₁]
      exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hx_mem.2])
        hε₀.le))
    let i : Fin m₁ := ⟨i_nat, hi_lt⟩
    have hx_lo : xPt i ≤ x := by
      dsimp only [xPt, i, i_nat]
      have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hx_mem.1) hε₀.le)
      linarith [(le_div_iff₀ hε₀).mp hfl]
    have hx_hi : x ≤ xPt i + ε := by
      dsimp only [xPt, i, i_nat]
      have hlt := (div_lt_iff₀ hε₀).mp (Nat.lt_floor_add_one ((x - a) / ε))
      linarith
    have hxi_Icc : xPt i ∈ Icc a b := by
      refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hε₀.le), ?_⟩
      dsimp only [xPt, i, i_nat]
      have hfl := Nat.floor_le (div_nonneg (sub_nonneg.mpr hx_mem.1) hε₀.le)
      linarith [(le_div_iff₀ hε₀).mp hfl, hx_mem.2]
    have hf_diff : |f x - f (xPt i)| ≤ K * ε ^ α := by
      have hdist : |x - xPt i| ≤ ε := by
        rw [abs_of_nonneg (sub_nonneg.mpr hx_lo)]
        linarith
      exact (hf x hx_mem (xPt i) hxi_Icc).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hdist hα₀.le) hK)
    have hf_bounds := abs_sub_le_iff.mp hf_diff
    have hy_nonneg : 0 ≤ f x - yBase i := by dsimp only [yBase]; linarith [hf_bounds.2]
    have hy_upper : f x - yBase i ≤ 2 * K * ε ^ α := by dsimp only [yBase]; linarith [hf_bounds.1]
    let k_nat : ℕ := ⌊(f x - yBase i) / ε⌋₊
    have hk_lt : k_nat < m₂ := by
      dsimp only [k_nat, m₂]
      exact Nat.lt_succ_of_le
        (Nat.floor_mono (div_le_div_of_nonneg_right hy_upper hε₀.le))
    let k : Fin m₂ := ⟨k_nat, hk_lt⟩
    have hy_lo : yBase i + (k.1 : ℝ) * ε ≤ f x := by
      dsimp only [k, k_nat]
      have hfl := Nat.floor_le (div_nonneg hy_nonneg hε₀.le)
      linarith [(le_div_iff₀ hε₀).mp hfl]
    have hy_hi : f x ≤ yBase i + ((k.1 : ℝ) + 1) * ε := by
      dsimp only [k, k_nat]
      have hlt := (div_lt_iff₀ hε₀).mp (Nat.lt_floor_add_one ((f x - yBase i) / ε))
      linarith
    refine mem_iUnion.mpr ⟨finProdFinEquiv (i, k), ?_⟩
    rw [Equiv.symm_apply_apply]
    exact ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
  · rcases hpk : finProdFinEquiv.symm p with ⟨i, k⟩
    dsimp only
    rw [hpk]
    have hdist : ∀ u ∈ boxSet (i, k), ∀ v ∈ boxSet (i, k), dist u v ≤ ε := by
      rintro ⟨u₁, u₂⟩ ⟨hu₁, hu₂⟩ ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le
        (abs_sub_le_iff.mpr ⟨by linarith [hu₁.2, hv₁.1], by linarith [hv₁.2, hu₁.1]⟩)
        (abs_sub_le_iff.mpr ⟨by linarith [hu₂.2, hv₂.1], by linarith [hv₂.2, hu₂.1]⟩)
    exact ⟨(isBounded_Icc _ _).prod (isBounded_Icc _ _), diam_le_of_forall_dist_le hε₀.le hdist⟩
  · have h1_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε₀).mpr hε₁.le
    have h1_rpow : 1 ≤ ε ^ (α - 1) := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge hε₀ hε₁.le (sub_nonpos.mpr hα₁)
    have hm₁_le : (m₁ : ℝ) ≤ (b - a + 1) * ε⁻¹ := by
      dsimp only [m₁]
      push_cast
      have hfl : (⌊(b - a) / ε⌋₊ : ℝ) ≤ (b - a) * ε⁻¹ := by
        rw [← div_eq_mul_inv]
        exact Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hε₀.le)
      linarith
    have hm₂_le : (m₂ : ℝ) ≤ (2 * K + 1) * ε ^ (α - 1) := by
      dsimp only [m₂]
      push_cast
      have hfl : (⌊2 * K * ε ^ α / ε⌋₊ : ℝ) ≤ 2 * K * ε ^ (α - 1) := by
        refine (Nat.floor_le (by positivity)).trans_eq ?_
        rw [mul_div_assoc, ← Real.rpow_sub_one hε₀.ne']
      linarith
    have hexp : ε⁻¹ * ε ^ (α - 1) = ε ^ (-(2 - α)) := by
      rw [← Real.rpow_neg_one ε, ← Real.rpow_add hε₀]
      congr 1
      ring
    push_cast
    calc (m₁ : ℝ) * (m₂ : ℝ)
      _ ≤ ((b - a + 1) * ε⁻¹) * ((2 * K + 1) * ε ^ (α - 1)) :=
          mul_le_mul hm₁_le hm₂_le (Nat.cast_nonneg m₂) (by positivity)
      _ = (b - a + 1) * (2 * K + 1) * (ε⁻¹ * ε ^ (α - 1)) := by ring
      _ = (b - a + 1) * (2 * K + 1) * ε ^ (-(2 - α)) := by rw [hexp]

/-- Every $\alpha$-Hölder function $f : \mathbb{R} \to \mathbb{R}$ ($\alpha \in (0, 1]$) on a
compact interval $[a, b]$ has a planar graph `Set.graphOn f (Icc a b)` with finite upper
box-counting dimension. -/
theorem hasFiniteUpperBoxDim_graphOn_Icc_of_holder {a b K α : ℝ} (hK : 0 ≤ K)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, ∀ x' ∈ Icc a b, |f x - f x'| ≤ K * |x - x'| ^ α) :
    HasFiniteUpperBoxDim (Set.graphOn f (Icc a b)) := by
  rcases lt_or_ge b a with hlt | hab
  · simp [Icc_eq_empty_of_lt hlt]
  · have hC : 0 < (b - a + 1) * (2 * K + 1) :=
      mul_pos (by linarith) (by linarith)
    exact hasFiniteUpperBoxDim_of_hasDiamCover_rpow hC (by linarith) zero_lt_one
      fun ε hε₀ hε₁ ↦ exists_hasDiamCover_graphOn_Icc_of_holder hab hK hα₀ hα₁ hf hε₀ hε₁

/-- Upper box-counting dimension bound $\overline{\dim}_{\mathrm{B}}(G(f)) \le 2 - \alpha$ in
$\mathbb{R} \times \mathbb{R}$ for any $\alpha$-Hölder function ($\alpha \in (0, 1]$) on
$[a, b]$. -/
theorem realUpperBoxDim_graphOn_Icc_le {a b K α : ℝ} (hK : 0 ≤ K)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, ∀ x' ∈ Icc a b, |f x - f x'| ≤ K * |x - x'| ^ α) :
    realUpperBoxDim (Set.graphOn f (Icc a b)) ≤ 2 - α := by
  rcases lt_or_ge b a with hlt | hab
  · simp [Icc_eq_empty_of_lt hlt]
    linarith
  · have hC : 0 < (b - a + 1) * (2 * K + 1) :=
      mul_pos (by linarith) (by linarith)
    exact realUpperBoxDim_le_of_hasDiamCover_rpow hC (by linarith) zero_lt_one
      fun ε hε₀ hε₁ ↦ exists_hasDiamCover_graphOn_Icc_of_holder hab hK hα₀ hα₁ hf hε₀ hε₁

/-- Closed $\varepsilon$-mesh square upper box-counting dimension bound
$\overline{\dim}_{\mathrm{B}}(G(f)) \le 2 - \alpha$ on `Fin 2 → ℝ` for any $\alpha$-Hölder
function ($\alpha \in (0, 1]$) on $[a, b]$. -/
theorem meshUpperBoxDim_planarGraphVec_Icc_le {a b K α : ℝ} (hK : 0 ≤ K)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, ∀ x' ∈ Icc a b, |f x - f x'| ≤ K * |x - x'| ^ α) :
    meshUpperBoxDim (planarGraphVec (Icc a b) f) ≤ 2 - α := by
  have hfin := hasFiniteUpperBoxDim_graphOn_Icc_of_holder hK hα₀ hα₁ hf
  have hbdd : IsBounded ((fun x ↦ (x, f x)) '' Icc a b) := by
    simpa only [Set.graphOn] using hfin.totallyBounded.isBounded
  rw [meshUpperBoxDim_planarGraphVec hbdd]
  simpa only [Set.graphOn] using realUpperBoxDim_graphOn_Icc_le hK hα₀ hα₁ hf

/-- Variant of `meshUpperBoxDim_planarGraphVec_Icc_le` assuming the strict off-diagonal
Hölder inequality $|f(x) - f(x')| < K |x - x'|^\alpha$ for all distinct $x \ne x'$ in $[a, b]$. -/
theorem meshUpperBoxDim_planarGraphVec_Icc_le_of_strict_holder {a b K α : ℝ} (hK : 0 ≤ K)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, ∀ x' ∈ Icc a b, x ≠ x' → |f x - f x'| < K * |x - x'| ^ α) :
    meshUpperBoxDim (planarGraphVec (Icc a b) f) ≤ 2 - α := by
  refine meshUpperBoxDim_planarGraphVec_Icc_le hK hα₀ hα₁ fun x hx x' hx' ↦ ?_
  by_cases hne : x = x'
  · subst hne; simp [Real.zero_rpow hα₀.ne']
  · exact (hf x hx x' hx' hne).le

/-- Sharpness of the upper exponent bound $\alpha \le 1$ in
`meshUpperBoxDim_planarGraphVec_Icc_le`: for every $\alpha > 1$, the constant zero function
on $[0, 1]$ satisfies $|f(x) - f(x')| \le 1 \cdot |x - x'|^\alpha$ while its planar graph has
upper box-counting dimension $1 > 2 - \alpha$. -/
theorem exists_holder_not_meshUpperBoxDim_le_two_sub_of_one_lt {α : ℝ} (hα : 1 < α) :
    ∃ f : ℝ → ℝ,
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1, |f x - f x'| ≤ 1 * |x - x'| ^ α) ∧
        ¬ meshUpperBoxDim (planarGraphVec (Icc (0 : ℝ) 1) f) ≤ 2 - α := by
  refine ⟨fun _ ↦ 0, fun x _ x' _ ↦ ?_, ?_⟩
  · simp only [sub_self, abs_zero, one_mul]
    exact Real.rpow_nonneg (abs_nonneg _) α
  · rw [meshUpperBoxDim_planarGraphVec_zero_Icc_zero_one]
    linarith

end HolderGraphBoxDimension

/-! ### Box-Counting Dimension of the EHVFIF and Non-Constant Witness -/

section EHVFIFBoxDimension

open Set

/-- Upper box-counting dimension bound $\overline{\dim}_{\mathrm{B}}(G(f_1)) \le 2 - \alpha$ in the
$\varepsilon$-mesh square formulation for the first component $f_1$ of any continuous path
$f \in C([t_0, t_N], \mathrm{WithLp}\,1\,(\mathbb{R} \times \mathbb{R}))$ satisfying the
$\alpha$-Hölder estimate ($\alpha \in (0, 1]$) on $[t_0, t_N]$. -/
theorem meshUpperBoxDim_ehvfifFirstComp_le {N : ℕ} {t : Fin (N + 1) → ℝ}
    {f : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))}
    {K α : ℝ} (hK : 0 ≤ K) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hhold : ∀ x ∈ Icc (t 0) (t (Fin.last N)), ∀ x' ∈ Icc (t 0) (t (Fin.last N)),
      |ehvfifFirstComp t f x - ehvfifFirstComp t f x'| ≤ K * |x - x'| ^ α) :
    meshUpperBoxDim
        (planarGraphVec (Icc (t 0) (t (Fin.last N))) (ehvfifFirstComp t f)) ≤ 2 - α :=
  meshUpperBoxDim_planarGraphVec_Icc_le hK hα₀ hα₁ hhold

/-- Off-diagonal strict-Hölder variant of `meshUpperBoxDim_ehvfifFirstComp_le`: if
$|f_1(x) - f_1(x')| < K |x - x'|^\alpha$ holds for all distinct $x \ne x'$ in $[t_0, t_N]$ with
$K \ge 0$ and $\alpha \in (0, 1]$, then $\overline{\dim}_{\mathrm{B}}(G(f_1)) \le 2 - \alpha$. -/
theorem meshUpperBoxDim_ehvfifFirstComp_le_of_strict_holder {N : ℕ} {t : Fin (N + 1) → ℝ}
    {f : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))}
    {K α : ℝ} (hK : 0 ≤ K) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hhold : ∀ x ∈ Icc (t 0) (t (Fin.last N)), ∀ x' ∈ Icc (t 0) (t (Fin.last N)), x ≠ x' →
      |ehvfifFirstComp t f x - ehvfifFirstComp t f x'| < K * |x - x'| ^ α) :
    meshUpperBoxDim
        (planarGraphVec (Icc (t 0) (t (Fin.last N))) (ehvfifFirstComp t f)) ≤ 2 - α :=
  meshUpperBoxDim_planarGraphVec_Icc_le_of_strict_holder hK hα₀ hα₁ hhold

/-- Upper box-counting dimension bound $\overline{\dim}_{\mathrm{B}}(G(f_1)) \le 2 - \alpha$ in
`Metric.realUpperBoxDim` for `ehvfifFirstComp t f` under the $\alpha$-Hölder estimate
($\alpha \in (0, 1]$) on $[t_0, t_N]$. -/
theorem realUpperBoxDim_ehvfifFirstComp_le {N : ℕ} {t : Fin (N + 1) → ℝ}
    {f : C(Set.Icc (t 0) (t (Fin.last N)), WithLp 1 (ℝ × ℝ))}
    {K α : ℝ} (hK : 0 ≤ K) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hhold : ∀ x ∈ Icc (t 0) (t (Fin.last N)), ∀ x' ∈ Icc (t 0) (t (Fin.last N)),
      |ehvfifFirstComp t f x - ehvfifFirstComp t f x'| ≤ K * |x - x'| ^ α) :
    Metric.realUpperBoxDim
        (Set.graphOn (ehvfifFirstComp t f) (Icc (t 0) (t (Fin.last N)))) ≤ 2 - α :=
  realUpperBoxDim_graphOn_Icc_le hK hα₀ hα₁ hhold

/-- Combined smoothness and box-counting dimension theorem for any fixed point $f \in C_e(I)$ of
`ehvfifRBOp` under `IsStrictColumnBounded`: there exist $K > 0$ and $\alpha \in (0, 1]$ such that
$f_1 = \mathrm{ehvfifFirstComp}\,t\,f$ satisfies both the non-strict and off-diagonal strict
$\alpha$-Hölder bounds on $I = [t_0, t_N]$ and
$\overline{\dim}_{\mathrm{B}}(G(f_1)) \le 2 - \alpha$ in both `meshUpperBoxDim` and
`Metric.realUpperBoxDim`. -/
theorem exists_holder_and_meshUpperBoxDim_ehvfifFirstComp {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ} (ht : StrictMono t)
    (hb : ∀ j, ∃ K, LipschitzOnWith K (b j) (Icc (t 0) (t (Fin.last N))))
    (hc : ∀ j, ∃ K, LipschitzOnWith K (c j) (Icc (t 0) (t (Fin.last N))))
    (hd : ∀ j, ∃ K, LipschitzOnWith K (d j) (Icc (t 0) (t (Fin.last N))))
    (he : ∀ j, ∃ K, LipschitzOnWith K (e j) (Icc (t 0) (t (Fin.last N))))
    (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
    (hp : ∀ j, ∃ K, LipschitzOnWith K (p j) (Icc (t 0) (t (Fin.last N))))
    (hq : ∀ j, ∃ K, LipschitzOnWith K (q j) (Icc (t 0) (t (Fin.last N))))
    {hb_cont : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last N)))}
    {hc_cont : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last N)))}
    {hd_cont : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last N)))}
    {he_cont : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last N)))}
    {hs_cont : ∀ j, Continuous (s j)} {hr_cont : ∀ j, Continuous (r j)}
    {hp_cont : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last N)))}
    {hq_cont : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last N)))}
    (hjoin : IsEHVFIFJoined t v w b c d e s r p q)
    (hcol : IsStrictColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e)
    {f : ehvfifEndpointSpace t v w}
    (hfix : ehvfifRBOp ht hb_cont hc_cont hd_cont he_cont hs_cont hr_cont hp_cont hq_cont
      hjoin f = f.1) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ α ≤ 1 ∧
      (∀ x ∈ Icc (t 0) (t (Fin.last N)), ∀ x' ∈ Icc (t 0) (t (Fin.last N)),
        |ehvfifFirstComp t f.1 x - ehvfifFirstComp t f.1 x'| ≤ K * |x - x'| ^ α) ∧
      (∀ x ∈ Icc (t 0) (t (Fin.last N)), ∀ x' ∈ Icc (t 0) (t (Fin.last N)), x ≠ x' →
        |ehvfifFirstComp t f.1 x - ehvfifFirstComp t f.1 x'| < K * |x - x'| ^ α) ∧
      meshUpperBoxDim
        (planarGraphVec (Icc (t 0) (t (Fin.last N))) (ehvfifFirstComp t f.1)) ≤ 2 - α ∧
      Metric.realUpperBoxDim
        (Set.graphOn (ehvfifFirstComp t f.1) (Icc (t 0) (t (Fin.last N)))) ≤ 2 - α := by
  obtain ⟨K, α, hK, hα₀, hα₁, hle, hlt⟩ :=
    exists_holder_ehvfifFirstComp_of_isFixedPt hN ht hb hc hd he hs hr hp hq hjoin hcol hfix
  exact ⟨K, α, hK, hα₀, hα₁, hle, hlt,
    meshUpperBoxDim_ehvfifFirstComp_le hK.le hα₀ hα₁ hle,
    realUpperBoxDim_ehvfifFirstComp_le hK.le hα₀ hα₁ hle⟩

/-- Concrete non-constant two-branch ($N = 2$) witness on $I = [0, 2]$ satisfying every hypothesis
of the EHVFIF smoothness and box-counting dimension theorems (`StrictMono t`, Lipschitz matrix and
join-up entries, `IsStrictColumnBounded`, Edelstein contractions $s_j, r_j$, and an explicit
non-constant fixed point $f(x) = (x, x)$ of `ehvfifRBOp` in $C_d(I)$). -/
theorem exists_nonconstant_ehvfif_smoothness_boxDim_witness :
    ∃ (t v w : Fin 3 → ℝ) (b c d e s r p q : Fin 2 → ℝ → ℝ)
      (ht : StrictMono t)
      (hb_cont : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last 2))))
      (hc_cont : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last 2))))
      (hd_cont : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last 2))))
      (he_cont : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last 2))))
      (hs_cont : ∀ j, Continuous (s j)) (hr_cont : ∀ j, Continuous (r j))
      (hp_cont : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last 2))))
      (hq_cont : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last 2))))
      (hjoin : IsEHVFIFJoined t v w b c d e s r p q)
      (f : ehvfifEndpointSpace t v w),
      ehvfifRBOp ht hb_cont hc_cont hd_cont he_cont hs_cont hr_cont hp_cont hq_cont hjoin f =
        f.1 ∧
      ehvfifFirstComp t f.1 (t 0) ≠ ehvfifFirstComp t f.1 (t (Fin.last 2)) ∧
      ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ α ≤ 1 ∧
        (∀ x ∈ Icc (t 0) (t (Fin.last 2)), ∀ x' ∈ Icc (t 0) (t (Fin.last 2)),
          |ehvfifFirstComp t f.1 x - ehvfifFirstComp t f.1 x'| ≤ K * |x - x'| ^ α) ∧
        meshUpperBoxDim
          (planarGraphVec (Icc (t 0) (t (Fin.last 2))) (ehvfifFirstComp t f.1)) ≤
            2 - α := by
  let t : Fin 3 → ℝ := fun k ↦ (k : ℝ)
  let b : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1 / 4
  let s : Fin 2 → ℝ → ℝ := fun _ x ↦ x / 2
  let p := ehvfifJoinP t t t b b s s
  let q := ehvfifJoinQ t t t b b s s
  have ht : StrictMono t := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  have hconst_lip : ∀ _ : Fin 2, ∃ K, LipschitzOnWith K (fun _ : ℝ ↦ (1 / 4 : ℝ))
      (Icc (t 0) (t (Fin.last 2))) := fun _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩
  have hp_lip := fun j : Fin 2 ↦ lipschitzOnWith_ehvfifJoinP t t t b b s s j
  have hq_lip := fun j : Fin 2 ↦ lipschitzOnWith_ehvfifJoinQ t t t b b s s j
  have hb_cont : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last 2))) := fun _ ↦ continuousOn_const
  have hs_cont : ∀ j, Continuous (s j) := fun _ ↦ continuous_id.div_const 2
  have hp_cont : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last 2))) := fun j ↦
    (continuous_ehvfifJoinP t t t b b s s j).continuousOn
  have hq_cont : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last 2))) := fun j ↦
    (continuous_ehvfifJoinQ t t t b b s s j).continuousOn
  have hjoin := isEHVFIFJoined_ehvfifJoin ht t t b b b b s s
  have hcol : IsStrictColumnBounded (Icc (t 0) (t (Fin.last 2))) b b b b := by
    rw [isStrictColumnBounded_iff]; intro j
    have hle : supNormOn (Icc (t 0) (t (Fin.last 2))) (b j) ≤ 1 / 4 :=
      supNormOn_le_of_forall_abs_le (by norm_num) fun _ _ ↦ by dsimp only [b]; norm_num
    exact ⟨by linarith, by linarith⟩
  let fMap : C(Icc (t 0) (t (Fin.last 2)), WithLp 1 (ℝ × ℝ)) :=
    ⟨fun x ↦ WithLp.toLp 1 (x.1, x.1),
      (WithLp.prod_continuous_toLp 1 ℝ ℝ).comp
        (continuous_subtype_val.prodMk continuous_subtype_val)⟩
  let f : ehvfifEndpointSpace t t t := ⟨fMap, mem_ehvfifEndpointSpace_iff.mpr
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  have hfix : ehvfifRBOp ht hb_cont hb_cont hb_cont hb_cont hs_cont hs_cont hp_cont hq_cont
      hjoin f = f.1 := by
    ext ⟨x, hx⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp ((iUnion_Icc_eq_Icc ht.monotone).symm ▸ hx)
    rw [ehvfifRBOp_eq_branch ht hb_cont hb_cont hb_cont hb_cont hs_cont hs_cont hp_cont hq_cont
      hjoin f hj]
    have hfst_eq : (ehvfifVerticalMap b b b b s s p q j (fifSubInvMap t j x)
        (f.1 ⟨fifSubInvMap t j x, fifSubInvMap_mapsTo_Icc ht j hj⟩)).fst = x := by
      rw [ehvfifVerticalMap_fst]
      change 1 / 4 * (fifSubInvMap t j x / 2) + 1 / 4 * (fifSubInvMap t j x / 2) +
          ehvfifJoinP t t t b b s s j (fifSubInvMap t j x) = x
      rw [ehvfifJoinP_apply, fifSubInvMap_apply, fifScaleCoeff_apply]
      dsimp only [b, s, t]; fin_cases j <;> simp [Fin.last] <;> ring
    have hsnd_eq : (ehvfifVerticalMap b b b b s s p q j (fifSubInvMap t j x)
        (f.1 ⟨fifSubInvMap t j x, fifSubInvMap_mapsTo_Icc ht j hj⟩)).snd = x := by
      rw [ehvfifVerticalMap_snd]
      change 1 / 4 * (fifSubInvMap t j x / 2) + 1 / 4 * (fifSubInvMap t j x / 2) +
          ehvfifJoinQ t t t b b s s j (fifSubInvMap t j x) = x
      rw [ehvfifJoinQ_apply, fifSubInvMap_apply, fifScaleCoeff_apply]
      dsimp only [b, s, t]; fin_cases j <;> simp [Fin.last] <;> ring
    exact (WithLp.equiv 1 (ℝ × ℝ)).injective (Prod.ext hfst_eq hsnd_eq)
  have hnonconst : ehvfifFirstComp t f.1 (t 0) ≠ ehvfifFirstComp t f.1 (t (Fin.last 2)) := by
    rw [ehvfifFirstComp_of_mem t f.1 (left_mem_Icc.mpr (ht.monotone (Fin.zero_le _))),
      ehvfifFirstComp_of_mem t f.1 (right_mem_Icc.mpr (ht.monotone (Fin.zero_le _)))]
    dsimp only [f, fMap, t]; norm_num [Fin.last]
  obtain ⟨K, α, hK, hα₀, hα₁, hle, _, hmesh, _⟩ :=
    exists_holder_and_meshUpperBoxDim_ehvfifFirstComp (by decide : 2 ≤ 2) ht
      hconst_lip hconst_lip hconst_lip hconst_lip
      (fun _ ↦ isEdelsteinContractive_half) (fun _ ↦ isEdelsteinContractive_half)
      hp_lip hq_lip hjoin hcol hfix
  exact ⟨t, t, t, b, b, b, b, s, s, p, q, ht, hb_cont, hb_cont, hb_cont, hb_cont,
    hs_cont, hs_cont, hp_cont, hq_cont, hjoin, f, hfix, hnonconst,
    K, α, hK, hα₀, hα₁, hle, hmesh⟩

end EHVFIFBoxDimension

/-! ### Direct Smoothness, Box Dimension, and Nonlinear Witnesses for `ehvfifFunction` -/

section ConstructedEHVFIFSmoothnessBoxDim

open Set
open scoped NNReal

section DirectCorollaries

variable {N : ℕ} (hN : 2 ≤ N)
  {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ}
  {K : Set (WithLp 1 (ℝ × ℝ))} (ht : StrictMono t)
  (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K)
  (hb : ∀ j, ∃ L, LipschitzOnWith L (b j) (Icc (t 0) (t (Fin.last N))))
  (hc : ∀ j, ∃ L, LipschitzOnWith L (c j) (Icc (t 0) (t (Fin.last N))))
  (hd : ∀ j, ∃ L, LipschitzOnWith L (d j) (Icc (t 0) (t (Fin.last N))))
  (he : ∀ j, ∃ L, LipschitzOnWith L (e j) (Icc (t 0) (t (Fin.last N))))
  (hp : ∀ j, ∃ L, LipschitzOnWith L (p j) (Icc (t 0) (t (Fin.last N))))
  (hq : ∀ j, ∃ L, LipschitzOnWith L (q j) (Icc (t 0) (t (Fin.last N))))
  (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
  (hjoin : IsEHVFIFJoined t v w b c d e s r p q)

private lemma ehvfifFirstComp_eq_ehvfifFunction
    (hcol : IsWeakColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e)
    (x : Icc (t 0) (t (Fin.last N))) :
    ehvfifFirstComp t (ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol hjoin) x.1 =
      ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol hjoin x := by
  rw [ehvfifFirstComp_of_mem t _ x.2, ehvfifFunction_apply]

/-- Hölder smoothness theorem applied directly to the constructed EHVFIF `ehvfifFunction`: under
`IsStrictColumnBounded`, there exist $C > 0$ and $\alpha \in (0, 1]$ such that
$|f_1(x) - f_1(x')| \le C |x - x'|^\alpha$ for all $x, x' \in I$ and
$|f_1(x) - f_1(x')| < C |x - x'|^\alpha$ for all distinct $x \ne x'$ in $I$. -/
theorem exists_holder_ehvfifFunction
    (hcol : IsStrictColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α ≤ 1 ∧
      (∀ x x' : Icc (t 0) (t (Fin.last N)),
        |ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin x -
          ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin x'| ≤
            C * |x.1 - x'.1| ^ α) ∧
      (∀ x x' : Icc (t 0) (t (Fin.last N)), x ≠ x' →
        |ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin x -
          ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin x'| <
            C * |x.1 - x'.1| ^ α) := by
  have : NeZero N := ⟨by omega⟩
  let fEnd : ehvfifEndpointSpace t v w :=
    ⟨ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin,
      ehvfifFixedPoint_mem_endpointSpace hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded
        hjoin⟩
  have hfix := ehvfifRBOp_ehvfifFixedPoint hN ht hK hb hc hd he hp hq hs hr
    hcol.isWeakColumnBounded hjoin
  obtain ⟨C, α, hC, hα₀, hα₁, hle, hlt⟩ :=
    exists_holder_ehvfifFirstComp_of_isFixedPt hN ht hb hc hd he hs hr hp hq hjoin hcol
      (f := fEnd) hfix
  refine ⟨C, α, hC, hα₀, hα₁, fun x x' ↦ ?_, fun x x' hne ↦ ?_⟩
  · simpa only [fEnd,
      ehvfifFirstComp_eq_ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hjoin
        hcol.isWeakColumnBounded] using hle x.1 x.2 x'.1 x'.2
  · have hval_ne : x.1 ≠ x'.1 := fun h ↦ hne (Subtype.ext h)
    simpa only [fEnd,
      ehvfifFirstComp_eq_ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hjoin
        hcol.isWeakColumnBounded] using hlt x.1 x.2 x'.1 x'.2 hval_ne

/-- Upper box-counting dimension bound $\overline{\dim}_{\mathrm{B}}(G(f_1)) \le 2 - \alpha$
applied directly to the planar graph of the constructed EHVFIF `ehvfifRealFun` over
$I = [t_0, t_N]$ for any Hölder exponent $\alpha \in (0, 1]$ of `ehvfifFunction`. -/
theorem meshUpperBoxDim_ehvfifRealFun_le
    (hcol : IsWeakColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e)
    {C α : ℝ} (hC : 0 ≤ C) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hhold : ∀ x x' : Icc (t 0) (t (Fin.last N)),
      |ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol hjoin x -
        ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol hjoin x'| ≤ C * |x.1 - x'.1| ^ α) :
    meshUpperBoxDim
      (planarGraphVec (Icc (t 0) (t (Fin.last N)))
        (ehvfifRealFun hN ht hK hb hc hd he hp hq hs hr hcol hjoin)) ≤ 2 - α := by
  refine meshUpperBoxDim_planarGraphVec_Icc_le hC hα₀ hα₁ fun x hx x' hx' ↦ ?_
  rw [ehvfifRealFun_of_mem hN ht hK hb hc hd he hp hq hs hr hcol hjoin hx,
    ehvfifRealFun_of_mem hN ht hK hb hc hd he hp hq hs hr hcol hjoin hx']
  exact hhold ⟨x, hx⟩ ⟨x', hx'⟩

/-- Combined Hölder smoothness and upper box-counting dimension theorem applied directly to the
constructed EHVFIF `ehvfifFunction` / `ehvfifRealFun` under `IsStrictColumnBounded`. -/
theorem exists_holder_and_meshUpperBoxDim_ehvfifFunction
    (hcol : IsStrictColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α ≤ 1 ∧
      (∀ x x' : Icc (t 0) (t (Fin.last N)),
        |ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin x -
          ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin x'| ≤
            C * |x.1 - x'.1| ^ α) ∧
      (∀ x x' : Icc (t 0) (t (Fin.last N)), x ≠ x' →
        |ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin x -
          ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin x'| <
            C * |x.1 - x'.1| ^ α) ∧
      meshUpperBoxDim
        (planarGraphVec (Icc (t 0) (t (Fin.last N)))
          (ehvfifRealFun hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin)) ≤
        2 - α ∧
      Metric.realUpperBoxDim
        (Set.graphOn (ehvfifRealFun hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin)
          (Icc (t 0) (t (Fin.last N)))) ≤ 2 - α := by
  obtain ⟨C, α, hC, hα₀, hα₁, hle, hlt⟩ :=
    exists_holder_ehvfifFunction hN ht hK hb hc hd he hp hq hs hr hjoin hcol
  have hreal_hold : ∀ x ∈ Icc (t 0) (t (Fin.last N)), ∀ x' ∈ Icc (t 0) (t (Fin.last N)),
      |ehvfifRealFun hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin x -
        ehvfifRealFun hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin x'| ≤
          C * |x - x'| ^ α := fun x hx x' hx' ↦ by
    rw [ehvfifRealFun_of_mem hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin hx,
      ehvfifRealFun_of_mem hN ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin hx']
    exact hle ⟨x, hx⟩ ⟨x', hx'⟩
  exact ⟨C, α, hC, hα₀, hα₁, hle, hlt,
    meshUpperBoxDim_ehvfifRealFun_le hN ht hK hb hc hd he hp hq hs hr hjoin
      hcol.isWeakColumnBounded hC.le hα₀ hα₁ hle,
    realUpperBoxDim_graphOn_Icc_le hC.le hα₀ hα₁ hreal_hold⟩

end DirectCorollaries

private lemma strictMono_zero_one_two : StrictMono (![0, 1, 2] : Fin 3 → ℝ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma lipschitzOnWith_const_fin_two (c₀ : ℝ) (I : Set ℝ) :
    ∀ _ : Fin 2, ∃ L : ℝ≥0, LipschitzOnWith L (fun _ : ℝ ↦ c₀) I :=
  fun _ ↦ ⟨0, (LipschitzWith.const c₀).lipschitzOnWith⟩

/-- Concrete non-Banach nonlinear two-subinterval ($N = 2$) EHVFIF witness on $[0, 2]$ with
non-collinear nodes $v = w = [0, 1, 0]$, coupled entries $b = c = d = e = 1 / 4$
(`IsStrictColumnBounded` and `IsNonvanishingColumnBounded`), and nonlinear contractions
$s_j = r_j = \mathrm{realEdelsteinMap}$, simultaneously inhabiting the EHVFIF construction, Hölder
smoothness, and box-counting dimension theorems while interpolating $(0, 0)$, $(1, 1)$, $(2, 0)$. -/
theorem exists_nonlinear_nonBanach_ehvfif_witness :
    ∃ (t v w : Fin 3 → ℝ) (b c d e s r p q : Fin 2 → ℝ → ℝ)
      (K : Set (WithLp 1 (ℝ × ℝ))) (ht : StrictMono t)
      (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K)
      (hb : ∀ j, ∃ L, LipschitzOnWith L (b j) (Icc (t 0) (t (Fin.last 2))))
      (hc : ∀ j, ∃ L, LipschitzOnWith L (c j) (Icc (t 0) (t (Fin.last 2))))
      (hd : ∀ j, ∃ L, LipschitzOnWith L (d j) (Icc (t 0) (t (Fin.last 2))))
      (he : ∀ j, ∃ L, LipschitzOnWith L (e j) (Icc (t 0) (t (Fin.last 2))))
      (hp : ∀ j, ∃ L, LipschitzOnWith L (p j) (Icc (t 0) (t (Fin.last 2))))
      (hq : ∀ j, ∃ L, LipschitzOnWith L (q j) (Icc (t 0) (t (Fin.last 2))))
      (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
      (hcol : IsStrictColumnBounded (Icc (t 0) (t (Fin.last 2))) b c d e)
      (hjoin : IsEHVFIFJoined t v w b c d e s r p q),
      IsNonvanishingColumnBounded (Icc (t 0) (t (Fin.last 2))) b c d e ∧
      (∀ j : Fin 2, ¬ IsBanachContraction (s j) ∧ ¬ IsBanachContraction (r j)) ∧
      ehvfifRealFun (le_refl 2) ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin 0 =
        0 ∧
      ehvfifRealFun (le_refl 2) ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin 1 =
        1 ∧
      ehvfifRealFun (le_refl 2) ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin 2 =
        0 ∧
      ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α ≤ 1 ∧
        (∀ x x' : Icc (t 0) (t (Fin.last 2)),
          |ehvfifFunction (le_refl 2) ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin
              x -
            ehvfifFunction (le_refl 2) ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded hjoin
              x'| ≤ C * |x.1 - x'.1| ^ α) ∧
        meshUpperBoxDim
          (planarGraphVec (Icc (t 0) (t (Fin.last 2)))
            (ehvfifRealFun (le_refl 2) ht hK hb hc hd he hp hq hs hr hcol.isWeakColumnBounded
              hjoin)) ≤ 2 - α := by
  let t : Fin 3 → ℝ := ![0, 1, 2]
  let v : Fin 3 → ℝ := ![0, 1, 0]
  let m : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1 / 4
  let s : Fin 2 → ℝ → ℝ := fun _ ↦ realEdelsteinMap
  let p := ehvfifJoinP t v v m m s s
  let q := ehvfifJoinQ t v v m m s s
  have ht : StrictMono t := strictMono_zero_one_two
  have hm := lipschitzOnWith_const_fin_two (1 / 4) (Icc (t 0) (t (Fin.last 2)))
  have hp := lipschitzOnWith_ehvfifJoinP t v v m m s s
  have hq := lipschitzOnWith_ehvfifJoinQ t v v m m s s
  have hs : ∀ j : Fin 2, IsEdelsteinContractive (s j) :=
    fun _ ↦ isEdelsteinContractive_realEdelsteinMap
  have hjoin := isEHVFIFJoined_ehvfifJoin ht v v m m m m s s
  have hsup : supNormOn (Icc (t 0) (t (Fin.last 2))) (fun _ ↦ (1 / 4 : ℝ)) ≤ 1 / 4 :=
    supNormOn_le_of_forall_abs_le (by norm_num) fun _ _ ↦ by norm_num
  have hstrict : IsStrictColumnBounded (Icc (t 0) (t (Fin.last 2))) m m m m := fun _ ↦ by
    change supNormOn (Icc (t 0) (t (Fin.last 2))) (fun _ ↦ (1 / 4 : ℝ)) +
      supNormOn (Icc (t 0) (t (Fin.last 2))) (fun _ ↦ (1 / 4 : ℝ)) < 1 ∧ _
    exact ⟨by linarith, by linarith⟩
  have hnonvan : IsNonvanishingColumnBounded (Icc (t 0) (t (Fin.last 2))) m m m m :=
    fun _ ↦ ⟨fun _ _ ↦ by dsimp [m]; norm_num,
      fun _ _ ↦ ⟨Or.inl (by dsimp [m]; norm_num), Or.inl (by dsimp [m]; norm_num)⟩⟩
  obtain ⟨K, hK⟩ := exists_ehvfifInvariantCompact_of_strictColumnBounded t v v hstrict
    (fun j ↦ (hm j).choose_spec.continuousOn) (fun j ↦ (hm j).choose_spec.continuousOn)
    (fun j ↦ (hm j).choose_spec.continuousOn) (fun j ↦ (hm j).choose_spec.continuousOn)
    (fun j ↦ (hp j).choose_spec.continuousOn) (fun j ↦ (hq j).choose_spec.continuousOn) hs hs
  obtain ⟨C, α, hC, hα₀, hα₁, hle, _, hmesh, _⟩ :=
    exists_holder_and_meshUpperBoxDim_ehvfifFunction (le_refl 2) ht hK hm hm hm hm hp hq hs hs
      hjoin hstrict
  exact ⟨t, v, v, m, m, m, m, s, s, p, q, K, ht, hK, hm, hm, hm, hm, hp, hq, hs, hs,
    hstrict, hjoin, hnonvan,
    fun _ ↦ ⟨not_isBanachContraction_realEdelsteinMap, not_isBanachContraction_realEdelsteinMap⟩,
    ehvfifRealFun_node (le_refl 2) ht hK hm hm hm hm hp hq hs hs hstrict.isWeakColumnBounded
      hjoin 0,
    ehvfifRealFun_node (le_refl 2) ht hK hm hm hm hm hp hq hs hs hstrict.isWeakColumnBounded
      hjoin 1,
    ehvfifRealFun_node (le_refl 2) ht hK hm hm hm hm hp hq hs hs hstrict.isWeakColumnBounded
      hjoin 2,
    C, α, hC, hα₀, hα₁, hle, hmesh⟩

/-- Critical boundary witness ($N = 2$ on $[0, 2]$) with $b = c = d = e = 1 / 2$
(`IsWeakColumnBounded` and `¬ IsStrictColumnBounded`) and $s_j = r_j = \mathrm{realEdelsteinMap}$,
demonstrating EHVFIF existence in the critical $= 1$ column-sum regime. -/
theorem exists_critical_weakColumnBounded_ehvfif_witness :
    ∃ (t v w : Fin 3 → ℝ) (b c d e s r p q : Fin 2 → ℝ → ℝ)
      (K : Set (WithLp 1 (ℝ × ℝ))) (ht : StrictMono t)
      (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K)
      (hb : ∀ j, ∃ L, LipschitzOnWith L (b j) (Icc (t 0) (t (Fin.last 2))))
      (hc : ∀ j, ∃ L, LipschitzOnWith L (c j) (Icc (t 0) (t (Fin.last 2))))
      (hd : ∀ j, ∃ L, LipschitzOnWith L (d j) (Icc (t 0) (t (Fin.last 2))))
      (he : ∀ j, ∃ L, LipschitzOnWith L (e j) (Icc (t 0) (t (Fin.last 2))))
      (hp : ∀ j, ∃ L, LipschitzOnWith L (p j) (Icc (t 0) (t (Fin.last 2))))
      (hq : ∀ j, ∃ L, LipschitzOnWith L (q j) (Icc (t 0) (t (Fin.last 2))))
      (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
      (hcol : IsWeakColumnBounded (Icc (t 0) (t (Fin.last 2))) b c d e)
      (hjoin : IsEHVFIFJoined t v w b c d e s r p q),
      ¬ IsStrictColumnBounded (Icc (t 0) (t (Fin.last 2))) b c d e ∧
      (∀ j : Fin 2, ¬ IsBanachContraction (s j) ∧ ¬ IsBanachContraction (r j)) ∧
      ehvfifRealFun (le_refl 2) ht hK hb hc hd he hp hq hs hr hcol hjoin 0 = 0 ∧
      ehvfifRealFun (le_refl 2) ht hK hb hc hd he hp hq hs hr hcol hjoin 1 = 1 ∧
      ehvfifRealFun (le_refl 2) ht hK hb hc hd he hp hq hs hr hcol hjoin 2 = 0 := by
  let t : Fin 3 → ℝ := ![0, 1, 2]
  let v : Fin 3 → ℝ := ![0, 1, 0]
  let m : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1 / 2
  let s : Fin 2 → ℝ → ℝ := fun _ ↦ realEdelsteinMap
  let p := ehvfifJoinP t v v m m s s
  let q := ehvfifJoinQ t v v m m s s
  have ht : StrictMono t := strictMono_zero_one_two
  have hm := lipschitzOnWith_const_fin_two (1 / 2) (Icc (t 0) (t (Fin.last 2)))
  have hp := lipschitzOnWith_ehvfifJoinP t v v m m s s
  have hq := lipschitzOnWith_ehvfifJoinQ t v v m m s s
  have hs : ∀ j : Fin 2, IsEdelsteinContractive (s j) :=
    fun _ ↦ isEdelsteinContractive_realEdelsteinMap
  have hjoin := isEHVFIFJoined_ehvfifJoin ht v v m m m m s s
  have hsup : supNormOn (Icc (t 0) (t (Fin.last 2))) (fun _ ↦ (1 / 2 : ℝ)) ≤ 1 / 2 :=
    supNormOn_le_of_forall_abs_le (by norm_num) fun _ _ ↦ by norm_num
  have hweak : IsWeakColumnBounded (Icc (t 0) (t (Fin.last 2))) m m m m := fun _ ↦ by
    change supNormOn (Icc (t 0) (t (Fin.last 2))) (fun _ ↦ (1 / 2 : ℝ)) +
      supNormOn (Icc (t 0) (t (Fin.last 2))) (fun _ ↦ (1 / 2 : ℝ)) ≤ 1 ∧ _
    exact ⟨by linarith, by linarith⟩
  have hnot_strict : ¬ IsStrictColumnBounded (Icc (t 0) (t (Fin.last 2))) m m m m := by
    intro hstr
    have h0_mem : t 0 ∈ Icc (t 0) (t (Fin.last 2)) :=
      left_mem_Icc.mpr (ht.monotone (Fin.zero_le _))
    have hge : 1 / 2 ≤ supNormOn (Icc (t 0) (t (Fin.last 2))) (fun _ ↦ (1 / 2 : ℝ)) := by
      have h1 := abs_le_supNormOn isCompact_Icc (continuousOn_const (c := (1 / 2 : ℝ))) h0_mem
      rwa [abs_of_pos (by norm_num)] at h1
    have hstr0 : supNormOn (Icc (t 0) (t (Fin.last 2))) (fun _ ↦ (1 / 2 : ℝ)) +
        supNormOn (Icc (t 0) (t (Fin.last 2))) (fun _ ↦ (1 / 2 : ℝ)) < 1 := (hstr 0).1
    linarith
  have hbdd : ∃ B : ℝ, ∀ j : Fin 2, ∀ z : ℝ, |s j z| ≤ B ∧ |s j z| ≤ B :=
    ⟨1, fun _ z ↦ ⟨(abs_realEdelsteinMap_lt_one z).le, (abs_realEdelsteinMap_lt_one z).le⟩⟩
  obtain ⟨K, hK⟩ := exists_ehvfifInvariantCompact_of_bddRange t v v hweak
    (fun j ↦ (hm j).choose_spec.continuousOn) (fun j ↦ (hm j).choose_spec.continuousOn)
    (fun j ↦ (hm j).choose_spec.continuousOn) (fun j ↦ (hm j).choose_spec.continuousOn)
    (fun j ↦ (hp j).choose_spec.continuousOn) (fun j ↦ (hq j).choose_spec.continuousOn) hbdd
  exact ⟨t, v, v, m, m, m, m, s, s, p, q, K, ht, hK, hm, hm, hm, hm, hp, hq, hs, hs,
    hweak, hjoin, hnot_strict,
    fun _ ↦ ⟨not_isBanachContraction_realEdelsteinMap, not_isBanachContraction_realEdelsteinMap⟩,
    ehvfifRealFun_node (le_refl 2) ht hK hm hm hm hm hp hq hs hs hweak hjoin 0,
    ehvfifRealFun_node (le_refl 2) ht hK hm hm hm hm hp hq hs hs hweak hjoin 1,
    ehvfifRealFun_node (le_refl 2) ht hK hm hm hm hm hp hq hs hs hweak hjoin 2⟩

end ConstructedEHVFIFSmoothnessBoxDim

end Papers.arxiv_2601_15658

end
