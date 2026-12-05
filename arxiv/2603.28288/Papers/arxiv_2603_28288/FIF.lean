module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, "FI-KAN:
   Fractal Interpolation Kolmogorov-Arnold Networks", arXiv:2603.28288 (v1),
   https://arxiv.org/abs/2603.28288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Topology.ContinuousMap.Interval

/-!
# Fractal Interpolation Functions (FIF) and Basis Decomposition

Formalization of the iterated function system (IFS) construction of fractal interpolation
functions, the Read--Bajraktarević (RB) contraction operator, Barnsley's existence and
uniqueness theorem (including uniqueness of the graph attractor), the FIF Kronecker basis
decomposition, and continuous dependence on vertical contraction parameters from
`arXiv:2603.28288v1`.

## Main declarations

* `Papers.arxiv_2603_28288.uniformGrid`, `affineSubMap`, `affineSubMapInv`, `fifShear`,
  `fifShift`, `fifIFSMap`: uniform grid and affine IFS maps (Definition `\label{def:fif}`).
* `Papers.arxiv_2603_28288.BoundaryFixedCMap`, `rbOp`, `contractingWith_rbOp`: the
  Read--Bajraktarević operator on continuous endpoint-fixing functions.
* `Papers.arxiv_2603_28288.existsUnique_fif`, `fif`, `fif_rb_eq`, `fif_apply_grid`,
  `eq_fif_of_rb_eq`, `fifGraph`, `graph_fif_is_unique_attractor`,
  `exists_other_attractor_fifIFSMap_one`: existence and uniqueness of the FIF and its IFS graph
  attractor for `2 ≤ N`, with `N = 1` singleton-attractor witness
  (Theorem `\label{thm:barnsley-existence}`).
* `Papers.arxiv_2603_28288.kroneckerOrd`, `fifBasis`, `fifBasis_apply_grid`,
  `fif_eq_sum_fifBasis`, `sum_fifBasis_eq_one`, `hatBasis`, `fifBasis_zero_eq_hat`: FIF basis
  system and partition of unity (Theorem `\label{thm:basis-decomposition}`).
* `Papers.arxiv_2603_28288.ContractionVec`, `norm_fifBasis_le`, `norm_fifBasis_sub_le`,
  `norm_fifBasis_sub_le_all`, `norm_fifBasis_sub_le_uniform`, `lipschitzOnWith_fifBasis`,
  `fifBasis_two_mid_one_third`, `fifBasis_sub_lower_bound_quadratic`,
  `not_exists_linear_inv_lipschitz_fifBasis`, `continuousOn_fifBasis`, `continuous_fifBasis`:
  sharp `(1 - δ)⁻²` uniform Lipschitz bounds, counterexample to `δ`-independent `(1 - δ)⁻¹`
  scaling, and continuity with respect to contraction parameters (Lemma `\label{lem:d-continuity}`).

## Source correspondence

* Definition `\label{def:fif}` (`main.tex`, lines 276--297)
* Theorem `\label{thm:barnsley-existence}` (`main.tex`,
  lines 306--309)
* Theorem `\label{thm:basis-decomposition}` (`main.tex`,
  lines 642--656)
* Lemma `\label{lem:d-continuity}` (`main.tex`, lines 682--691)

## Formalization Notes

* **Theorem 2.2**: While the continuous RB fixed point `fif` is
  unique for every `N ≥ 1`, uniqueness of `fifGraph` among nonempty compact IFS-invariant sets
  requires `2 ≤ N`; at `N = 1` the horizontal contraction factor is `(x_1 - x_0) / (b - a) = 1`
  and the singleton `{(a, y_0)}` is also invariant (`exists_other_attractor_fifIFSMap_one`).
* **Lemma 4.2 (`\label{lem:d-continuity}`, Eq. `\label{eq:d-lipschitz}`)**: Equation (13) states
  `‖φ_j(·; d) - φ_j(·; d')‖_∞ ≤ (C_j / (1 - δ)) ‖d - d'‖_∞` on `[-δ, δ]^N` with `C_j` depending
  only on the grid and `j`, because the proof substitutes `C_j = ‖φ_j(·; d')‖_∞` without bounding
  its `(1 - δ)⁻¹` growth as `δ → 1⁻`. On `[0, 1]` with `N = 2`, `j = 1`, we have
  `φ_1(1/3; (t, t)) = 2 / (3 (1 - t))` (`fifBasis_two_mid_one_third`), yielding a `Θ((1 - δ)⁻²)`
  lower bound (`fifBasis_sub_lower_bound_quadratic`) that refutes any `δ`-independent `(1 - δ)⁻¹`
  constant (`not_exists_linear_inv_lipschitz_fifBasis`). The sharp uniform `δ`-only bound on
  `[-δ, δ]^N` is `‖φ_j(·; d) - φ_j(·; d')‖ ≤ (1 / (1 - δ)^2) ‖d - d'‖`
  (`norm_fifBasis_sub_le_uniform`, `lipschitzOnWith_fifBasis`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28288

open scoped NNReal

section GridAndIFS

/-- Uniform partition point `x_i = a + i * (b - a) / N` on `[a, b]`. -/
def uniformGrid (a b : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  a + (i : ℝ) * (b - a) / N

theorem uniformGrid_def (a b : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    uniformGrid a b N i = a + (i : ℝ) * (b - a) / N := by rfl

@[simp]
theorem uniformGrid_zero (a b : ℝ) (N : ℕ) : uniformGrid a b N 0 = a := by simp [uniformGrid]

@[simp]
theorem uniformGrid_last {a b : ℝ} {N : ℕ} (hN : 0 < N) :
    uniformGrid a b N (Fin.last N) = b := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp [uniformGrid, hN']

private theorem uniformGrid_sub (a b : ℝ) (N : ℕ) (p q : Fin (N + 1)) :
    uniformGrid a b N q - uniformGrid a b N p = ((q : ℝ) - p) * ((b - a) / N) := by
  unfold uniformGrid; ring

/-- Monotonicity of uniform grid nodes when `a ≤ b` and `0 < N`. -/
theorem uniformGrid_mono {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    {i j : Fin (N + 1)} (hij : i ≤ j) : uniformGrid a b N i ≤ uniformGrid a b N j := by
  unfold uniformGrid
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hij' : (i : ℝ) ≤ j := Nat.cast_le.2 hij
  have hsub : 0 ≤ b - a := sub_nonneg.2 hab
  gcongr

/-- Every uniform grid node lies in `Set.Icc a b` when `a ≤ b` and `0 < N`. -/
theorem uniformGrid_mem_Icc {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    (i : Fin (N + 1)) : uniformGrid a b N i ∈ Set.Icc a b :=
  ⟨by simpa using uniformGrid_mono hab hN (Fin.zero_le i),
    by simpa [uniformGrid_last hN] using uniformGrid_mono hab hN (Fin.le_last i)⟩

/-- Every point of `[a, b]` belongs to at least one closed uniform subinterval `[x_i, x_{i+1}]`. -/
theorem exists_mem_uniformGrid_Icc {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ i : Fin N, x ∈ Set.Icc (uniformGrid a b N i.castSucc) (uniformGrid a b N i.succ) := by
  have hrec : ∀ k (hk : k ≤ N), x ≤ uniformGrid a b N ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∃ i : Fin N, x ∈ Set.Icc (uniformGrid a b N i.castSucc) (uniformGrid a b N i.succ) := by
    intro k
    induction k with
    | zero =>
      intro _ hle
      have h0 : x ≤ a := by simpa using hle
      exact ⟨⟨0, hN⟩, by simpa using hx.1,
        (le_antisymm h0 hx.1).le.trans (by simpa using uniformGrid_mono hab hN (Fin.zero_le _))⟩
    | succ k ih =>
      intro hk hle
      by_cases hprev : x ≤ uniformGrid a b N ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
      · exact ih (Nat.le_of_succ_le hk) hprev
      · exact ⟨⟨k, Nat.lt_of_succ_le hk⟩, le_of_not_ge hprev, hle⟩
  refine hrec N le_rfl ?_
  have hlast : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = Fin.last N := rfl
  rw [hlast, uniformGrid_last hN]; exact hx.2

/-- Affine map `L_i(x) = x_i + (x - a) / N` sending `[a, b]` onto `[x_i, x_{i+1}]`. -/
def affineSubMap (a b : ℝ) (N : ℕ) (i : Fin N) (x : ℝ) : ℝ :=
  uniformGrid a b N i.castSucc + (x - a) / N

theorem affineSubMap_def (a b : ℝ) (N : ℕ) (i : Fin N) (x : ℝ) :
    affineSubMap a b N i x = uniformGrid a b N i.castSucc + (x - a) / N := by rfl

@[simp]
theorem affineSubMap_left (a b : ℝ) (N : ℕ) (i : Fin N) :
    affineSubMap a b N i a = uniformGrid a b N i.castSucc := by simp [affineSubMap]

@[simp]
theorem affineSubMap_right {a b : ℝ} {N : ℕ} (hN : 0 < N) (i : Fin N) :
    affineSubMap a b N i b = uniformGrid a b N i.succ := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [affineSubMap, uniformGrid, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  field_simp [hN']; ring

/-- `affineSubMap a b N i` maps `Set.Icc a b` into `[x_i, x_{i+1}]`. -/
theorem affineSubMap_mem_subIcc {a b : ℝ} {N : ℕ} (hN : 0 < N)
    (i : Fin N) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    affineSubMap a b N i x ∈
      Set.Icc (uniformGrid a b N i.castSucc) (uniformGrid a b N i.succ) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine ⟨?_, ?_⟩
  · rw [← affineSubMap_left a b N i]; unfold affineSubMap; gcongr; exact hx.1
  · rw [← affineSubMap_right hN i]; unfold affineSubMap; gcongr; exact hx.2

/-- `affineSubMap a b N i` maps `Set.Icc a b` into `Set.Icc a b`. -/
theorem affineSubMap_mem_Icc {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    (i : Fin N) {x : ℝ} (hx : x ∈ Set.Icc a b) : affineSubMap a b N i x ∈ Set.Icc a b := by
  have hsub := affineSubMap_mem_subIcc hN i hx
  exact ⟨(uniformGrid_mem_Icc hab hN i.castSucc).1.trans hsub.1,
    hsub.2.trans (uniformGrid_mem_Icc hab hN i.succ).2⟩

/-- Inverse affine map `L_i⁻¹(u) = a + N * (u - x_i)` sending `[x_i, x_{i+1}]` onto `[a, b]`. -/
def affineSubMapInv (a b : ℝ) (N : ℕ) (i : Fin N) (x : ℝ) : ℝ :=
  a + (N : ℝ) * (x - uniformGrid a b N i.castSucc)

theorem affineSubMapInv_def (a b : ℝ) (N : ℕ) (i : Fin N) (x : ℝ) :
    affineSubMapInv a b N i x = a + (N : ℝ) * (x - uniformGrid a b N i.castSucc) := by rfl

@[simp]
theorem affineSubMapInv_affineSubMap {a b : ℝ} {N : ℕ} (hN : 0 < N) (i : Fin N) (x : ℝ) :
    affineSubMapInv a b N i (affineSubMap a b N i x) = x := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [affineSubMapInv, affineSubMap]; field_simp [hN']; ring

@[simp]
theorem affineSubMap_affineSubMapInv {a b : ℝ} {N : ℕ} (hN : 0 < N) (i : Fin N) (x : ℝ) :
    affineSubMap a b N i (affineSubMapInv a b N i x) = x := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [affineSubMapInv, affineSubMap]; field_simp [hN']; ring

/-- `affineSubMapInv a b N i` maps `[x_i, x_{i+1}]` into `Set.Icc a b`. -/
theorem affineSubMapInv_mem_Icc {a b : ℝ} {N : ℕ} (hN : 0 < N) {i : Fin N} {x : ℝ}
    (hx : x ∈ Set.Icc (uniformGrid a b N i.castSucc) (uniformGrid a b N i.succ)) :
    affineSubMapInv a b N i x ∈ Set.Icc a b := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hright : a + (N : ℝ) * (uniformGrid a b N i.succ - uniformGrid a b N i.castSucc) = b := by
    rw [← affineSubMap_right hN i]; exact affineSubMapInv_affineSubMap hN i b
  unfold affineSubMapInv; exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- Every point `x ∈ [a, b]` lies in the image of `[a, b]` under some `affineSubMap a b N i`. -/
theorem exists_affineSubMap_pt {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N)
    (x : Set.Icc a b) :
    ∃ (i : Fin N) (u : Set.Icc a b),
      x = ⟨affineSubMap a b N i u.1, affineSubMap_mem_Icc hab hN i u.2⟩ := by
  obtain ⟨i, hxi⟩ := exists_mem_uniformGrid_Icc hab hN x.2
  refine ⟨i, ⟨affineSubMapInv a b N i x.1, affineSubMapInv_mem_Icc hN hxi⟩, ?_⟩
  ext; simp [hN]

/-- Vertical shear parameter `c_i = (y_{i+1} - y_i - d_i (y_N - y_0)) / (b - a)`. -/
def fifShear (a b : ℝ) {N : ℕ} (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (i : Fin N) : ℝ :=
  (y i.succ - y i.castSucc - d i * (y (Fin.last N) - y 0)) / (b - a)

theorem fifShear_def (a b : ℝ) {N : ℕ} (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (i : Fin N) :
    fifShear a b y d i =
      (y i.succ - y i.castSucc - d i * (y (Fin.last N) - y 0)) / (b - a) := by rfl

/-- Vertical translation parameter `f_i = y_i - c_i * a - d_i * y_0`. -/
def fifShift (a b : ℝ) {N : ℕ} (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (i : Fin N) : ℝ :=
  y i.castSucc - fifShear a b y d i * a - d i * y 0

theorem fifShift_def (a b : ℝ) {N : ℕ} (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (i : Fin N) :
    fifShift a b y d i = y i.castSucc - fifShear a b y d i * a - d i * y 0 := by rfl

private theorem fif_vertical_left (a b : ℝ) {N : ℕ} (y : Fin (N + 1) → ℝ)
    (d : Fin N → ℝ) (i : Fin N) :
    fifShear a b y d i * a + d i * y 0 + fifShift a b y d i = y i.castSucc := by
  unfold fifShift; ring

private theorem fif_vertical_right {a b : ℝ} (hab : a < b) {N : ℕ} (y : Fin (N + 1) → ℝ)
    (d : Fin N → ℝ) (i : Fin N) :
    fifShear a b y d i * b + d i * y (Fin.last N) + fifShift a b y d i = y i.succ := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  simp only [fifShift, fifShear]; field_simp [hba]; ring

/-- The `i`-th affine IFS map `w_i(x, z) = (L_i(x), c_i x + d_i z + f_i)` on `[a, b] × ℝ`. -/
def fifIFSMap {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (i : Fin N) (p : Set.Icc a b × ℝ) :
    Set.Icc a b × ℝ :=
  (⟨affineSubMap a b N i p.1.1, affineSubMap_mem_Icc hab.le hN i p.1.2⟩,
    fifShear a b y d i * p.1.1 + d i * p.2 + fifShift a b y d i)

/-- Left endpoint interpolation `w_i(x_0, y_0) = (x_i, y_i)`. -/
theorem fifIFSMap_left_endpoint {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (i : Fin N) :
    fifIFSMap hab hN y d i (⟨a, Set.left_mem_Icc.2 hab.le⟩, y 0) =
      (⟨uniformGrid a b N i.castSucc, uniformGrid_mem_Icc hab.le hN i.castSucc⟩, y i.castSucc) :=
  Prod.ext (Subtype.ext (affineSubMap_left a b N i)) (fif_vertical_left a b y d i)

/-- Right endpoint interpolation `w_i(x_N, y_N) = (x_{i+1}, y_{i+1})`. -/
theorem fifIFSMap_right_endpoint {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (i : Fin N) :
    fifIFSMap hab hN y d i (⟨b, Set.right_mem_Icc.2 hab.le⟩, y (Fin.last N)) =
      (⟨uniformGrid a b N i.succ, uniformGrid_mem_Icc hab.le hN i.succ⟩, y i.succ) :=
  Prod.ext (Subtype.ext (affineSubMap_right hN i)) (fif_vertical_right hab y d i)

end GridAndIFS

section ReadBajraktarevic

/-- Continuous functions on `[a, b]` pinned to prescribed endpoint values `y₀` and `yN`. -/
abbrev BoundaryFixedCMap {a b : ℝ} (hab : a < b) (y₀ yN : ℝ) : Type :=
  {g : C(Set.Icc a b, ℝ) //
    g ⟨a, Set.left_mem_Icc.2 hab.le⟩ = y₀ ∧ g ⟨b, Set.right_mem_Icc.2 hab.le⟩ = yN}

/-- The affine interpolant connecting `(a, y₀)` to `(b, yN)` in `BoundaryFixedCMap`. -/
def linearBoundaryMap {a b : ℝ} (hab : a < b) (y₀ yN : ℝ) : BoundaryFixedCMap hab y₀ yN :=
  ⟨⟨fun x ↦ y₀ + (yN - y₀) * (x.1 - a) / (b - a), by fun_prop⟩, by simp, by
    have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
    simp only [ContinuousMap.coe_mk]; field_simp [hba]; ring⟩

theorem linearBoundaryMap_apply {a b : ℝ} (hab : a < b) (y₀ yN : ℝ) (x : Set.Icc a b) :
    (linearBoundaryMap hab y₀ yN).1 x = y₀ + (yN - y₀) * (x.1 - a) / (b - a) := by rfl

instance {a b : ℝ} (hab : a < b) (y₀ yN : ℝ) : Nonempty (BoundaryFixedCMap hab y₀ yN) :=
  ⟨linearBoundaryMap hab y₀ yN⟩

instance {a b : ℝ} (hab : a < b) (y₀ yN : ℝ) : CompleteSpace (BoundaryFixedCMap hab y₀ yN) :=
  ((isClosed_eq (continuous_eval_const _) continuous_const).inter
    (isClosed_eq (continuous_eval_const _) continuous_const)).completeSpace_coe

/-- Continuous extension of the `i`-th Read--Bajraktarević branch to all of `[a, b]`. -/
def rbBranch {a b : ℝ} (hab : a < b) {N : ℕ} (_hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (g : C(Set.Icc a b, ℝ)) (i : Fin N) :
    C(Set.Icc a b, ℝ) where
  toFun x :=
    let u := affineSubMapInv a b N i x.1
    fifShear a b y d i * u + d i * g (Set.projIcc a b hab.le u) + fifShift a b y d i
  continuous_toFun := by
    have hu : Continuous (fun x : Set.Icc a b ↦ affineSubMapInv a b N i x.1) := by
      unfold affineSubMapInv; fun_prop
    exact ((continuous_const.mul hu).add
      (continuous_const.mul (g.continuous.comp (continuous_projIcc.comp hu)))).add continuous_const

private theorem rbBranch_apply_affineSubMap {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (g : C(Set.Icc a b, ℝ))
    (i : Fin N) (x : Set.Icc a b) :
    rbBranch hab hN y d g i ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
      fifShear a b y d i * x.1 + d i * g x + fifShift a b y d i := by
  simp only [rbBranch, ContinuousMap.coe_mk, affineSubMapInv_affineSubMap hN,
    Set.projIcc_of_mem hab.le x.2]

private theorem rbBranch_left {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ)
    (g : BoundaryFixedCMap hab (y 0) (y (Fin.last N))) (i : Fin N) :
    rbBranch hab hN y d g.1 i
      ⟨uniformGrid a b N i.castSucc, uniformGrid_mem_Icc hab.le hN i.castSucc⟩ = y i.castSucc := by
  have heq : (⟨uniformGrid a b N i.castSucc, uniformGrid_mem_Icc hab.le hN i.castSucc⟩ :
      Set.Icc a b) = ⟨affineSubMap a b N i a,
        affineSubMap_mem_Icc hab.le hN i (Set.left_mem_Icc.2 hab.le)⟩ := by ext; simp
  rw [heq, rbBranch_apply_affineSubMap hab hN y d g.1 i ⟨a, Set.left_mem_Icc.2 hab.le⟩, g.2.1]
  exact fif_vertical_left a b y d i

private theorem rbBranch_right {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ)
    (g : BoundaryFixedCMap hab (y 0) (y (Fin.last N))) (i : Fin N) :
    rbBranch hab hN y d g.1 i
      ⟨uniformGrid a b N i.succ, uniformGrid_mem_Icc hab.le hN i.succ⟩ = y i.succ := by
  have heq : (⟨uniformGrid a b N i.succ, uniformGrid_mem_Icc hab.le hN i.succ⟩ :
      Set.Icc a b) = ⟨affineSubMap a b N i b,
        affineSubMap_mem_Icc hab.le hN i (Set.right_mem_Icc.2 hab.le)⟩ := by ext; simp [hN]
  rw [heq, rbBranch_apply_affineSubMap hab hN y d g.1 i ⟨b, Set.right_mem_Icc.2 hab.le⟩, g.2.2]
  exact fif_vertical_right hab y d i

private def rbPieceFun {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (g : C(Set.Icc a b, ℝ)) :
    ℕ → Set.Icc a b → ℝ :=
  Nat.rec (rbBranch hab hN y d g ⟨0, hN⟩) fun k prev x ↦
    if hk : k + 1 < N then
      if x.1 ≤ uniformGrid a b N ⟨k + 1, Nat.lt_succ_of_lt hk⟩ then prev x
      else rbBranch hab hN y d g ⟨k + 1, hk⟩ x
    else prev x

private theorem rbPieceFun_succ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (g : C(Set.Icc a b, ℝ)) (k : ℕ) (x : Set.Icc a b) :
    rbPieceFun hab hN y d g (k + 1) x =
      if hk : k + 1 < N then
        if x.1 ≤ uniformGrid a b N ⟨k + 1, Nat.lt_succ_of_lt hk⟩ then
          rbPieceFun hab hN y d g k x
        else rbBranch hab hN y d g ⟨k + 1, hk⟩ x
      else rbPieceFun hab hN y d g k x := rfl

private theorem rbPieceFun_eq_rbBranch {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ)
    (g : BoundaryFixedCMap hab (y 0) (y (Fin.last N))) :
    ∀ k (_hk : k < N) {i : Fin N}, i.val ≤ k → ∀ {x : Set.Icc a b},
      x.1 ∈ Set.Icc (uniformGrid a b N i.castSucc) (uniformGrid a b N i.succ) →
      rbPieceFun hab hN y d g.1 k x = rbBranch hab hN y d g.1 i x
  | 0, _, i, hik, _, _ => by
    have hi0 : i = ⟨0, hN⟩ := Fin.ext (Nat.eq_zero_of_le_zero hik); subst hi0; rfl
  | m + 1, hk, i, hik, x, hx => by
    rw [rbPieceFun_succ, dite_eq_left_of_eq_true (eq_true hk)]
    split_ifs with hle
    · by_cases him : i.val ≤ m
      · exact rbPieceFun_eq_rbBranch hab hN y d g m (Nat.lt_of_succ_lt hk) him hx
      · have him_eq : i = ⟨m + 1, hk⟩ := Fin.ext (by dsimp only; omega)
        subst him_eq
        have hxm : x = ⟨uniformGrid a b N ⟨m + 1, Nat.lt_succ_of_lt hk⟩,
            uniformGrid_mem_Icc hab.le hN _⟩ := Subtype.ext (le_antisymm hle hx.1)
        subst hxm
        have hmem : uniformGrid a b N ⟨m + 1, Nat.lt_succ_of_lt hk⟩ ∈
            Set.Icc (uniformGrid a b N (⟨m, Nat.lt_of_succ_lt hk⟩ : Fin N).castSucc)
              (uniformGrid a b N (⟨m, Nat.lt_of_succ_lt hk⟩ : Fin N).succ) :=
          ⟨uniformGrid_mono hab.le hN (Fin.castSucc_le_succ _), le_rfl⟩
        have hright := rbBranch_right hab hN y d g ⟨m, Nat.lt_of_succ_lt hk⟩
        have hsucc : (⟨m, Nat.lt_of_succ_lt hk⟩ : Fin N).succ =
            ⟨m + 1, Nat.lt_succ_of_lt hk⟩ := rfl
        rw [hsucc] at hright
        rw [rbPieceFun_eq_rbBranch hab hN y d g m (Nat.lt_of_succ_lt hk)
            (i := ⟨m, Nat.lt_of_succ_lt hk⟩) le_rfl hmem, hright]
        exact (rbBranch_left hab hN y d g ⟨m + 1, hk⟩).symm
    · have him_eq : i = ⟨m + 1, hk⟩ := by
        by_contra hne
        have hne' : i.val ≠ m + 1 := fun h ↦ hne (Fin.ext h)
        exact hle (hx.2.trans (uniformGrid_mono hab.le hN (Fin.mk_le_mk.2 (by omega))))
      subst him_eq; rfl

private theorem rbPieceFun_continuous {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ)
    (g : BoundaryFixedCMap hab (y 0) (y (Fin.last N))) :
    ∀ k, Continuous (rbPieceFun hab hN y d g.1 k)
  | 0 => (rbBranch hab hN y d g.1 ⟨0, hN⟩).continuous
  | m + 1 => by
    by_cases hm : m + 1 < N
    · have hfn : rbPieceFun hab hN y d g.1 (m + 1) = fun x ↦
          if x.1 ≤ uniformGrid a b N ⟨m + 1, Nat.lt_succ_of_lt hm⟩ then
            rbPieceFun hab hN y d g.1 m x
          else rbBranch hab hN y d g.1 ⟨m + 1, hm⟩ x :=
        funext fun x ↦ (rbPieceFun_succ hab hN y d g.1 m x).trans
          (dite_eq_left_of_eq_true (eq_true hm))
      rw [hfn]
      refine (rbPieceFun_continuous hab hN y d g m).if_le
        (rbBranch hab hN y d g.1 ⟨m + 1, hm⟩).continuous
        continuous_subtype_val continuous_const fun x hx ↦ ?_
      have hxk : x = ⟨uniformGrid a b N ⟨m + 1, Nat.lt_succ_of_lt hm⟩,
          uniformGrid_mem_Icc hab.le hN _⟩ := Subtype.ext hx
      subst hxk
      have hmem : uniformGrid a b N ⟨m + 1, Nat.lt_succ_of_lt hm⟩ ∈
          Set.Icc (uniformGrid a b N (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin N).castSucc)
            (uniformGrid a b N (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin N).succ) :=
        ⟨uniformGrid_mono hab.le hN (Fin.castSucc_le_succ _), le_rfl⟩
      have hright := rbBranch_right hab hN y d g ⟨m, Nat.lt_of_succ_lt hm⟩
      have hsucc : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin N).succ =
          ⟨m + 1, Nat.lt_succ_of_lt hm⟩ := rfl
      rw [hsucc] at hright
      rw [rbPieceFun_eq_rbBranch hab hN y d g m (Nat.lt_of_succ_lt hm)
          (i := ⟨m, Nat.lt_of_succ_lt hm⟩) le_rfl hmem, hright]
      exact (rbBranch_left hab hN y d g ⟨m + 1, hm⟩).symm
    · have hfn : rbPieceFun hab hN y d g.1 (m + 1) = rbPieceFun hab hN y d g.1 m :=
        funext fun x ↦ (rbPieceFun_succ hab hN y d g.1 m x).trans
          (dite_eq_right_of_eq_false (eq_false hm))
      rw [hfn]; exact rbPieceFun_continuous hab hN y d g m

/-- The Read--Bajraktarević operator `T` on `BoundaryFixedCMap hab (y 0) (y (Fin.last N))`. -/
def rbOp {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ)
    (g : BoundaryFixedCMap hab (y 0) (y (Fin.last N))) :
    BoundaryFixedCMap hab (y 0) (y (Fin.last N)) :=
  ⟨⟨rbPieceFun hab hN y d g.1 (N - 1), rbPieceFun_continuous hab hN y d g (N - 1)⟩,
    by
      have h0 := rbPieceFun_eq_rbBranch hab hN y d g (N - 1) (Nat.sub_lt hN zero_lt_one)
        (i := ⟨0, hN⟩) (Nat.zero_le _) (x := ⟨a, Set.left_mem_Icc.2 hab.le⟩)
        ⟨by simp, by simpa using (uniformGrid_mem_Icc hab.le hN (⟨0, hN⟩ : Fin N).succ).1⟩
      dsimp only [ContinuousMap.coe_mk]
      rw [h0]; simpa using rbBranch_left hab hN y d g ⟨0, hN⟩,
    by
      let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      have hlast_idx : iLast.succ = Fin.last N := by ext; simp [iLast]; omega
      have hb_eq : (⟨b, Set.right_mem_Icc.2 hab.le⟩ : Set.Icc a b) =
          ⟨uniformGrid a b N iLast.succ, uniformGrid_mem_Icc hab.le hN iLast.succ⟩ := by
        ext; simp [hlast_idx, hN]
      have hN' := rbPieceFun_eq_rbBranch hab hN y d g (N - 1) (Nat.sub_lt hN zero_lt_one)
        (i := iLast) le_rfl (x := ⟨uniformGrid a b N iLast.succ,
          uniformGrid_mem_Icc hab.le hN iLast.succ⟩)
        ⟨uniformGrid_mono hab.le hN (Fin.castSucc_le_succ _), le_rfl⟩
      dsimp only [ContinuousMap.coe_mk]
      rw [congrArg (rbPieceFun hab hN y d g.1 (N - 1)) hb_eq, hN']
      have hr := rbBranch_right hab hN y d g iLast; simpa [hlast_idx] using hr⟩

/-- The Read--Bajraktarević functional equation `(T g)(L_i(x)) = c_i x + d_i g(x) + f_i`. -/
theorem rbOp_apply_affineSubMap {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ)
    (g : BoundaryFixedCMap hab (y 0) (y (Fin.last N)))
    (i : Fin N) (x : Set.Icc a b) :
    (rbOp hab hN y d g).1
      ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
      fifShear a b y d i * x.1 + d i * g.1 x + fifShift a b y d i := by
  change rbPieceFun hab hN y d g.1 (N - 1) _ = _
  rw [rbPieceFun_eq_rbBranch hab hN y d g (N - 1) (Nat.sub_lt hN zero_lt_one)
    (Nat.le_sub_one_of_lt i.2) (affineSubMap_mem_subIcc hN i x.2)]
  exact rbBranch_apply_affineSubMap hab hN y d g.1 i x

/-- `rbOp` interpolates `(x_k, y_k)` at every grid node `k : Fin (N + 1)`. -/
theorem rbOp_apply_grid {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ)
    (g : BoundaryFixedCMap hab (y 0) (y (Fin.last N))) (k : Fin (N + 1)) :
    (rbOp hab hN y d g).1 ⟨uniformGrid a b N k, uniformGrid_mem_Icc hab.le hN k⟩ = y k := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · have h0 : (⟨uniformGrid a b N 0, uniformGrid_mem_Icc hab.le hN 0⟩ : Set.Icc a b) =
        ⟨a, Set.left_mem_Icc.2 hab.le⟩ := by ext; simp
    rw [h0]; exact (rbOp hab hN y d g).2.1
  · have hi : (⟨uniformGrid a b N i.succ, uniformGrid_mem_Icc hab.le hN i.succ⟩ : Set.Icc a b) =
        ⟨affineSubMap a b N i b,
          affineSubMap_mem_Icc hab.le hN i (Set.right_mem_Icc.2 hab.le)⟩ := by
      ext; simp [hN]
    rw [hi]
    exact (rbOp_apply_affineSubMap hab hN y d g i ⟨b, Set.right_mem_Icc.2 hab.le⟩).trans
      (by rw [g.2.2]; exact fif_vertical_right hab y d i)

/-- Maximum vertical contraction factor `d_max = max_i |d_i|` as a `ℝ≥0`. -/
def maxContraction {N : ℕ} (d : Fin N → ℝ) : ℝ≥0 := Finset.univ.sup fun i ↦ ‖d i‖₊

theorem maxContraction_def {N : ℕ} (d : Fin N → ℝ) :
    maxContraction d = Finset.univ.sup fun i ↦ ‖d i‖₊ := by rfl

/-- `maxContraction d < 1` whenever `0 < N` and `|d i| < 1` for all `i`. -/
theorem maxContraction_lt_one {N : ℕ} (_hN : 0 < N) {d : Fin N → ℝ} (hd : ∀ i, |d i| < 1) :
    maxContraction d < 1 := by
  rw [maxContraction, Finset.sup_lt_iff zero_lt_one]; intro i _; exact_mod_cast hd i

/-- The Read--Bajraktarević operator is a contraction with constant `maxContraction d < 1`. -/
theorem contractingWith_rbOp {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) {d : Fin N → ℝ} (hd : ∀ i, |d i| < 1) :
    ContractingWith (maxContraction d) (rbOp hab hN y d) := by
  refine ⟨maxContraction_lt_one hN hd, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
    ContinuousMap.norm_le _ (mul_nonneg (maxContraction d).coe_nonneg (norm_nonneg _))]
  intro x
  obtain ⟨i, u, rfl⟩ := exists_affineSubMap_pt hab.le hN x
  rw [ContinuousMap.sub_apply, rbOp_apply_affineSubMap, rbOp_apply_affineSubMap]
  have hsub : (fifShear a b y d i * u.1 + d i * g₁.1 u + fifShift a b y d i) -
      (fifShear a b y d i * u.1 + d i * g₂.1 u + fifShift a b y d i) =
      d i * (g₁.1 - g₂.1) u := by simp only [ContinuousMap.sub_apply]; ring
  rw [Real.norm_eq_abs, hsub, abs_mul]
  exact mul_le_mul (Finset.le_sup (f := fun j : Fin N ↦ ‖d j‖₊) (Finset.mem_univ i))
    ((g₁.1 - g₂.1).norm_coe_le_norm u) (abs_nonneg _) (maxContraction d).coe_nonneg

private theorem endpoint_values_of_rb_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) {d : Fin N → ℝ} (hd : ∀ i, |d i| < 1) {f : C(Set.Icc a b, ℝ)}
    (hf : ∀ (i : Fin N) (x : Set.Icc a b),
      f ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
        fifShear a b y d i * x.1 + d i * f x + fifShift a b y d i) :
    f ⟨a, Set.left_mem_Icc.2 hab.le⟩ = y 0 ∧
      f ⟨b, Set.right_mem_Icc.2 hab.le⟩ = y (Fin.last N) := by
  refine ⟨?_, ?_⟩
  · let ptA : Set.Icc a b := ⟨a, Set.left_mem_Icc.2 hab.le⟩
    have h0 := hf ⟨0, hN⟩ ptA
    have ha : (⟨affineSubMap a b N ⟨0, hN⟩ ptA.1,
        affineSubMap_mem_Icc hab.le hN ⟨0, hN⟩ ptA.2⟩ : Set.Icc a b) = ptA := by ext; simp [ptA]
    rw [ha] at h0
    have hvl : fifShear a b y d ⟨0, hN⟩ * ptA.1 + d ⟨0, hN⟩ * y 0 + fifShift a b y d ⟨0, hN⟩ =
        y 0 := fif_vertical_left a b y d ⟨0, hN⟩
    have hne : 1 - d ⟨0, hN⟩ ≠ 0 := sub_ne_zero.2 (ne_of_gt (abs_lt.1 (hd ⟨0, hN⟩)).2)
    exact sub_eq_zero.1 ((mul_eq_zero.1 (show (1 - d ⟨0, hN⟩) * (f ptA - y 0) = 0 by linarith))
      |>.resolve_left hne)
  · let ptB : Set.Icc a b := ⟨b, Set.right_mem_Icc.2 hab.le⟩
    let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    have hlast_idx : iLast.succ = Fin.last N := by ext; simp [iLast]; omega
    have hN' := hf iLast ptB
    have hb : (⟨affineSubMap a b N iLast ptB.1,
        affineSubMap_mem_Icc hab.le hN iLast ptB.2⟩ : Set.Icc a b) = ptB := by
      ext; simp [ptB, hN, hlast_idx]
    rw [hb] at hN'
    have hvr := fif_vertical_right hab y d iLast
    rw [hlast_idx] at hvr
    have hne : 1 - d iLast ≠ 0 := sub_ne_zero.2 (ne_of_gt (abs_lt.1 (hd iLast)).2)
    exact sub_eq_zero.1 ((mul_eq_zero.1
      (show (1 - d iLast) * (f ptB - y (Fin.last N)) = 0 by linarith)).resolve_left hne)

/-- Existence and uniqueness of the continuous Read--Bajraktarević fixed point (Theorem 2.2). -/
theorem existsUnique_fif {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) :
    ∃! f : C(Set.Icc a b, ℝ),
      ∀ (i : Fin N) (x : Set.Icc a b),
        f ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
          fifShear a b y d i * x.1 + d i * f x + fifShift a b y d i := by
  let hc := contractingWith_rbOp hab hN y hd
  let fp := hc.fixedPoint (rbOp hab hN y d)
  have hfp : rbOp hab hN y d fp = fp := hc.fixedPoint_isFixedPt
  refine ⟨fp.1, fun i x ↦ ?_, fun f hf ↦ ?_⟩
  · have h := rbOp_apply_affineSubMap hab hN y d fp i x; rwa [hfp] at h
  · let g : BoundaryFixedCMap hab (y 0) (y (Fin.last N)) :=
      ⟨f, endpoint_values_of_rb_eq hab hN y hd hf⟩
    have hfix : Function.IsFixedPt (rbOp hab hN y d) g := by
      apply Subtype.ext; ext x
      obtain ⟨i, u, rfl⟩ := exists_affineSubMap_pt hab.le hN x
      rw [rbOp_apply_affineSubMap, hf]
    exact congrArg Subtype.val (hc.fixedPoint_unique hfix)

/-- The unique continuous fractal interpolation function `f* : C(Set.Icc a b, ℝ)`. -/
def fif {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) : C(Set.Icc a b, ℝ) :=
  ((contractingWith_rbOp hab hN y hd).fixedPoint (rbOp hab hN y d)).1

/-- The FIF satisfies the Read--Bajraktarević functional equation on every subinterval. -/
theorem fif_rb_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1)
    (i : Fin N) (x : Set.Icc a b) :
    fif hab hN y d hd ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
      fifShear a b y d i * x.1 + d i * fif hab hN y d hd x + fifShift a b y d i := by
  let hc := contractingWith_rbOp hab hN y hd
  have h := rbOp_apply_affineSubMap hab hN y d (hc.fixedPoint (rbOp hab hN y d)) i x
  have hfp : rbOp hab hN y d (hc.fixedPoint (rbOp hab hN y d)) =
      hc.fixedPoint (rbOp hab hN y d) := hc.fixedPoint_isFixedPt
  rwa [hfp] at h

/-- The FIF interpolates `y k` at every uniform grid point `x_k`. -/
theorem fif_apply_grid {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (k : Fin (N + 1)) :
    fif hab hN y d hd ⟨uniformGrid a b N k, uniformGrid_mem_Icc hab.le hN k⟩ = y k := by
  let hc := contractingWith_rbOp hab hN y hd
  have h := rbOp_apply_grid hab hN y d (hc.fixedPoint (rbOp hab hN y d)) k
  have hfp : rbOp hab hN y d (hc.fixedPoint (rbOp hab hN y d)) =
      hc.fixedPoint (rbOp hab hN y d) := hc.fixedPoint_isFixedPt
  rwa [hfp] at h

/-- Uniqueness characterization: any continuous function satisfying the RB equation equals `fif`. -/
theorem eq_fif_of_rb_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1)
    {f : C(Set.Icc a b, ℝ)}
    (hf : ∀ (i : Fin N) (x : Set.Icc a b),
      f ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
        fifShear a b y d i * x.1 + d i * f x + fifShift a b y d i) :
    f = fif hab hN y d hd :=
  (existsUnique_fif hab hN y d hd).unique hf (fif_rb_eq hab hN y d hd)

/-- The compact nonempty graph `{(x, fif x) | x ∈ [a, b]}` in `Set.Icc a b × ℝ`. -/
def fifGraph {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) :
    TopologicalSpace.NonemptyCompacts (Set.Icc a b × ℝ) where
  carrier := Set.range fun x : Set.Icc a b ↦ (x, fif hab hN y d hd x)
  isCompact' := isCompact_range (continuous_id.prodMk (fif hab hN y d hd).continuous)
  nonempty' :=
    let _ : Nonempty (Set.Icc a b) := ⟨⟨a, Set.left_mem_Icc.2 hab.le⟩⟩
    Set.range_nonempty _

private structure WeightedPt (a b θ : ℝ) where
  val : Set.Icc a b × ℝ

private def weightedDist (a b θ : ℝ) (p q : WeightedPt a b θ) : ℝ :=
  |p.val.1.1 - q.val.1.1| + θ * |p.val.2 - q.val.2|

@[instance_reducible]
private def weightedMetricSpace {a b θ : ℝ} (hθ : 0 < θ) : MetricSpace (WeightedPt a b θ) where
  dist := weightedDist a b θ
  dist_self p := by simp [weightedDist]
  dist_comm p q := by simp [weightedDist, abs_sub_comm]
  dist_triangle p q r := by
    simp only [weightedDist]
    have h1 := abs_sub_le p.val.1.1 q.val.1.1 r.val.1.1
    have h2 := abs_sub_le p.val.2 q.val.2 r.val.2
    nlinarith
  eq_of_dist_eq_zero {p q} h := by
    simp only [weightedDist] at h
    have hx_nn := abs_nonneg (p.val.1.1 - q.val.1.1)
    have hy_nn := abs_nonneg (p.val.2 - q.val.2)
    have hx0 : |p.val.1.1 - q.val.1.1| = 0 := by nlinarith
    have hy0 : |p.val.2 - q.val.2| = 0 := by nlinarith
    have hx : p.val.1 = q.val.1 := Subtype.ext (sub_eq_zero.1 (abs_eq_zero.1 hx0))
    have hy : p.val.2 = q.val.2 := sub_eq_zero.1 (abs_eq_zero.1 hy0)
    cases p with | mk vp => cases q with | mk vq => cases vp; cases vq; simp_all
  edist_dist p q := rfl

private def weightedEquiv {a b θ : ℝ} (hθ : 0 < θ) :
    let _ := weightedMetricSpace (a := a) (b := b) hθ
    WeightedPt a b θ ≃ₜ Set.Icc a b × ℝ := by
  let _ := weightedMetricSpace (a := a) (b := b) hθ
  refine
    { toFun := WeightedPt.val, invFun := WeightedPt.mk
      left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := Metric.continuous_iff.2 fun p ε hε ↦
        ⟨ε * min 1 θ, mul_pos hε (lt_min zero_lt_one hθ), fun q hq ↦ ?_⟩
      continuous_invFun := Metric.continuous_iff.2 fun p ε hε ↦
        ⟨ε / (1 + θ), div_pos hε (by linarith), fun q hq ↦ ?_⟩ }
  · have hd : |q.val.1.1 - p.val.1.1| + θ * |q.val.2 - p.val.2| < ε * min 1 θ := hq
    have h1 : |q.val.1.1 - p.val.1.1| < ε := by
      have hle : ε * min 1 θ ≤ ε := mul_le_of_le_one_right hε.le (min_le_left 1 θ)
      linarith [mul_nonneg hθ.le (abs_nonneg (q.val.2 - p.val.2))]
    have h2 : |q.val.2 - p.val.2| < ε := by
      have hle : ε * min 1 θ ≤ θ * ε := by
        rw [mul_comm θ ε]; exact mul_le_mul_of_nonneg_left (min_le_right 1 θ) hε.le
      exact lt_of_mul_lt_mul_left (by linarith [abs_nonneg (q.val.1.1 - p.val.1.1)]) hθ.le
    exact max_lt h1 h2
  · have hmax : max |q.1.1 - p.1.1| |q.2 - p.2| < ε / (1 + θ) := hq
    have h1 : |q.1.1 - p.1.1| < ε / (1 + θ) := (max_lt_iff.1 hmax).1
    have h2 : |q.2 - p.2| < ε / (1 + θ) := (max_lt_iff.1 hmax).2
    change |q.1.1 - p.1.1| + θ * |q.2 - p.2| < ε
    have hsum : |q.1.1 - p.1.1| + θ * |q.2 - p.2| < (1 + θ) * (ε / (1 + θ)) := by nlinarith
    rwa [mul_div_cancel₀ _ (by linarith)] at hsum

private def hutchinsonOp {α : Type*} [MetricSpace α] {N : ℕ} (hN : 0 < N)
    (w : Fin N → α → α) (hw : ∀ i, Continuous (w i))
    (K : TopologicalSpace.NonemptyCompacts α) : TopologicalSpace.NonemptyCompacts α where
  carrier := ⋃ i : Fin N, w i '' (K : Set α)
  isCompact' := isCompact_iUnion fun i ↦ K.isCompact.image (hw i)
  nonempty' :=
    let i0 : Fin N := ⟨0, hN⟩
    ⟨w i0 K.nonempty.some, Set.mem_iUnion.2 ⟨i0, Set.mem_image_of_mem _ K.nonempty.some_mem⟩⟩

private theorem contractingWith_hutchinsonOp {α : Type*} [MetricSpace α] {N : ℕ} (hN : 0 < N)
    {w : Fin N → α → α} {r : ℝ≥0} (hr : r < 1) (hw : ∀ i, LipschitzWith r (w i)) :
    ContractingWith r (hutchinsonOp hN w fun i ↦ (hw i).continuous) := by
  refine ⟨hr, LipschitzWith.of_dist_le_mul fun A B ↦ ?_⟩
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, TopologicalSpace.NonemptyCompacts.dist_eq]
  refine Metric.hausdorffDist_le_of_mem_dist
    (mul_nonneg r.coe_nonneg Metric.hausdorffDist_nonneg) ?_ ?_
  · intro z hz
    rcases Set.mem_iUnion.1 hz with ⟨i, x, hxA, rfl⟩
    obtain ⟨y, hyB, hxy⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
    have hinf : Metric.infDist x (B : Set α) ≤ Metric.hausdorffDist (A : Set α) (B : Set α) :=
      Metric.infDist_le_hausdorffDist_of_mem hxA
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
          A.isCompact.isBounded B.isCompact.isBounded)
    refine ⟨w i y, Set.mem_iUnion.2 ⟨i, Set.mem_image_of_mem _ hyB⟩, ?_⟩
    calc dist (w i x) (w i y) ≤ (r : ℝ) * dist x y := (hw i).dist_le_mul x y
      _ = (r : ℝ) * Metric.infDist x (B : Set α) := by rw [hxy]
      _ ≤ (r : ℝ) * Metric.hausdorffDist (A : Set α) (B : Set α) :=
        mul_le_mul_of_nonneg_left hinf r.coe_nonneg
  · intro z hz
    rcases Set.mem_iUnion.1 hz with ⟨i, y, hyB, rfl⟩
    obtain ⟨x, hxA, hyx⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty y
    have hinf : Metric.infDist y (A : Set α) ≤ Metric.hausdorffDist (B : Set α) (A : Set α) :=
      Metric.infDist_le_hausdorffDist_of_mem hyB
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded B.nonempty A.nonempty
          B.isCompact.isBounded A.isCompact.isBounded)
    refine ⟨w i x, Set.mem_iUnion.2 ⟨i, Set.mem_image_of_mem _ hxA⟩, ?_⟩
    calc dist (w i y) (w i x) ≤ (r : ℝ) * dist y x := (hw i).dist_le_mul y x
      _ = (r : ℝ) * Metric.infDist y (A : Set α) := by rw [hyx]
      _ ≤ (r : ℝ) * Metric.hausdorffDist (A : Set α) (B : Set α) := by
        rw [Metric.hausdorffDist_comm]
        exact mul_le_mul_of_nonneg_left hinf r.coe_nonneg

/-- Invariance of `fifGraph` under the IFS union operator and its uniqueness as a nonempty
compact invariant attractor for `2 ≤ N` (Theorem 2.2). -/
theorem graph_fif_is_unique_attractor {a b : ℝ} (hab : a < b) {N : ℕ} (hN2 : 2 ≤ N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) :
    let hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_two hN2
    (⋃ i : Fin N,
        fifIFSMap hab hN y d i '' (fifGraph hab hN y d hd : Set (Set.Icc a b × ℝ))) =
      (fifGraph hab hN y d hd : Set (Set.Icc a b × ℝ)) ∧
    ∀ K : TopologicalSpace.NonemptyCompacts (Set.Icc a b × ℝ),
      (⋃ i : Fin N, fifIFSMap hab hN y d i '' (K : Set (Set.Icc a b × ℝ))) =
        (K : Set (Set.Icc a b × ℝ)) →
      K = fifGraph hab hN y d hd := by
  intro hN
  have hinv : (⋃ i : Fin N,
      fifIFSMap hab hN y d i '' (fifGraph hab hN y d hd : Set (Set.Icc a b × ℝ))) =
      (fifGraph hab hN y d hd : Set (Set.Icc a b × ℝ)) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨i, _, ⟨x, rfl⟩, rfl⟩
      exact ⟨⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩,
        Prod.ext rfl (fif_rb_eq hab hN y d hd i x)⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨i, u, rfl⟩ := exists_affineSubMap_pt hab.le hN z
      exact ⟨i, (u, fif hab hN y d hd u), ⟨u, rfl⟩,
        Prod.ext rfl (fif_rb_eq hab hN y d hd i u).symm⟩
  refine ⟨hinv, fun K hK ↦ ?_⟩
  let cMax : ℝ := (Finset.univ.sup fun i : Fin N ↦ ‖fifShear a b y d i‖₊ : ℝ≥0)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let θ : ℝ := 1 / (2 * (N : ℝ) * (1 + cMax))
  have hθ_pos : 0 < θ := by positivity
  let _ : MetricSpace (WeightedPt a b θ) := weightedMetricSpace hθ_pos
  let e := weightedEquiv (a := a) (b := b) hθ_pos
  let w' : Fin N → WeightedPt a b θ → WeightedPt a b θ :=
    fun i p ↦ ⟨fifIFSMap hab hN y d i p.val⟩
  let r34 : ℝ≥0 := ⟨3 / 4, by norm_num⟩
  let r : ℝ≥0 := max r34 (maxContraction d)
  have hr_lt : r < 1 := max_lt (show (3 / 4 : ℝ) < 1 by norm_num) (maxContraction_lt_one hN hd)
  have hw_lip : ∀ i, LipschitzWith r (w' i) := by
    intro i
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    change |affineSubMap a b N i p.val.1.1 - affineSubMap a b N i q.val.1.1| +
      θ * |(fifShear a b y d i * p.val.1.1 + d i * p.val.2 + fifShift a b y d i) -
        (fifShear a b y d i * q.val.1.1 + d i * q.val.2 + fifShift a b y d i)| ≤
      (r : ℝ) * (|p.val.1.1 - q.val.1.1| + θ * |p.val.2 - q.val.2|)
    have hx_diff : affineSubMap a b N i p.val.1.1 - affineSubMap a b N i q.val.1.1 =
        (p.val.1.1 - q.val.1.1) / N := by unfold affineSubMap; ring
    have hy_diff : (fifShear a b y d i * p.val.1.1 + d i * p.val.2 + fifShift a b y d i) -
        (fifShear a b y d i * q.val.1.1 + d i * q.val.2 + fifShift a b y d i) =
        fifShear a b y d i * (p.val.1.1 - q.val.1.1) + d i * (p.val.2 - q.val.2) := by ring
    rw [hx_diff, hy_diff, abs_div, Nat.abs_cast]
    have hy_abs : |fifShear a b y d i * (p.val.1.1 - q.val.1.1) + d i * (p.val.2 - q.val.2)| ≤
        |fifShear a b y d i| * |p.val.1.1 - q.val.1.1| + |d i| * |p.val.2 - q.val.2| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    have hci : |fifShear a b y d i| ≤ cMax :=
      Finset.le_sup (f := fun j : Fin N ↦ ‖fifShear a b y d j‖₊) (Finset.mem_univ i)
    have hθc : θ * |fifShear a b y d i| ≤ 1 / (2 * (N : ℝ)) := by
      calc θ * |fifShear a b y d i| ≤ θ * cMax := mul_le_mul_of_nonneg_left hci hθ_pos.le
        _ ≤ 1 / (2 * (N : ℝ)) := by
          dsimp [θ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [NNReal.coe_nonneg (Finset.univ.sup fun j ↦ ‖fifShear a b y d j‖₊)]
    have hN2' : (2 : ℝ) ≤ N := Nat.cast_le.2 hN2
    have hx_coeff : 1 / (N : ℝ) + θ * |fifShear a b y d i| ≤ (r : ℝ) := by
      have h34 : 1 / (N : ℝ) + 1 / (2 * (N : ℝ)) ≤ 3 / 4 := by
        rw [div_add_div _ _ hN_pos.ne' (by positivity),
          div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hr1 : (3 / 4 : ℝ) ≤ (r : ℝ) := NNReal.coe_le_coe.2 (le_max_left r34 _)
      linarith
    have hdi : |d i| ≤ (r : ℝ) :=
      (Finset.le_sup (f := fun j : Fin N ↦ ‖d j‖₊) (Finset.mem_univ i) :
        |d i| ≤ (maxContraction d : ℝ)).trans (NNReal.coe_le_coe.2 (le_max_right r34 _))
    have hle_y : θ * |fifShear a b y d i * (p.val.1.1 - q.val.1.1) + d i * (p.val.2 - q.val.2)| ≤
        θ * (|fifShear a b y d i| * |p.val.1.1 - q.val.1.1| + |d i| * |p.val.2 - q.val.2|) :=
      mul_le_mul_of_nonneg_left hy_abs hθ_pos.le
    have hdiv : |p.val.1.1 - q.val.1.1| / N = 1 / (N : ℝ) * |p.val.1.1 - q.val.1.1| := by ring
    calc |p.val.1.1 - q.val.1.1| / N +
          θ * |fifShear a b y d i * (p.val.1.1 - q.val.1.1) + d i * (p.val.2 - q.val.2)|
        ≤ (1 / (N : ℝ) + θ * |fifShear a b y d i|) * |p.val.1.1 - q.val.1.1| +
          |d i| * (θ * |p.val.2 - q.val.2|) := by linarith
      _ ≤ (r : ℝ) * |p.val.1.1 - q.val.1.1| + (r : ℝ) * (θ * |p.val.2 - q.val.2|) :=
          add_le_add (mul_le_mul_of_nonneg_right hx_coeff (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hdi (mul_nonneg hθ_pos.le (abs_nonneg _)))
      _ = (r : ℝ) * (|p.val.1.1 - q.val.1.1| + θ * |p.val.2 - q.val.2|) := by ring
  let T' := hutchinsonOp hN w' fun i ↦ (hw_lip i).continuous
  have hcT' : ContractingWith r T' := contractingWith_hutchinsonOp hN hr_lt hw_lip
  let K' : TopologicalSpace.NonemptyCompacts (WeightedPt a b θ) := K.map e.symm e.symm.continuous
  let G' : TopologicalSpace.NonemptyCompacts (WeightedPt a b θ) :=
    (fifGraph hab hN y d hd).map e.symm e.symm.continuous
  have hfixK' : Function.IsFixedPt T' K' := by
    apply TopologicalSpace.NonemptyCompacts.ext; ext p; cases p with | mk p =>
    have hp : p ∈ (⋃ i : Fin N, fifIFSMap hab hN y d i '' (K : Set (Set.Icc a b × ℝ))) ↔
        p ∈ (K : Set (Set.Icc a b × ℝ)) := by rw [hK]
    simpa [T', hutchinsonOp, K', e, weightedEquiv, w'] using hp
  have hfixG' : Function.IsFixedPt T' G' := by
    apply TopologicalSpace.NonemptyCompacts.ext; ext p; cases p with | mk p =>
    have hp : p ∈ (⋃ i : Fin N,
        fifIFSMap hab hN y d i '' (fifGraph hab hN y d hd : Set (Set.Icc a b × ℝ))) ↔
        p ∈ (fifGraph hab hN y d hd : Set (Set.Icc a b × ℝ)) := by rw [hinv]
    simpa [T', hutchinsonOp, G', e, weightedEquiv, w'] using hp
  have hKG' : K' = G' := hcT'.fixedPoint_unique' hfixK' hfixG'
  apply TopologicalSpace.NonemptyCompacts.ext; ext p
  have hmem : (⟨p⟩ : WeightedPt a b θ) ∈ (K' : Set (WeightedPt a b θ)) ↔
      (⟨p⟩ : WeightedPt a b θ) ∈ (G' : Set (WeightedPt a b θ)) := by rw [hKG']
  simpa [K', G', e, weightedEquiv] using hmem

/-- At `N = 1`, the compact-attractor uniqueness clause for the IFS fails: the singleton
`{(a, y 0)}` is also invariant under the single IFS map while differing from `fifGraph`. -/
theorem exists_other_attractor_fifIFSMap_one {a b : ℝ} (hab : a < b)
    (y : Fin 2 → ℝ) (d : Fin 1 → ℝ) (hd : ∀ i, |d i| < 1) :
    ∃ K : TopologicalSpace.NonemptyCompacts (Set.Icc a b × ℝ),
      (⋃ i : Fin 1,
          fifIFSMap hab Nat.zero_lt_one y d i '' (K : Set (Set.Icc a b × ℝ))) =
        (K : Set (Set.Icc a b × ℝ)) ∧
      K ≠ fifGraph hab Nat.zero_lt_one y d hd := by
  let ptA : Set.Icc a b := ⟨a, Set.left_mem_Icc.2 hab.le⟩
  let ptB : Set.Icc a b := ⟨b, Set.right_mem_Icc.2 hab.le⟩
  let K₀ : TopologicalSpace.NonemptyCompacts (Set.Icc a b × ℝ) :=
    { carrier := {(ptA, y 0)}
      isCompact' := isCompact_singleton
      nonempty' := Set.singleton_nonempty _ }
  refine ⟨K₀, ?_, ?_⟩
  · ext p
    simp only [K₀, TopologicalSpace.NonemptyCompacts.coe_mk, Set.mem_iUnion, Fin.exists_fin_one]
    have hleft := fifIFSMap_left_endpoint hab Nat.zero_lt_one y d 0
    have hpt : (⟨uniformGrid a b 1 (0 : Fin 1).castSucc,
        uniformGrid_mem_Icc hab.le Nat.zero_lt_one (0 : Fin 1).castSucc⟩ : Set.Icc a b) = ptA := by
      ext; simp [ptA]
    rw [hpt] at hleft
    simp [ptA, hleft]
  · intro hEq
    have hmem : (ptB, fif hab Nat.zero_lt_one y d hd ptB) ∈
        (fifGraph hab Nat.zero_lt_one y d hd : Set (Set.Icc a b × ℝ)) := ⟨ptB, rfl⟩
    rw [← hEq] at hmem
    have hba : b = a := congrArg (fun q : Set.Icc a b × ℝ ↦ q.1.1) (Set.mem_singleton_iff.1 hmem)
    exact hab.ne' hba

end ReadBajraktarevic

section BasisSystem

/-- Kronecker delta ordinates `δ_{i, j}` on `Fin (N + 1)`. -/
def kroneckerOrd (N : ℕ) (j i : Fin (N + 1)) : ℝ := if i = j then 1 else 0

theorem kroneckerOrd_def (N : ℕ) (j i : Fin (N + 1)) :
    kroneckerOrd N j i = if i = j then 1 else 0 := by rfl

/-- The `j`-th FIF basis function `φ_j(·; d)`, defined as the FIF through `(x_i, δ_{i,j})`. -/
def fifBasis {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (j : Fin (N + 1)) : C(Set.Icc a b, ℝ) :=
  fif hab hN (kroneckerOrd N j) d hd

/-- Kronecker interpolation property `φ_j(x_i; d) = δ_{i, j}` (Theorem 4.1(i)). -/
theorem fifBasis_apply_grid {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (j i : Fin (N + 1)) :
    fifBasis hab hN d hd j ⟨uniformGrid a b N i, uniformGrid_mem_Icc hab.le hN i⟩ =
      kroneckerOrd N j i :=
  fif_apply_grid hab hN (kroneckerOrd N j) d hd i

/-- Linear representation `f*(x) = ∑_j y_j φ_j(x; d)` in the FIF basis (Theorem 4.1(ii)). -/
theorem fif_eq_sum_fifBasis {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (x : Set.Icc a b) :
    fif hab hN y d hd x = ∑ j : Fin (N + 1), y j * fifBasis hab hN d hd j x := by
  let S : C(Set.Icc a b, ℝ) := ∑ j : Fin (N + 1), y j • fifBasis hab hN d hd j
  have hS_apply (z : Set.Icc a b) : S z = ∑ j : Fin (N + 1), y j * fifBasis hab hN d hd j z := by
    simp [S, ContinuousMap.coe_sum, Finset.sum_apply]
  have hy_decomp (k : Fin (N + 1)) : y k = ∑ j : Fin (N + 1), y j * kroneckerOrd N j k := by
    simp [kroneckerOrd]
  have hshear (i : Fin N) :
      fifShear a b y d i = ∑ j : Fin (N + 1), y j * fifShear a b (kroneckerOrd N j) d i := by
    simp only [fifShear, div_eq_mul_inv]
    rw [hy_decomp i.succ, hy_decomp i.castSucc, hy_decomp (Fin.last N), hy_decomp 0]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hshift (i : Fin N) :
      fifShift a b y d i = ∑ j : Fin (N + 1), y j * fifShift a b (kroneckerOrd N j) d i := by
    simp only [fifShift, hshear, hy_decomp i.castSucc, hy_decomp 0,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hSeq : S = fif hab hN y d hd := by
    apply eq_fif_of_rb_eq hab hN y d hd
    intro i z
    rw [hS_apply, hS_apply, hshear i, hshift i]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold fifBasis; rw [fif_rb_eq hab hN (kroneckerOrd N j) d hd i z]; ring
  rw [← hSeq, hS_apply]

/-- Partition of unity `∑_j φ_j(x; d) = 1` for all `x ∈ [a, b]` (Theorem 4.1(iii)). -/
theorem sum_fifBasis_eq_one {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (x : Set.Icc a b) :
    ∑ j : Fin (N + 1), fifBasis hab hN d hd j x = 1 := by
  let y1 : Fin (N + 1) → ℝ := fun _ ↦ 1
  have h1 : (1 : C(Set.Icc a b, ℝ)) = fif hab hN y1 d hd := by
    apply eq_fif_of_rb_eq hab hN y1 d hd
    intro i z; simp [fifShear, fifShift, y1]
  have hval := congrArg (fun f : C(Set.Icc a b, ℝ) ↦ f x) h1
  rw [fif_eq_sum_fifBasis] at hval; simpa [y1] using hval.symm

/-- Standard piecewise linear hat function `Λ_j(x) = max(0, 1 - |x - x_j| / ((b - a) / N))`. -/
def hatBasis {a b : ℝ} (_hab : a < b) {N : ℕ} (_hN : 0 < N)
    (j : Fin (N + 1)) : C(Set.Icc a b, ℝ) where
  toFun x := max 0 (1 - |x.1 - uniformGrid a b N j| / ((b - a) / N))
  continuous_toFun := by fun_prop

theorem hatBasis_apply {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin (N + 1)) (x : Set.Icc a b) :
    hatBasis hab hN j x = max 0 (1 - |x.1 - uniformGrid a b N j| / ((b - a) / N)) := by rfl

private theorem hatBasis_mem_Icc {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin (N + 1)) (x : Set.Icc a b) : hatBasis hab hN j x ∈ Set.Icc 0 1 := by
  have hh : 0 < (b - a) / N := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN)
  exact ⟨le_max_left _ _, max_le zero_le_one
    (by linarith [div_nonneg (abs_nonneg (x.1 - uniformGrid a b N j)) hh.le])⟩

private theorem hatBasis_apply_affineSubMap {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin (N + 1)) (i : Fin N) (x : Set.Icc a b) :
    hatBasis hab hN j ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
      fifShear a b (kroneckerOrd N j) 0 i * x.1 + fifShift a b (kroneckerOrd N j) 0 i := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have hba_pos : 0 < b - a := sub_pos.2 hab
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hh : 0 < (b - a) / N := div_pos hba_pos hN_pos
  simp only [hatBasis, ContinuousMap.coe_mk, fifShift, fifShear, Pi.zero_apply, zero_mul, sub_zero,
    kroneckerOrd]
  by_cases hj1 : i.castSucc = j
  · subst hj1
    have hne : i.succ ≠ i.castSucc := Fin.ne_of_gt i.castSucc_lt_succ
    have hle1 : (x.1 - a) / (b - a) ≤ 1 := (div_le_one hba_pos).2 (by linarith [x.2.2])
    simp only [hne, ↓reduceIte, affineSubMap, add_sub_cancel_left]
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.2 x.2.1) hN_pos.le),
      show (x.1 - a) / N / ((b - a) / N) = (x.1 - a) / (b - a) by field_simp [hN_ne],
      max_eq_right (by linarith)]
    field_simp [hba]; ring
  · by_cases hj2 : i.succ = j
    · subst hj2
      have hle1 : (b - x.1) / (b - a) ≤ 1 := (div_le_one hba_pos).2 (by linarith [x.2.1])
      simp only [hj1, ↓reduceIte]
      have hdiff : affineSubMap a b N i x.1 - uniformGrid a b N i.succ = -((b - x.1) / N) := by
        simp only [affineSubMap, uniformGrid, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
          Nat.cast_one]
        field_simp [hN_ne]; ring
      rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.2 x.2.2) hN_pos.le),
        show (b - x.1) / N / ((b - a) / N) = (b - x.1) / (b - a) by field_simp [hN_ne],
        max_eq_right (by linarith)]
      field_simp [hba]; ring
    · simp only [hj1, hj2, ↓reduceIte]
      have hge1 : 1 ≤ |affineSubMap a b N i x.1 - uniformGrid a b N j| / ((b - a) / N) := by
        rw [one_le_div hh]
        have hsub := affineSubMap_mem_subIcc hN i x.2
        rcases lt_or_gt_of_ne (Ne.symm hj1) with hlt | hgt
        · have hj1' : (j.val : ℝ) + 1 ≤ i.val := by
            have : j.val < i.val := hlt; exact_mod_cast this
          have hstep : (b - a) / N ≤ uniformGrid a b N i.castSucc - uniformGrid a b N j := by
            rw [uniformGrid_sub]; nlinarith [show (i.castSucc : ℝ) = i.val from rfl]
          rw [abs_of_nonneg (by linarith [hsub.1])]; linarith [hsub.1]
        · have hi1' : (i.val : ℝ) + 1 + 1 ≤ j.val := by
            have h1 : i.val < j.val := hgt
            have h2 : i.val + 1 ≠ j.val := fun e ↦ hj2 (Fin.ext e)
            have : i.val + 2 ≤ j.val := by omega
            exact_mod_cast this
          have hstep : (b - a) / N ≤ uniformGrid a b N j - uniformGrid a b N i.succ := by
            rw [uniformGrid_sub]; nlinarith [show (i.succ : ℝ) = (i.val : ℝ) + 1 by simp]
          rw [abs_of_nonpos (by linarith [hsub.2])]; linarith [hsub.2]
      rw [max_eq_left (by linarith)]; ring

/-- Degeneration to piecewise linear hat functions at `d = 0` (Theorem 4.1(iv)). -/
theorem fifBasis_zero_eq_hat {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (hd0 : ∀ i : Fin N, |(0 : Fin N → ℝ) i| < 1) (j : Fin (N + 1)) :
    fifBasis hab hN 0 hd0 j = hatBasis hab hN j := by
  symm; apply eq_fif_of_rb_eq hab hN (kroneckerOrd N j) 0 hd0
  intro i x; simpa using hatBasis_apply_affineSubMap hab hN j i x

end BasisSystem

section ParameterContinuity

/-- Open hypercube `(-1, 1)^N` of valid vertical contraction parameter vectors. -/
abbrev ContractionVec (N : ℕ) : Type := {d : Fin N → ℝ // ∀ i, |d i| < 1}

private def bdryLinearBasis {a b : ℝ} (hab : a < b) (N : ℕ)
    (j : Fin (N + 1)) : C(Set.Icc a b, ℝ) :=
  (linearBoundaryMap hab (kroneckerOrd N j 0) (kroneckerOrd N j (Fin.last N))).1

private theorem bdryLinearBasis_mem_Icc {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin (N + 1)) (x : Set.Icc a b) : bdryLinearBasis hab N j x ∈ Set.Icc 0 1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  set u := (x.1 - a) / (b - a)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 x.2.1) hba.le
  have hu1 : u ≤ 1 := (div_le_one hba).2 (by linarith [x.2.2])
  simp only [bdryLinearBasis, linearBoundaryMap, ContinuousMap.coe_mk, kroneckerOrd, mul_div_assoc]
  change (if (0 : Fin (N + 1)) = j then 1 else 0) +
    ((if Fin.last N = j then 1 else 0) - (if (0 : Fin (N + 1)) = j then 1 else 0)) * u ∈
      Set.Icc 0 1
  split_ifs with h0 hN'
  · subst h0
    have hN0 : N = 0 := by simpa [Fin.ext_iff] using congrArg Fin.val hN'
    exact False.elim (Nat.ne_of_gt hN hN0)
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · simp

private theorem fif_sub_bdry_eq {a b : ℝ} (hab : a < b) (N : ℕ)
    (d : Fin N → ℝ) (j : Fin (N + 1)) (i : Fin N) (x : Set.Icc a b) :
    fifShear a b (kroneckerOrd N j) d i * x.1 + fifShift a b (kroneckerOrd N j) d i =
      (fifShear a b (kroneckerOrd N j) 0 i * x.1 + fifShift a b (kroneckerOrd N j) 0 i) -
        d i * bdryLinearBasis hab N j x := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  simp only [fifShift, fifShear, Pi.zero_apply, zero_mul, sub_zero, bdryLinearBasis,
    linearBoundaryMap, ContinuousMap.coe_mk]
  field_simp [hba]; ring

private theorem fifBasis_rb_decomp {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (j : Fin (N + 1)) (i : Fin N) (x : Set.Icc a b) :
    fifBasis hab hN d hd j ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ -
      hatBasis hab hN j ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
      d i * (fifBasis hab hN d hd j x - bdryLinearBasis hab N j x) := by
  unfold fifBasis
  have h1 := fif_rb_eq hab hN (kroneckerOrd N j) d hd i x
  have h2 := hatBasis_apply_affineSubMap hab hN j i x
  have h3 := fif_sub_bdry_eq hab N d j i x
  linarith

private theorem fifBasis_rb_diff {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d d' : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (hd' : ∀ i, |d' i| < 1)
    (j : Fin (N + 1)) (i : Fin N) (x : Set.Icc a b) :
    fifBasis hab hN d hd j ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ -
      fifBasis hab hN d' hd' j ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩ =
      d i * (fifBasis hab hN d hd j x - fifBasis hab hN d' hd' j x) +
        (d i - d' i) * (fifBasis hab hN d' hd' j x - bdryLinearBasis hab N j x) := by
  unfold fifBasis
  have h1 := fif_rb_eq hab hN (kroneckerOrd N j) d hd i x
  have h2 := fif_rb_eq hab hN (kroneckerOrd N j) d' hd' i x
  have h3 := fif_sub_bdry_eq hab N d j i x
  have h4 := fif_sub_bdry_eq hab N d' j i x
  linarith

private theorem norm_fifBasis_sub_hatBasis_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {d : Fin N → ℝ} (hd : ∀ i, |d i| ≤ δ) (hd_lt : ∀ i, |d i| < 1) (j : Fin (N + 1)) :
    ‖fifBasis hab hN d hd_lt j - hatBasis hab hN j‖ ≤ δ / (1 - δ) := by
  let diff : C(Set.Icc a b, ℝ) := fifBasis hab hN d hd_lt j - hatBasis hab hN j
  have hstep : ‖diff‖ ≤ δ * (‖diff‖ + 1) := by
    rw [diff.norm_le (mul_nonneg hδ0 (by linarith [norm_nonneg diff]))]
    intro x; obtain ⟨i, u, rfl⟩ := exists_affineSubMap_pt hab.le hN x
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, fifBasis_rb_decomp, abs_mul]
    have hhat := hatBasis_mem_Icc hab hN j u
    have hbdry := bdryLinearBasis_mem_Icc hab hN j u
    have h2 : |hatBasis hab hN j u - bdryLinearBasis hab N j u| ≤ 1 :=
      abs_le.2 ⟨by linarith [hhat.1, hbdry.2], by linarith [hhat.2, hbdry.1]⟩
    have hub : |fifBasis hab hN d hd_lt j u - bdryLinearBasis hab N j u| ≤ ‖diff‖ + 1 := by
      have hdecomp : fifBasis hab hN d hd_lt j u - bdryLinearBasis hab N j u =
          diff u + (hatBasis hab hN j u - bdryLinearBasis hab N j u) := by simp [diff]
      calc _ ≤ |diff u| + |hatBasis hab hN j u - bdryLinearBasis hab N j u| := by
            rw [hdecomp]; exact abs_add_le _ _
        _ ≤ ‖diff‖ + 1 := add_le_add (diff.norm_coe_le_norm u) h2
    exact mul_le_mul (hd i) hub (abs_nonneg _) hδ0
  rw [le_div_iff₀ (sub_pos.2 hδ1)]; linarith

/-- Uniform norm bound `‖φ_j(·; d)‖ ≤ (1 + δ) / (1 - δ)` for `d ∈ [-δ, δ]^N`. -/
theorem norm_fifBasis_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {d : Fin N → ℝ} (hd : ∀ i, |d i| ≤ δ) (hd_lt : ∀ i, |d i| < 1) (j : Fin (N + 1)) :
    ‖fifBasis hab hN d hd_lt j‖ ≤ (1 + δ) / (1 - δ) := by
  let diff : C(Set.Icc a b, ℝ) := fifBasis hab hN d hd_lt j - hatBasis hab hN j
  have hdiff_le : ‖diff‖ ≤ δ / (1 - δ) := norm_fifBasis_sub_hatBasis_le hab hN hδ0 hδ1 hd hd_lt j
  have hhat_norm : ‖hatBasis hab hN j‖ ≤ 1 := by
    rw [(hatBasis hab hN j).norm_le zero_le_one]
    intro x
    have h := hatBasis_mem_Icc hab hN j x
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have htri : ‖fifBasis hab hN d hd_lt j‖ ≤ ‖diff‖ + ‖hatBasis hab hN j‖ := by
    simpa [diff] using norm_add_le diff (hatBasis hab hN j)
  have hsum : δ / (1 - δ) + 1 = 1 / (1 - δ) := by
    have hne : 1 - δ ≠ 0 := sub_ne_zero.2 hδ1.ne'; field_simp [hne]; ring
  have hle : 1 / (1 - δ) ≤ (1 + δ) / (1 - δ) :=
    div_le_div_of_nonneg_right (by linarith) (sub_nonneg.2 hδ1.le)
  linarith

private theorem norm_fifBasis_sub_le_aux {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {d d' : Fin N → ℝ} (hd : ∀ i, |d i| ≤ δ) (hd_lt : ∀ i, |d i| < 1)
    (hd'_lt : ∀ i, |d' i| < 1) (j : Fin (N + 1)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : Set.Icc a b, |fifBasis hab hN d' hd'_lt j x - bdryLinearBasis hab N j x| ≤ M) :
    ‖fifBasis hab hN d hd_lt j - fifBasis hab hN d' hd'_lt j‖ ≤ (M / (1 - δ)) * ‖d - d'‖ := by
  let diff : C(Set.Icc a b, ℝ) := fifBasis hab hN d hd_lt j - fifBasis hab hN d' hd'_lt j
  have hstep : ‖diff‖ ≤ δ * ‖diff‖ + M * ‖d - d'‖ := by
    rw [diff.norm_le (add_nonneg (mul_nonneg hδ0 (norm_nonneg _)) (mul_nonneg hM0 (norm_nonneg _)))]
    intro x; obtain ⟨i, u, rfl⟩ := exists_affineSubMap_pt hab.le hN x
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, fifBasis_rb_diff]
    have h1 : |d i * diff u| ≤ δ * ‖diff‖ := by
      rw [abs_mul]; exact mul_le_mul (hd i) (diff.norm_coe_le_norm u) (abs_nonneg _) hδ0
    have hdi : |d i - d' i| ≤ ‖d - d'‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (d - d') i
    have h2 : |(d i - d' i) * (fifBasis hab hN d' hd'_lt j u - bdryLinearBasis hab N j u)| ≤
        M * ‖d - d'‖ := by
      rw [abs_mul, mul_comm M]; exact mul_le_mul hdi (hM u) (abs_nonneg _) (norm_nonneg _)
    calc _ ≤ |d i * diff u| + |(d i - d' i) * (fifBasis hab hN d' hd'_lt j u -
            bdryLinearBasis hab N j u)| := abs_add_le _ _
      _ ≤ δ * ‖diff‖ + M * ‖d - d'‖ := add_le_add h1 h2
  calc ‖diff‖ ≤ (M * ‖d - d'‖) / (1 - δ) := by rw [le_div_iff₀ (sub_pos.2 hδ1)]; linarith
    _ = (M / (1 - δ)) * ‖d - d'‖ := by ring

/-- Pointwise-`d'` perturbation bound `‖φ_j(·; d) - φ_j(·; d')‖ ≤ (‖φ_j(·; d')‖ / (1 - δ)) ‖d - d'‖`
for interior FIF basis functions (`j ∉ {0, N}`). -/
theorem norm_fifBasis_sub_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {d d' : Fin N → ℝ} (hd : ∀ i, |d i| ≤ δ) (hd_lt : ∀ i, |d i| < 1)
    (hd'_lt : ∀ i, |d' i| < 1) {j : Fin (N + 1)} (hj0 : j ≠ 0) (hjN : j ≠ Fin.last N) :
    ‖fifBasis hab hN d hd_lt j - fifBasis hab hN d' hd'_lt j‖ ≤
      (‖fifBasis hab hN d' hd'_lt j‖ / (1 - δ)) * ‖d - d'‖ := by
  refine norm_fifBasis_sub_le_aux hab hN hδ0 hδ1 hd hd_lt hd'_lt j (norm_nonneg _) fun x ↦ ?_
  have hbdry0 : bdryLinearBasis hab N j x = 0 := by
    simp [bdryLinearBasis, linearBoundaryMap, kroneckerOrd, hj0.symm, hjN.symm]
  rw [hbdry0, sub_zero]; exact (fifBasis hab hN d' hd'_lt j).norm_coe_le_norm x

/-- Pointwise-`d'` perturbation bound in `d` valid for all FIF basis functions `j : Fin (N + 1)`. -/
theorem norm_fifBasis_sub_le_all {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {d d' : Fin N → ℝ} (hd : ∀ i, |d i| ≤ δ) (hd_lt : ∀ i, |d i| < 1)
    (hd'_lt : ∀ i, |d' i| < 1) (j : Fin (N + 1)) :
    ‖fifBasis hab hN d hd_lt j - fifBasis hab hN d' hd'_lt j‖ ≤
      ((‖fifBasis hab hN d' hd'_lt j‖ + 1) / (1 - δ)) * ‖d - d'‖ := by
  refine norm_fifBasis_sub_le_aux hab hN hδ0 hδ1 hd hd_lt hd'_lt j (by positivity) fun x ↦ ?_
  have hbdry := bdryLinearBasis_mem_Icc hab hN j x
  have h2 : |bdryLinearBasis hab N j x| ≤ 1 := by rw [abs_of_nonneg hbdry.1]; exact hbdry.2
  calc _ ≤ |fifBasis hab hN d' hd'_lt j x| + |bdryLinearBasis hab N j x| := abs_sub _ _
    _ ≤ ‖fifBasis hab hN d' hd'_lt j‖ + 1 :=
      add_le_add ((fifBasis hab hN d' hd'_lt j).norm_coe_le_norm x) h2

/-- Sharp uniform Lipschitz bound `‖φ_j(·; d) - φ_j(·; d')‖ ≤ (1 / (1 - δ)^2) ‖d - d'‖` on
`[-δ, δ]^N` with `δ`-independent numerator `1` for every basis index `j : Fin (N + 1)`. -/
theorem norm_fifBasis_sub_le_uniform {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {d d' : Fin N → ℝ} (hd : ∀ i, |d i| ≤ δ) (hd' : ∀ i, |d' i| ≤ δ)
    (hd_lt : ∀ i, |d i| < 1) (hd'_lt : ∀ i, |d' i| < 1) (j : Fin (N + 1)) :
    ‖fifBasis hab hN d hd_lt j - fifBasis hab hN d' hd'_lt j‖ ≤
      (1 / (1 - δ) ^ 2) * ‖d - d'‖ := by
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1
  have hdiff' := norm_fifBasis_sub_hatBasis_le hab hN hδ0 hδ1 hd' hd'_lt j
  have haux := norm_fifBasis_sub_le_aux hab hN hδ0 hδ1 hd hd_lt hd'_lt j (M := 1 / (1 - δ))
    (by positivity) fun x ↦ by
      have hhat := hatBasis_mem_Icc hab hN j x
      have hbdry := bdryLinearBasis_mem_Icc hab hN j x
      have h2 : |hatBasis hab hN j x - bdryLinearBasis hab N j x| ≤ 1 :=
        abs_le.2 ⟨by linarith [hhat.1, hbdry.2], by linarith [hhat.2, hbdry.1]⟩
      have hdecomp : fifBasis hab hN d' hd'_lt j x - bdryLinearBasis hab N j x =
          (fifBasis hab hN d' hd'_lt j - hatBasis hab hN j) x +
            (hatBasis hab hN j x - bdryLinearBasis hab N j x) := by simp
      have hsum : δ / (1 - δ) + 1 = 1 / (1 - δ) := by
        field_simp [h1δ.ne']; ring
      calc |fifBasis hab hN d' hd'_lt j x - bdryLinearBasis hab N j x|
          ≤ |(fifBasis hab hN d' hd'_lt j - hatBasis hab hN j) x| +
              |hatBasis hab hN j x - bdryLinearBasis hab N j x| := by
                rw [hdecomp]; exact abs_add_le _ _
        _ ≤ ‖fifBasis hab hN d' hd'_lt j - hatBasis hab hN j‖ + 1 :=
              add_le_add ((fifBasis hab hN d' hd'_lt j - hatBasis hab hN j).norm_coe_le_norm x) h2
        _ ≤ δ / (1 - δ) + 1 := by linarith
        _ = 1 / (1 - δ) := hsum
  have hdiv : (1 / (1 - δ)) / (1 - δ) = 1 / (1 - δ) ^ 2 := by
    field_simp [h1δ.ne']
  rwa [hdiv] at haux

/-- Uniform `LipschitzOnWith` bound with sharp constant `(1 - δ)⁻²` for `d ↦ φ_j(·; d)` on
`[-δ, δ]^N`. -/
theorem lipschitzOnWith_fifBasis {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (j : Fin (N + 1)) :
    LipschitzOnWith ⟨1 / (1 - δ) ^ 2, by have : 0 < 1 - δ := sub_pos.2 hδ1; positivity⟩
      (fun d : ContractionVec N ↦ fifBasis hab hN d.1 d.2 j)
      {d : ContractionVec N | ∀ i, |d.1 i| ≤ δ} := by
  refine LipschitzOnWith.of_dist_le_mul fun d hd d' hd' ↦ ?_
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  exact norm_fifBasis_sub_le_uniform hab hN hδ0 hδ1 hd hd' d.2 d'.2 j

/-- Explicit evaluation `φ_1(1/3; (t, t)) = 2 / (3 * (1 - t))` for the interior FIF basis
function on `[0, 1]` with `N = 2` and uniform vertical scaling `(t, t)`. -/
theorem fifBasis_two_mid_one_third {t : ℝ} (ht : |t| < 1) :
    fifBasis zero_lt_one Nat.zero_lt_two (fun _ ↦ t) (fun _ ↦ ht) 1
      ⟨1 / 3, by norm_num⟩ = 2 / (3 * (1 - t)) := by
  let pt1 : Set.Icc (0 : ℝ) 1 := ⟨1 / 3, by norm_num⟩
  let pt2 : Set.Icc (0 : ℝ) 1 := ⟨2 / 3, by norm_num⟩
  let φ := fifBasis zero_lt_one Nat.zero_lt_two (fun _ ↦ t) (fun _ ↦ ht) 1
  have hrb0 := fif_rb_eq zero_lt_one Nat.zero_lt_two (kroneckerOrd 2 1)
    (fun _ ↦ t) (fun _ ↦ ht) 0 pt2
  have hrb1 := fif_rb_eq zero_lt_one Nat.zero_lt_two (kroneckerOrd 2 1)
    (fun _ ↦ t) (fun _ ↦ ht) 1 pt1
  have hpt0 : (⟨affineSubMap 0 1 2 0 pt2.1,
      affineSubMap_mem_Icc zero_le_one Nat.zero_lt_two 0 pt2.2⟩ : Set.Icc (0 : ℝ) 1) = pt1 := by
    ext; simp [affineSubMap, uniformGrid, pt1, pt2]; norm_num
  have hpt1 : (⟨affineSubMap 0 1 2 1 pt1.1,
      affineSubMap_mem_Icc zero_le_one Nat.zero_lt_two 1 pt1.2⟩ : Set.Icc (0 : ℝ) 1) = pt2 := by
    ext; simp [affineSubMap, uniformGrid, pt1, pt2]; norm_num
  rw [hpt0] at hrb0
  rw [hpt1] at hrb1
  change φ pt1 = _ at hrb0
  change φ pt2 = _ at hrb1
  have hs0 : fifShear 0 1 (kroneckerOrd 2 1) (fun _ ↦ t) 0 = 1 := by
    simp [fifShear, kroneckerOrd, Fin.last]
  have hf0 : fifShift 0 1 (kroneckerOrd 2 1) (fun _ ↦ t) 0 = 0 := by
    simp [fifShift, fifShear, kroneckerOrd]
  have hs1 : fifShear 0 1 (kroneckerOrd 2 1) (fun _ ↦ t) 1 = -1 := by
    simp [fifShear, kroneckerOrd, Fin.last]
  have hf1 : fifShift 0 1 (kroneckerOrd 2 1) (fun _ ↦ t) 1 = 1 := by
    simp [fifShift, fifShear, kroneckerOrd]
  rw [hs0, hf0] at hrb0
  rw [hs1, hf1] at hrb1
  have hpt1_val : pt1.1 = 1 / 3 := rfl
  have hpt2_val : pt2.1 = 2 / 3 := rfl
  rw [hpt2_val] at hrb0
  rw [hpt1_val] at hrb1
  change _ = 1 * (2 / 3) + t * φ pt2 + 0 at hrb0
  change _ = -1 * (1 / 3) + t * φ pt1 + 1 at hrb1
  have ht_bounds := abs_lt.1 ht
  have heq12 : φ pt1 = φ pt2 := by
    have hprod : (1 + t) * (φ pt1 - φ pt2) = 0 := by linarith
    have hpos : 1 + t ≠ 0 := by linarith [ht_bounds.1]
    exact sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_left hpos)
  have hne : 3 * (1 - t) ≠ 0 := by linarith [ht_bounds.2]
  rw [eq_div_iff hne]
  linarith

/-- Quantitative `Θ((1 - δ)⁻²)` lower bound on the Lipschitz constant of `d ↦ φ_1(·; d)` over
`[-δ, δ]^2` for every `δ ∈ (1/2, 1)`. -/
theorem fifBasis_sub_lower_bound_quadratic {δ : ℝ} (hδ_half : 1 / 2 < δ) (hδ1 : δ < 1) :
    ∃ (d d' : Fin 2 → ℝ) (hd : ∀ i, |d i| ≤ δ) (hd' : ∀ i, |d' i| ≤ δ),
      ‖d - d'‖ = 1 - δ ∧
      (1 / (3 * (1 - δ) ^ 2)) * ‖d - d'‖ ≤
        ‖fifBasis zero_lt_one Nat.zero_lt_two d (fun i ↦ lt_of_le_of_lt (hd i) hδ1) 1 -
          fifBasis zero_lt_one Nat.zero_lt_two d' (fun i ↦ lt_of_le_of_lt (hd' i) hδ1) 1‖ := by
  let d : Fin 2 → ℝ := fun _ ↦ δ
  let d' : Fin 2 → ℝ := fun _ ↦ 2 * δ - 1
  have hd : ∀ i, |d i| ≤ δ := fun _ ↦ by
    dsimp [d]; rw [abs_of_pos (by linarith)]
  have hd' : ∀ i, |d' i| ≤ δ := fun _ ↦ by
    dsimp [d']; rw [abs_of_pos (by linarith)]; linarith
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1
  have hnorm : ‖d - d'‖ = 1 - δ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg h1δ.le).2 fun i ↦ ?_
      dsimp [d, d']
      rw [show δ - (2 * δ - 1) = 1 - δ by ring, abs_of_pos h1δ]
    · have h0 := norm_le_pi_norm (d - d') 0
      dsimp [d, d'] at h0
      rwa [show δ - (2 * δ - 1) = 1 - δ by ring, abs_of_pos h1δ] at h0
  refine ⟨d, d', hd, hd', hnorm, ?_⟩
  let pt1 : Set.Icc (0 : ℝ) 1 := ⟨1 / 3, by norm_num⟩
  let diff := fifBasis zero_lt_one Nat.zero_lt_two d (fun i ↦ lt_of_le_of_lt (hd i) hδ1) 1 -
    fifBasis zero_lt_one Nat.zero_lt_two d' (fun i ↦ lt_of_le_of_lt (hd' i) hδ1) 1
  have hval : diff pt1 = 1 / (3 * (1 - δ)) := by
    change fifBasis zero_lt_one Nat.zero_lt_two (fun _ ↦ δ) _ 1 pt1 -
      fifBasis zero_lt_one Nat.zero_lt_two (fun _ ↦ 2 * δ - 1) _ 1 pt1 = _
    rw [fifBasis_two_mid_one_third (t := δ) (lt_of_le_of_lt (hd 0) hδ1),
      fifBasis_two_mid_one_third (t := 2 * δ - 1) (lt_of_le_of_lt (hd' 0) hδ1)]
    have h2 : 1 - (2 * δ - 1) = 2 * (1 - δ) := by ring
    rw [h2]
    field_simp [h1δ.ne']
    ring
  have hpt_le : |diff pt1| ≤ ‖diff‖ := diff.norm_coe_le_norm pt1
  rw [hval, abs_of_pos (by positivity)] at hpt_le
  have hprod : (1 / (3 * (1 - δ) ^ 2)) * ‖d - d'‖ = 1 / (3 * (1 - δ)) := by
    rw [hnorm]; field_simp [h1δ.ne']
  rwa [hprod]

/-- Formal refutation of a `δ`-independent `(1 - δ)⁻¹` Lipschitz constant on `[-δ, δ]^2`: no
constant `C` independent of `δ ∈ [0, 1)` satisfies
`‖φ_1(·; d) - φ_1(·; d')‖ ≤ (C / (1 - δ)) ‖d - d'‖` for all `d, d' ∈ [-δ, δ]^2`. -/
theorem not_exists_linear_inv_lipschitz_fifBasis :
    ¬ ∃ C : ℝ, ∀ (δ : ℝ), 0 ≤ δ → (hδ1 : δ < 1) →
      ∀ (d d' : Fin 2 → ℝ) (hd : ∀ i, |d i| ≤ δ) (hd' : ∀ i, |d' i| ≤ δ),
        ‖fifBasis zero_lt_one Nat.zero_lt_two d (fun i ↦ lt_of_le_of_lt (hd i) hδ1) 1 -
          fifBasis zero_lt_one Nat.zero_lt_two d' (fun i ↦ lt_of_le_of_lt (hd' i) hδ1) 1‖ ≤
          (C / (1 - δ)) * ‖d - d'‖ := by
  rintro ⟨C, hC⟩
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hCM : C ≤ M := le_max_left C 1
  let δ : ℝ := max (3 / 4) (1 - 1 / (6 * M))
  have hδ_34 : (3 / 4 : ℝ) ≤ δ := le_max_left _ _
  have hδ_half : 1 / 2 < δ := by linarith
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ < 1 := max_lt (by norm_num) (by
    have hpos : 0 < 1 / (6 * M) := by positivity
    linarith)
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ1
  obtain ⟨d, d', hd, hd', hnorm, hlb⟩ := fifBasis_sub_lower_bound_quadratic hδ_half hδ1
  have hub := hC δ hδ0 hδ1 d d' hd hd'
  have hcomb : (1 / (3 * (1 - δ) ^ 2)) * ‖d - d'‖ ≤ (C / (1 - δ)) * ‖d - d'‖ := hlb.trans hub
  rw [hnorm] at hcomb
  have hsimp1 : (1 / (3 * (1 - δ) ^ 2)) * (1 - δ) = 1 / (3 * (1 - δ)) := by
    field_simp [h1δ.ne']
  have hsimp2 : (C / (1 - δ)) * (1 - δ) = C := div_mul_cancel₀ C h1δ.ne'
  rw [hsimp1, hsimp2] at hcomb
  have h1_le : 1 ≤ 3 * (1 - δ) * M := by
    have hCM' : 1 / (3 * (1 - δ)) ≤ M := hcomb.trans hCM
    rwa [div_le_iff₀ (by positivity), mul_comm M] at hCM'
  have hδ_ge : 1 - 1 / (6 * M) ≤ δ := le_max_right _ _
  have h1δ_le : 1 - δ ≤ 1 / (6 * M) := by linarith
  have h3M_le : 3 * (1 - δ) * M ≤ 1 / 2 := by
    calc 3 * (1 - δ) * M ≤ 3 * (1 / (6 * M)) * M := by nlinarith
      _ = 1 / 2 := by field_simp [hM_pos.ne']; norm_num
  linarith

/-- `d ↦ φ_j(·; d)` is continuous on every closed box `[-δ, δ]^N` with `δ < 1`. -/
theorem continuousOn_fifBasis {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (j : Fin (N + 1)) :
    ContinuousOn
      (fun d : ContractionVec N ↦ fifBasis hab hN d.1 d.2 j)
      {d : ContractionVec N | ∀ i, |d.1 i| ≤ δ} :=
  (lipschitzOnWith_fifBasis hab hN hδ0 hδ1 j).continuousOn

/-- Continuity of `d ↦ φ_j(·; d)` from `(-1, 1)^N` to `C(Set.Icc a b, ℝ)` (Lemma 4.2). -/
theorem continuous_fifBasis {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (j : Fin (N + 1)) :
    Continuous (fun d : ContractionVec N ↦ fifBasis hab hN d.1 d.2 j) := by
  rw [continuous_iff_continuousAt]; intro d₀
  have hlt1 : ‖d₀.1‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 fun i ↦ by
    simpa [Real.norm_eq_abs] using d₀.2 i
  let δ : ℝ := (1 + ‖d₀.1‖) / 2
  have hδ0 : 0 ≤ δ := by have := norm_nonneg d₀.1; dsimp [δ]; linarith
  have hδ_gt : ‖d₀.1‖ < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hnhds : {d : ContractionVec N | ∀ i, |d.1 i| ≤ δ} ∈ nhds d₀ := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds d₀ (sub_pos.2 hδ_gt)) fun d hd i ↦ ?_
    have hi0 : |d₀.1 i| ≤ ‖d₀.1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm d₀.1 i
    have hid : |d.1 i - d₀.1 i| < δ - ‖d₀.1‖ := by
      have : ‖d.1 - d₀.1‖ < δ - ‖d₀.1‖ := hd
      exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (d.1 - d₀.1) i) this
    calc |d.1 i| = |(d.1 i - d₀.1 i) + d₀.1 i| := by ring_nf
      _ ≤ |d.1 i - d₀.1 i| + |d₀.1 i| := abs_add_le _ _
      _ ≤ (δ - ‖d₀.1‖) + ‖d₀.1‖ := add_le_add hid.le hi0
      _ = δ := sub_add_cancel _ _
  exact (continuousOn_fifBasis hab hN hδ0 hδ1 j).continuousAt hnhds

end ParameterContinuity

end Papers.arxiv_2603_28288

end
