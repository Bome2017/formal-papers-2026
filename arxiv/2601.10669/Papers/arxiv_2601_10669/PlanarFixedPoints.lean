module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasil Zhelinski, "On Necessary and
   Sufficient Conditions for Fixed Point Convergence: A Contractive Iteration Principle",
   arXiv:2601.10669 (v1), https://arxiv.org/abs/2601.10669. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2601_10669.ContractiveIteration

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Planar Fixed Points via Closed Contractive Covers

Formalization of Example 3 of Vasil Zhelinski, *On Necessary and Sufficient Conditions for Fixed
Point Convergence: A Contractive Iteration Principle* (`arXiv:2601.10669v1`).

## Main declarations

- `planarDomain`, `planarCoordMap`, `planarMajorantMap`, `planarMap`: the domain
  $U = \{(x, y) \in \mathbb{R}_2^2 : 0 \le x < 1,\, 0 < y \le 1\}$, coordinate map
  $f_y(x) = x / (1 + 5 x y \cos(\frac{\pi}{2} x))$, majorant map
  $f_{y, r}(x) = x / (1 + 5 x y \cos(\frac{\pi}{2} r))$, and planar self-map
  $T(x, y) = (f_y(x), y)$.
- `monotoneOn_planarCoordMap`, `mapsTo_planarMap_planarDomain`, `isFixedPt_planarMap_zero_left`:
  monotonicity of $f_y$ on $[0, 1]$, invariance $T(U) \subseteq U$, and uncountably many fixed
  points $(0, y) \in U$ for $y \in (0, 1]$.
- `iterate_planarMajorantMap`, `iterate_planarCoordMap_le_iterate_planarMajorantMap`,
  `iterate_planarMajorantMap_le_inv`: closed-form iterate formula for $f_{y,r}$ and upper bound
  $0 \le f_y^{[n]}(x) \le f_{y,r}^{[n]}(x) \le \frac{1}{5 n y \cos(\frac{\pi}{2} r)}$ for
  $x \in [0, r]$ and $n \ge 1$.
- `planarSlice`, `isUniversalIterativeContraction_planarSlice`: closed complete $T$-invariant
  slices $S^y_r = \{(u, v) \in \mathbb{R}_2^2 : 0 \le u \le r,\, v = y\}$ covering $U$, on each of
  which $T$ restricts to a universal iterative contraction with constant $k = 1 / 2$.
- `planarMap_tendsto_fixedPt`: application of Theorem 6
  (`exists_closed_cover_universalIterativeContraction_iff`) showing that $\{T^{[n]} u\}_{n \ge 0}$
  converges to a fixed point of $T$ in $U$ for every $u \in U$.

## Source correspondence

- `arXiv:2601.10669v1`, `Zhelinski.tex`, Example 3 (`\label{e3e1}`–`\label{e3e3.1}`)
- Theorem 6: applied via `exists_closed_cover_universalIterativeContraction_iff`
-/

@[expose] public section

namespace Papers.arxiv_2601_10669

open Filter Function Set
open scoped Topology

section Definitions

/-- The planar region $U = \{(x, y) \in \mathbb{R}_2^2 : 0 \le x < 1,\, 0 < y \le 1\}$. -/
def planarDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 ≤ 1}

lemma planarDomain_def :
    planarDomain = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 ≤ 1} :=
  rfl

@[simp, grind =]
lemma mem_planarDomain_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarDomain ↔ 0 ≤ p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 ≤ 1 :=
  Iff.rfl

/-- The first-coordinate map $f_y(x) = \frac{x}{1 + 5 x y \cos(\frac{\pi}{2} x)}$. -/
noncomputable def planarCoordMap (y x : ℝ) : ℝ :=
  x / (1 + 5 * x * y * Real.cos (Real.pi / 2 * x))

lemma planarCoordMap_def (y x : ℝ) :
    planarCoordMap y x = x / (1 + 5 * x * y * Real.cos (Real.pi / 2 * x)) :=
  rfl

/-- The majorant map $f_{y,r}(x) = \frac{x}{1 + 5 x y \cos(\frac{\pi}{2} r)}$. -/
noncomputable def planarMajorantMap (y r x : ℝ) : ℝ :=
  x / (1 + 5 * x * y * Real.cos (Real.pi / 2 * r))

lemma planarMajorantMap_def (y r x : ℝ) :
    planarMajorantMap y r x = x / (1 + 5 * x * y * Real.cos (Real.pi / 2 * r)) :=
  rfl

/-- The planar self-map $T(x, y) = (f_y(x), y)$ on $\mathbb{R}_2^2$. -/
noncomputable def planarMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![planarCoordMap (p 1) (p 0), p 1]

lemma planarMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    planarMap p = WithLp.toLp 2 ![planarCoordMap (p 1) (p 0), p 1] :=
  rfl

@[simp]
lemma planarMap_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planarMap p 0 = planarCoordMap (p 1) (p 0) :=
  rfl

@[simp]
lemma planarMap_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    planarMap p 1 = p 1 :=
  rfl

@[simp]
lemma planarMap_toLp (x y : ℝ) :
    planarMap (WithLp.toLp 2 ![x, y]) = WithLp.toLp 2 ![planarCoordMap y x, y] :=
  rfl

/-- The horizontal closed slice $S^y_r = \{(u, v) \in \mathbb{R}_2^2 : 0 \le u \le r,\, v = y\}$. -/
def planarSlice (y r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ r ∧ p 1 = y}

lemma planarSlice_def (y r : ℝ) :
    planarSlice y r = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ p 0 ≤ r ∧ p 1 = y} :=
  rfl

@[simp, grind =]
lemma mem_planarSlice_iff {y r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarSlice y r ↔ 0 ≤ p 0 ∧ p 0 ≤ r ∧ p 1 = y :=
  Iff.rfl

end Definitions

section CoordinateEstimates

lemma cos_pi_div_two_mul_nonneg {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ Real.cos (Real.pi / 2 * x) := by
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · nlinarith [Real.pi_pos, hx.1]
  · nlinarith [Real.pi_pos, hx.2]

lemma cos_pi_div_two_mul_pos {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    0 < Real.cos (Real.pi / 2 * x) := by
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · nlinarith [Real.pi_pos, hx.1]
  · nlinarith [Real.pi_pos, hx.2]

lemma cos_pi_div_two_mul_anti {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (h₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ 1) :
    Real.cos (Real.pi / 2 * x₂) ≤ Real.cos (Real.pi / 2 * x₁) := by
  refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
  · nlinarith [Real.pi_pos, hx₁]
  · nlinarith [Real.pi_pos, hx₂]
  · nlinarith [Real.pi_pos, h₁₂]

lemma one_add_five_mul_cos_pos {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Ioc 0 1) :
    0 < 1 + 5 * x * y * Real.cos (Real.pi / 2 * x) := by
  have hx0 : 0 ≤ x := hx.1
  have hy0 : 0 < y := hy.1
  have hcos : 0 ≤ Real.cos (Real.pi / 2 * x) := cos_pi_div_two_mul_nonneg hx
  have hprod : 0 ≤ 5 * x * y * Real.cos (Real.pi / 2 * x) := by positivity
  linarith

lemma one_add_five_mul_majorant_cos_pos {x y r : ℝ} (hx : 0 ≤ x) (hy : y ∈ Set.Ioc 0 1)
    (hr : r ∈ Set.Ioo 0 1) :
    0 < 1 + 5 * x * y * Real.cos (Real.pi / 2 * r) := by
  have hy0 : 0 < y := hy.1
  have hcos : 0 < Real.cos (Real.pi / 2 * r) := cos_pi_div_two_mul_pos ⟨hr.1.le, hr.2⟩
  have hprod : 0 ≤ 5 * x * y * Real.cos (Real.pi / 2 * r) := by positivity
  linarith

@[simp]
lemma planarCoordMap_zero (y : ℝ) : planarCoordMap y 0 = 0 := by
  simp [planarCoordMap]

@[simp]
lemma planarCoordMap_one (y : ℝ) : planarCoordMap y 1 = 1 := by
  simp [planarCoordMap, Real.cos_pi_div_two]

/-- For every $y \in (0, 1]$, $f_y$ is monotone increasing on $[0, 1]$. -/
theorem monotoneOn_planarCoordMap {y : ℝ} (hy : y ∈ Set.Ioc 0 1) :
    MonotoneOn (planarCoordMap y) (Set.Icc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ h₁₂
  have hd₁ : 0 < 1 + 5 * x₁ * y * Real.cos (Real.pi / 2 * x₁) :=
    one_add_five_mul_cos_pos hx₁ hy
  have hd₂ : 0 < 1 + 5 * x₂ * y * Real.cos (Real.pi / 2 * x₂) :=
    one_add_five_mul_cos_pos hx₂ hy
  simp only [planarCoordMap]
  rw [div_le_div_iff₀ hd₁ hd₂]
  have hcos : Real.cos (Real.pi / 2 * x₂) ≤ Real.cos (Real.pi / 2 * x₁) :=
    cos_pi_div_two_mul_anti hx₁.1 h₁₂ hx₂.2
  have hx₁0 := hx₁.1
  have hx₂0 := hx₂.1
  have hy0 := hy.1
  have hcoeff : 0 ≤ 5 * x₁ * x₂ * y := by positivity
  nlinarith

lemma planarCoordMap_nonneg {y x : ℝ} (hy : y ∈ Set.Ioc 0 1) (hx : x ∈ Set.Icc 0 1) :
    0 ≤ planarCoordMap y x :=
  div_nonneg hx.1 (one_add_five_mul_cos_pos hx hy).le

lemma planarCoordMap_le_self {y x : ℝ} (hy : y ∈ Set.Ioc 0 1) (hx : x ∈ Set.Icc 0 1) :
    planarCoordMap y x ≤ x := by
  have hd : 0 < 1 + 5 * x * y * Real.cos (Real.pi / 2 * x) :=
    one_add_five_mul_cos_pos hx hy
  have hcos : 0 ≤ Real.cos (Real.pi / 2 * x) := cos_pi_div_two_mul_nonneg hx
  have hx0 := hx.1
  have hy0 := hy.1
  have hprod : 0 ≤ 5 * x * y * Real.cos (Real.pi / 2 * x) := by positivity
  simp only [planarCoordMap]
  rw [div_le_iff₀ hd]
  nlinarith

lemma planarCoordMap_lt_one {y x : ℝ} (hy : y ∈ Set.Ioc 0 1) (hx : x ∈ Set.Ico 0 1) :
    planarCoordMap y x < 1 :=
  lt_of_le_of_lt (planarCoordMap_le_self hy ⟨hx.1, hx.2.le⟩) hx.2

lemma planarCoordMap_mem_Icc_self {y r x : ℝ} (hy : y ∈ Set.Ioc 0 1) (hr : r ∈ Set.Ioo 0 1)
    (hx : x ∈ Set.Icc 0 r) :
    0 ≤ planarCoordMap y x ∧ planarCoordMap y x ≤ x :=
  ⟨planarCoordMap_nonneg hy ⟨hx.1, hx.2.trans hr.2.le⟩,
    planarCoordMap_le_self hy ⟨hx.1, hx.2.trans hr.2.le⟩⟩

/-- $T(U) \subseteq U$. -/
theorem mapsTo_planarMap_planarDomain :
    Set.MapsTo planarMap planarDomain planarDomain := by
  intro p hp
  rcases hp with ⟨hx0, hx1, hy0, hy1⟩
  refine ⟨planarCoordMap_nonneg ⟨hy0, hy1⟩ ⟨hx0, hx1.le⟩,
    planarCoordMap_lt_one ⟨hy0, hy1⟩ ⟨hx0, hx1⟩, hy0, hy1⟩

/-- Every point $(0, y)$ with $y \in (0, 1]$ lies in $U$ and is a fixed point of $T$. -/
theorem mem_planarDomain_zero_left {y : ℝ} (hy : y ∈ Set.Ioc 0 1) :
    WithLp.toLp 2 ![0, y] ∈ planarDomain := by
  refine ⟨le_rfl, zero_lt_one, hy.1, hy.2⟩

theorem isFixedPt_planarMap_zero_left (y : ℝ) :
    IsFixedPt planarMap (WithLp.toLp 2 ![0, y]) := by
  simp [IsFixedPt]

end CoordinateEstimates

section MajorantAndIterates

/-- Comparison $f_y(x) \le f_{y, r}(x)$ for $x \in [0, r]$, $y \in (0, 1]$, $r \in (0, 1)$. -/
theorem planarCoordMap_le_planarMajorantMap {y r x : ℝ} (hy : y ∈ Set.Ioc 0 1)
    (hr : r ∈ Set.Ioo 0 1) (hx : x ∈ Set.Icc 0 r) :
    planarCoordMap y x ≤ planarMajorantMap y r x := by
  have hd₁ : 0 < 1 + 5 * x * y * Real.cos (Real.pi / 2 * x) :=
    one_add_five_mul_cos_pos ⟨hx.1, hx.2.trans hr.2.le⟩ hy
  have hd₂ : 0 < 1 + 5 * x * y * Real.cos (Real.pi / 2 * r) :=
    one_add_five_mul_majorant_cos_pos hx.1 hy hr
  simp only [planarCoordMap, planarMajorantMap]
  rw [div_le_div_iff₀ hd₁ hd₂]
  have hcos : Real.cos (Real.pi / 2 * r) ≤ Real.cos (Real.pi / 2 * x) :=
    cos_pi_div_two_mul_anti hx.1 hx.2 hr.2.le
  have hx0 := hx.1
  have hy0 := hy.1
  have hcoeff : 0 ≤ 5 * x * x * y := by positivity
  nlinarith

/-- Explicit closed form for iterates of the majorant map:
$f_{y,r}^{[n]}(x) = \frac{x}{1 + 5 n x y \cos(\frac{\pi}{2} r)}$. -/
theorem iterate_planarMajorantMap {y r x : ℝ} (hy : y ∈ Set.Ioc 0 1) (hr : r ∈ Set.Ioo 0 1)
    (hx : 0 ≤ x) (n : ℕ) :
    (planarMajorantMap y r)^[n] x =
      x / (1 + 5 * (n : ℝ) * x * y * Real.cos (Real.pi / 2 * r)) := by
  have hy0 : 0 < y := hy.1
  have hcos : 0 < Real.cos (Real.pi / 2 * r) := cos_pi_div_two_mul_pos ⟨hr.1.le, hr.2⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, planarMajorantMap]
    have hd : 0 < 1 + 5 * (n : ℝ) * x * y * Real.cos (Real.pi / 2 * r) := by
      have : 0 ≤ 5 * (n : ℝ) * x * y * Real.cos (Real.pi / 2 * r) := by positivity
      linarith
    have hcancel : (1 + 5 * (n : ℝ) * x * y * Real.cos (Real.pi / 2 * r)) *
        (x / (1 + 5 * (n : ℝ) * x * y * Real.cos (Real.pi / 2 * r))) = x :=
      mul_div_cancel₀ x hd.ne'
    rw [div_div]
    congr 1
    push_cast
    linear_combination 5 * y * Real.cos (Real.pi / 2 * r) * hcancel

lemma iterate_planarMajorantMap_mem_Icc {y r x : ℝ} (hy : y ∈ Set.Ioc 0 1) (hr : r ∈ Set.Ioo 0 1)
    (hx : x ∈ Set.Icc 0 r) (n : ℕ) :
    (planarMajorantMap y r)^[n] x ∈ Set.Icc 0 r := by
  rw [iterate_planarMajorantMap hy hr hx.1 n]
  have hx0 := hx.1
  have hy0 := hy.1
  have hcos : 0 < Real.cos (Real.pi / 2 * r) := cos_pi_div_two_mul_pos ⟨hr.1.le, hr.2⟩
  have hprod : 0 ≤ 5 * (n : ℝ) * x * y * Real.cos (Real.pi / 2 * r) := by positivity
  have hd : 0 < 1 + 5 * (n : ℝ) * x * y * Real.cos (Real.pi / 2 * r) := by linarith
  refine ⟨div_nonneg hx0 hd.le, ?_⟩
  rw [div_le_iff₀ hd]
  nlinarith [hx.2]

/-- Iterated comparison $0 \le f_y^{[n]}(x) \le f_{y,r}^{[n]}(x)$ for all $x \in [0, r]$ and
$n \in \mathbb{N}$. -/
theorem iterate_planarCoordMap_le_iterate_planarMajorantMap {y r x : ℝ} (hy : y ∈ Set.Ioc 0 1)
    (hr : r ∈ Set.Ioo 0 1) (hx : x ∈ Set.Icc 0 r) (n : ℕ) :
    0 ≤ (planarCoordMap y)^[n] x ∧
      (planarCoordMap y)^[n] x ≤ (planarMajorantMap y r)^[n] x := by
  induction n with
  | zero => simp [hx.1]
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    have hmajMem : (planarMajorantMap y r)^[n] x ∈ Set.Icc 0 r :=
      iterate_planarMajorantMap_mem_Icc hy hr hx n
    have hcoordMem : (planarCoordMap y)^[n] x ∈ Set.Icc 0 1 :=
      ⟨ih.1, ih.2.trans (hmajMem.2.trans hr.2.le)⟩
    have hmajMem1 : (planarMajorantMap y r)^[n] x ∈ Set.Icc 0 1 :=
      ⟨hmajMem.1, hmajMem.2.trans hr.2.le⟩
    refine ⟨planarCoordMap_nonneg hy hcoordMem, ?_⟩
    exact (monotoneOn_planarCoordMap hy hcoordMem hmajMem1 ih.2).trans
      (planarCoordMap_le_planarMajorantMap hy hr hmajMem)

/-- Quantitative tail bound $f_{y,r}^{[n]}(x) \le \frac{1}{5 n y \cos(\frac{\pi}{2} r)}$ for
$n \ge 1$. -/
theorem iterate_planarMajorantMap_le_inv {y r x : ℝ} (hy : y ∈ Set.Ioc 0 1) (hr : r ∈ Set.Ioo 0 1)
    (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    (planarMajorantMap y r)^[n] x ≤ 1 / (5 * (n : ℝ) * y * Real.cos (Real.pi / 2 * r)) := by
  rw [iterate_planarMajorantMap hy hr hx n]
  have hy0 := hy.1
  have hcos : 0 < Real.cos (Real.pi / 2 * r) := cos_pi_div_two_mul_pos ⟨hr.1.le, hr.2⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hA : 0 < 5 * (n : ℝ) * y * Real.cos (Real.pi / 2 * r) := by positivity
  have hprod : 0 ≤ 5 * (n : ℝ) * x * y * Real.cos (Real.pi / 2 * r) := by positivity
  have hd : 0 < 1 + 5 * (n : ℝ) * x * y * Real.cos (Real.pi / 2 * r) := by linarith
  rw [div_le_div_iff₀ hd hA]
  nlinarith [show 5 * (n : ℝ) * x * y * Real.cos (Real.pi / 2 * r) =
      x * (5 * (n : ℝ) * y * Real.cos (Real.pi / 2 * r)) by ring]

lemma iterate_planarCoordMap_antitone {y x : ℝ} (hy : y ∈ Set.Ioc 0 1) (hx : x ∈ Set.Icc 0 1) :
    Antitone (fun n : ℕ ↦ (planarCoordMap y)^[n] x) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hmem : ∀ m : ℕ, (planarCoordMap y)^[m] x ∈ Set.Icc 0 1 := by
    intro m
    induction m with
    | zero => exact hx
    | succ m ihm =>
      rw [iterate_succ_apply']
      exact ⟨planarCoordMap_nonneg hy ihm, (planarCoordMap_le_self hy ihm).trans ihm.2⟩
  rw [iterate_succ_apply']
  exact planarCoordMap_le_self hy (hmem n)

lemma iterate_planarMap_apply_one (p : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    (planarMap^[n] p) 1 = p 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', planarMap_apply_one, ih]

lemma iterate_planarMap_apply_zero (p : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    (planarMap^[n] p) 0 = (planarCoordMap (p 1))^[n] (p 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', planarMap_apply_zero,
      iterate_planarMap_apply_one, ih]

end MajorantAndIterates

section SliceContractionAndCover

lemma dist_eq_abs_sub_zero_of_apply_one_eq {p q : EuclideanSpace ℝ (Fin 2)} (h : p 1 = q 1) :
    dist p q = |p 0 - q 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, h, dist_self, Real.dist_eq]
  simp [Real.sqrt_sq_eq_abs]

lemma planarSlice_subset_planarDomain {y r : ℝ} (hy : y ∈ Set.Ioc 0 1) (hr : r ∈ Set.Ioo 0 1) :
    planarSlice y r ⊆ planarDomain := by
  rintro p ⟨hx0, hxr, hpy⟩
  exact ⟨hx0, hxr.trans_lt hr.2, hpy ▸ hy.1, hpy ▸ hy.2⟩

theorem isClosed_planarSlice (y r : ℝ) : IsClosed (planarSlice y r) := by
  have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    PiLp.continuous_apply 2 _ 1
  have heq : planarSlice y r =
      ({p | 0 ≤ p 0} ∩ {p | p 0 ≤ r}) ∩ {p | p 1 = y} := by
    ext p
    simp [planarSlice, and_assoc]
  rw [heq]
  exact ((isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const)).inter
    (isClosed_eq h1 continuous_const)

theorem isComplete_planarSlice (y r : ℝ) : IsComplete (planarSlice y r) :=
  (isClosed_planarSlice y r).isComplete

theorem mapsTo_planarMap_planarSlice {y r : ℝ} (hy : y ∈ Set.Ioc 0 1) (hr : r ∈ Set.Ioo 0 1) :
    Set.MapsTo planarMap (planarSlice y r) (planarSlice y r) := by
  rintro p ⟨hx0, hxr, hpy⟩
  have hstep := planarCoordMap_mem_Icc_self hy hr ⟨hx0, hxr⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [planarMap_apply_zero, hpy]
    exact hstep.1
  · rw [planarMap_apply_zero, hpy]
    exact hstep.2.trans hxr
  · rw [planarMap_apply_one, hpy]

/-- Pairwise iterate order
$N(x_1, x_2) = \left\lceil \frac{2}{|x_1 - x_2| 5 y \cos(\frac{\pi}{2} r)} \right\rceil$. -/
noncomputable def planarPairStep (y r x₁ x₂ : ℝ) : ℕ :=
  Nat.ceil (2 / (|x₁ - x₂| * 5 * y * Real.cos (Real.pi / 2 * r)))

/-- Self-contraction iterate order $p(x)$ on $S^y_r$. -/
noncomputable def planarSelfStep (y r x : ℝ) : ℕ :=
  if 0 < |planarCoordMap y x - x| then
    Nat.ceil (2 / (|planarCoordMap y x - x| * 5 * y * Real.cos (Real.pi / 2 * r)))
  else
    1

/-- For every $y \in (0, 1]$ and $r \in (0, 1)$, $T$ restricts to a universal iterative contraction
with constant $k = 1 / 2$ on the closed slice $S^y_r$. -/
theorem isUniversalIterativeContraction_planarSlice {y r : ℝ} (hy : y ∈ Set.Ioc 0 1)
    (hr : r ∈ Set.Ioo 0 1) :
    IsUniversalIterativeContraction (1 / 2)
      ((mapsTo_planarMap_planarSlice hy hr).restrict planarMap
        (planarSlice y r) (planarSlice y r)) := by
  let hS := mapsTo_planarMap_planarSlice hy hr
  let TS : planarSlice y r → planarSlice y r :=
    hS.restrict planarMap (planarSlice y r) (planarSlice y r)
  have hvalIter : ∀ (s : planarSlice y r) (n : ℕ), (TS^[n] s).1 = planarMap^[n] s.1 := by
    intro s n
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate_succ_apply', TS, MapsTo.val_restrict_apply, ih]
  have hy0 := hy.1
  have hcos : 0 < Real.cos (Real.pi / 2 * r) := cos_pi_div_two_mul_pos ⟨hr.1.le, hr.2⟩
  have hceilBound : ∀ {d : ℝ}, 0 < d →
      0 < Nat.ceil (2 / (d * 5 * y * Real.cos (Real.pi / 2 * r))) ∧
        1 / (5 * (Nat.ceil (2 / (d * 5 * y * Real.cos (Real.pi / 2 * r))) : ℝ) *
          y * Real.cos (Real.pi / 2 * r)) ≤ d / 2 := by
    intro d hd
    set q : ℝ := 2 / (d * 5 * y * Real.cos (Real.pi / 2 * r))
    have hden2 : 0 < d * 5 * y * Real.cos (Real.pi / 2 * r) := by positivity
    have hq : 0 < q := div_pos zero_lt_two hden2
    have hNpos : 0 < Nat.ceil q := Nat.ceil_pos.mpr hq
    refine ⟨hNpos, ?_⟩
    have hqle : q ≤ (Nat.ceil q : ℝ) := Nat.le_ceil q
    have hN' : (0 : ℝ) < Nat.ceil q := Nat.cast_pos.mpr hNpos
    have hden1 : 0 < 5 * (Nat.ceil q : ℝ) * y * Real.cos (Real.pi / 2 * r) := by positivity
    rw [div_le_div_iff₀ hden1 zero_lt_two]
    have hmul : 2 ≤ (Nat.ceil q : ℝ) * (d * 5 * y * Real.cos (Real.pi / 2 * r)) :=
      (div_le_iff₀ hden2).mp hqle
    nlinarith [show (Nat.ceil q : ℝ) * (d * 5 * y * Real.cos (Real.pi / 2 * r)) =
        d * (5 * (Nat.ceil q : ℝ) * y * Real.cos (Real.pi / 2 * r)) by ring]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro s₁ s₂ hsne
    have hs₁ : s₁.1 ∈ planarSlice y r := s₁.2
    have hs₂ : s₂.1 ∈ planarSlice y r := s₂.2
    have hxne : s₁.1 0 ≠ s₂.1 0 := by
      intro hxeq
      apply hsne
      ext i
      fin_cases i
      · exact hxeq
      · exact hs₁.2.2.trans hs₂.2.2.symm
    have hdpos : 0 < |s₁.1 0 - s₂.1 0| := abs_pos.mpr (sub_ne_zero.mpr hxne)
    set N : ℕ := planarPairStep y r (s₁.1 0) (s₂.1 0)
    obtain ⟨hNpos, hNbound⟩ := hceilBound hdpos
    refine ⟨N, hNpos, ?_⟩
    have hdist0 : dist s₁ s₂ = |s₁.1 0 - s₂.1 0| :=
      dist_eq_abs_sub_zero_of_apply_one_eq (hs₁.2.2.trans hs₂.2.2.symm)
    have hdistN : dist (TS^[N] s₁) (TS^[N] s₂) =
        |(planarCoordMap y)^[N] (s₁.1 0) - (planarCoordMap y)^[N] (s₂.1 0)| := by
      change dist (TS^[N] s₁).1 (TS^[N] s₂).1 = _
      rw [hvalIter, hvalIter,
        dist_eq_abs_sub_zero_of_apply_one_eq
          ((iterate_planarMap_apply_one s₁.1 N).trans
            (hs₁.2.2.trans (hs₂.2.2.symm.trans (iterate_planarMap_apply_one s₂.1 N).symm))),
        iterate_planarMap_apply_zero, iterate_planarMap_apply_zero, hs₁.2.2, hs₂.2.2]
    have hb₁ := iterate_planarCoordMap_le_iterate_planarMajorantMap hy hr ⟨hs₁.1, hs₁.2.1⟩ N
    have hb₂ := iterate_planarCoordMap_le_iterate_planarMajorantMap hy hr ⟨hs₂.1, hs₂.2.1⟩ N
    have hm₁ := iterate_planarMajorantMap_le_inv hy hr hs₁.1 hNpos
    have hm₂ := iterate_planarMajorantMap_le_inv hy hr hs₂.1 hNpos
    have h1le : (planarCoordMap y)^[N] (s₁.1 0) ≤ |s₁.1 0 - s₂.1 0| / 2 :=
      hb₁.2.trans (hm₁.trans hNbound)
    have h2le : (planarCoordMap y)^[N] (s₂.1 0) ≤ |s₁.1 0 - s₂.1 0| / 2 :=
      hb₂.2.trans (hm₂.trans hNbound)
    rw [hdistN, hdist0, abs_le]
    constructor <;> linarith [hb₁.1, hb₂.1]
  · intro s
    have hs : s.1 ∈ planarSlice y r := s.2
    set x : ℝ := s.1 0
    have hx : x ∈ Set.Icc 0 r := ⟨hs.1, hs.2.1⟩
    have hx1 : x ∈ Set.Icc 0 1 := ⟨hx.1, hx.2.trans hr.2.le⟩
    by_cases hfix : planarCoordMap y x = x
    · refine ⟨1, Nat.one_pos, fun n _ ↦ ?_⟩
      have hiterFix : ∀ m : ℕ, (planarCoordMap y)^[m] x = x := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => rw [iterate_succ_apply', ihm, hfix]
      have hdistN : dist (TS^[1] s) (TS^[1 + n] s) = 0 := by
        change dist (TS^[1] s).1 (TS^[1 + n] s).1 = 0
        rw [hvalIter, hvalIter,
          dist_eq_abs_sub_zero_of_apply_one_eq
            ((iterate_planarMap_apply_one s.1 1).trans
              (iterate_planarMap_apply_one s.1 (1 + n)).symm),
          iterate_planarMap_apply_zero, iterate_planarMap_apply_zero, hs.2.2,
          hiterFix 1, hiterFix (1 + n), sub_self, abs_zero]
      rw [hdistN]
      exact mul_nonneg (by norm_num) dist_nonneg
    · have hfxle : planarCoordMap y x ≤ x := planarCoordMap_le_self hy hx1
      have hfxlt : planarCoordMap y x < x := lt_of_le_of_ne hfxle hfix
      have hdpos : 0 < |planarCoordMap y x - x| := abs_pos.mpr (sub_ne_zero.mpr hfix)
      have hdeq : |planarCoordMap y x - x| = x - planarCoordMap y x := by
        rw [abs_of_neg (sub_neg.mpr hfxlt)]
        ring
      set N : ℕ := planarSelfStep y r x
      have hNeq :
          N = Nat.ceil (2 / (|planarCoordMap y x - x| * 5 * y * Real.cos (Real.pi / 2 * r))) := by
        simp [N, planarSelfStep, hdpos]
      obtain ⟨hNpos, hNbound⟩ := hceilBound hdpos
      rw [← hNeq] at hNpos hNbound
      refine ⟨N, hNpos, fun n hn ↦ ?_⟩
      have hanti := iterate_planarCoordMap_antitone hy hx1
      have hNnleN : (planarCoordMap y)^[N + n] x ≤ (planarCoordMap y)^[N] x :=
        hanti (Nat.le_add_right N n)
      have hNnnonneg : 0 ≤ (planarCoordMap y)^[N + n] x :=
        (iterate_planarCoordMap_le_iterate_planarMajorantMap hy hr hx (N + n)).1
      have hNle : (planarCoordMap y)^[N] x ≤ |planarCoordMap y x - x| / 2 :=
        (iterate_planarCoordMap_le_iterate_planarMajorantMap hy hr hx N).2.trans
          ((iterate_planarMajorantMap_le_inv hy hr hx.1 hNpos).trans hNbound)
      have hnle1 : (planarCoordMap y)^[n] x ≤ planarCoordMap y x := by
        simpa only [iterate_one] using hanti hn
      have hdistL : dist (TS^[N] s) (TS^[N + n] s) =
          (planarCoordMap y)^[N] x - (planarCoordMap y)^[N + n] x := by
        change dist (TS^[N] s).1 (TS^[N + n] s).1 = _
        rw [hvalIter, hvalIter,
          dist_eq_abs_sub_zero_of_apply_one_eq
            ((iterate_planarMap_apply_one s.1 N).trans
              (iterate_planarMap_apply_one s.1 (N + n)).symm),
          iterate_planarMap_apply_zero, iterate_planarMap_apply_zero, hs.2.2,
          abs_of_nonneg (sub_nonneg.mpr hNnleN)]
      have hdistR : dist s (TS^[n] s) = x - (planarCoordMap y)^[n] x := by
        change dist s.1 (TS^[n] s).1 = _
        rw [hvalIter,
          dist_eq_abs_sub_zero_of_apply_one_eq (iterate_planarMap_apply_one s.1 n).symm,
          iterate_planarMap_apply_zero, hs.2.2,
          abs_of_nonneg (sub_nonneg.mpr (hnle1.trans hfxle))]
      rw [hdistL, hdistR]
      linarith

end SliceContractionAndCover

section MainTheorem

lemma isUniversalIterativeContraction_of_isometry {α β : Type*} [MetricSpace α] [MetricSpace β]
    {k : ℝ} {T₁ : α → α} {T₂ : β → β} (e : α ≃ β)
    (hdist : ∀ x y : α, dist (e x) (e y) = dist x y)
    (hconj : ∀ x : α, e (T₁ x) = T₂ (e x))
    (hT₂ : IsUniversalIterativeContraction k T₂) :
    IsUniversalIterativeContraction k T₁ := by
  have hconjIter : ∀ (n : ℕ) (x : α), e (T₁^[n] x) = T₂^[n] (e x) := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', hconj, ih]
  refine ⟨hT₂.nonneg, hT₂.lt_one, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨N, hN, hbound⟩ := hT₂.exists_pair_iterate (e.injective.ne hxy)
    refine ⟨N, hN, ?_⟩
    rw [← hdist (T₁^[N] x) (T₁^[N] y), ← hdist x y, hconjIter, hconjIter]
    exact hbound
  · intro x
    obtain ⟨N, hN, hbound⟩ := hT₂.exists_self_iterate (e x)
    refine ⟨N, hN, fun n _ ↦ ?_⟩
    rw [← hdist (T₁^[N] x) (T₁^[N + n] x), ← hdist x (T₁^[n] x), hconjIter, hconjIter, hconjIter]
    exact hbound n

lemma isComplete_preimage_subtype_of_subset {X : Type*} [MetricSpace X] {U S : Set X}
    (hsub : S ⊆ U) (hcomp : IsComplete S) :
    IsComplete (Subtype.val ⁻¹' S : Set U) := by
  intro f hf hle
  obtain ⟨z, hzS, hzlim⟩ :=
    hcomp (Filter.map Subtype.val f)
      (Cauchy.map hf isometry_subtype_coe.uniformContinuous)
      (Filter.map_le_iff_le_comap.mpr (by simpa only [Filter.comap_principal] using hle))
  refine ⟨⟨z, hsub hzS⟩, hzS, ?_⟩
  rwa [nhds_subtype_eq_comap, ← Filter.map_le_iff_le_comap]

/-- **Example 3**: For every $u \in U$, the iterative sequence $\{T^{[n]} u\}_{n=0}^\infty$
converges to a fixed point of $T$ in $U$. -/
theorem planarMap_tendsto_fixedPt :
    ∀ u ∈ planarDomain, ∃ α ∈ planarDomain, IsFixedPt planarMap α ∧
      Tendsto (fun n ↦ planarMap^[n] u) atTop (𝓝 α) := by
  let TU : planarDomain → planarDomain :=
    mapsTo_planarMap_planarDomain.restrict planarMap planarDomain planarDomain
  let 𝒞 : Set (Set planarDomain) :=
    {S' | ∃ y ∈ Set.Ioc (0 : ℝ) 1, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      S' = Subtype.val ⁻¹' (planarSlice y r)}
  have hcover : ⋃₀ 𝒞 = Set.univ := by
    ext u
    simp only [mem_sUnion, mem_univ, iff_true]
    rcases u.2 with ⟨hx0, hx1, hy0, hy1⟩
    refine ⟨Subtype.val ⁻¹' (planarSlice (u.1 1) ((u.1 0 + 1) / 2)),
      ⟨u.1 1, ⟨hy0, hy1⟩, (u.1 0 + 1) / 2, ⟨by linarith, by linarith⟩, rfl⟩,
      ⟨hx0, by linarith, rfl⟩⟩
  have hconvU : ∀ u : planarDomain, ∃ α : planarDomain, IsFixedPt TU α ∧
      Tendsto (fun n ↦ TU^[n] u) atTop (𝓝 α) := by
    refine (exists_closed_cover_universalIterativeContraction_iff
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) TU).mp ?_
    refine ⟨𝒞, hcover, ?_⟩
    rintro S' ⟨y, hy, r, hr, rfl⟩
    have hsub : planarSlice y r ⊆ planarDomain := planarSlice_subset_planarDomain hy hr
    have hclosed : IsClosed (Subtype.val ⁻¹' (planarSlice y r) : Set planarDomain) :=
      (isClosed_planarSlice y r).preimage continuous_subtype_val
    have hmap' : Set.MapsTo TU (Subtype.val ⁻¹' (planarSlice y r))
        (Subtype.val ⁻¹' (planarSlice y r)) := by
      intro u hu
      exact mapsTo_planarMap_planarSlice hy hr hu
    have hcomp : IsComplete (Subtype.val ⁻¹' (planarSlice y r) : Set planarDomain) :=
      isComplete_preimage_subtype_of_subset hsub (isComplete_planarSlice y r)
    let e : (Subtype.val ⁻¹' (planarSlice y r) : Set planarDomain) ≃ planarSlice y r :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩
        invFun := fun z ↦ ⟨⟨z.1, hsub z.2⟩, z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcontr : IsUniversalIterativeContraction (1 / 2)
        (hmap'.restrict TU (Subtype.val ⁻¹' (planarSlice y r))
          (Subtype.val ⁻¹' (planarSlice y r))) :=
      isUniversalIterativeContraction_of_isometry e (fun _ _ ↦ rfl) (fun _ ↦ rfl)
        (isUniversalIterativeContraction_planarSlice hy hr)
    exact ⟨hclosed, hmap', hcomp, hcontr⟩
  intro u hu
  obtain ⟨α, hαfix, hαlim⟩ := hconvU ⟨u, hu⟩
  refine ⟨α.1, α.2, congrArg Subtype.val hαfix, ?_⟩
  have hval : (fun n ↦ planarMap^[n] u) = fun n ↦ (TU^[n] ⟨u, hu⟩).1 := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate_succ_apply', TU, MapsTo.val_restrict_apply, ih]
  rw [hval]
  exact (continuous_subtype_val.tendsto α).comp hαlim

end MainTheorem

end Papers.arxiv_2601_10669
