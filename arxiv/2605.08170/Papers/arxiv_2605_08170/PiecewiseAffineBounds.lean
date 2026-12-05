module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Hao, "Quantitative Sobolev
   Approximation Bounds for Neural Operators with Empirical Validation on Burgers Equation",
   arXiv:2605.08170 (v2), https://arxiv.org/abs/2605.08170. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

import Mathlib.Data.List.Sort

/-!
# Piecewise-Affine Breakpoint Bounds for Multi-Layer ReLU Networks Along Lines

This module formalizes the piecewise-affine decomposition of multi-layer ReLU neural networks
`ANNChain` along 1-dimensional affine rays `t ↦ a + t • b` supporting the Section 4 analysis
(, `main.tex:214-328`) of Nicole Hao, *Quantitative Sobolev
Approximation Bounds for Neural Operators with Empirical Validation on Burgers' Equation*
(`arXiv:2605.08170v2`):

* `IsAffineOnIoo`: predicate asserting that `f : ℝ → V` agrees with the affine interpolant of its
  endpoints on an open interval `(u, v)`.
* `chainBreakBound` and `chainBreakBound_le_pow`: upper bound `(P + 1)^P` on the number of
  breakpoint singularities of an `ANNChain` with `P` scalar parameters along any line.
* `exists_finset_affine_on_line`: existence of a finite set `S` with `|S| ≤ (P + 1)^P` off which
  `t ↦ c.realize relu (a + t • b)` is affine on every open interval disjoint from `S`.

## Main declarations

* `Papers.arxiv_2605_08170.IsAffineOnIoo`: open-interval affine interpolation predicate.
* `Papers.arxiv_2605_08170.chainBreakBound`,
  `Papers.arxiv_2605_08170.chainBreakBound_le_pow`: explicit breakpoint count bound for
  multi-layer ReLU chains.
* `Papers.arxiv_2605_08170.exists_finset_affine_on_line`: finite singularity set along lines for
  ReLU neural network chains.

## Source correspondence

* Section 4 (, `main.tex:214-328`, structural piecewise-affine
  complexity of multi-layer ReLU chains): `IsAffineOnIoo`, `chainBreakBound_le_pow`,
  `exists_finset_affine_on_line`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08170

open Filter Metric NeuralNetwork Set TopologicalSpace
open scoped Topology

section PiecewiseAffineLines

/-- A function `f : ℝ → V` is affine on the open interval `(u, v)` if it equals the linear
interpolant of `f u` and `f v` at every interior point `w ∈ (u, v)`. -/
def IsAffineOnIoo {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℝ → V)
    (u v : ℝ) : Prop :=
  ∀ w : ℝ, u < w → w < v →
    f w = ((v - w) / (v - u)) • f u + ((w - u) / (v - u)) • f v

/-- A continuous function that is affine on every compactly contained open subinterval
`(u', v') ⊂ (u, v)` is affine on `(u, v)`. -/
lemma isAffineOnIoo_of_continuous_interior {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : ℝ → V} (hf : Continuous f) {u v : ℝ}
    (hint : ∀ u' v' : ℝ, u < u' → u' < v' → v' < v → IsAffineOnIoo f u' v') :
    IsAffineOnIoo f u v := by
  intro w hu hv
  let uSeq : ℕ → ℝ := fun n ↦ u + (w - u) / ((n : ℝ) + 2)
  let vSeq : ℕ → ℝ := fun n ↦ v - (v - w) / ((n : ℝ) + 2)
  have hu_lim : Tendsto uSeq atTop (𝓝 u) := by
    have h0 : Tendsto (fun n : ℕ ↦ (w - u) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa [uSeq] using tendsto_const_nhds.add h0
  have hv_lim : Tendsto vSeq atTop (𝓝 v) := by
    have h0 : Tendsto (fun n : ℕ ↦ (v - w) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa [vSeq] using tendsto_const_nhds.sub h0
  have hseq_eq : ∀ n : ℕ,
      ((vSeq n - w) / (vSeq n - uSeq n)) • f (uSeq n) +
        ((w - uSeq n) / (vSeq n - uSeq n)) • f (vSeq n) = f w := by
    intro n
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hu_lt : u < uSeq n := by
      dsimp [uSeq]
      have hpos : 0 < (w - u) / ((n : ℝ) + 2) := by positivity
      linarith
    have huw : uSeq n < w := by
      dsimp [uSeq]
      have : (w - u) / ((n : ℝ) + 2) < w - u := div_lt_self (by linarith) hn2
      linarith
    have hwv : w < vSeq n := by
      dsimp [vSeq]
      have : (v - w) / ((n : ℝ) + 2) < v - w := div_lt_self (by linarith) hn2
      linarith
    have hv_lt : vSeq n < v := by
      dsimp [vSeq]
      have hpos : 0 < (v - w) / ((n : ℝ) + 2) := by positivity
      linarith
    exact (hint (uSeq n) (vSeq n) hu_lt (huw.trans hwv) hv_lt w huw hwv).symm
  have hne : v - u ≠ 0 := by linarith
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      ((vSeq n - w) / (vSeq n - uSeq n)) • f (uSeq n) +
        ((w - uSeq n) / (vSeq n - uSeq n)) • f (vSeq n)) atTop
      (𝓝 (((v - w) / (v - u)) • f u + ((w - u) / (v - u)) • f v)) := by
    refine Tendsto.add ?_ ?_
    · refine Tendsto.smul ?_ (hf.continuousAt.tendsto.comp hu_lim)
      exact (hv_lim.sub tendsto_const_nhds).div (hv_lim.sub hu_lim) hne
    · refine Tendsto.smul ?_ (hf.continuousAt.tendsto.comp hv_lim)
      exact (tendsto_const_nhds.sub hu_lim).div (hv_lim.sub hu_lim) hne
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hseq_eq n).symm) hlim_rhs

/-- Vanishing of the centered second difference `f u - 2 • f ((u + v) / 2) + f v = 0` for any
function affine on `(u, v)`. -/
lemma affine_midpoint_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : ℝ → V} {u v : ℝ} (huv : u < v) (haff : IsAffineOnIoo f u v) :
    f u - (2 : ℝ) • f ((u + v) / 2) + f v = 0 := by
  have hw1 : u < (u + v) / 2 := by linarith
  have hw2 : (u + v) / 2 < v := by linarith
  have h := haff ((u + v) / 2) hw1 hw2
  have hne : v - u ≠ 0 := by linarith
  have hc1 : (v - (u + v) / 2) / (v - u) = 1 / 2 := by field_simp [hne]; ring
  have hc2 : ((u + v) / 2 - u) / (v - u) = 1 / 2 := by field_simp [hne]; ring
  rw [hc1, hc2] at h
  have h2 : (2 : ℝ) • f ((u + v) / 2) = f u + f v := by
    rw [h, smul_add, ← mul_smul, ← mul_smul]
    norm_num
  rw [h2]
  abel

/-- Every affine ray `t ↦ a + t • b` is affine on every open interval `(u, v)`. -/
lemma line_isAffineOnIoo {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) (u v : ℝ) :
    IsAffineOnIoo (fun t : ℝ ↦ a + t • b) u v := by
  intro w hu hv
  have hne : v - u ≠ 0 := by linarith
  have hsum : (v - w) / (v - u) + (w - u) / (v - u) = 1 := by field_simp [hne]; ring
  have ht : ((v - w) / (v - u)) * u + ((w - u) / (v - u)) * v = w := by
    field_simp [hne]; ring
  calc a + w • b
      = (1 : ℝ) • a + (((v - w) / (v - u)) * u + ((w - u) / (v - u)) * v) • b := by
          rw [one_smul, ht]
    _ = ((v - w) / (v - u) + (w - u) / (v - u)) • a +
          (((v - w) / (v - u)) • (u • b) + ((w - u) / (v - u)) • (v • b)) := by
          rw [hsum, add_smul, mul_smul, mul_smul]
    _ = ((v - w) / (v - u)) • (a + u • b) + ((w - u) / (v - u)) • (a + v • b) := by
          rw [add_smul, smul_add, smul_add]; abel

/-- Composition with a real linear map preserves `IsAffineOnIoo`. -/
lemma isAffineOnIoo_linear_comp {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) {f : ℝ → V} {u v : ℝ}
    (hf : IsAffineOnIoo f u v) : IsAffineOnIoo (fun t ↦ L (f t)) u v := by
  intro w hu hv
  dsimp only
  rw [hf w hu hv, map_add, map_smul, map_smul]

private lemma exists_line_of_isAffineOnIoo_Iio {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : ℝ → V} {s₀ : ℝ} (hg : ∀ u v : ℝ, u < v → v ≤ s₀ → IsAffineOnIoo g u v) :
    ∃ a b : V, ∀ t : ℝ, t < s₀ → g t = a + t • b := by
  let t₁ := s₀ - 2
  let t₂ := s₀ - 1
  let b := g t₂ - g t₁
  let a := g t₁ - t₁ • b
  refine ⟨a, b, fun t ht ↦ ?_⟩
  let u := min t t₁ - 1
  let v := (max t t₂ + s₀) / 2
  have huv_le : v ≤ s₀ := by
    dsimp [v, t₂]
    rcases le_total t (s₀ - 1) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith [ht]
  have ht1_mem : u < t₁ ∧ t₁ < v := ⟨by dsimp [u]; linarith [min_le_right t t₁],
    by dsimp [v, t₂, t₁]; linarith [le_max_right t t₂]⟩
  have ht2_mem : u < t₂ ∧ t₂ < v := ⟨by dsimp [u, t₁, t₂]; linarith [min_le_right t t₁],
    by dsimp [v, t₂]; linarith [le_max_right t t₂]⟩
  have ht_mem : u < t ∧ t < v := ⟨by dsimp [u]; linarith [min_le_left t t₁],
    by dsimp [v, t₂]; linarith [le_max_left t t₂, ht]⟩
  have huv : u < v := ht_mem.1.trans ht_mem.2
  have h1 := hg u v huv huv_le t₁ ht1_mem.1 ht1_mem.2
  have h2 := hg u v huv huv_le t₂ ht2_mem.1 ht2_mem.2
  have h3 := hg u v huv huv_le t ht_mem.1 ht_mem.2
  have hne : v - u ≠ 0 := by linarith
  have hb_eq : b = (1 / (v - u)) • (g v - g u) := by
    dsimp [b]
    rw [h2, h1]
    have hc1 : (v - t₂) / (v - u) - (v - t₁) / (v - u) = -(1 / (v - u)) := by
      dsimp [t₁, t₂]; field_simp [hne]; ring
    have hc2 : (t₂ - u) / (v - u) - (t₁ - u) / (v - u) = 1 / (v - u) := by
      dsimp [t₁, t₂]; field_simp [hne]; ring
    calc ((v - t₂) / (v - u)) • g u + ((t₂ - u) / (v - u)) • g v -
          (((v - t₁) / (v - u)) • g u + ((t₁ - u) / (v - u)) • g v)
        = ((v - t₂) / (v - u) - (v - t₁) / (v - u)) • g u +
            ((t₂ - u) / (v - u) - (t₁ - u) / (v - u)) • g v := by
          rw [sub_smul, sub_smul]; abel
      _ = (-(1 / (v - u))) • g u + (1 / (v - u)) • g v := by rw [hc1, hc2]
      _ = (1 / (v - u)) • (g v - g u) := by rw [neg_smul, smul_sub]; abel
  have h3_minus_h1 : g t - g t₁ = (t - t₁) • b := by
    rw [h3, h1, hb_eq, smul_smul]
    have hc1 : (v - t) / (v - u) - (v - t₁) / (v - u) = -((t - t₁) * (1 / (v - u))) := by
      field_simp [hne]; ring
    have hc2 : (t - u) / (v - u) - (t₁ - u) / (v - u) = (t - t₁) * (1 / (v - u)) := by
      field_simp [hne]; ring
    calc ((v - t) / (v - u)) • g u + ((t - u) / (v - u)) • g v -
          (((v - t₁) / (v - u)) • g u + ((t₁ - u) / (v - u)) • g v)
        = ((v - t) / (v - u) - (v - t₁) / (v - u)) • g u +
            ((t - u) / (v - u) - (t₁ - u) / (v - u)) • g v := by
          rw [sub_smul, sub_smul]; abel
      _ = (-((t - t₁) * (1 / (v - u)))) • g u + ((t - t₁) * (1 / (v - u))) • g v := by
          rw [hc1, hc2]
      _ = ((t - t₁) * (1 / (v - u))) • (g v - g u) := by rw [neg_smul, smul_sub]; abel
  calc g t = g t₁ + (g t - g t₁) := by abel
    _ = g t₁ + (t - t₁) • b := by rw [h3_minus_h1]
    _ = a + t • b := by dsimp [a]; rw [sub_smul]; abel

private lemma nonneg_endpoints_of_affine_nonneg {α β u v : ℝ} (huv : u < v)
    (h : ∀ t ∈ Ioo u v, 0 ≤ α * t + β) : 0 ≤ α * u + β ∧ 0 ≤ α * v + β := by
  have hcont : Continuous fun t : ℝ ↦ α * t + β := by fun_prop
  have hcl : closure (Ioo u v) ⊆ {t : ℝ | 0 ≤ α * t + β} :=
    (isClosed_Ici.preimage hcont).closure_subset_iff.mpr h
  rw [closure_Ioo huv.ne] at hcl
  exact ⟨hcl ⟨le_rfl, huv.le⟩, hcl ⟨huv.le, le_rfl⟩⟩

private lemma exists_line_of_isAffineOnIoo_Ioo {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : ℝ → V} {a₀ b₀ : ℝ} (hab₀ : a₀ < b₀)
    (hg : ∀ u v : ℝ, a₀ ≤ u → u < v → v ≤ b₀ → IsAffineOnIoo g u v) :
    ∃ a b : V, ∀ t ∈ Ioo a₀ b₀, g t = a + t • b := by
  let t₁ := a₀ + (b₀ - a₀) / 3
  let t₂ := a₀ + 2 * (b₀ - a₀) / 3
  have hstep_ne : (b₀ - a₀) / 3 ≠ 0 := by linarith
  let b := (3 / (b₀ - a₀)) • (g t₂ - g t₁)
  let a := g t₁ - t₁ • b
  refine ⟨a, b, fun t ht ↦ ?_⟩
  let u := (a₀ + min t t₁) / 2
  let v := (max t t₂ + b₀) / 2
  have ha₀_min : a₀ < min t t₁ := lt_min ht.1 (by dsimp [t₁]; linarith)
  have hmax_b₀ : max t t₂ < b₀ := max_lt ht.2 (by dsimp [t₂]; linarith)
  have ha₀u : a₀ ≤ u := by dsimp [u]; linarith
  have hvb₀ : v ≤ b₀ := by dsimp [v]; linarith
  have ht1_mem : u < t₁ ∧ t₁ < v :=
    ⟨by dsimp [u]; linarith [min_le_right t t₁],
     by dsimp [v, t₁, t₂]; linarith [le_max_right t (a₀ + 2 * (b₀ - a₀) / 3), hab₀]⟩
  have ht2_mem : u < t₂ ∧ t₂ < v :=
    ⟨by dsimp [u, t₁, t₂]; linarith [min_le_right t (a₀ + (b₀ - a₀) / 3), hab₀],
     by dsimp [v]; linarith [le_max_right t t₂]⟩
  have ht_mem : u < t ∧ t < v :=
    ⟨by dsimp [u]; linarith [min_le_left t t₁], by dsimp [v]; linarith [le_max_left t t₂]⟩
  have huv : u < v := ht_mem.1.trans ht_mem.2
  have h1 := hg u v ha₀u huv hvb₀ t₁ ht1_mem.1 ht1_mem.2
  have h2 := hg u v ha₀u huv hvb₀ t₂ ht2_mem.1 ht2_mem.2
  have h3 := hg u v ha₀u huv hvb₀ t ht_mem.1 ht_mem.2
  have hne : v - u ≠ 0 := by linarith
  have hb_eq : b = (1 / (v - u)) • (g v - g u) := by
    dsimp [b]
    rw [h2, h1]
    have hc1 : (v - t₂) / (v - u) - (v - t₁) / (v - u) = -(((b₀ - a₀) / 3) / (v - u)) := by
      dsimp [t₁, t₂]; field_simp [hne]; ring
    have hc2 : (t₂ - u) / (v - u) - (t₁ - u) / (v - u) = ((b₀ - a₀) / 3) / (v - u) := by
      dsimp [t₁, t₂]; field_simp [hne]; ring
    calc (3 / (b₀ - a₀)) •
          (((v - t₂) / (v - u)) • g u + ((t₂ - u) / (v - u)) • g v -
            (((v - t₁) / (v - u)) • g u + ((t₁ - u) / (v - u)) • g v))
        = (3 / (b₀ - a₀)) •
            (((v - t₂) / (v - u) - (v - t₁) / (v - u)) • g u +
              ((t₂ - u) / (v - u) - (t₁ - u) / (v - u)) • g v) := by
          congr 1; rw [sub_smul, sub_smul]; abel
      _ = (3 / (b₀ - a₀)) •
            ((-(((b₀ - a₀) / 3) / (v - u))) • g u + (((b₀ - a₀) / 3) / (v - u)) • g v) := by
          rw [hc1, hc2]
      _ = (1 / (v - u)) • (g v - g u) := by
          rw [smul_add, smul_smul, smul_smul, smul_sub]
          have h31 : (3 / (b₀ - a₀)) * (((b₀ - a₀) / 3) / (v - u)) = 1 / (v - u) := by
            field_simp [hstep_ne, hne]
          have h32 : (3 / (b₀ - a₀)) * (-(((b₀ - a₀) / 3) / (v - u))) = -(1 / (v - u)) := by
            field_simp [hstep_ne, hne]
          rw [h31, h32, neg_smul]; abel
  have h3_minus_h1 : g t - g t₁ = (t - t₁) • b := by
    rw [h3, h1, hb_eq, smul_smul]
    have hc1 : (v - t) / (v - u) - (v - t₁) / (v - u) = -((t - t₁) * (1 / (v - u))) := by
      field_simp [hne]; ring
    have hc2 : (t - u) / (v - u) - (t₁ - u) / (v - u) = (t - t₁) * (1 / (v - u)) := by
      field_simp [hne]; ring
    calc ((v - t) / (v - u)) • g u + ((t - u) / (v - u)) • g v -
          (((v - t₁) / (v - u)) • g u + ((t₁ - u) / (v - u)) • g v)
        = ((v - t) / (v - u) - (v - t₁) / (v - u)) • g u +
            ((t - u) / (v - u) - (t₁ - u) / (v - u)) • g v := by
          rw [sub_smul, sub_smul]; abel
      _ = (-((t - t₁) * (1 / (v - u)))) • g u + ((t - t₁) * (1 / (v - u))) • g v := by
          rw [hc1, hc2]
      _ = ((t - t₁) * (1 / (v - u))) • (g v - g u) := by rw [neg_smul, smul_sub]; abel
  calc g t = g t₁ + (g t - g t₁) := by abel
    _ = g t₁ + (t - t₁) • b := by rw [h3_minus_h1]
    _ = a + t • b := by dsimp [a]; rw [sub_smul]; abel

/-- Recursive upper bound on the number of breakpoint singularities of a ReLU `ANNChain` along
a 1-dimensional line. -/
def chainBreakBound : {m n : ℕ} → ANNChain m n → ℕ
  | _, _, ANNChain.single _ => 0
  | _, _, @ANNChain.cons _ k _ _ tail => 2 * k + (k + 1) * chainBreakBound tail

private lemma chainBreakBound_eq_zero_of_paramCount_eq_zero :
    ∀ {m n : ℕ} (c : ANNChain m n), c.paramCount = 0 → chainBreakBound c = 0 := by
  intro m n c
  induction c with
  | single _ => intro _; rfl
  | @cons m k n head tail ih =>
      intro hpc
      simp only [ANNChain.paramCount_cons] at hpc
      have hk0 : k = 0 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rfl
        · have : 0 < k * (m + 1) := Nat.mul_pos hk (Nat.succ_pos m)
          omega
      simp only [chainBreakBound, hk0, Nat.mul_zero, Nat.zero_mul, Nat.zero_add,
        Nat.one_mul] at hpc ⊢
      exact ih hpc

private lemma two_mul_le_two_pow : ∀ n : ℕ, 1 ≤ n → 2 * n ≤ 2 ^ n
  | 0, h => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
      have ih := two_mul_le_two_pow (n + 1) (by omega)
      calc 2 * (n + 2) = 2 * (n + 1) + 2 := by ring
        _ ≤ 2 ^ (n + 1) + 2 ^ (n + 1) := by
            have : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (by omega) 2
            omega
        _ = 2 ^ (n + 2) := by rw [pow_succ]; ring

/-- Upper bound `chainBreakBound c ≤ (c.paramCount + 1)^c.paramCount` in terms of parameter
count. -/
lemma chainBreakBound_le_pow : ∀ {m n : ℕ} (c : ANNChain m n),
    chainBreakBound c ≤ (c.paramCount + 1) ^ c.paramCount
  | _, _, ANNChain.single _ => by simp [chainBreakBound]
  | m, n, @ANNChain.cons _ k _ head tail => by
      simp only [chainBreakBound, ANNChain.paramCount_cons]
      let P := k * (m + 1) + tail.paramCount
      have hkP : k ≤ P := by dsimp [P]; nlinarith
      have htP : tail.paramCount ≤ P := by dsimp [P]; omega
      have ih := chainBreakBound_le_pow tail
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simpa [P] using ih
      · rcases Nat.eq_zero_or_pos tail.paramCount with ht0 | ht_pos
        · have hcb0 : chainBreakBound tail = 0 :=
            chainBreakBound_eq_zero_of_paramCount_eq_zero tail ht0
          rw [hcb0, Nat.mul_zero, Nat.add_zero]
          have hP_ge1 : 1 ≤ P := by omega
          calc 2 * k ≤ 2 * P := by omega
            _ ≤ 2 ^ P := two_mul_le_two_pow P hP_ge1
            _ ≤ (P + 1) ^ P := Nat.pow_le_pow_left (by omega) P
        · have hk1 : k + 1 ≤ P := by dsimp [P]; nlinarith
          have ht1 : tail.paramCount + 1 ≤ P := by dsimp [P]; nlinarith
          have hP_ge2 : 2 ≤ P := by omega
          rcases Nat.eq_or_lt_of_le ht_pos with ht_eq1 | ht_ge2
          · have hcb_le2 : chainBreakBound tail ≤ 2 := by
              rw [← ht_eq1] at ih
              simpa using ih
            have hstep1 : 2 * k + (k + 1) * chainBreakBound tail ≤ 4 * P - 2 := by
              have hmul : (k + 1) * chainBreakBound tail ≤ (k + 1) * 2 :=
                Nat.mul_le_mul_left _ hcb_le2
              omega
            have h4P : 4 * P - 2 ≤ (P + 1) ^ 2 := by
              calc 4 * P - 2 ≤ 4 * P := Nat.sub_le _ _
                _ ≤ P ^ 2 + 2 * P + 1 := by nlinarith
                _ = (P + 1) ^ 2 := by ring
            calc 2 * k + (k + 1) * chainBreakBound tail
                ≤ 4 * P - 2 := hstep1
              _ ≤ (P + 1) ^ 2 := h4P
              _ ≤ (P + 1) ^ P := Nat.pow_le_pow_right (Nat.succ_pos P) hP_ge2
          · have hP_ge3 : 3 ≤ P := by omega
            have htm1 : tail.paramCount = (tail.paramCount - 1) + 1 :=
              (Nat.succ_pred_eq_of_pos ht_pos).symm
            have htm1_pos : 1 ≤ tail.paramCount - 1 := by omega
            have hp2 : chainBreakBound tail + 2 ≤ (P + 1) ^ tail.paramCount := by
              have hle1 : (tail.paramCount + 1) ^ tail.paramCount ≤ P ^ tail.paramCount :=
                Nat.pow_le_pow_left ht1 tail.paramCount
              have hpow_step : P ^ tail.paramCount + 2 ≤ (P + 1) ^ tail.paramCount := by
                rw [htm1, pow_succ', pow_succ']
                have hP_tm1_ge3 : 3 ≤ P ^ (tail.paramCount - 1) := by
                  calc 3 ≤ P := hP_ge3
                    _ = P ^ 1 := (pow_one P).symm
                    _ ≤ P ^ (tail.paramCount - 1) :=
                        Nat.pow_le_pow_right (by omega) htm1_pos
                have hle_tm1 : P ^ (tail.paramCount - 1) ≤ (P + 1) ^ (tail.paramCount - 1) :=
                  Nat.pow_le_pow_left (Nat.le_succ P) (tail.paramCount - 1)
                nlinarith
              calc chainBreakBound tail + 2
                  ≤ (tail.paramCount + 1) ^ tail.paramCount + 2 := Nat.add_le_add_right ih 2
                _ ≤ P ^ tail.paramCount + 2 := Nat.add_le_add_right hle1 2
                _ ≤ (P + 1) ^ tail.paramCount := hpow_step
            have hstep1 : 2 * k + (k + 1) * chainBreakBound tail ≤
                (k + 1) * (chainBreakBound tail + 2) := by ring_nf; omega
            calc 2 * k + (k + 1) * chainBreakBound tail
                ≤ (k + 1) * (chainBreakBound tail + 2) := hstep1
              _ ≤ (P + 1) * (P + 1) ^ tail.paramCount :=
                  Nat.mul_le_mul (Nat.add_le_add_right hkP 1) hp2
              _ = (P + 1) ^ (tail.paramCount + 1) := by rw [pow_succ']
              _ ≤ (P + 1) ^ P := Nat.pow_le_pow_right (Nat.succ_pos P) ht1

/-- Along any affine line `t ↦ a + t • b`, a ReLU `ANNChain` `c` admits a finite singularity set
`S` of cardinality `≤ chainBreakBound c` such that `t ↦ c.realize relu (a + t • b)` is affine on
every open interval disjoint from `S`. -/
theorem exists_finset_affine_on_line :
    ∀ {m n : ℕ} (c : ANNChain m n) (a b : Fin m → ℝ),
      ∃ S : Finset ℝ, S.card ≤ chainBreakBound c ∧
        ∀ u v : ℝ, u < v → Disjoint (Ioo u v) (S : Set ℝ) →
          IsAffineOnIoo (fun t : ℝ ↦ c.realize relu (a + t • b)) u v
  | m, n, ANNChain.single L, a, b => by
      refine ⟨∅, by simp [chainBreakBound], fun u v _ _ ↦ ?_⟩
      have hlin : (fun t : ℝ ↦ (ANNChain.single L).realize relu (a + t • b)) =
          fun t : ℝ ↦ L.eval a + t • (L.weight.mulVec b) := by
        ext t i
        simp [ANNChain.realize_single, AffineLayer.eval_apply, Matrix.mulVec_add,
          Matrix.mulVec_smul]
        ring
      rw [hlin]
      exact line_isAffineOnIoo _ _ u v
  | m, n, @ANNChain.cons _ k _ head tail, a, b => by
      let α : Fin k → ℝ := fun i ↦ (head.weight.mulVec b) i
      let β : Fin k → ℝ := fun i ↦ (head.eval a) i
      have heval_eq : ∀ (t : ℝ) (i : Fin k), (head.eval (a + t • b)) i = α i * t + β i := by
        intro t i
        simp [α, β, AffineLayer.eval_apply, Matrix.mulVec_add, Matrix.mulVec_smul]
        ring
      let S₀ : Finset ℝ := Finset.univ.biUnion fun i : Fin k ↦
        if α i = 0 then ∅ else {-β i / α i}
      have hS₀_card : S₀.card ≤ k := by
        calc S₀.card ≤ ∑ i : Fin k, (if α i = 0 then (∅ : Finset ℝ) else {-β i / α i}).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp
          _ = k := by simp
      have hlayer_aff : ∀ u v : ℝ, u < v → Disjoint (Ioo u v) (S₀ : Set ℝ) →
          IsAffineOnIoo (fun t : ℝ ↦ multidimAct relu (head.eval (a + t • b))) u v := by
        intro u v huv hdisj
        suffices hcoord : ∀ i : Fin k, IsAffineOnIoo (fun t : ℝ ↦ relu (α i * t + β i)) u v by
          intro w hu hv
          ext i
          have h1 := hcoord i w hu hv
          dsimp only at h1 ⊢
          simp only [Pi.add_apply, Pi.smul_apply, multidimAct_apply, heval_eq]
          exact h1
        intro i
        by_cases hα : α i = 0
        · have hconst : (fun t : ℝ ↦ relu (α i * t + β i)) =
              fun t : ℝ ↦ (relu (β i)) + t • (0 : ℝ) := by
            ext t; simp [hα]
          rw [hconst]
          exact line_isAffineOnIoo _ _ u v
        · have hnot_mem : -β i / α i ∉ Ioo u v := by
            intro hmem
            have hmemS : -β i / α i ∈ S₀ := by
              refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
              simp [hα]
            exact Set.disjoint_left.mp hdisj hmem hmemS
          have hsamesign : (∀ t ∈ Ioo u v, 0 ≤ α i * t + β i) ∨
              (∀ t ∈ Ioo u v, α i * t + β i ≤ 0) := by
            by_contra hboth
            push Not at hboth
            rcases hboth with ⟨⟨t₁, ht₁, hneg⟩, ⟨t₂, ht₂, hpos⟩⟩
            have hroot : u < -β i / α i ∧ -β i / α i < v := by
              rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
              · rw [div_lt_iff_of_neg hα_neg, lt_div_iff_of_neg hα_neg]
                constructor <;> nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
              · rw [div_lt_iff₀ hα_pos, lt_div_iff₀ hα_pos]
                constructor <;> nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
            exact hnot_mem hroot
          rcases hsamesign with hnn | hnp
          · intro w hu hv
            dsimp only
            obtain ⟨hu_nn, hv_nn⟩ := nonneg_endpoints_of_affine_nonneg huv hnn
            rw [relu_eq_self_of_nonneg (hnn w ⟨hu, hv⟩),
              relu_eq_self_of_nonneg hu_nn, relu_eq_self_of_nonneg hv_nn]
            have hne : v - u ≠ 0 := by linarith
            calc α i * w + β i
                = ((α i * w + β i) * (v - u)) / (v - u) := (mul_div_cancel_right₀ _ hne).symm
              _ = ((v - w) * (α i * u + β i) + (w - u) * (α i * v + β i)) / (v - u) := by
                  congr 1; ring
              _ = (v - w) / (v - u) * (α i * u + β i) +
                  (w - u) / (v - u) * (α i * v + β i) := by
                  rw [add_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
          · intro w hu hv
            dsimp only
            have hnn' : ∀ t ∈ Ioo u v, 0 ≤ (-α i) * t + (-β i) := fun t ht ↦ by
              have := hnp t ht; linarith
            obtain ⟨hu_np, hv_np⟩ := nonneg_endpoints_of_affine_nonneg huv hnn'
            rw [relu_eq_zero_of_nonpos (hnp w ⟨hu, hv⟩),
              relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith)]
            simp
      have hind_list : ∀ (l : List ℝ) (g : ℝ → (Fin k → ℝ)),
          Continuous g → l.Pairwise (· < ·) →
          (∀ u v : ℝ, u < v → (∀ s ∈ l, s ∉ Ioo u v) → IsAffineOnIoo g u v) →
          ∃ S : Finset ℝ, S.card ≤ l.length + (l.length + 1) * chainBreakBound tail ∧
            ∀ u v : ℝ, u < v → Disjoint (Ioo u v) (S : Set ℝ) →
              IsAffineOnIoo (fun t : ℝ ↦ tail.realize relu (g t)) u v := by
        intro l
        induction l with
        | nil =>
            intro g _ _ hg
            obtain ⟨a', b', hab'⟩ := exists_line_of_isAffineOnIoo_Iio (s₀ := 1) fun u v huv _ ↦
              hg u v huv (by simp)
            have hglob : g = fun t : ℝ ↦ a' + t • b' := by
              ext t
              obtain ⟨a'', b'', hab''⟩ := exists_line_of_isAffineOnIoo_Iio (s₀ := max t 1 + 1)
                fun u v huv _ ↦ hg u v huv (by simp)
              have h0 : a' = a'' := by
                have e1 := hab' 0 (by norm_num)
                have e2 := hab'' 0 (by linarith [le_max_right t 1])
                simp only [zero_smul, add_zero] at e1 e2
                exact e1.symm.trans e2
              have hm1 : a' + (-1 : ℝ) • b' = a'' + (-1 : ℝ) • b'' := by
                have e1 := hab' (-1) (by norm_num)
                have e2 := hab'' (-1) (by linarith [le_max_right t 1])
                exact e1.symm.trans e2
              have hb_eq : b' = b'' := by
                rw [h0, neg_one_smul, neg_one_smul] at hm1
                exact neg_injective (add_left_cancel hm1)
              rw [hab'' t (by linarith [le_max_left t 1]), h0, hb_eq]
            obtain ⟨S, hScard, hSaff⟩ := exists_finset_affine_on_line tail a' b'
            refine ⟨S, by simpa using hScard, fun u v huv hdisj ↦ ?_⟩
            rw [hglob]
            exact hSaff u v huv hdisj
        | cons s₀ tl ih =>
            have hbcap_le_tl : ∀ (l' : List ℝ) (s : ℝ), s ∈ l' → l'.foldr min (s₀ + 3) ≤ s := by
              intro l'
              induction l' with
              | nil => intro s hs; simp at hs
              | cons s₁ rest ihr =>
                  intro s hs
                  simp only [List.foldr_cons]
                  rcases List.mem_cons.mp hs with rfl | hrest
                  · exact min_le_left _ _
                  · exact (min_le_right _ _).trans (ihr s hrest)
            have hs₀_bcap_aux :
                ∀ (l' : List ℝ), (∀ s ∈ l', s₀ < s) → s₀ < l'.foldr min (s₀ + 3) := by
              intro l'
              induction l' with
              | nil => intro _; simp
              | cons s₁ rest ihr =>
                  intro hlt'
                  simp only [List.foldr_cons, lt_min_iff]
                  exact ⟨hlt' s₁ List.mem_cons_self,
                    ihr (fun s hs ↦ hlt' s (List.mem_cons_of_mem s₁ hs))⟩
            intro g hg_cont hpair hg
            have hs₀_lt : ∀ s ∈ tl, s₀ < s := (List.pairwise_cons.mp hpair).1
            obtain ⟨a_L, b_L, hL_eq⟩ := exists_line_of_isAffineOnIoo_Iio (s₀ := s₀)
              fun u v huv hv ↦ hg u v huv fun s hs hmem ↦ by
                rcases List.mem_cons.mp hs with rfl | htl
                · linarith [hmem.2]
                · have := hs₀_lt s htl; linarith [hmem.2]
            obtain ⟨S_L, hSL_card, hSL_aff⟩ := exists_finset_affine_on_line tail a_L b_L
            let b_cap : ℝ := tl.foldr min (s₀ + 3)
            have hs₀_bcap : s₀ < b_cap := hs₀_bcap_aux tl hs₀_lt
            obtain ⟨a_R, b_R, hR_eq⟩ := exists_line_of_isAffineOnIoo_Ioo hs₀_bcap
              fun u' v' hs₀u' huv' hv'bcap ↦ hg u' v' huv' fun s hs hmem ↦ by
                rcases List.mem_cons.mp hs with rfl | htl
                · linarith [hmem.1]
                · have := hbcap_le_tl tl s htl; linarith [hmem.2]
            let g_R : ℝ → (Fin k → ℝ) := fun t ↦ if s₀ < t then g t else a_R + t • b_R
            have hgR_cont : Continuous g_R := by
              have hcont_line : Continuous (fun t : ℝ ↦ a_R + t • b_R) := by fun_prop
              have heq_s₀ : g s₀ = a_R + s₀ • b_R := by
                let seq : ℕ → ℝ := fun n ↦ s₀ + (b_cap - s₀) / ((n : ℝ) + 2)
                have hseq_lim : Tendsto seq atTop (𝓝 s₀) := by
                  have h0 : Tendsto (fun n : ℕ ↦ (b_cap - s₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
                    tendsto_const_nhds.div_atTop
                      (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
                  simpa [seq] using tendsto_const_nhds.add h0
                have hlim1 : Tendsto (fun n : ℕ ↦ g (seq n)) atTop (𝓝 (g s₀)) :=
                  hg_cont.continuousAt.tendsto.comp hseq_lim
                have hlim2 : Tendsto (fun n : ℕ ↦ a_R + (seq n) • b_R) atTop
                    (𝓝 (a_R + s₀ • b_R)) :=
                  hcont_line.continuousAt.tendsto.comp hseq_lim
                have hseq_eq : ∀ n : ℕ, g (seq n) = a_R + (seq n) • b_R := fun n ↦ by
                  refine hR_eq (seq n) ⟨?_, ?_⟩
                  · dsimp [seq]
                    have hpos : 0 < (b_cap - s₀) / ((n : ℝ) + 2) := by positivity
                    linarith
                  · dsimp [seq]
                    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
                    have : (b_cap - s₀) / ((n : ℝ) + 2) < b_cap - s₀ :=
                      div_lt_self (by linarith) hn2
                    linarith
                exact tendsto_nhds_unique hlim1 (hlim2.congr fun n ↦ (hseq_eq n).symm)
              rw [continuous_iff_continuousAt]
              intro t
              by_cases hgt : s₀ < t
              · exact (hg_cont.continuousAt).congr
                  (Filter.eventuallyEq_of_mem
                    ((isOpen_lt continuous_const continuous_id).mem_nhds hgt)
                    fun x hx ↦ (ite_eq_left hx).symm)
              · push Not at hgt
                rcases lt_or_eq_of_le hgt with hlt | heq_t
                · exact (hcont_line.continuousAt).congr
                    (Filter.eventuallyEq_of_mem
                      (isOpen_lt continuous_id continuous_const |>.mem_nhds hlt)
                      fun x hx ↦ (ite_eq_right (not_lt.mpr hx.le)).symm)
                · subst heq_t
                  rw [Metric.continuousAt_iff]
                  intro ε hε
                  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt ε hε
                  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hcont_line.continuousAt ε hε
                  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
                  by_cases hxgt : t < x
                  · have hgx : g_R x = g x := ite_eq_left hxgt
                    have hgt_self : g_R t = g t := by simp [g_R, heq_s₀]
                    rw [hgx, hgt_self]
                    exact h1 (hx.trans_le (min_le_left _ _))
                  · have hgx : g_R x = a_R + x • b_R := ite_eq_right hxgt
                    have hgt_self : g_R t = a_R + t • b_R := by simp [g_R]
                    rw [hgx, hgt_self]
                    exact h2 (hx.trans_le (min_le_right _ _))
            have hgR_aff : ∀ u v : ℝ, u < v → (∀ s ∈ tl, s ∉ Ioo u v) → IsAffineOnIoo g_R u v := by
              intro u v _ htl_out
              refine isAffineOnIoo_of_continuous_interior hgR_cont fun u' v' hu' huv' hv' ↦ ?_
              by_cases hsv' : v' ≤ s₀
              · intro w hu hv
                have h1 : ¬ (s₀ < w) := by linarith
                have h2 : ¬ (s₀ < u') := by linarith
                have h3 : ¬ (s₀ < v') := by linarith
                simp only [g_R, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
                exact line_isAffineOnIoo a_R b_R u' v' w hu hv
              · push Not at hsv'
                by_cases hsu' : s₀ < u'
                · intro w hu hv
                  simp only [g_R, ite_eq_left (hsu'.trans hu), ite_eq_left hsu',
                    ite_eq_left (hsu'.trans huv')]
                  refine hg u' v' huv' (fun s hs hmem ↦ ?_) w hu hv
                  rcases List.mem_cons.mp hs with rfl | htl
                  · linarith [hmem.1]
                  · exact htl_out s htl ⟨hu'.trans hmem.1, hmem.2.trans hv'⟩
                · have hv_le_tl : ∀ s ∈ tl, v ≤ s := by
                    intro s hs
                    by_contra hlt
                    push Not at hlt
                    exact htl_out s hs ⟨hu'.trans (by linarith [hs₀_lt s hs]), hlt⟩
                  obtain ⟨a', b', hab'⟩ :=
                    exists_line_of_isAffineOnIoo_Ioo (show s₀ < v by linarith)
                      fun a0 b0 hs0a0 ha0b0 hb0v ↦ hg a0 b0 ha0b0 fun s hs hmem ↦ by
                        rcases List.mem_cons.mp hs with rfl | htl
                        · linarith [hmem.1]
                        · have := hv_le_tl s htl; linarith [hmem.2]
                  let top := min v b_cap
                  have hs₀_top : s₀ < top := lt_min (by linarith) hs₀_bcap
                  let p₁ := s₀ + (top - s₀) / 3
                  let p₂ := s₀ + 2 * (top - s₀) / 3
                  have hp₁_v : p₁ ∈ Ioo s₀ v := ⟨by dsimp [p₁]; linarith, by
                    dsimp [p₁]; have : top ≤ v := min_le_left _ _; linarith⟩
                  have hp₂_v : p₂ ∈ Ioo s₀ v := ⟨by dsimp [p₂]; linarith, by
                    dsimp [p₂]; have : top ≤ v := min_le_left _ _; linarith⟩
                  have hp₁_b : p₁ ∈ Ioo s₀ b_cap := ⟨by dsimp [p₁]; linarith, by
                    dsimp [p₁]; have : top ≤ b_cap := min_le_right _ _; linarith⟩
                  have hp₂_b : p₂ ∈ Ioo s₀ b_cap := ⟨by dsimp [p₂]; linarith, by
                    dsimp [p₂]; have : top ≤ b_cap := min_le_right _ _; linarith⟩
                  have e1 : a' + p₁ • b' = a_R + p₁ • b_R :=
                    (hab' p₁ hp₁_v).symm.trans (hR_eq p₁ hp₁_b)
                  have e2 : a' + p₂ • b' = a_R + p₂ • b_R :=
                    (hab' p₂ hp₂_v).symm.trans (hR_eq p₂ hp₂_b)
                  have hb' : b_R = b' := by
                    have hdiff : (p₂ - p₁) • b' = (p₂ - p₁) • b_R := by
                      calc (p₂ - p₁) • b' = (a' + p₂ • b') - (a' + p₁ • b') := by
                            rw [sub_smul]; abel
                        _ = (a_R + p₂ • b_R) - (a_R + p₁ • b_R) := by rw [e1, e2]
                        _ = (p₂ - p₁) • b_R := by rw [sub_smul]; abel
                    have hne : p₂ - p₁ ≠ 0 := by dsimp [p₁, p₂]; linarith
                    have hinv := congrArg (fun x ↦ (p₂ - p₁)⁻¹ • x) hdiff
                    simpa [smul_smul, inv_mul_cancel₀ hne] using hinv.symm
                  have ha' : a_R = a' := by
                    rw [hb'] at e1
                    exact (add_right_cancel e1).symm
                  have hgR_lt_v : ∀ t : ℝ, t < v → g_R t = a_R + t • b_R := by
                    intro t htv
                    dsimp [g_R]
                    split_ifs with hgt
                    · rw [hab' t ⟨hgt, htv⟩, ha', hb']
                    · rfl
                  intro w hu hv
                  have haff := line_isAffineOnIoo a_R b_R u' v' w hu hv
                  dsimp only at haff ⊢
                  rw [hgR_lt_v w (hv.trans hv'), hgR_lt_v u' (huv'.trans hv'), hgR_lt_v v' hv']
                  exact haff
            obtain ⟨S_R, hSR_card, hSR_aff⟩ :=
              ih g_R hgR_cont (List.pairwise_cons.mp hpair).2 hgR_aff
            refine ⟨insert s₀ (S_L ∪ S_R), ?_, fun u v huv hdisj ↦ ?_⟩
            · have h1 : (insert s₀ (S_L ∪ S_R)).card ≤ (S_L.card + S_R.card) + 1 :=
                (Finset.card_insert_le _ _).trans
                  (Nat.add_le_add_right (Finset.card_union_le _ _) 1)
              simp only [List.length_cons]
              nlinarith
            · have hs₀_not : s₀ ∉ Ioo u v := fun hmem ↦
                Set.disjoint_left.mp hdisj hmem (Finset.mem_insert_self _ _)
              have hdisj_L : Disjoint (Ioo u v) (S_L : Set ℝ) := by
                refine Set.disjoint_left.mpr fun t ht hmem ↦ Set.disjoint_left.mp hdisj ht ?_
                exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _ hmem))
              have hdisj_R : Disjoint (Ioo u v) (S_R : Set ℝ) := by
                refine Set.disjoint_left.mpr fun t ht hmem ↦ Set.disjoint_left.mp hdisj ht ?_
                exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem))
              have hreal_cont : Continuous (fun t : ℝ ↦ tail.realize relu (g t)) :=
                (tail.continuous_realize continuous_relu).comp hg_cont
              refine isAffineOnIoo_of_continuous_interior hreal_cont fun u' v' hu' huv' hv' ↦ ?_
              have hdisj_L' : Disjoint (Ioo u' v') (S_L : Set ℝ) :=
                hdisj_L.mono_left (Ioo_subset_Ioo hu'.le hv'.le)
              have hdisj_R' : Disjoint (Ioo u' v') (S_R : Set ℝ) :=
                hdisj_R.mono_left (Ioo_subset_Ioo hu'.le hv'.le)
              by_cases hv_le : v ≤ s₀
              · have heq_uv' : ∀ t ∈ Icc u' v', g t = a_L + t • b_L := fun t ht ↦
                  hL_eq t (lt_of_le_of_lt ht.2 (lt_of_lt_of_le hv' hv_le))
                intro w hu hv
                have haff_L := hSL_aff u' v' huv' hdisj_L' w hu hv
                dsimp only at haff_L ⊢
                rw [heq_uv' w ⟨hu.le, hv.le⟩, heq_uv' u' ⟨le_rfl, huv'.le⟩,
                  heq_uv' v' ⟨huv'.le, le_rfl⟩]
                exact haff_L
              · push Not at hv_le
                have hu_ge : s₀ ≤ u := by
                  by_contra hu_lt; push Not at hu_lt; exact hs₀_not ⟨hu_lt, hv_le⟩
                have heq_uv' : ∀ t ∈ Icc u' v', g t = g_R t := fun t ht ↦ by
                  have hgt : s₀ < t := lt_of_le_of_lt hu_ge (lt_of_lt_of_le hu' ht.1)
                  simp [g_R, ite_eq_left hgt]
                intro w hu hv
                have haff_R := hSR_aff u' v' huv' hdisj_R' w hu hv
                dsimp only at haff_R ⊢
                rw [heq_uv' w ⟨hu.le, hv.le⟩, heq_uv' u' ⟨le_rfl, huv'.le⟩,
                  heq_uv' v' ⟨huv'.le, le_rfl⟩]
                exact haff_R
      let l : List ℝ := S₀.sort (· ≤ ·)
      have hl_lt : l.Pairwise (· < ·) := by
        have hle := S₀.pairwise_sort (· ≤ ·)
        have hnd := S₀.sort_nodup (· ≤ ·)
        rw [List.pairwise_iff_getElem] at hle ⊢
        intro i j hi hj hij
        have h1 := hle i j hi hj hij
        have h2 : l[i] ≠ l[j] := (List.Nodup.getElem_inj_iff hnd).not.mpr hij.ne
        exact lt_of_le_of_ne h1 h2
      have hg_cont : Continuous (fun t : ℝ ↦ multidimAct relu (head.eval (a + t • b))) :=
        (continuous_multidimAct continuous_relu).comp
          (head.continuous_eval.comp (continuous_const.add (continuous_id.smul continuous_const)))
      obtain ⟨S_tail, hStail_card, hStail_aff⟩ := hind_list l
        (fun t : ℝ ↦ multidimAct relu (head.eval (a + t • b))) hg_cont hl_lt
        (fun u v huv hnot ↦ hlayer_aff u v huv (Set.disjoint_left.mpr fun s hs hmemS ↦
          hnot s ((S₀.mem_sort (· ≤ ·)).mpr hmemS) hs))
      refine ⟨S₀ ∪ S_tail, ?_, fun u v huv hdisj ↦ ?_⟩
      · have hlen_l : l.length = S₀.card := S₀.length_sort (· ≤ ·)
        rw [hlen_l] at hStail_card
        have hmul : (S₀.card + 1) * chainBreakBound tail ≤ (k + 1) * chainBreakBound tail :=
          Nat.mul_le_mul_right _ (by omega)
        calc (S₀ ∪ S_tail).card ≤ S₀.card + S_tail.card := Finset.card_union_le _ _
          _ ≤ S₀.card + (S₀.card + (S₀.card + 1) * chainBreakBound tail) :=
              Nat.add_le_add_left hStail_card _
          _ ≤ S₀.card + (S₀.card + (k + 1) * chainBreakBound tail) :=
              Nat.add_le_add_left (Nat.add_le_add_left hmul _) _
          _ ≤ 2 * k + (k + 1) * chainBreakBound tail := by omega
      · have hdisj_tail : Disjoint (Ioo u v) (S_tail : Set ℝ) :=
          hdisj.mono_right (Finset.coe_subset.mpr Finset.subset_union_right)
        simpa [ANNChain.realize_cons] using hStail_aff u v huv hdisj_tail

end PiecewiseAffineLines

end Papers.arxiv_2605_08170
