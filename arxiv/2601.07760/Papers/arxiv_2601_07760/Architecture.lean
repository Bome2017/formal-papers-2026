module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Ting Chiu, Siu Wun Cheung, Ulisses
   Braga-Neto, Chak Shing Lee, Rui Peng Li, "Free-RBF-KAN: Kolmogorov-Arnold Networks with
   Adaptive Radial Basis Functions for Efficient Function Learning", arXiv:2601.07760 (v3),
   https://arxiv.org/abs/2601.07760. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2601_07760.Defs
public import Papers.arxiv_2601_07760.Kernels

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Layer Regularity, Parameter Counts, and Bijective Adaptive Reparameterizations

This module establishes the analytical regularity, parameter-count comparisons, and smooth
diffeomorphic reparameterization theorems for the RBF-KAN and Free-RBF-KAN architectures
(Sections 3.2, 4, 4.1, and 4.2 of Chiu et al., `arXiv:2601.07760v3`, `arxiv.tex`):

* **Layer and Network Regularity (Eqs. (1)–(2))**: $C^n$
  smoothness and continuity of `rbf1D`, `RbfKanLayer.eval`, `GeneralRbfKanLayer.eval`,
  `RbfKanNetwork.eval`, `GeneralRbfKanNetwork.eval`, `silu`, `ResidualRbfKanLayer.eval`,
  `FreeRbfKanLayer.eval`, and `PerEdgeFreeRbfKanLayer.eval`.
* **Table 1 Parameter Complexity**: exact comparisons between fixed-grid
  RBF-KAN, B-spline KAN, shared-grid Free-RBF-KAN, and per-edge Free-RBF-KAN.
* **Adaptive Centroid and Smoothness Reparameterizations (`arxiv.tex:255-281`)**: range
  containment, strict monotonicity, bijectivity, and $C^n$ smoothness of `reparamCentroid`,
  `adaptiveCentroid`, `tanhCentroid`, and `adaptiveSmoothness`, culminating in the unique
  unconstrained realization theorems `exists_freeRbfKanLayer_eq_of_mem_Ioo_of_pos` and
  `exists_perEdgeFreeRbfKanLayer_eq_of_mem_Ioo_of_pos`.

## Formalization notes

See `Papers/arxiv_2601_07760/README.md` (`## Formalization Notes`, Item 2) for the closed-interval
codomain discrepancy in Section 4.1 (`arxiv.tex:255-261`), the compiling endpoint and smooth
monotone witness counterexamples `reparamCentroid_not_mem_Ioo_at_endpoint` and
`exists_smooth_monotone_reparamCentroid_not_mem_Ioo`, and the strict-monotonicity repair
`reparamCentroid_mem_Ioo_of_strictMono`.
-/

public section

open Finset Filter Set
open scoped Topology

namespace Papers.arxiv_2601_07760

/-! ### 1. Layer and Multilayer Network Regularity -/

/-- A univariate RBF expansion `rbf1D K w c σ` is $C^n$ whenever the kernel `K` is $C^n$. -/
theorem contDiff_rbf1D {N : ℕ} {n : WithTop ℕ∞} {K : ℝ → ℝ} (hK : ContDiff ℝ n K)
    (w c σ : Fin N → ℝ) : ContDiff ℝ n (rbf1D K w c σ) := by
  rw [rbf1D_def]
  refine ContDiff.sum fun m _ ↦ contDiff_const.mul ?_
  exact hK.comp ((contDiff_id.sub contDiff_const).div_const (σ m))

/-- A univariate RBF expansion `rbf1D K w c σ` is continuous whenever the kernel `K` is
continuous. -/
theorem continuous_rbf1D {N : ℕ} {K : ℝ → ℝ} (hK : Continuous K) (w c σ : Fin N → ℝ) :
    Continuous (rbf1D K w c σ) :=
  (contDiff_rbf1D (n := 0) (contDiff_zero.mpr hK) w c σ).continuous

/-- Forward evaluation of `RbfKanLayer` is $C^n$ whenever the kernel `K` is $C^n$. -/
theorem contDiff_rbfKanLayer_eval {d_in d_out N : ℕ} {n : WithTop ℕ∞}
    (L : RbfKanLayer d_in d_out N) {K : ℝ → ℝ} (hK : ContDiff ℝ n K) :
    ContDiff ℝ n (L.eval K) := by
  rw [contDiff_pi]
  intro j
  have hj : (fun x ↦ L.eval K x j) =
      fun x ↦ ∑ i : Fin d_in, rbf1D K (L.w j i) L.c L.σ (x i) :=
    funext fun x ↦ L.eval_eq_sum_rbf1D K x j
  rw [hj]
  refine ContDiff.sum fun i _ ↦ ?_
  exact (contDiff_rbf1D hK (L.w j i) L.c L.σ).comp (contDiff_apply ℝ (fun _ ↦ ℝ) i)

/-- Forward evaluation of `RbfKanLayer` is continuous whenever the kernel `K` is continuous. -/
theorem continuous_rbfKanLayer_eval {d_in d_out N : ℕ}
    (L : RbfKanLayer d_in d_out N) {K : ℝ → ℝ} (hK : Continuous K) :
    Continuous (L.eval K) :=
  (contDiff_rbfKanLayer_eval (n := 0) L (contDiff_zero.mpr hK)).continuous

/-- Forward evaluation of a per-edge `GeneralRbfKanLayer` is $C^n$ whenever `K` is $C^n$. -/
theorem contDiff_generalRbfKanLayer_eval {d_in d_out N : ℕ} {n : WithTop ℕ∞}
    (L : GeneralRbfKanLayer d_in d_out N) {K : ℝ → ℝ} (hK : ContDiff ℝ n K) :
    ContDiff ℝ n (L.eval K) := by
  rw [contDiff_pi]
  intro j
  have hj : (fun x ↦ L.eval K x j) =
      fun x ↦ ∑ i : Fin d_in, rbf1D K (L.w j i) (L.c j i) (L.σ j i) (x i) := by
    ext x
    simp [GeneralRbfKanLayer.eval_apply, rbf1D_apply]
  rw [hj]
  refine ContDiff.sum fun i _ ↦ ?_
  exact (contDiff_rbf1D hK (L.w j i) (L.c j i) (L.σ j i)).comp (contDiff_apply ℝ (fun _ ↦ ℝ) i)

/-- Forward evaluation of any multilayer `RbfKanNetwork` is $C^n$ whenever `K` is $C^n$. -/
theorem contDiff_rbfKanNetwork_eval {dims : List ℕ} {N : ℕ} {n : WithTop ℕ∞}
    (net : RbfKanNetwork dims N) {K : ℝ → ℝ} (hK : ContDiff ℝ n K) :
    ContDiff ℝ n (net.eval K) := by
  induction net with
  | empty m =>
    have heq : (RbfKanNetwork.empty m).eval K = id :=
      funext fun x ↦ RbfKanNetwork.eval_empty m K x
    rw [heq]
    exact contDiff_id
  | single d m =>
    have heq : (RbfKanNetwork.single d m).eval K = id :=
      funext fun x ↦ RbfKanNetwork.eval_single d m K x
    rw [heq]
    exact contDiff_id
  | cons layer tail iht =>
    have heq : (RbfKanNetwork.cons layer tail).eval K = fun x ↦ tail.eval K (layer.eval K x) :=
      funext fun x ↦ RbfKanNetwork.eval_cons layer tail K x
    rw [heq]
    exact iht.comp (contDiff_rbfKanLayer_eval layer hK)

/-- Forward evaluation of any multilayer per-edge `GeneralRbfKanNetwork` is $C^n$ whenever `K` is
$C^n$. -/
theorem contDiff_generalRbfKanNetwork_eval {dims : List ℕ} {G : ℕ} {n : WithTop ℕ∞}
    (net : GeneralRbfKanNetwork dims G) {K : ℝ → ℝ} (hK : ContDiff ℝ n K) :
    ContDiff ℝ n (net.eval K) := by
  induction net with
  | empty m =>
    have heq : (GeneralRbfKanNetwork.empty m).eval K = id :=
      funext fun x ↦ GeneralRbfKanNetwork.eval_empty m K x
    rw [heq]
    exact contDiff_id
  | single d m =>
    have heq : (GeneralRbfKanNetwork.single d m).eval K = id :=
      funext fun x ↦ GeneralRbfKanNetwork.eval_single d m K x
    rw [heq]
    exact contDiff_id
  | cons layer tail iht =>
    have heq :
        (GeneralRbfKanNetwork.cons layer tail).eval K = fun x ↦ tail.eval K (layer.eval K x) :=
      funext fun x ↦ GeneralRbfKanNetwork.eval_cons layer tail K x
    rw [heq]
    exact iht.comp (contDiff_generalRbfKanLayer_eval layer hK)

/-! ### 2. Residual SiLU Regularity and Table 1 Parameter Complexity -/

@[grind =]
lemma silu_zero : silu 0 = 0 :=
  Real.silu_zero

/-- Mathlib's `Real.sigmoid` is $C^n$ for every smoothness order $n$. -/
theorem contDiff_realSigmoid {n : WithTop ℕ∞} : ContDiff ℝ n Real.sigmoid :=
  contDiff_sigmoid.of_le le_top

/-- The SiLU activation function is $C^n$ (and hence $C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_silu {n : WithTop ℕ∞} : ContDiff ℝ n silu :=
  Real.contDiff_silu.of_le le_top

/-- The SiLU activation function is continuous on $\mathbb{R}$. -/
theorem continuous_silu : Continuous silu :=
  Real.continuous_silu

/-- Forward evaluation of a `ResidualRbfKanLayer` is $C^n$ whenever `K` is $C^n$. -/
theorem contDiff_residualRbfKanLayer_eval {d_in d_out N : ℕ} {n : WithTop ℕ∞}
    (L : ResidualRbfKanLayer d_in d_out N) {K : ℝ → ℝ} (hK : ContDiff ℝ n K) :
    ContDiff ℝ n (L.eval K) := by
  rw [contDiff_pi]
  intro j
  have hj : (fun x ↦ L.eval K x j) = fun x ↦ ∑ i : Fin d_in,
      (L.wB j i * silu (x i) + L.wS j i * rbf1D K (L.w j i) L.c L.σ (x i)) :=
    funext fun x ↦ L.eval_apply K x j
  rw [hj]
  refine ContDiff.sum fun i _ ↦ ContDiff.add ?_ ?_
  · exact contDiff_const.mul (contDiff_silu.comp (contDiff_apply ℝ (fun _ ↦ ℝ) i))
  · exact contDiff_const.mul
      ((contDiff_rbf1D hK (L.w j i) L.c L.σ).comp (contDiff_apply ℝ (fun _ ↦ ℝ) i))

/-- Generalized residual RBF-KAN layer evaluation `evalWithActivation` is $C^n$ whenever `K`,
`ρ_o`, and `ρ` are $C^n$ (`arxiv.tex` Section 4 Eq. (4)). -/
theorem contDiff_residualRbfKanLayer_evalWithActivation {d_in d_out N : ℕ} {n : WithTop ℕ∞}
    (L : ResidualRbfKanLayer d_in d_out N) {K ρ_o ρ : ℝ → ℝ}
    (hK : ContDiff ℝ n K) (hρ_o : ContDiff ℝ n ρ_o) (hρ : ContDiff ℝ n ρ) :
    ContDiff ℝ n (L.evalWithActivation K ρ_o ρ) := by
  rw [contDiff_pi]
  intro j
  have hj : (fun x ↦ L.evalWithActivation K ρ_o ρ x j) = fun x ↦ ρ_o (∑ i : Fin d_in,
      (L.wB j i * ρ (x i) + L.wS j i * rbf1D K (L.w j i) L.c L.σ (x i))) :=
    funext fun x ↦ L.evalWithActivation_apply K ρ_o ρ x j
  rw [hj]
  refine hρ_o.comp (ContDiff.sum fun i _ ↦ ContDiff.add ?_ ?_)
  · exact contDiff_const.mul (hρ.comp (contDiff_apply ℝ (fun _ ↦ ℝ) i))
  · exact contDiff_const.mul
      ((contDiff_rbf1D hK (L.w j i) L.c L.σ).comp (contDiff_apply ℝ (fun _ ↦ ℝ) i))

/-- A shared-grid Free-RBF-KAN layer adds `2 * N` trainable grid parameters over a fixed-grid
RBF-KAN layer. -/
@[simp, grind =]
theorem freeRbfKanLayerParams_eq_fixedGrid_add (d_in d_out N : ℕ) :
    freeRbfKanLayerParams d_in d_out N = rbfKanFixedGridLayerParams d_in d_out N + 2 * N := by
  rw [freeRbfKanLayerParams_def, rbfKanFixedGridLayerParams_def]

/-- Total parameter count of Table 1 decomposes into the `3 G n_{l+1} n_l`
per-edge RBF parameters plus `2 n_{l+1} n_l` scaling matrix entries ($W_{\mathrm{rbf}}, W$). -/
@[simp, grind =]
theorem perEdgeResidualFreeRbfKanLayerParams_eq_add_scaling (d_in d_out N : ℕ) :
    perEdgeResidualFreeRbfKanLayerParams d_in d_out N =
      perEdgeFreeRbfKanLayerParams d_in d_out N + 2 * (d_in * d_out) := by
  rw [perEdgeResidualFreeRbfKanLayerParams_def, perEdgeFreeRbfKanLayerParams_def]
  ring

/-- A fixed-grid RBF-KAN layer uses fewer parameters than a B-spline KAN layer of the same grid
size `N` and positive spline order `k > 0` whenever `d_in * d_out > 0`. -/
theorem rbfKanFixedGridLayerParams_lt_kanSplineLayerParams {d_in d_out N k : ℕ}
    (hd : 0 < d_in * d_out) (hk : 0 < k) :
    rbfKanFixedGridLayerParams d_in d_out N < kanSplineLayerParams d_in d_out N k := by
  rw [rbfKanFixedGridLayerParams_def, kanSplineLayerParams_def]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_right hk) hd

/-- Shared-grid Free-RBF-KAN has strictly fewer trainable parameters than per-edge adaptive
RBF-KAN (`perEdgeFreeRbfKanLayerParams d_in d_out N`) whenever `d_in * d_out > 1` and `N > 0`. -/
theorem freeRbfKanLayerParams_lt_perEdge {d_in d_out N : ℕ}
    (hd : 1 < d_in * d_out) (hN : 0 < N) :
    freeRbfKanLayerParams d_in d_out N < perEdgeFreeRbfKanLayerParams d_in d_out N := by
  rw [freeRbfKanLayerParams_def, perEdgeFreeRbfKanLayerParams_def]
  have h2 : 2 * N < 2 * (d_in * d_out * N) := by
    calc
      2 * N = 2 * (1 * N) := by ring
      _ < 2 * (d_in * d_out * N) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hd hN) (by decide)
  linarith

/-! ### 3. Sections 4.1 & 4.2: Adaptive Meshing and Smoothness Reparameterizations -/

/-- General range containment for Section 4.1 (`arxiv.tex:255-265`): if $x_l < x_r$, $a < b$,
and $\rho(t) \in (a, b)$, then `reparamCentroid x_l x_r a b ρ t ∈ Ioo x_l x_r`. -/
theorem reparamCentroid_mem_Ioo {x_l x_r a b : ℝ} {ρ : ℝ → ℝ} (hxlr : x_l < x_r) (hab : a < b)
    {t : ℝ} (hρ : ρ t ∈ Ioo a b) :
    reparamCentroid x_l x_r a b ρ t ∈ Ioo x_l x_r := by
  have hx : 0 < x_r - x_l := sub_pos.mpr hxlr
  have hb : 0 < b - a := sub_pos.mpr hab
  have h1 : 0 < ρ t - a := sub_pos.mpr hρ.1
  have h2 : ρ t - a < b - a := sub_lt_sub_right hρ.2 a
  rw [reparamCentroid_apply]
  refine ⟨by linarith [mul_pos (div_pos hx hb) h1], ?_⟩
  have hlt : (x_r - x_l) / (b - a) * (ρ t - a) < (x_r - x_l) / (b - a) * (b - a) :=
    mul_lt_mul_of_pos_left h2 (div_pos hx hb)
  rw [div_mul_cancel₀ _ hb.ne'] at hlt
  linarith

/-- **Sharp repair for Section 4.1 (`arxiv.tex:255-265`)**: if $\rho$ maps $\mathbb{R}$ into
$[a, b]$ and is **strictly** monotone on $\mathbb{R}$, then every value $\rho(t)$ lies strictly
inside $(a, b)$ and hence `reparamCentroid x_l x_r a b ρ t ∈ Ioo x_l x_r` for all
$t \in \mathbb{R}$. -/
theorem reparamCentroid_mem_Ioo_of_strictMono {x_l x_r a b : ℝ} {ρ : ℝ → ℝ}
    (hxlr : x_l < x_r) (hab : a < b) (hmono : StrictMono ρ) (hrange : ∀ t, ρ t ∈ Icc a b)
    (t : ℝ) :
    reparamCentroid x_l x_r a b ρ t ∈ Ioo x_l x_r := by
  refine reparamCentroid_mem_Ioo hxlr hab ⟨?_, ?_⟩
  · exact lt_of_le_of_lt (hrange (t - 1)).1 (hmono (by linarith))
  · exact lt_of_lt_of_le (hmono (by linarith)) (hrange (t + 1)).2

/-- **Counterexample for closed-interval codomain `[a, b]` in Section 4.1
(`arxiv.tex:255-265`)**: if $\rho : \mathbb{R} \to [a, b]$ attains either endpoint $a$ or $b$ at
$t \in \mathbb{R}$, then `reparamCentroid x_l x_r a b ρ t ∉ Ioo x_l x_r`. -/
theorem reparamCentroid_not_mem_Ioo_at_endpoint {x_l x_r a b : ℝ} {ρ : ℝ → ℝ}
    (hab : a < b) {t : ℝ} (ht : ρ t = a ∨ ρ t = b) :
    reparamCentroid x_l x_r a b ρ t ∉ Ioo x_l x_r := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rcases ht with h | h
  · simp [reparamCentroid_apply, h]
  · simp [reparamCentroid_apply, h, div_mul_cancel₀ _ hba]

/-- **Concrete $C^\infty$ monotone surjective counterexample for closed-interval codomain `[a, b]`
in Section 4.1 (`arxiv.tex:255-265`)**: for any $x_l < x_r$ and $a < b$, there exists a
$C^\infty$, monotone, surjective activation $\rho : \mathbb{R} \to [a, b]$ satisfying all
hypotheses stated in Section 4.1 (`arxiv.tex:255-265`) whose reparameterized centroid hits
$(x_l, x_r)$ (at $t = 1 / 2$) yet fails to stay inside $(x_l, x_r)$ everywhere (at $t = 0$, landing
on $x_l$). -/
theorem exists_smooth_monotone_reparamCentroid_not_mem_Ioo {x_l x_r a b : ℝ}
    (hxlr : x_l < x_r) (hab : a < b) :
    ∃ ρ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ρ ∧ Monotone ρ ∧ (∀ t, ρ t ∈ Icc a b) ∧ Set.range ρ = Icc a b ∧
      reparamCentroid x_l x_r a b ρ (1 / 2) ∈ Ioo x_l x_r ∧
      ∃ t : ℝ, reparamCentroid x_l x_r a b ρ t ∉ Ioo x_l x_r := by
  let ρ : ℝ → ℝ := fun t ↦ a + (b - a) * Real.smoothTransition t
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcont : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))))
  have hmono : Monotone ρ := fun t₁ t₂ ht ↦ by
    dsimp only [ρ]
    linarith [mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ht) hba.le]
  have hmem : ∀ t, ρ t ∈ Icc a b := fun t ↦ by
    dsimp only [ρ]
    constructor
    · linarith [mul_nonneg hba.le (Real.smoothTransition.nonneg t)]
    · have hle : (b - a) * Real.smoothTransition t ≤ (b - a) * 1 :=
        mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) hba.le
      linarith
  have hrange : Set.range ρ = Icc a b := by
    refine Set.Subset.antisymm (Set.range_subset_iff.mpr hmem) ?_
    have h0 : ρ 0 = a := by simp [ρ, Real.smoothTransition.zero]
    have h1 : ρ 1 = b := by simp [ρ, Real.smoothTransition.one]
    have hivt : Icc (ρ 0) (ρ 1) ⊆ ρ '' Icc (0 : ℝ) 1 :=
      intermediate_value_Icc zero_le_one hcont.continuous.continuousOn
    intro y hy
    rw [← h0, ← h1] at hy
    obtain ⟨t, _, ht⟩ := hivt hy
    exact ⟨t, ht⟩
  have hmid : ρ (1 / 2) ∈ Ioo a b := by
    dsimp only [ρ]
    have hpos : 0 < Real.smoothTransition (1 / 2) :=
      Real.smoothTransition.pos_of_pos (by norm_num)
    have hlt : Real.smoothTransition (1 / 2) < 1 :=
      Real.smoothTransition.lt_one_of_lt_one (by norm_num)
    refine ⟨by linarith [mul_pos hba hpos], ?_⟩
    have hmul : (b - a) * Real.smoothTransition (1 / 2) < (b - a) * 1 :=
      mul_lt_mul_of_pos_left hlt hba
    linarith
  refine ⟨ρ, hcont, hmono, hmem, hrange, reparamCentroid_mem_Ioo hxlr hab hmid, 0, ?_⟩
  have h0 : ρ 0 = a := by simp [ρ, Real.smoothTransition.zero]
  exact reparamCentroid_not_mem_Ioo_at_endpoint hab (Or.inl h0)

/-- General strict monotonicity for Section 4.1 (`arxiv.tex:255-265`): if $x_l < x_r$, $a < b$,
and $\rho$ is strictly monotone, then `reparamCentroid x_l x_r a b ρ` is strictly monotone. -/
theorem strictMono_reparamCentroid {x_l x_r a b : ℝ} {ρ : ℝ → ℝ}
    (hxlr : x_l < x_r) (hab : a < b) (hρ : StrictMono ρ) :
    StrictMono (reparamCentroid x_l x_r a b ρ) := by
  intro t₁ t₂ ht
  rw [reparamCentroid_apply, reparamCentroid_apply]
  have hpos : 0 < (x_r - x_l) / (b - a) := div_pos (sub_pos.mpr hxlr) (sub_pos.mpr hab)
  linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right (hρ ht) a) hpos]

/-- General $C^n$ regularity for Section 4.1 (`arxiv.tex:255-265`):
`reparamCentroid x_l x_r a b ρ` is $C^n$ whenever $\rho$ is $C^n$. -/
theorem contDiff_reparamCentroid {n : WithTop ℕ∞} (x_l x_r a b : ℝ) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ n ρ) : ContDiff ℝ n (reparamCentroid x_l x_r a b ρ) := by
  rw [reparamCentroid_def]
  exact contDiff_const.add (contDiff_const.mul (hρ.sub contDiff_const))

/-- `adaptiveCentroid` specializes `reparamCentroid` at $a = 0, b = 1, \rho = \mathrm{sigmoid}$. -/
theorem reparamCentroid_sigmoid (x_l x_r t : ℝ) :
    reparamCentroid x_l x_r 0 1 Real.sigmoid t = adaptiveCentroid x_l x_r t := by
  simp [reparamCentroid_apply, adaptiveCentroid_apply]

/-- `tanhCentroid` specializes `reparamCentroid` at $a = -1, b = 1, \rho = \tanh$
(Section 4.1, `arxiv.tex:255-265`; $a = -1, b = 1, \rho = \tanh$ specified at
`arxiv.tex:264`). -/
theorem reparamCentroid_tanh (x_l x_r t : ℝ) :
    reparamCentroid x_l x_r (-1) 1 Real.tanh t = tanhCentroid x_l x_r t := by
  rw [reparamCentroid_apply, tanhCentroid_apply]; ring

/-- Algebraic identity relating the $\tanh$ and logistic-sigmoid unit-interval rescalings:
$(1 + \tanh(t)) / 2 = \sigma(2t)$. -/
theorem one_add_tanh_div_two_eq_sigmoid (t : ℝ) :
    (1 + Real.tanh t) / 2 = Real.sigmoid (2 * t) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.sigmoid_def]
  have h1 : (Real.exp t + Real.exp (-t)) / 2 ≠ 0 := by positivity
  have h2 : 1 + Real.exp (-(2 * t)) ≠ 0 := by positivity
  have hexp2 : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  have hexp_mul : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [← sub_eq_zero]
  apply mul_right_cancel₀ h1; apply mul_right_cancel₀ h2
  calc
    ((1 + (Real.exp t - Real.exp (-t)) / 2 / ((Real.exp t + Real.exp (-t)) / 2)) / 2 -
        (1 + Real.exp (-(2 * t)))⁻¹) * ((Real.exp t + Real.exp (-t)) / 2) *
        (1 + Real.exp (-(2 * t)))
      = (Real.exp t * (1 + Real.exp (-(2 * t))) - (Real.exp t + Real.exp (-t))) / 2 := by
        field_simp [h1, h2]; ring
    _ = (Real.exp t + (Real.exp t * Real.exp (-t)) * Real.exp (-t) -
          (Real.exp t + Real.exp (-t))) / 2 := by rw [hexp2]; ring
    _ = 0 * ((Real.exp t + Real.exp (-t)) / 2) * (1 + Real.exp (-(2 * t))) := by
        rw [hexp_mul]; ring

/-- The $\tanh$-based adaptive centroid is a factor-of-$2$ rescaling of `adaptiveCentroid`:
$\mathrm{tanhCentroid}(x_l, x_r, t) = \mathrm{adaptiveCentroid}(x_l, x_r, 2t)$. -/
theorem tanhCentroid_eq_adaptiveCentroid (x_l x_r t : ℝ) :
    tanhCentroid x_l x_r t = adaptiveCentroid x_l x_r (2 * t) := by
  simp [tanhCentroid_apply, adaptiveCentroid_apply, one_add_tanh_div_two_eq_sigmoid]

/-- For $x_l < x_r$, every unconstrained parameter $t \in \mathbb{R}$ maps strictly inside the
open grid interval $(x_l, x_r)$ under `adaptiveCentroid x_l x_r` (Section 4.1,
`arxiv.tex:255-265`). -/
theorem adaptiveCentroid_mem_Ioo {x_l x_r : ℝ} (h : x_l < x_r) (t : ℝ) :
    adaptiveCentroid x_l x_r t ∈ Ioo x_l x_r := by
  rw [← reparamCentroid_sigmoid]
  exact reparamCentroid_mem_Ioo h zero_lt_one ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩

/-- For $x_l \le x_r$, every unconstrained parameter $t \in \mathbb{R}$ maps into $[x_l, x_r]$. -/
theorem adaptiveCentroid_mem_Icc {x_l x_r : ℝ} (h : x_l ≤ x_r) (t : ℝ) :
    adaptiveCentroid x_l x_r t ∈ Icc x_l x_r := by
  have hsub : 0 ≤ x_r - x_l := sub_nonneg.mpr h
  have hsig0 : 0 ≤ Real.sigmoid t := Real.sigmoid_nonneg t
  have hsig1 : Real.sigmoid t ≤ 1 := Real.sigmoid_le_one t
  rw [adaptiveCentroid_apply]
  refine ⟨by linarith [mul_nonneg hsub hsig0], ?_⟩
  have hmul : (x_r - x_l) * Real.sigmoid t ≤ (x_r - x_l) * 1 :=
    mul_le_mul_of_nonneg_left hsig1 hsub
  linarith

/-- For $x_l < x_r$, `adaptiveCentroid x_l x_r` is strictly monotone on $\mathbb{R}$. -/
theorem strictMono_adaptiveCentroid {x_l x_r : ℝ} (h : x_l < x_r) :
    StrictMono (adaptiveCentroid x_l x_r) := by
  intro t₁ t₂ ht
  rw [← reparamCentroid_sigmoid, ← reparamCentroid_sigmoid]
  exact strictMono_reparamCentroid h zero_lt_one (fun _ _ ↦ Real.sigmoid_lt) ht

/-- Right-inverse law for `adaptiveCentroidInv`: every $c \in (x_l, x_r)$ satisfies
`adaptiveCentroid x_l x_r (adaptiveCentroidInv x_l x_r c) = c`. -/
@[simp, grind =]
theorem adaptiveCentroid_adaptiveCentroidInv {x_l x_r c : ℝ} (hc : c ∈ Ioo x_l x_r) :
    adaptiveCentroid x_l x_r (adaptiveCentroidInv x_l x_r c) = c := by
  have hcl : 0 < c - x_l := sub_pos.mpr hc.1
  have hcr : 0 < x_r - c := sub_pos.mpr hc.2
  have hdiv : 0 < (c - x_l) / (x_r - c) := div_pos hcl hcr
  rw [adaptiveCentroid_apply, adaptiveCentroidInv_apply, Real.sigmoid_def,
    Real.exp_neg, Real.exp_log hdiv, inv_div]
  have hsum : x_r - x_l ≠ 0 := by linarith
  field_simp [hcl.ne', hcr.ne', hsum]
  ring

/-- Left-inverse law for `adaptiveCentroidInv`: for $x_l < x_r$,
`adaptiveCentroidInv x_l x_r (adaptiveCentroid x_l x_r t) = t` for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem adaptiveCentroidInv_adaptiveCentroid {x_l x_r : ℝ} (h : x_l < x_r) (t : ℝ) :
    adaptiveCentroidInv x_l x_r (adaptiveCentroid x_l x_r t) = t := by
  have hsub : 0 < x_r - x_l := sub_pos.mpr h
  have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have h1 : 1 + Real.exp (-t) ≠ 0 := by positivity
  rw [adaptiveCentroidInv_apply, adaptiveCentroid_apply, Real.sigmoid_def]
  have hratio :
      (x_l + (x_r - x_l) * (1 + Real.exp (-t))⁻¹ - x_l) /
        (x_r - (x_l + (x_r - x_l) * (1 + Real.exp (-t))⁻¹)) = (Real.exp (-t))⁻¹ := by
    have hnum :
        x_l + (x_r - x_l) * (1 + Real.exp (-t))⁻¹ - x_l =
          (x_r - x_l) * (1 + Real.exp (-t))⁻¹ := by ring
    have hden :
        x_r - (x_l + (x_r - x_l) * (1 + Real.exp (-t))⁻¹) =
          (x_r - x_l) * (1 - (1 + Real.exp (-t))⁻¹) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hsub.ne']
    field_simp [hexp.ne', h1]
    ring
  rw [hratio, ← Real.exp_neg, neg_neg, Real.log_exp]

/-- `adaptiveCentroid x_l x_r` maps $\mathbb{R}$ surjectively onto $(x_l, x_r)$. -/
theorem surjOn_adaptiveCentroid_Ioo (x_l x_r : ℝ) :
    SurjOn (adaptiveCentroid x_l x_r) univ (Ioo x_l x_r) := fun c hc ↦
  ⟨adaptiveCentroidInv x_l x_r c, trivial, adaptiveCentroid_adaptiveCentroidInv hc⟩

/-- For $x_l < x_r$, `adaptiveCentroid x_l x_r` is a bijection from $\mathbb{R}$ onto
$(x_l, x_r)$. -/
theorem bijOn_adaptiveCentroid_Ioo {x_l x_r : ℝ} (h : x_l < x_r) :
    BijOn (adaptiveCentroid x_l x_r) univ (Ioo x_l x_r) :=
  ⟨fun t _ ↦ adaptiveCentroid_mem_Ioo h t,
    (strictMono_adaptiveCentroid h).injective.injOn,
    surjOn_adaptiveCentroid_Ioo x_l x_r⟩

/-- `adaptiveCentroid x_l x_r` is $C^n$ (and hence $C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_adaptiveCentroid {n : WithTop ℕ∞} (x_l x_r : ℝ) :
    ContDiff ℝ n (adaptiveCentroid x_l x_r) := by
  rw [adaptiveCentroid_def]
  exact contDiff_const.add (contDiff_const.mul contDiff_realSigmoid)

/-- For $x_l < x_r$, `tanhCentroid x_l x_r` maps $\mathbb{R}$ into $(x_l, x_r)$. -/
theorem tanhCentroid_mem_Ioo {x_l x_r : ℝ} (h : x_l < x_r) (t : ℝ) :
    tanhCentroid x_l x_r t ∈ Ioo x_l x_r := by
  rw [tanhCentroid_eq_adaptiveCentroid]
  exact adaptiveCentroid_mem_Ioo h (2 * t)

/-- For $x_l < x_r$, `tanhCentroid x_l x_r` is strictly monotone on $\mathbb{R}$. -/
theorem strictMono_tanhCentroid {x_l x_r : ℝ} (h : x_l < x_r) :
    StrictMono (tanhCentroid x_l x_r) := by
  intro t₁ t₂ ht
  rw [tanhCentroid_eq_adaptiveCentroid, tanhCentroid_eq_adaptiveCentroid]
  exact strictMono_adaptiveCentroid h (by linarith)

/-- For $x_l < x_r$, `tanhCentroid x_l x_r` is a bijection from $\mathbb{R}$ onto $(x_l, x_r)$. -/
theorem bijOn_tanhCentroid_Ioo {x_l x_r : ℝ} (h : x_l < x_r) :
    BijOn (tanhCentroid x_l x_r) univ (Ioo x_l x_r) := by
  refine ⟨fun t _ ↦ tanhCentroid_mem_Ioo h t, (strictMono_tanhCentroid h).injective.injOn, ?_⟩
  intro c hc
  refine ⟨adaptiveCentroidInv x_l x_r c / 2, trivial, ?_⟩
  rw [tanhCentroid_eq_adaptiveCentroid, mul_div_cancel₀ _ (by norm_num)]
  exact adaptiveCentroid_adaptiveCentroidInv hc

/-- The $\tanh$-based adaptive centroid reparameterization is $C^n$ on $\mathbb{R}$. -/
theorem contDiff_tanhCentroid {n : WithTop ℕ∞} (x_l x_r : ℝ) :
    ContDiff ℝ n (tanhCentroid x_l x_r) := by
  have h : tanhCentroid x_l x_r = fun t ↦ adaptiveCentroid x_l x_r (2 * t) :=
    funext fun t ↦ tanhCentroid_eq_adaptiveCentroid x_l x_r t
  rw [h]
  exact (contDiff_adaptiveCentroid x_l x_r).comp (contDiff_const.mul contDiff_id)

@[simp, grind =]
lemma adaptiveSmoothness_zero : adaptiveSmoothness 0 = 1 := by
  simp [adaptiveSmoothness_apply]

theorem adaptiveSmoothness_pos (s : ℝ) : 0 < adaptiveSmoothness s := by
  rw [adaptiveSmoothness_apply]
  exact Real.exp_pos s

theorem adaptiveSmoothness_ne_zero (s : ℝ) : adaptiveSmoothness s ≠ 0 :=
  (adaptiveSmoothness_pos s).ne'

theorem strictMono_adaptiveSmoothness : StrictMono adaptiveSmoothness := by
  rw [adaptiveSmoothness_def]
  exact Real.exp_strictMono

/-- The adaptive smoothness map $s \mapsto \exp(s)$ is a bijection from $\mathbb{R}$ onto
$(0, \infty)$. -/
theorem bijOn_adaptiveSmoothness_Ioi : BijOn adaptiveSmoothness univ (Ioi (0 : ℝ)) := by
  refine ⟨fun s _ ↦ adaptiveSmoothness_pos s, strictMono_adaptiveSmoothness.injective.injOn, ?_⟩
  intro σ hσ
  exact ⟨Real.log σ, trivial, by simp [adaptiveSmoothness_apply, Real.exp_log hσ]⟩

/-- The adaptive smoothness map $s \mapsto \exp(s)$ is $C^n$ on $\mathbb{R}$. -/
theorem contDiff_adaptiveSmoothness {n : WithTop ℕ∞} : ContDiff ℝ n adaptiveSmoothness := by
  rw [adaptiveSmoothness_def]
  exact Real.contDiff_exp

/-! ### 4. Unconstrained Free-RBF-KAN Layers and Bijective Realization -/

/-- Every generated centroid of a `FreeRbfKanLayer` with $x_l < x_r$ lies strictly in
$(x_l, x_r)$. -/
theorem FreeRbfKanLayer.toRbfKanLayer_c_mem_Ioo {d_in d_out N : ℕ}
    (L : FreeRbfKanLayer d_in d_out N) (h : L.x_l < L.x_r) (n : Fin N) :
    L.toRbfKanLayer.c n ∈ Ioo L.x_l L.x_r := by
  rw [FreeRbfKanLayer.toRbfKanLayer_c]
  exact adaptiveCentroid_mem_Ioo h (L.t n)

/-- Every generated smoothness parameter of a `FreeRbfKanLayer` is strictly positive. -/
theorem FreeRbfKanLayer.toRbfKanLayer_σ_pos {d_in d_out N : ℕ}
    (L : FreeRbfKanLayer d_in d_out N) (n : Fin N) :
    0 < L.toRbfKanLayer.σ n := by
  rw [FreeRbfKanLayer.toRbfKanLayer_σ]
  exact Real.exp_pos (L.s n)

/-- For any $C^n$ kernel `K`, `FreeRbfKanLayer.eval L K` is $C^n$ without constraints on `t, s`. -/
theorem contDiff_freeRbfKanLayer_eval {d_in d_out N : ℕ} {n : WithTop ℕ∞}
    (L : FreeRbfKanLayer d_in d_out N) {K : ℝ → ℝ} (hK : ContDiff ℝ n K) :
    ContDiff ℝ n (L.eval K) := by
  have heq : L.eval K = L.toRbfKanLayer.eval K := funext fun x ↦ L.eval_def K x
  rw [heq]
  exact contDiff_rbfKanLayer_eval L.toRbfKanLayer hK

/-- For any $C^n$ kernel `K`, `PerEdgeFreeRbfKanLayer.eval L K` is $C^n$ on `Fin d_in → ℝ`. -/
theorem contDiff_perEdgeFreeRbfKanLayer_eval {d_in d_out N : ℕ} {n : WithTop ℕ∞}
    (L : PerEdgeFreeRbfKanLayer d_in d_out N) {K : ℝ → ℝ} (hK : ContDiff ℝ n K) :
    ContDiff ℝ n (L.eval K) := by
  have heq : L.eval K = L.toGeneralRbfKanLayer.eval K := funext fun x ↦ L.eval_def K x
  rw [heq]
  exact contDiff_generalRbfKanLayer_eval L.toGeneralRbfKanLayer hK

/-- Joint $C^n$ regularity of each reparameterized basis term in the unconstrained parameters
$(t, s) \in \mathbb{R}^2$. -/
theorem contDiff_freeRbfKan_basis_in_params {n : WithTop ℕ∞} (x_l x_r : ℝ)
    {K : ℝ → ℝ} (hK : ContDiff ℝ n K) (x : ℝ) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦
      K ((x - adaptiveCentroid x_l x_r p.1) / adaptiveSmoothness p.2)) := by
  refine hK.comp (ContDiff.div ?_ ?_ fun p ↦ adaptiveSmoothness_ne_zero p.2)
  · exact contDiff_const.sub ((contDiff_adaptiveCentroid x_l x_r).comp contDiff_fst)
  · exact contDiff_adaptiveSmoothness.comp contDiff_snd

@[simp, grind =]
theorem RbfKanLayer.toRbfKanLayer_toFreeRbfKanLayer {d_in d_out N : ℕ} {x_l x_r : ℝ}
    (M : RbfKanLayer d_in d_out N)
    (hc : ∀ n, M.c n ∈ Ioo x_l x_r) (hσ : ∀ n, 0 < M.σ n) :
    (M.toFreeRbfKanLayer x_l x_r).toRbfKanLayer = M := by
  refine RbfKanLayer.ext ?_ (funext fun n ↦ ?_) (funext fun n ↦ ?_)
  · simp
  · rw [FreeRbfKanLayer.toRbfKanLayer_c, RbfKanLayer.toFreeRbfKanLayer_x_l,
      RbfKanLayer.toFreeRbfKanLayer_x_r, RbfKanLayer.toFreeRbfKanLayer_t,
      adaptiveCentroid_adaptiveCentroidInv (hc n)]
  · rw [FreeRbfKanLayer.toRbfKanLayer_σ, RbfKanLayer.toFreeRbfKanLayer_s,
      Real.exp_log (hσ n)]

/-- Bijective reparameterization theorem for `FreeRbfKanLayer`: any `RbfKanLayer` whose centroids
lie in $(x_l, x_r)$ and whose smoothness parameters satisfy $\sigma_n > 0$ is realized as
`L.toRbfKanLayer` for a unique `FreeRbfKanLayer` with domain endpoints `x_l, x_r`. -/
theorem exists_freeRbfKanLayer_eq_of_mem_Ioo_of_pos {d_in d_out N : ℕ} {x_l x_r : ℝ}
    (h : x_l < x_r) (M : RbfKanLayer d_in d_out N)
    (hc : ∀ n, M.c n ∈ Ioo x_l x_r) (hσ : ∀ n, 0 < M.σ n) :
    ∃! L : FreeRbfKanLayer d_in d_out N,
      L.x_l = x_l ∧ L.x_r = x_r ∧ L.toRbfKanLayer = M := by
  refine ⟨M.toFreeRbfKanLayer x_l x_r,
    ⟨by simp, by simp, M.toRbfKanLayer_toFreeRbfKanLayer hc hσ⟩, ?_⟩
  rintro L ⟨hxl, hxr, hL⟩
  refine FreeRbfKanLayer.ext (by simpa using hxl) (by simpa using hxr) ?_ ?_ ?_
  · have hw := congr_arg RbfKanLayer.w hL
    simpa using hw
  · ext n
    have hc_eq : adaptiveCentroid x_l x_r (L.t n) = M.c n := by
      have h1 := congr_fun (congr_arg RbfKanLayer.c hL) n
      rw [FreeRbfKanLayer.toRbfKanLayer_c, hxl, hxr] at h1
      exact h1
    rw [RbfKanLayer.toFreeRbfKanLayer_t, ← hc_eq, adaptiveCentroidInv_adaptiveCentroid h]
  · ext n
    have hσ_eq : Real.exp (L.s n) = M.σ n := by
      have h1 := congr_fun (congr_arg RbfKanLayer.σ hL) n
      rw [FreeRbfKanLayer.toRbfKanLayer_σ] at h1
      exact h1
    rw [RbfKanLayer.toFreeRbfKanLayer_s, ← hσ_eq, Real.log_exp]

@[simp, grind =]
theorem GeneralRbfKanLayer.toGeneralRbfKanLayer_toPerEdgeFreeRbfKanLayer
    {d_in d_out N : ℕ} {x_l x_r : ℝ} (M : GeneralRbfKanLayer d_in d_out N)
    (hc : ∀ j i n, M.c j i n ∈ Ioo x_l x_r) (hσ : ∀ j i n, 0 < M.σ j i n) :
    (M.toPerEdgeFreeRbfKanLayer x_l x_r).toGeneralRbfKanLayer = M := by
  refine GeneralRbfKanLayer.ext (by simp) ?_ ?_
  · ext j i n
    rw [PerEdgeFreeRbfKanLayer.toGeneralRbfKanLayer_c,
      GeneralRbfKanLayer.toPerEdgeFreeRbfKanLayer_x_l,
      GeneralRbfKanLayer.toPerEdgeFreeRbfKanLayer_x_r,
      GeneralRbfKanLayer.toPerEdgeFreeRbfKanLayer_t,
      tanhCentroid_eq_adaptiveCentroid, mul_div_cancel₀ _ (by norm_num),
      adaptiveCentroid_adaptiveCentroidInv (hc j i n)]
  · ext j i n
    rw [PerEdgeFreeRbfKanLayer.toGeneralRbfKanLayer_σ,
      GeneralRbfKanLayer.toPerEdgeFreeRbfKanLayer_s,
      Real.exp_log (hσ j i n)]

/-- Bijective reparameterization theorem for per-edge `PerEdgeFreeRbfKanLayer` (`\rho = \tanh`):
any `GeneralRbfKanLayer` with centroids in $(x_l, x_r)$ and smoothness $\sigma_{j,i,n} > 0$ is
realized as `L.toGeneralRbfKanLayer` for a unique `PerEdgeFreeRbfKanLayer` with endpoints
`x_l, x_r`. -/
theorem exists_perEdgeFreeRbfKanLayer_eq_of_mem_Ioo_of_pos {d_in d_out N : ℕ} {x_l x_r : ℝ}
    (h : x_l < x_r) (M : GeneralRbfKanLayer d_in d_out N)
    (hc : ∀ j i n, M.c j i n ∈ Ioo x_l x_r) (hσ : ∀ j i n, 0 < M.σ j i n) :
    ∃! L : PerEdgeFreeRbfKanLayer d_in d_out N,
      L.x_l = x_l ∧ L.x_r = x_r ∧ L.toGeneralRbfKanLayer = M := by
  refine ⟨M.toPerEdgeFreeRbfKanLayer x_l x_r,
    ⟨by simp, by simp, M.toGeneralRbfKanLayer_toPerEdgeFreeRbfKanLayer hc hσ⟩, ?_⟩
  rintro L ⟨hxl, hxr, hL⟩
  refine PerEdgeFreeRbfKanLayer.ext (by simpa using hxl) (by simpa using hxr) ?_ ?_ ?_
  · have hw := congr_arg GeneralRbfKanLayer.w hL
    simpa using hw
  · ext j i n
    have hc_eq : adaptiveCentroid x_l x_r (2 * L.t j i n) = M.c j i n := by
      have h1 := congr_fun (congr_fun (congr_fun (congr_arg GeneralRbfKanLayer.c hL) j) i) n
      rw [PerEdgeFreeRbfKanLayer.toGeneralRbfKanLayer_c, hxl, hxr,
        tanhCentroid_eq_adaptiveCentroid] at h1
      exact h1
    rw [GeneralRbfKanLayer.toPerEdgeFreeRbfKanLayer_t, ← hc_eq,
      adaptiveCentroidInv_adaptiveCentroid h]
    ring
  · ext j i n
    have hσ_eq : Real.exp (L.s j i n) = M.σ j i n := by
      have h1 := congr_fun (congr_fun (congr_fun (congr_arg GeneralRbfKanLayer.σ hL) j) i) n
      rw [PerEdgeFreeRbfKanLayer.toGeneralRbfKanLayer_σ] at h1
      exact h1
    rw [GeneralRbfKanLayer.toPerEdgeFreeRbfKanLayer_s, ← hσ_eq, Real.log_exp]

end Papers.arxiv_2601_07760
