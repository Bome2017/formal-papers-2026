module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Khosravi and Mehdi Tatari,
   "Characteristic-Based Physics-Informed Neural Networks for Advection Equations with a Focus
   on Discontinuous Solutions", arXiv:2601.20978v2, https://arxiv.org/abs/2601.20978v2. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.MedianFilter.Basic
public import Papers.arxiv_2601_20978.AdvectionProblem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spatial Median Filtering and Corner-Preserving Characteristic Masking

Formalizes Section 3.3 (`\label{sec:median}`, lines 220--236), the corner-preserving 2D median
filter of Section 4.1 (lines 252, 265), and the regular 1D median filter of Section 4.2 (line
330) of `arXiv:2601.20978v2` (`PINNs_en.tex`), using standard Lean axioms. Includes the window
cardinality API (`fintype_card_hypercubeWindow`, `odd_card_hypercubeWindow`), general odd-window
`hypercubeMedian` / `gridMedianFilter`, 1D comparisons, and 2D corner clipping vs. masking.

## Formalization notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2601_20978

open Set

/-! ### 1. General `d`-Dimensional Hypercube/Hyperrectangle Median Filter (lines 225--231) -/

section HypercubeMedian
private lemma odd_prod_two_mul_add_one {d : ℕ} (r : Fin d → ℕ) :
    Odd (∏ j : Fin d, (2 * r j + 1)) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Fin.prod_univ_succ]; exact Odd.mul ⟨r 0, rfl⟩ (ih fun j ↦ r j.succ)
private lemma two_mul_hypercubeHalf_add_one {d : ℕ} (r : Fin d → ℕ) :
    2 * (((∏ j : Fin d, (2 * r j + 1)) - 1) / 2) + 1 = ∏ j : Fin d, (2 * r j + 1) := by
  rcases odd_prod_two_mul_add_one r with ⟨m, hm⟩; rw [hm]; omega
theorem fintype_card_hypercubeWindow {d : ℕ} (r : Fin d → ℕ) :
    Fintype.card (Π j : Fin d, Fin (2 * r j + 1)) = ∏ j : Fin d, (2 * r j + 1) := by
  simp [Fintype.card_pi, Fintype.card_fin]
theorem odd_card_hypercubeWindow {d : ℕ} (r : Fin d → ℕ) :
    Odd (Fintype.card (Π j : Fin d, Fin (2 * r j + 1))) := by
  rw [fintype_card_hypercubeWindow]; exact odd_prod_two_mul_add_one r

/-- Explicit equivalence flattening `Π j : Fin d, Fin (2 * r j + 1)` onto `Fin (2 * m + 1)`. -/
def hypercubeEquiv {d : ℕ} (r : Fin d → ℕ) : (Π j : Fin d, Fin (2 * r j + 1)) ≃
    Fin (2 * (((∏ j : Fin d, (2 * r j + 1)) - 1) / 2) + 1) :=
  Fintype.equivFinOfCardEq (by rw [fintype_card_hypercubeWindow, two_mul_hypercubeHalf_add_one])

/-- Odd-window median on a `d`-dimensional hypercube/hyperrectangle window (lines 225--230). -/
def hypercubeMedian {d : ℕ} (r : Fin d → ℕ) (v : (Π j : Fin d, Fin (2 * r j + 1)) → ℝ) : ℝ :=
  NumericalAnalysis.oddMedian (fun k ↦ v ((hypercubeEquiv r).symm k))
lemma hypercubeMedian_def {d : ℕ} (r : Fin d → ℕ) : hypercubeMedian r = fun v ↦
    NumericalAnalysis.oddMedian (fun k ↦ v ((hypercubeEquiv r).symm k)) := by
  funext v; rw [hypercubeMedian]
@[simp, grind =]
lemma hypercubeMedian_apply {d : ℕ} (r : Fin d → ℕ) (v : (Π j : Fin d, Fin (2 * r j + 1)) → ℝ) :
    hypercubeMedian r v = NumericalAnalysis.oddMedian (fun k ↦ v ((hypercubeEquiv r).symm k)) := by
  rw [hypercubeMedian]
private lemma card_filter_hypercubeEquiv {d : ℕ} (r : Fin d → ℕ)
    (P : (Π j : Fin d, Fin (2 * r j + 1)) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun k ↦ P ((hypercubeEquiv r).symm k)).card =
      (Finset.univ.filter P).card := Finset.card_equiv (hypercubeEquiv r).symm fun _ ↦ by simp
theorem hypercubeMedian_le_iff_card {d : ℕ} (r : Fin d → ℕ)
    (v : (Π j : Fin d, Fin (2 * r j + 1)) → ℝ) (y : ℝ) : hypercubeMedian r v ≤ y ↔
      (∏ j : Fin d, (2 * r j + 1)) / 2 < (Finset.univ.filter fun p ↦ v p ≤ y).card := by
  rcases odd_prod_two_mul_add_one r with ⟨m, hm⟩
  rw [hypercubeMedian_apply, NumericalAnalysis.oddMedian_le_iff_card,
    card_filter_hypercubeEquiv r (fun p ↦ v p ≤ y), hm,
    show (2 * m + 1) / 2 = (2 * m + 1 - 1) / 2 by omega, Nat.lt_iff_add_one_le]
theorem le_hypercubeMedian_iff_card {d : ℕ} (r : Fin d → ℕ)
    (v : (Π j : Fin d, Fin (2 * r j + 1)) → ℝ) (y : ℝ) : y ≤ hypercubeMedian r v ↔
      (∏ j : Fin d, (2 * r j + 1)) / 2 < (Finset.univ.filter fun p ↦ y ≤ v p).card := by
  rcases odd_prod_two_mul_add_one r with ⟨m, hm⟩
  rw [hypercubeMedian_apply, NumericalAnalysis.le_oddMedian_iff_card,
    card_filter_hypercubeEquiv r (fun p ↦ y ≤ v p), hm,
    show (2 * m + 1) / 2 = (2 * m + 1 - 1) / 2 by omega, Nat.lt_iff_add_one_le]
theorem hypercubeMedian_eq_of_majority {d : ℕ} (r : Fin d → ℕ)
    (v : (Π j : Fin d, Fin (2 * r j + 1)) → ℝ) {c : ℝ}
    (hmaj : (∏ j : Fin d, (2 * r j + 1)) / 2 < (Finset.univ.filter fun p ↦ v p = c).card) :
    hypercubeMedian r v = c := by
  have hle : (Finset.univ.filter fun p ↦ v p = c).card ≤
      (Finset.univ.filter fun p ↦ v p ≤ c).card := Finset.card_le_card fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.le⟩
  have hge : (Finset.univ.filter fun p ↦ v p = c).card ≤
      (Finset.univ.filter fun p ↦ c ≤ v p).card := Finset.card_le_card fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.symm.le⟩
  exact le_antisymm ((hypercubeMedian_le_iff_card r v c).mpr (lt_of_lt_of_le hmaj hle))
    ((le_hypercubeMedian_iff_card r v c).mpr (lt_of_lt_of_le hmaj hge))
theorem hypercubeMedian_const {d : ℕ} (r : Fin d → ℕ) (c : ℝ) : hypercubeMedian r (fun _ ↦ c) = c :=
  by rw [hypercubeMedian_apply, NumericalAnalysis.oddMedian_const]
theorem hypercubeMedian_monotone {d : ℕ} (r : Fin d → ℕ)
    {u v : (Π j : Fin d, Fin (2 * r j + 1)) → ℝ} (h : ∀ p, u p ≤ v p) :
    hypercubeMedian r u ≤ hypercubeMedian r v := by
  rw [hypercubeMedian_apply, hypercubeMedian_apply]
  exact NumericalAnalysis.oddMedian_monotone fun _ ↦ h _
theorem hypercubeMedian_mem_Icc {d : ℕ} (r : Fin d → ℕ) {a b : ℝ}
    {v : (Π j : Fin d, Fin (2 * r j + 1)) → ℝ} (hv : ∀ p, v p ∈ Icc a b) :
    hypercubeMedian r v ∈ Icc a b := by
  rw [hypercubeMedian_apply]; exact NumericalAnalysis.oddMedian_mem_Icc fun _ ↦ hv _

/-- `d`-dimensional boundary-guarded spatial median filter (lines 225--231). -/
def gridMedianFilter {d : ℕ} (N r : Fin d → ℕ) (u : (Π j : Fin d, Fin (N j)) → ℝ)
    (i : Π j : Fin d, Fin (N j)) : ℝ :=
  if h : ∀ j : Fin d, r j ≤ (i j : ℕ) ∧ (i j : ℕ) + r j < N j then hypercubeMedian r fun δ ↦
    u fun j ↦ ⟨(i j : ℕ) + (δ j : ℕ) - r j, by have := h j; have := (δ j).isLt; omega⟩
  else u i
lemma gridMedianFilter_def {d : ℕ} (N r : Fin d → ℕ) (u : (Π j : Fin d, Fin (N j)) → ℝ) :
    gridMedianFilter N r u = fun i ↦ if h : ∀ j : Fin d, r j ≤ (i j : ℕ) ∧ (i j : ℕ) + r j < N j
      then hypercubeMedian r fun δ ↦ u fun j ↦ ⟨(i j : ℕ) + (δ j : ℕ) - r j, by
        have := h j; have := (δ j).isLt; omega⟩ else u i := by funext i; rw [gridMedianFilter]
@[simp, grind =]
lemma gridMedianFilter_apply {d : ℕ} (N r : Fin d → ℕ) (u : (Π j : Fin d, Fin (N j)) → ℝ)
    (i : Π j : Fin d, Fin (N j)) : gridMedianFilter N r u i =
      if h : ∀ j : Fin d, r j ≤ (i j : ℕ) ∧ (i j : ℕ) + r j < N j then hypercubeMedian r fun δ ↦
        u fun j ↦ ⟨(i j : ℕ) + (δ j : ℕ) - r j, by have := h j; have := (δ j).isLt; omega⟩
      else u i := by rw [gridMedianFilter]

theorem gridMedianFilter_boundary {d : ℕ} (N r : Fin d → ℕ) (u : (Π j : Fin d, Fin (N j)) → ℝ)
    (i : Π j : Fin d, Fin (N j)) (hi : ¬ ∀ j : Fin d, r j ≤ (i j : ℕ) ∧ (i j : ℕ) + r j < N j) :
    gridMedianFilter N r u i = u i := by rw [gridMedianFilter_apply]; split_ifs; rfl
theorem gridMedianFilter_interior {d : ℕ} (N r : Fin d → ℕ) (u : (Π j : Fin d, Fin (N j)) → ℝ)
    (i : Π j : Fin d, Fin (N j)) (hi : ∀ j : Fin d, r j ≤ (i j : ℕ) ∧ (i j : ℕ) + r j < N j) :
    gridMedianFilter N r u i = hypercubeMedian r fun δ ↦ u fun j ↦ ⟨(i j : ℕ) + (δ j : ℕ) - r j,
      by have := hi j; have := (δ j).isLt; omega⟩ := by rw [gridMedianFilter_apply]; split_ifs; rfl
theorem gridMedianFilter_const {d : ℕ} (N r : Fin d → ℕ) (c : ℝ) :
    gridMedianFilter N r (fun _ ↦ c) = fun _ ↦ c := by
  ext i; rw [gridMedianFilter_apply]; split_ifs <;> [exact hypercubeMedian_const r c; rfl]
theorem gridMedianFilter_monotone {d : ℕ} (N r : Fin d → ℕ)
    {u v : (Π j : Fin d, Fin (N j)) → ℝ} (h : ∀ p, u p ≤ v p) (i : Π j : Fin d, Fin (N j)) :
    gridMedianFilter N r u i ≤ gridMedianFilter N r v i := by
  rw [gridMedianFilter_apply, gridMedianFilter_apply]
  split_ifs <;> [exact hypercubeMedian_monotone r fun _ ↦ h _; exact h i]
theorem gridMedianFilter_mem_Icc {d : ℕ} (N r : Fin d → ℕ) {a b : ℝ}
    {u : (Π j : Fin d, Fin (N j)) → ℝ} (hu : ∀ p, u p ∈ Icc a b) (i : Π j : Fin d, Fin (N j)) :
    gridMedianFilter N r u i ∈ Icc a b := by
  rw [gridMedianFilter_apply]
  split_ifs <;> [exact hypercubeMedian_mem_Icc r fun _ ↦ hu _; exact hu i]
private lemma card_filter_ne_ge_of_injective {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (b₀ : β) :
    Fintype.card α - 1 ≤ (Finset.univ.filter fun a : α ↦ ¬ f a = b₀).card := by
  classical
  have hle : (Finset.univ.filter fun a : α ↦ f a = b₀).card ≤ 1 := Finset.card_le_one.mpr
    fun a₁ h₁ a₂ h₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂; exact hf (h₁.trans h₂.symm)
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
    (p := fun a ↦ f a = b₀)
  rw [Finset.card_univ] at hpart; omega

/-- **Isolated interior impulse removal in `d` dimensions (line 231)**: whenever `∃ j₀, 1 ≤ r j₀`
(so `d ≥ 1`), an isolated interior impulse `c + A` on `c` is completely eliminated to `c`. -/
theorem gridMedianFilter_removes_isolated_impulse {d : ℕ} (N r : Fin d → ℕ)
    (hr : ∃ j₀ : Fin d, 1 ≤ r j₀) {p₀ : Π j : Fin d, Fin (N j)}
    (hp₀ : ∀ j : Fin d, r j ≤ (p₀ j).1 ∧ (p₀ j).1 + r j < N j)
    (c A : ℝ) (i : Π j : Fin d, Fin (N j)) :
    gridMedianFilter N r (fun p ↦ if p = p₀ then c + A else c) i = c := by
  classical
  let u : (Π j : Fin d, Fin (N j)) → ℝ := fun p ↦ if p = p₀ then c + A else c
  by_cases hi : ∀ j : Fin d, r j ≤ (i j : ℕ) ∧ (i j : ℕ) + r j < N j
  · rw [gridMedianFilter_interior N r u i hi]
    let center : (Π j : Fin d, Fin (2 * r j + 1)) → Π j : Fin d, Fin (N j) := fun δ j ↦
      ⟨(i j : ℕ) + (δ j : ℕ) - r j, by have := hi j; have := (δ j).isLt; omega⟩
    have hinj : Function.Injective center := fun δ₁ δ₂ heq ↦ by
      ext j; have := congrArg (fun p ↦ (p j : ℕ)) heq; dsimp only [center] at this
      have := (hi j).1; omega
    have hcard_ne := card_filter_ne_ge_of_injective hinj p₀
    rw [fintype_card_hypercubeWindow] at hcard_ne
    have hcard_c : (Finset.univ.filter fun δ ↦ ¬ center δ = p₀).card ≤
        (Finset.univ.filter fun δ ↦ u (center δ) = c).card := Finset.card_le_card fun δ hδ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
      dsimp only [u]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hδ h)
    rcases hr with ⟨j₀, hj₀⟩
    have hprod_ge : 3 ≤ ∏ j : Fin d, (2 * r j + 1) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ 2 * r j + 1) (Finset.mem_univ j₀)]
      have h2 := Finset.one_le_prod (s := Finset.univ.erase j₀) (f := fun j ↦ 2 * r j + 1)
        fun j _ ↦ by omega
      nlinarith
    rcases odd_prod_two_mul_add_one r with ⟨m, hm⟩
    exact hypercubeMedian_eq_of_majority r (fun δ ↦ u (center δ))
      (by have := hcard_ne.trans hcard_c; rw [hm] at hprod_ge this ⊢; omega)
  · rw [gridMedianFilter_boundary N r u i hi]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hi (h ▸ hp₀))
end HypercubeMedian

/-! ### 2. 1D Spatial Median Filter vs. Mean Filter (lines 231 and 330) -/

section SpatialMedian1D
private lemma odd_two_mul_half_add_one {k : ℕ} (hk : Odd k) :
    2 * ((k - 1) / 2) + 1 = k := by rcases hk with ⟨m, rfl⟩; omega

/-- 1D spatial odd-window median filter of nominal width `k` at each fixed time slice `t`. -/
def paperSpatialMedian (k : ℕ) (h : ℝ) (N_fn : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  NumericalAnalysis.spatialMedianFilter ((k - 1) / 2) h (fun y s ↦ N_fn (y, s)) x t
lemma paperSpatialMedian_def (k : ℕ) (h : ℝ) (N_fn : ℝ × ℝ → ℝ) : paperSpatialMedian k h N_fn =
    fun x t ↦ NumericalAnalysis.spatialMedianFilter ((k - 1) / 2) h (fun y s ↦ N_fn (y, s)) x t :=
  by funext x t; rw [paperSpatialMedian]
@[simp, grind =]
lemma paperSpatialMedian_apply (k : ℕ) (h : ℝ) (N_fn : ℝ × ℝ → ℝ) (x t : ℝ) :
    paperSpatialMedian k h N_fn x t = NumericalAnalysis.spatialMedianFilter ((k - 1) / 2) h
      (fun y s ↦ N_fn (y, s)) x t := by rw [paperSpatialMedian]

theorem paperSpatialMedian_window_eq_of_odd {k : ℕ} (hk : Odd k) (h : ℝ)
    (N_fn : ℝ × ℝ → ℝ) (x t : ℝ) :
    2 * ((k - 1) / 2) + 1 = k ∧ paperSpatialMedian k h N_fn x t = NumericalAnalysis.oddMedian
      (fun j : Fin (2 * ((k - 1) / 2) + 1) ↦
        N_fn (x + (((j : ℕ) : ℤ) - (((k - 1) / 2 : ℕ) : ℤ) : ℝ) * h, t)) :=
  ⟨odd_two_mul_half_add_one hk,
    by rw [paperSpatialMedian_apply, NumericalAnalysis.spatialMedianFilter_def]⟩

/-- Boundary-guarded 1D finite-vector median filter with odd window size `k` (lines 231, 330). -/
def paperFinMedian {N : ℕ} (k : ℕ) (v : Fin N → ℝ) : Fin N → ℝ :=
  NumericalAnalysis.finMedianFilter ((k - 1) / 2) v
lemma paperFinMedian_def {N : ℕ} (k : ℕ) (v : Fin N → ℝ) :
    paperFinMedian k v = NumericalAnalysis.finMedianFilter ((k - 1) / 2) v := by rw [paperFinMedian]
@[simp, grind =]
lemma paperFinMedian_apply {N : ℕ} (k : ℕ) (v : Fin N → ℝ) (i : Fin N) : paperFinMedian k v i =
    NumericalAnalysis.finMedianFilter ((k - 1) / 2) v i := by rw [paperFinMedian]
theorem paperFinMedian_boundary {N : ℕ} (k : ℕ) (v : Fin N → ℝ) (i : Fin N)
    (hi : i.1 < (k - 1) / 2 ∨ N ≤ i.1 + (k - 1) / 2) : paperFinMedian k v i = v i := by
  rw [paperFinMedian_apply]
  exact NumericalAnalysis.finMedianFilter_of_not_interior _ v i (by omega)
theorem paperFinMedian_interior_stencil {N : ℕ} (k : ℕ) (v : Fin N → ℝ) (i : Fin N)
    (hi : (k - 1) / 2 ≤ i.1 ∧ i.1 + (k - 1) / 2 < N) : paperFinMedian k v i =
      NumericalAnalysis.oddMedian (fun j : Fin (2 * ((k - 1) / 2) + 1) ↦
        v ⟨i.1 - (k - 1) / 2 + j.1, by omega⟩) := by
  rw [paperFinMedian_apply, NumericalAnalysis.finMedianFilter_def]; simp only [hi, and_self,
    ↓reduceDIte]
theorem paperFinMedian_interior_eq_discrete {N : ℕ} {k : ℕ} (hk : Odd k) (v : Fin N → ℝ)
    (V : ℤ → ℝ) (hV : ∀ j : Fin N, V (j.1 : ℤ) = v j) (i : Fin N)
    (hi : (k - 1) / 2 ≤ i.1 ∧ i.1 + (k - 1) / 2 < N) :
    paperFinMedian k v i = NumericalAnalysis.discreteMedianFilter ((k - 1) / 2) V (i.1 : ℤ) ∧
      2 * ((k - 1) / 2) + 1 = k := by
  rw [paperFinMedian_apply]
  exact ⟨NumericalAnalysis.finMedianFilter_eq_discreteMedianFilter _ v V hV i hi,
    odd_two_mul_half_add_one hk⟩

/-- Section 4.2 parameters (line 330): `k = 9` on `N = 1000` leaves boundary nodes unfiltered. -/
theorem paperFinMedian_sec42_window (v : Fin 1000 → ℝ) : 2 * ((9 - 1) / 2) + 1 = 9 ∧
    (∀ i : Fin 1000, i.1 < 4 ∨ 996 ≤ i.1 → paperFinMedian 9 v i = v i) :=
  ⟨by norm_num, fun i hi ↦ paperFinMedian_boundary 9 v i (by omega)⟩

/-- Boundary-guarded 3-point discrete mean filter on `Fin N → ℝ`. -/
def threePointMeanFilter {N : ℕ} (v : Fin N → ℝ) (i : Fin N) : ℝ :=
  if _ : 1 ≤ i.1 ∧ i.1 + 1 < N then (v ⟨i.1 - 1, by omega⟩ + v i + v ⟨i.1 + 1, by omega⟩) / 3
  else v i
lemma threePointMeanFilter_def {N : ℕ} (v : Fin N → ℝ) : threePointMeanFilter v = fun i ↦
    if _ : 1 ≤ i.1 ∧ i.1 + 1 < N then (v ⟨i.1 - 1, by omega⟩ + v i + v ⟨i.1 + 1, by omega⟩) / 3
    else v i := by funext i; rw [threePointMeanFilter]
@[simp, grind =]
lemma threePointMeanFilter_apply {N : ℕ} (v : Fin N → ℝ) (i : Fin N) : threePointMeanFilter v i =
    if _ : 1 ≤ i.1 ∧ i.1 + 1 < N then (v ⟨i.1 - 1, by omega⟩ + v i + v ⟨i.1 + 1, by omega⟩) / 3
    else v i := by rw [threePointMeanFilter]
theorem threePointMeanFilter_boundary {N : ℕ} (v : Fin N → ℝ) (i : Fin N)
    (hi : i.1 < 1 ∨ N ≤ i.1 + 1) : threePointMeanFilter v i = v i := by
  rw [threePointMeanFilter_apply]; split_ifs <;> [omega; rfl]
theorem threePointMeanFilter_interior {N : ℕ} (v : Fin N → ℝ) (i : Fin N)
    (hi : 1 ≤ i.1 ∧ i.1 + 1 < N) : threePointMeanFilter v i =
      (v ⟨i.1 - 1, by omega⟩ + v i + v ⟨i.1 + 1, by omega⟩) / 3 := by
  rw [threePointMeanFilter_apply]; split_ifs; rfl

/-- **Mean vs. median filter on a step discontinuity (line 231)**: `paperFinMedian 3` preserves
`![0, 0, 1, 1]` (`0` MAE), whereas `threePointMeanFilter` smears the jump (MAE `1 / 6`). -/
theorem stepProfile_mean_vs_median_contrast :
    let step : Fin 4 → ℝ := ![0, 0, 1, 1]
    paperFinMedian 3 step = step ∧ |threePointMeanFilter step 1 - step 1| = 1 / 3 ∧
      |threePointMeanFilter step 2 - step 2| = 1 / 3 ∧
      NeuralNetwork.meanAbsError (paperFinMedian 3 step) step = 0 ∧
      NeuralNetwork.meanAbsError (threePointMeanFilter step) step = 1 / 6 := by
  intro step
  have hmed : paperFinMedian 3 step = step := by
    ext i; fin_cases i
    · exact paperFinMedian_boundary 3 step 0 (by simp)
    · change paperFinMedian 3 step 1 = step 1
      rw [paperFinMedian_interior_stencil 3 step 1 (by simp), show (fun j : Fin (2 * ((3 - 1) / 2)
        + 1) ↦ step ⟨(1 : Fin 4).1 - (3 - 1) / 2 + j.1, by omega⟩) = ![0, 0, 1] from by
          ext j; fin_cases j <;> rfl, NumericalAnalysis.oddMedian_fin_three]; norm_num [step]
    · change paperFinMedian 3 step 2 = step 2
      rw [paperFinMedian_interior_stencil 3 step 2 (by simp), show (fun j : Fin (2 * ((3 - 1) / 2)
        + 1) ↦ step ⟨(2 : Fin 4).1 - (3 - 1) / 2 + j.1, by omega⟩) = ![0, 1, 1] from by
          ext j; fin_cases j <;> rfl, NumericalAnalysis.oddMedian_fin_three]; norm_num [step]
    · exact paperFinMedian_boundary 3 step 3 (by simp)
  have hm1 : threePointMeanFilter step 1 = 1 / 3 := by
    rw [threePointMeanFilter_interior step 1 (by simp)]; norm_num [step]
  have hm2 : threePointMeanFilter step 2 = 2 / 3 := by
    rw [threePointMeanFilter_interior step 2 (by simp)]; norm_num [step]
  refine ⟨hmed, by rw [hm1]; norm_num [step], by rw [hm2]; norm_num [step],
    by rw [hmed, NeuralNetwork.meanAbsError_self], ?_⟩
  rw [NeuralNetwork.meanAbsError_def, Fin.sum_univ_four, Fintype.card_fin,
    threePointMeanFilter_boundary step 0 (by simp), hm1, hm2,
    threePointMeanFilter_boundary step 3 (by simp)]; norm_num [step]

/-- **Mean vs. median filter under impulsive noise (line 231)**: `paperFinMedian 3` erases an
interior spike `A` at `i₀` completely (`0` MAE), while `threePointMeanFilter` retains `|A| / 3`. -/
theorem singleImpulse_mean_vs_median_contrast {N : ℕ} (c A : ℝ) (i₀ : Fin N)
    (hi₀ : 1 ≤ i₀.1 ∧ i₀.1 + 1 < N) :
    let v : Fin N → ℝ := fun j ↦ if j = i₀ then c + A else c
    (∀ j : Fin N, paperFinMedian 3 v j = c) ∧ |threePointMeanFilter v i₀ - c| = |A| / 3 ∧
      NeuralNetwork.meanAbsError (paperFinMedian 3 v) (fun _ ↦ c) = 0 := by
  intro v
  let V : ℤ → ℝ := fun k ↦ if k = (i₀.1 : ℤ) then c + A else c
  have hmed : ∀ j : Fin N, paperFinMedian 3 v j = c := fun j ↦ by
    by_cases hj : 1 ≤ j.1 ∧ j.1 + 1 < N
    · rw [(paperFinMedian_interior_eq_discrete (by decide) v V
        (fun k ↦ by simp [V, v, Fin.ext_iff]) j (by omega)).1]
      exact NumericalAnalysis.discreteMedianFilter_one_singleSpike_erasure c A (i₀.1 : ℤ) (j.1 : ℤ)
    · rw [paperFinMedian_boundary 3 v j (by omega)]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hj (h ▸ hi₀))
  have hmean : threePointMeanFilter v i₀ = c + A / 3 := by
    rw [threePointMeanFilter_interior v i₀ hi₀]
    simp only [v, ↓reduceIte,
      show (⟨i₀.1 - 1, by omega⟩ : Fin N) ≠ i₀ from fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega,
      show (⟨i₀.1 + 1, by omega⟩ : Fin N) ≠ i₀ from fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega]; ring
  refine ⟨hmed, ?_, by rw [show paperFinMedian 3 v = fun _ ↦ c from funext hmed,
      NeuralNetwork.meanAbsError_self]⟩
  rw [hmean]; simp only [add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]

/-- Non-vacuous `fivePlateauIC` witness (Section 4.2, line 326): on plateau 1 (`[0.1, 0.3]`) with
a spike of amplitude `5` at `x = 0.2`, `paperSpatialMedian 3 0.02` attains `0` MAE vs. `5 / 3`. -/
theorem fivePlateauIC_spike_mae_witness :
    let u : ℝ × ℝ → ℝ := fun p ↦ fivePlateauIC p.1
    let N_fn : ℝ × ℝ → ℝ := fun p ↦ if p.1 = 0.2 then 5.6 else u p
    let pts : Fin 3 → ℝ × ℝ := ![((0.15 : ℝ), 0), ((0.2 : ℝ), 0), ((0.25 : ℝ), 0)]
    NeuralNetwork.meanAbsError
        (fun i ↦ paperSpatialMedian 3 0.02 N_fn (pts i).1 (pts i).2) (fun i ↦ u (pts i)) = 0 ∧
      NeuralNetwork.meanAbsError (fun i ↦ N_fn (pts i)) (fun i ↦ u (pts i)) = 5 / 3 := by
  intro u N_fn pts
  have hmed3 : ∀ a : ℝ, NumericalAnalysis.oddMedian (m := 1) ![0.6, a, 0.6] = 0.6 := fun a ↦ by
    rw [NumericalAnalysis.oddMedian_fin_three]; rcases le_total a 0.6 with ha | ha <;>
      [rw [min_eq_right ha, max_eq_left ha, min_self, max_eq_right ha];
       rw [min_eq_left ha, max_eq_right ha, min_eq_right ha, max_self]]
  have hstep : ∀ x : ℝ, (x = 0.15 ∨ x = 0.2 ∨ x = 0.25) →
      paperSpatialMedian 3 0.02 N_fn x 0 = u (x, 0) := fun x hx ↦ by
    rw [paperSpatialMedian_apply, NumericalAnalysis.spatialMedianFilter_def]
    have hux : u (x, 0) = 0.6 := by
      rcases hx with rfl | rfl | rfl <;> exact fivePlateauIC_plateau1 (by norm_num)
    have hside : ∀ δ : ℝ, (δ = -0.02 ∨ δ = 0.02) → N_fn (x + δ, 0) = 0.6 := fun δ hδ ↦ by
      have hne : x + δ ≠ 0.2 := by
        rcases hx with rfl | rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num
      have hpl : |x + δ - 0.2| ≤ 0.1 := by
        rcases hx with rfl | rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num
      dsimp only [N_fn, u]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, fivePlateauIC_plateau1 hpl]
    have hvec : (fun j : Fin (2 * ((3 - 1) / 2) + 1) ↦
        N_fn (x + (((j : ℕ) : ℤ) - (((3 - 1) / 2 : ℕ) : ℤ) : ℝ) * 0.02, 0)) =
        ![0.6, N_fn (x, 0), 0.6] := by
      ext j; fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [show x + (((0 : ℕ) : ℤ) - (((3 - 1) / 2 : ℕ) : ℤ) : ℝ) * 0.02 = x + (-0.02) by
          norm_num]; exact hside (-0.02) (Or.inl rfl)
      · simp
      · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [show x + (((2 : ℕ) : ℤ) - (((3 - 1) / 2 : ℕ) : ℤ) : ℝ) * 0.02 = x + 0.02 by norm_num]
        exact hside 0.02 (Or.inr rfl)
    rw [hvec, hmed3, hux]
  have hpt : (fun i ↦ paperSpatialMedian 3 0.02 N_fn (pts i).1 (pts i).2) = fun i ↦ u (pts i) := by
    ext i; fin_cases i <;> [exact hstep 0.15 (Or.inl rfl);
      exact hstep 0.2 (Or.inr (Or.inl rfl)); exact hstep 0.25 (Or.inr (Or.inr rfl))]
  refine ⟨by rw [hpt, NeuralNetwork.meanAbsError_self], ?_⟩
  rw [NeuralNetwork.meanAbsError_def, Fin.sum_univ_three, Fintype.card_fin]
  dsimp only [pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [N_fn, show (0.15 : ℝ) ≠ 0.2 by norm_num, show (0.25 : ℝ) ≠ 0.2 by norm_num, ↓reduceIte,
    sub_self, abs_zero, zero_add, add_zero, show u (0.2, 0) = 0.6 from fivePlateauIC_plateau1
      (by norm_num)]; norm_num
end SpatialMedian1D

/-! ### 3. 2D Corner Clipping vs. Characteristic-Masked Median Filter (lines 233, 252, 265) -/

section Median2DAndCornerPreserving
/-- Dependent 2D index embedding into `Π k : Fin 2, Fin (![Nx, Ny] k)`. -/
def grid2DIndex {Nx Ny : ℕ} (i : Fin Nx) (j : Fin Ny) : Π k : Fin 2, Fin (![Nx, Ny] k)
  | ⟨0, _⟩ => i
  | ⟨1, _⟩ => j
@[simp, grind =] lemma grid2DIndex_zero {Nx Ny : ℕ} (i : Fin Nx) (j : Fin Ny) :
    grid2DIndex i j 0 = i := by rw [grid2DIndex.eq_def]
@[simp, grind =] lemma grid2DIndex_one {Nx Ny : ℕ} (i : Fin Nx) (j : Fin Ny) :
    grid2DIndex i j 1 = j := by rw [grid2DIndex.eq_def]

/-- 2D bounded-grid spatial median filter with odd window `(2 * m + 1) × (2 * m + 1)` (lines 225,
252), leaving boundary rows/columns unfiltered. -/
def grid2DMedianFilter {Nx Ny : ℕ} (m : ℕ) (u : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) :
    ℝ := gridMedianFilter (d := 2) ![Nx, Ny] ![m, m] (fun p ↦ u (p 0) (p 1)) (grid2DIndex i j)
lemma grid2DMedianFilter_def {Nx Ny : ℕ} (m : ℕ) (u : Fin Nx → Fin Ny → ℝ) :
    grid2DMedianFilter m u = fun i j ↦ gridMedianFilter (d := 2) ![Nx, Ny] ![m, m]
      (fun p ↦ u (p 0) (p 1)) (grid2DIndex i j) := by funext i j; rw [grid2DMedianFilter]
@[simp, grind =]
lemma grid2DMedianFilter_apply {Nx Ny : ℕ} (m : ℕ) (u : Fin Nx → Fin Ny → ℝ) (i : Fin Nx)
    (j : Fin Ny) : grid2DMedianFilter m u i j = gridMedianFilter (d := 2) ![Nx, Ny] ![m, m]
      (fun p ↦ u (p 0) (p 1)) (grid2DIndex i j) := by rw [grid2DMedianFilter]

theorem grid2DMedianFilter_boundary {Nx Ny : ℕ} (m : ℕ) (u : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) (hij : i.1 < m ∨ Nx ≤ i.1 + m ∨ j.1 < m ∨ Ny ≤ j.1 + m) :
    grid2DMedianFilter m u i j = u i j := by
  rw [grid2DMedianFilter_apply]
  have hnot : ¬ ∀ k : Fin 2, ![m, m] k ≤ (grid2DIndex i j k : ℕ) ∧
      (grid2DIndex i j k : ℕ) + ![m, m] k < ![Nx, Ny] k := fun hall ↦ by
    have h0 := hall 0; have h1 := hall 1
    simp only [grid2DIndex_zero, grid2DIndex_one] at h0 h1; dsimp at h0 h1; omega
  simpa only [grid2DIndex_zero, grid2DIndex_one] using
    gridMedianFilter_boundary ![Nx, Ny] ![m, m] (fun p ↦ u (p 0) (p 1)) (grid2DIndex i j) hnot
private def finPairEquiv2D (m : ℕ) :
    (Π k : Fin 2, Fin (2 * (![m, m] k) + 1)) ≃ Fin (2 * m + 1) × Fin (2 * m + 1) where
  toFun δ := (δ 0, δ 1)
  invFun p k := Fin.cast (by fin_cases k <;> rfl) (if k = 0 then p.1 else p.2)
  left_inv δ := by funext k; fin_cases k <;> exact Fin.ext rfl
  right_inv p := by ext <;> simp

theorem grid2DMedianFilter_eq_of_majority {Nx Ny : ℕ} (m : ℕ) (u : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) (hi : m ≤ i.1 ∧ i.1 + m < Nx) (hj : m ≤ j.1 ∧ j.1 + m < Ny)
    {c : ℝ} (hmaj : (2 * m + 1) ^ 2 / 2 < (Finset.univ.filter fun p : Fin (2 * m + 1) ×
      Fin (2 * m + 1) ↦ u ⟨i.1 + p.1.1 - m, by have := p.1.isLt; omega⟩
        ⟨j.1 + p.2.1 - m, by have := p.2.isLt; omega⟩ = c).card) :
    grid2DMedianFilter m u i j = c := by
  have hall : ∀ k : Fin 2, ![m, m] k ≤ (grid2DIndex i j k : ℕ) ∧
      (grid2DIndex i j k : ℕ) + ![m, m] k < ![Nx, Ny] k := fun k ↦ by fin_cases k <;> simpa
  rw [grid2DMedianFilter_apply, gridMedianFilter_interior ![Nx, Ny] ![m, m]
    (fun p ↦ u (p 0) (p 1)) (grid2DIndex i j) hall]
  refine hypercubeMedian_eq_of_majority ![m, m] _ ?_
  rw [Fin.prod_univ_two, show (2 * (![m, m] 0) + 1) * (2 * (![m, m] 1) + 1) = (2 * m + 1) ^ 2
    by simp; ring]
  refine lt_of_lt_of_eq hmaj (Finset.card_equiv (finPairEquiv2D m).symm fun p ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, finPairEquiv2D, Equiv.coe_fn_symm_mk,
    grid2DIndex_zero, grid2DIndex_one]
  apply iff_of_eq; congr 2
theorem two_mul_sq_add_one_lt_two_mul_add_one_sq {m : ℕ} (hm : 1 ≤ m) :
    2 * (m + 1) ^ 2 < (2 * m + 1) ^ 2 := by have : 1 ≤ m * m := Nat.mul_le_mul hm hm; nlinarith

/-- **2D Corner-Clipping Theorem (line 233)**: for `m ≥ 1`, an interior corner `(i₀, j₀)` of a
square pulse `[i₀, i₁] × [j₀, j₁]` has at most `(m + 1)^2` unit entries in its `(2 * m + 1)^2`
window, and since `2 * (m + 1)^2 < (2 * m + 1)^2`, `grid2DMedianFilter m` clips `u i₀ j₀ = 1`
down to `0`. -/
theorem grid2DMedianFilter_clips_square_corner {Nx Ny m : ℕ} (hm : 1 ≤ m)
    (i₀ i₁ : Fin Nx) (j₀ j₁ : Fin Ny) (hi : i₀ ≤ i₁) (hj : j₀ ≤ j₁)
    (hi₀ : m ≤ i₀.1 ∧ i₀.1 + m < Nx) (hj₀ : m ≤ j₀.1 ∧ j₀.1 + m < Ny) :
    let u : Fin Nx → Fin Ny → ℝ :=
      fun i j ↦ if i₀ ≤ i ∧ i ≤ i₁ ∧ j₀ ≤ j ∧ j ≤ j₁ then 1 else 0
    u i₀ j₀ = 1 ∧ (Finset.univ.filter fun p : Fin (2 * m + 1) × Fin (2 * m + 1) ↦
      u ⟨i₀.1 + p.1.1 - m, by have := p.1.isLt; omega⟩
        ⟨j₀.1 + p.2.1 - m, by have := p.2.isLt; omega⟩ = 1).card ≤ (m + 1) ^ 2 ∧
      2 * (m + 1) ^ 2 < (2 * m + 1) ^ 2 ∧ grid2DMedianFilter m u i₀ j₀ = 0 := by
  classical
  intro u
  let S1 : Finset (Fin (2 * m + 1)) := Finset.Ici ⟨m, by omega⟩
  have hS1 : S1.card = m + 1 := by simp [S1, Fin.card_Ici]; omega
  let win : Fin (2 * m + 1) × Fin (2 * m + 1) → ℝ := fun p ↦ u ⟨i₀.1 + p.1.1 - m, by
    have := p.1.isLt; omega⟩ ⟨j₀.1 + p.2.1 - m, by have := p.2.isLt; omega⟩
  have hsub : (Finset.univ.filter fun p ↦ win p = 1) ⊆ S1 ×ˢ S1 := fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, S1,
      Finset.mem_Ici, Fin.le_def] at hp ⊢
    dsimp only [win, u] at hp; split_ifs at hp with hcond
    · rcases hcond with ⟨h1, -, h3, -⟩; rw [Fin.le_def] at h1 h3
      exact ⟨by dsimp at h1 ⊢; omega, by dsimp at h3 ⊢; omega⟩
    · norm_num at hp
  have hcard1 : (Finset.univ.filter fun p ↦ win p = 1).card ≤ (m + 1) ^ 2 :=
    (Finset.card_le_card hsub).trans (by rw [Finset.card_product, hS1, sq])
  have hlt := two_mul_sq_add_one_lt_two_mul_add_one_sq hm
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * m + 1) × Fin (2 * m + 1)))) (p := fun p ↦ win p = 1)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hpart
  have hcard0 : (Finset.univ.filter fun p ↦ ¬ win p = 1).card ≤
      (Finset.univ.filter fun p : Fin (2 * m + 1) × Fin (2 * m + 1) ↦
        u ⟨i₀.1 + p.1.1 - m, by have := p.1.isLt; omega⟩
          ⟨j₀.1 + p.2.1 - m, by have := p.2.isLt; omega⟩ = 0).card :=
    Finset.card_le_card fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      dsimp only [win, u] at hp ⊢; split_ifs at hp ⊢ <;> first | contradiction | rfl
  rcases (⟨2 * m * (m + 1), by ring⟩ : Odd ((2 * m + 1) ^ 2)) with ⟨q, hq⟩
  exact ⟨by simp [u, hi, hj], hcard1, hlt,
    grid2DMedianFilter_eq_of_majority m u i₀ j₀ hi₀ hj₀ (by rw [hq] at hpart hlt ⊢; omega)⟩
theorem grid2DMedianFilter_removes_isolated_impulse {Nx Ny m : ℕ} (hm : 1 ≤ m)
    {i₀ : Fin Nx} {j₀ : Fin Ny} (hi₀ : m ≤ i₀.1 ∧ i₀.1 + m < Nx)
    (hj₀ : m ≤ j₀.1 ∧ j₀.1 + m < Ny) (c A : ℝ) (i : Fin Nx) (j : Fin Ny) :
    grid2DMedianFilter m (fun a b ↦ if (a, b) = (i₀, j₀) then c + A else c) i j = c := by
  let u : Fin Nx → Fin Ny → ℝ := fun a b ↦ if (a, b) = (i₀, j₀) then c + A else c
  rw [grid2DMedianFilter_apply]
  have hfn : (fun p : Π k : Fin 2, Fin (![Nx, Ny] k) ↦ u (p 0) (p 1)) =
      fun p ↦ if p = grid2DIndex i₀ j₀ then c + A else c := by
    classical
    ext p; dsimp only [u]; split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (funext fun k ↦ by
        fin_cases k <;> [simpa using (Prod.ext_iff.mp h1).1; simpa using (Prod.ext_iff.mp h1).2]))
    · exact False.elim (h1 (by subst h2; simp))
    · rfl
  have hp₀ : ∀ k : Fin 2, ![m, m] k ≤ (grid2DIndex i₀ j₀ k : ℕ) ∧
      (grid2DIndex i₀ j₀ k : ℕ) + ![m, m] k < ![Nx, Ny] k := fun k ↦ by fin_cases k <;> simpa
  rw [hfn]; exact gridMedianFilter_removes_isolated_impulse _ _ ⟨0, hm⟩ hp₀ c A _

/-- **Corner-preserving characteristic-masked 2D median filter** (Section 3.3 line 233;
Section 4.1 lines 252, 265): leaves `u i j` unfiltered inside radius `ρ` of tracked corners. -/
def cornerPreserving2DMedianFilter {ι : Type*} {Nx Ny : ℕ} (m : ℕ) (corners : ι → ℝ × ℝ)
    (ρ : ℝ) (coord : Fin Nx → Fin Ny → ℝ × ℝ) (u : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ :=
  @ite ℝ (∃ c : ι, ((coord i j).1 - (corners c).1) ^ 2 +
    ((coord i j).2 - (corners c).2) ^ 2 ≤ ρ ^ 2) (Classical.propDecidable _)
    (u i j) (grid2DMedianFilter m u i j)
lemma cornerPreserving2DMedianFilter_def {ι : Type*} {Nx Ny : ℕ} (m : ℕ)
    (corners : ι → ℝ × ℝ) (ρ : ℝ) (coord : Fin Nx → Fin Ny → ℝ × ℝ) (u : Fin Nx → Fin Ny → ℝ) :
    cornerPreserving2DMedianFilter m corners ρ coord u = fun i j ↦
      @ite ℝ (∃ c : ι, ((coord i j).1 - (corners c).1) ^ 2 +
        ((coord i j).2 - (corners c).2) ^ 2 ≤ ρ ^ 2) (Classical.propDecidable _)
        (u i j) (grid2DMedianFilter m u i j) := by
  funext i j; rw [cornerPreserving2DMedianFilter]
@[simp, grind =]
lemma cornerPreserving2DMedianFilter_apply {ι : Type*} {Nx Ny : ℕ} (m : ℕ)
    (corners : ι → ℝ × ℝ) (ρ : ℝ) (coord : Fin Nx → Fin Ny → ℝ × ℝ) (u : Fin Nx → Fin Ny → ℝ)
    (i : Fin Nx) (j : Fin Ny) : cornerPreserving2DMedianFilter m corners ρ coord u i j =
      @ite ℝ (∃ c : ι, ((coord i j).1 - (corners c).1) ^ 2 +
        ((coord i j).2 - (corners c).2) ^ 2 ≤ ρ ^ 2) (Classical.propDecidable _)
        (u i j) (grid2DMedianFilter m u i j) := by
  rw [cornerPreserving2DMedianFilter]
theorem cornerPreserving2DMedianFilter_preserves_masked {ι : Type*} {Nx Ny : ℕ} (m : ℕ)
    (corners : ι → ℝ × ℝ) (ρ : ℝ) (coord : Fin Nx → Fin Ny → ℝ × ℝ)
    (u : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) (hmask : ∃ c : ι,
      ((coord i j).1 - (corners c).1) ^ 2 + ((coord i j).2 - (corners c).2) ^ 2 ≤ ρ ^ 2) :
    cornerPreserving2DMedianFilter m corners ρ coord u i j = u i j := by
  rw [cornerPreserving2DMedianFilter_apply]; split_ifs; rfl
theorem cornerPreserving2DMedianFilter_at_corner {ι : Type*} {Nx Ny : ℕ} (m : ℕ)
    (corners : ι → ℝ × ℝ) {ρ : ℝ} (_ : 0 ≤ ρ) (coord : Fin Nx → Fin Ny → ℝ × ℝ)
    (u : Fin Nx → Fin Ny → ℝ) (i : Fin Nx) (j : Fin Ny) {c : ι} (hpt : coord i j = corners c) :
    cornerPreserving2DMedianFilter m corners ρ coord u i j = u i j :=
  cornerPreserving2DMedianFilter_preserves_masked m corners ρ coord u i j
    ⟨c, by rw [hpt, sub_self, sub_self]; simp [sq_nonneg ρ]⟩

/-- **Unmasked isolated impulse removal (line 233)**: outside the corner masks, an isolated
interior impulse `c₀ + A` on a constant field `c₀` is completely eliminated to `c₀`. -/
theorem cornerPreserving2DMedianFilter_removes_unmasked_impulse {ι : Type*} {Nx Ny m : ℕ}
    (hm : 1 ≤ m) (corners : ι → ℝ × ℝ) (ρ : ℝ) (coord : Fin Nx → Fin Ny → ℝ × ℝ)
    {i₀ : Fin Nx} {j₀ : Fin Ny} (hi₀ : m ≤ i₀.1 ∧ i₀.1 + m < Nx)
    (hj₀ : m ≤ j₀.1 ∧ j₀.1 + m < Ny) (hunmask₀ : ∀ c : ι,
      ρ ^ 2 < ((coord i₀ j₀).1 - (corners c).1) ^ 2 + ((coord i₀ j₀).2 - (corners c).2) ^ 2)
    (c₀ A : ℝ) (i : Fin Nx) (j : Fin Ny) :
    cornerPreserving2DMedianFilter m corners ρ coord
      (fun a b ↦ if (a, b) = (i₀, j₀) then c₀ + A else c₀) i j = c₀ := by
  rw [cornerPreserving2DMedianFilter_apply]; split_ifs with hmask hxy
  · rcases hmask with ⟨c, _⟩; rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩; linarith [hunmask₀ c]
  · rfl
  · exact grid2DMedianFilter_removes_isolated_impulse hm hi₀ hj₀ c₀ A i j
private lemma sq_dist_nat_le_quarter {x y a b : ℕ}
    (h : ((x : ℝ) - a) ^ 2 + ((y : ℝ) - b) ^ 2 ≤ (0.5 : ℝ) ^ 2) : x = a ∧ y = b := by
  by_contra hnot; rw [not_and_or] at hnot
  have hsq : ∀ u v : ℕ, u ≠ v → (1 : ℝ) ≤ ((u : ℝ) - v) ^ 2 := fun u v huv ↦ by
    rcases lt_or_gt_of_ne huv with hlt | hgt <;>
      [nlinarith [(by exact_mod_cast hlt : (u : ℝ) + 1 ≤ v)];
       nlinarith [(by exact_mod_cast hgt : (v : ℝ) + 1 ≤ u)]]
  rcases hnot with h1 | h1
  · linarith [le_add_of_le_of_nonneg (hsq x a h1) (sq_nonneg ((y : ℝ) - b))]
  · linarith [le_add_of_nonneg_of_le (sq_nonneg ((x : ℝ) - a)) (hsq y b h1)]
private lemma fin7_maxAbsError_eq {u v : Fin 7 → Fin 7 → ℝ} {M : ℝ}
    (hub : ∀ i j, |u i j - v i j| ≤ M) (i₀ j₀ : Fin 7) (hat : |u i₀ j₀ - v i₀ j₀| = M) :
    NeuralNetwork.maxAbsError (Function.uncurry u) (Function.uncurry v) = M := by
  refine le_antisymm ?_ ?_
  · rw [NeuralNetwork.maxAbsError_le_iff]; rintro ⟨pi, pj⟩; exact hub pi pj
  · have h := NeuralNetwork.abs_sub_le_maxAbsError (Function.uncurry u) (Function.uncurry v)
      (i₀, j₀)
    change |u i₀ j₀ - v i₀ j₀| ≤ _ at h; linarith
private lemma fin7_rmse_sq_eq {u v : Fin 7 → Fin 7 → ℝ} {S : ℝ}
    (hsum : (∑ i : Fin 7, ∑ j : Fin 7, (u i j - v i j) ^ 2) = S) :
    NeuralNetwork.overallRootMeanSquareError u v ^ 2 = S / 49 := by
  have hS : 0 ≤ S := hsum ▸ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [NeuralNetwork.overallRootMeanSquareError_eq_sqrt_double_sum, hsum, Fintype.card_fin,
    Real.sq_sqrt (by positivity)]; norm_num

/-- **Concrete `7 × 7` 2D benchmark witness (lines 233, 252, 265, 274)**:
On a `7 × 7` grid (`m = 1`) with square pulse `u_exact` on `[2, 4] × [2, 4]` and an off-corner
spike (`+2` at `(3, 3)`), `u_raw` has `(L^∞, L^2²) = (2, 4/49)` and `grid2DMedianFilter 1 u_raw`
clips all 4 corners leaving `(1, 4/49)`, whereas `cornerPreserving2DMedianFilter` achieves `(0, 0)`.
-/
theorem exists_cornerPreserving_beats_raw_and_regular_witness :
    let u_exact : Fin 7 → Fin 7 → ℝ :=
      fun i j ↦ if 2 ≤ i.1 ∧ i.1 ≤ 4 ∧ 2 ≤ j.1 ∧ j.1 ≤ 4 then 1 else 0
    let u_raw : Fin 7 → Fin 7 → ℝ := fun i j ↦ if (i, j) = (3, 3) then 3 else u_exact i j
    let corners : Fin 4 → ℝ × ℝ := ![(2, 2), (2, 4), (4, 2), (4, 4)]
    let coord : Fin 7 → Fin 7 → ℝ × ℝ := fun i j ↦ ((i.1 : ℝ), (j.1 : ℝ))
    let u_reg := grid2DMedianFilter 1 u_raw
    let u_cp := cornerPreserving2DMedianFilter 1 corners 0.5 coord u_raw
    NeuralNetwork.maxAbsError (Function.uncurry u_raw) (Function.uncurry u_exact) = 2 ∧
      NeuralNetwork.overallRootMeanSquareError u_raw u_exact ^ 2 = 4 / 49 ∧
      NeuralNetwork.maxAbsError (Function.uncurry u_reg) (Function.uncurry u_exact) = 1 ∧
      NeuralNetwork.overallRootMeanSquareError u_reg u_exact ^ 2 = 4 / 49 ∧
      NeuralNetwork.maxAbsError (Function.uncurry u_cp) (Function.uncurry u_exact) = 0 ∧
      NeuralNetwork.overallRootMeanSquareError u_cp u_exact ^ 2 = 0 ∧
      NeuralNetwork.maxAbsError (Function.uncurry u_cp) (Function.uncurry u_exact) <
        NeuralNetwork.maxAbsError (Function.uncurry u_reg) (Function.uncurry u_exact) ∧
      NeuralNetwork.overallRootMeanSquareError u_cp u_exact ^ 2 <
        NeuralNetwork.overallRootMeanSquareError u_reg u_exact ^ 2 ∧
      NeuralNetwork.maxAbsError (Function.uncurry u_cp) (Function.uncurry u_exact) <
        NeuralNetwork.maxAbsError (Function.uncurry u_raw) (Function.uncurry u_exact) ∧
      NeuralNetwork.overallRootMeanSquareError u_cp u_exact ^ 2 <
        NeuralNetwork.overallRootMeanSquareError u_raw u_exact ^ 2 := by
  intro u_exact u_raw corners coord u_reg u_cp
  let u_exactN : Fin 7 → Fin 7 → ℕ := fun i j ↦ if 2 ≤ i.1 ∧ i.1 ≤ 4 ∧ 2 ≤ j.1 ∧ j.1 ≤ 4 then 1
    else 0
  let u_rawN : Fin 7 → Fin 7 → ℕ := fun i j ↦ if i.1 = 3 ∧ j.1 = 3 then 3 else u_exactN i j
  let isCorner : Fin 7 → Fin 7 → Bool :=
    fun i j ↦ decide ((i.1 = 2 ∨ i.1 = 4) ∧ (j.1 = 2 ∨ j.1 = 4))
  let u_regN : Fin 7 → Fin 7 → ℕ := fun i j ↦ if isCorner i j = true then 0 else u_exactN i j
  have hu_raw_cast : ∀ i j : Fin 7, u_raw i j = (u_rawN i j : ℝ) := fun i j ↦ by
    dsimp [u_raw, u_exact, u_rawN, u_exactN]
    have hiff : (i, j) = (3, 3) ↔ i.1 = 3 ∧ j.1 = 3 := by
      rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]; rfl
    split_ifs <;> simp_all
  have hmask_iff : ∀ i j : Fin 7, (∃ c : Fin 4, ((coord i j).1 - (corners c).1) ^ 2 +
      ((coord i j).2 - (corners c).2) ^ 2 ≤ (0.5 : ℝ) ^ 2) ↔ isCorner i j = true := fun i j ↦ by
    constructor
    · rintro ⟨c, hc⟩; simp only [isCorner, decide_eq_true_eq]
      fin_cases c
      all_goals dsimp only [coord, corners] at hc
      all_goals obtain ⟨h1, h2⟩ := sq_dist_nat_le_quarter hc
      all_goals simp [h1, h2]
    · intro hc; simp only [isCorner, decide_eq_true_eq] at hc
      rcases hc with ⟨hi | hi, hj | hj⟩ <;> [exact ⟨0, by norm_num [coord, corners, hi, hj]⟩;
        exact ⟨1, by norm_num [coord, corners, hi, hj]⟩;
        exact ⟨2, by norm_num [coord, corners, hi, hj]⟩;
        exact ⟨3, by norm_num [coord, corners, hi, hj]⟩]
  have hmajN : ∀ (i j : Fin 7) (hi : 1 ≤ i.1 ∧ i.1 + 1 < 7) (hj : 1 ≤ j.1 ∧ j.1 + 1 < 7),
      4 < (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ u_rawN ⟨i.1 + p.1.1 - 1, by
        have := p.1.isLt; omega⟩ ⟨j.1 + p.2.1 - 1, by have := p.2.isLt; omega⟩ =
        u_regN i j).card := by decide
  have hreg_val : ∀ i j : Fin 7, u_reg i j = (u_regN i j : ℝ) := fun i j ↦ by
    by_cases hbd : i.1 < 1 ∨ 7 ≤ i.1 + 1 ∨ j.1 < 1 ∨ 7 ≤ j.1 + 1
    · have hbdN : u_rawN i j = u_regN i j := by
        dsimp [u_rawN, u_regN, u_exactN]; simp only [isCorner, decide_eq_true_eq]
        split_ifs <;> omega
      rw [show u_reg i j = grid2DMedianFilter 1 u_raw i j from rfl,
        grid2DMedianFilter_boundary 1 u_raw i j hbd, hu_raw_cast, hbdN]
    · have hi : 1 ≤ i.1 ∧ i.1 + 1 < 7 := by omega
      have hj : 1 ≤ j.1 ∧ j.1 + 1 < 7 := by omega
      exact grid2DMedianFilter_eq_of_majority 1 u_raw i j hi hj
        (lt_of_lt_of_le (hmajN i j hi hj) (Finset.card_le_card fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; rw [hu_raw_cast, hp]))
  have hraw_diff : ∀ i j : Fin 7,
      u_raw i j - u_exact i j = if i = 3 ∧ j = 3 then 2 else 0 := fun i j ↦ by
    dsimp only [u_raw]; have hiff : (i, j) = (3, 3) ↔ i = 3 ∧ j = 3 := Prod.ext_iff
    split_ifs with h1 h2 h2
    · rw [h2.1, h2.2]; simp [u_exact]; norm_num
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · ring
  have hreg_diff : ∀ i j : Fin 7,
      u_reg i j - u_exact i j = if isCorner i j = true then -1 else 0 := fun i j ↦ by
    rw [hreg_val]; by_cases hc : isCorner i j = true
    · have hc' := hc; simp only [isCorner, decide_eq_true_eq] at hc'
      simp [u_regN, u_exact, hc, show 2 ≤ i.1 ∧ i.1 ≤ 4 ∧ 2 ≤ j.1 ∧ j.1 ≤ 4 by omega]
    · dsimp [u_regN, u_exactN, u_exact]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]; split_ifs <;> simp
  have hcp_eq : u_cp = u_exact := by
    ext i j; dsimp only [u_cp]; rw [cornerPreserving2DMedianFilter_apply]; split_ifs with hmask
    · have hc := (hmask_iff i j).mp hmask
      have hne33 : (i, j) ≠ (3, 3) := fun h ↦ by
        simp only [isCorner, decide_eq_true_eq] at hc
        have := congrArg (fun q ↦ q.1.1) h; dsimp at this; omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne33
    · change u_reg i j = u_exact i j
      rw [← sub_eq_zero, hreg_diff, ite_eq_right_iff.mpr fun h ↦ absurd h (mt (hmask_iff i j).mpr
        hmask)]
  have hraw_linf := fin7_maxAbsError_eq (u := u_raw) (v := u_exact) (M := 2)
    (fun i j ↦ by rw [hraw_diff]; split_ifs <;> norm_num) 3 3 (by rw [hraw_diff]; norm_num)
  have hraw_l2 := fin7_rmse_sq_eq (u := u_raw) (v := u_exact) (S := 4) (by
    simp_rw [show ∀ i j : Fin 7, (u_raw i j - u_exact i j) ^ 2 =
      if i = 3 ∧ j = 3 then (4 : ℝ) else 0 from fun i j ↦ by rw [hraw_diff]; split_ifs <;> norm_num,
      Fin.sum_univ_seven]; norm_num)
  have hreg_linf := fin7_maxAbsError_eq (u := u_reg) (v := u_exact) (M := 1)
    (fun i j ↦ by rw [hreg_diff]; split_ifs <;> norm_num) 2 2
    (by rw [hreg_diff]; norm_num [isCorner])
  have hreg_l2 := fin7_rmse_sq_eq (u := u_reg) (v := u_exact) (S := 4) (by
    simp_rw [show ∀ i j : Fin 7, (u_reg i j - u_exact i j) ^ 2 =
      if isCorner i j = true then (1 : ℝ) else 0 from fun i j ↦ by
        rw [hreg_diff]; split_ifs <;> norm_num, Fin.sum_univ_seven, isCorner]; norm_num)
  have hcp_linf : NeuralNetwork.maxAbsError (Function.uncurry u_cp) (Function.uncurry u_exact) =
      0 := by rw [hcp_eq, NeuralNetwork.maxAbsError_self]
  have hcp_l2 : NeuralNetwork.overallRootMeanSquareError u_cp u_exact ^ 2 = 0 := by
    rw [hcp_eq, NeuralNetwork.overallRootMeanSquareError_self]; norm_num
  refine ⟨hraw_linf, hraw_l2, hreg_linf, hreg_l2, hcp_linf, hcp_l2, ?_, ?_, ?_, ?_⟩ <;> linarith

end Median2DAndCornerPreserving
end Papers.arxiv_2601_20978
