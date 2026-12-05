module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Fulton, Christopher Fulton, Arvind
   Sharma, Aleksandar Tomic, "Retrospective Orthogonal Design: Response-Surface Reconstruction
   from Observational Data", arXiv:2607.26219 (v1), https://arxiv.org/abs/2607.26219v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexTriangulation.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2607_26219.Defs
public import Papers.arxiv_2607_26219.ScaleAndCompletion

/-!
# Retrospective Orthogonal Design: Freudenthal–Kuhn Hypercube Interpolation

This module formalizes Step 7 of the Retrospective Orthogonal Design (ROD) pipeline from Lawrence
V. Fulton, Christopher P. Fulton, Arvind Sharma, and Aleksandar Tomić, *Retrospective Orthogonal
Design: Response-Surface Reconstruction from Observational Data* (`arXiv:2607.26219v1`) under
standard Lean axioms:

* **Simplex interpolation**: `simplexInterp`, `freudenthalBarycentric`, vertex exactness,
  constant preservation, min-max bounds, and affine reproduction.
* **Global hypercube and lattice interpolation**: `freudenthalVertex`, permutation-invariant Lovász
  corner weights (`cubeCornerWeight`), `unitCubeCubeInterp`, fast `Tuple.sortDesc` evaluation
  (`unitCubeEvalFast`), multi-cell boundary-glued `latticeCubeInterp`, scaled `rodCubeInterp`,
  `LipschitzOnWith` and `ContinuousOn` regularity via
  `FiniteElement.lipschitzOnWith_of_finite_closed_cover`, and explicit weight matrices
  (`latticeCubeEvalMatrix`, `rodCubeEvalMatrix`).

## Source correspondence

* `arXiv:2607.26219v1`, Section 2 (`\label{sec-meth}`, Step 7).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix NNReal

namespace Papers.arxiv_2607_26219

/-! ### Step 7: Freudenthal–Kuhn Piecewise-Affine Hypercube Interpolation -/

section FreudenthalInterpolation

/-- Barycentric simplex interpolation over `Fin (k + 1)` vertices. -/
noncomputable def simplexInterp {k : ℕ} (lam yVertex : Fin (k + 1) → ℝ) : ℝ :=
  ∑ r : Fin (k + 1), lam r * yVertex r

theorem simplexInterp_def {k : ℕ} (lam yVertex : Fin (k + 1) → ℝ) :
    simplexInterp lam yVertex = ∑ r : Fin (k + 1), lam r * yVertex r := by rfl

@[simp, grind =] theorem simplexInterp_single {k : ℕ} (r : Fin (k + 1))
    (yVertex : Fin (k + 1) → ℝ) : simplexInterp (Pi.single r 1) yVertex = yVertex r := by
  rw [simplexInterp_def, Fintype.sum_eq_single r] <;> simp +contextual [Pi.single_eq_of_ne]

theorem simplexInterp_const {k : ℕ} (lam : Fin (k + 1) → ℝ) (c : ℝ)
    (hsum : ∑ r : Fin (k + 1), lam r = 1) : simplexInterp lam (fun _ ↦ c) = c := by
  rw [simplexInterp_def, ← Finset.sum_mul, hsum, one_mul]

theorem le_simplexInterp {k : ℕ} (lam yVertex : Fin (k + 1) → ℝ) (m : ℝ) (hnn : ∀ r, 0 ≤ lam r)
    (hsum : ∑ r, lam r = 1) (hm : ∀ r, m ≤ yVertex r) : m ≤ simplexInterp lam yVertex := by
  calc m = ∑ r : Fin (k + 1), lam r * m := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ simplexInterp lam yVertex :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hm r) (hnn r)

theorem simplexInterp_le {k : ℕ} (lam yVertex : Fin (k + 1) → ℝ) (M : ℝ) (hnn : ∀ r, 0 ≤ lam r)
    (hsum : ∑ r, lam r = 1) (hM : ∀ r, yVertex r ≤ M) : simplexInterp lam yVertex ≤ M := by
  calc simplexInterp lam yVertex ≤ ∑ r : Fin (k + 1), lam r * M :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hM r) (hnn r)
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

theorem simplexInterp_affine {k : ℕ} (lam : Fin (k + 1) → ℝ) (v : Fin (k + 1) → Fin k → ℝ)
    (x : Fin k → ℝ) (a0 : ℝ) (a : Fin k → ℝ) (hsum : ∑ r : Fin (k + 1), lam r = 1)
    (hbary : ∀ j : Fin k, ∑ r : Fin (k + 1), lam r * v r j = x j) :
    simplexInterp lam (fun r ↦ a0 + ∑ j : Fin k, a j * v r j) = a0 + ∑ j : Fin k, a j * x j := by
  rw [simplexInterp_def]; simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum,
    one_mul, Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hbary j, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring

private def freudenthalCoord {k : ℕ} (x : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) (i : ℕ) : ℝ :=
  if i = 0 then 1 else if h : i - 1 < k then x (σ ⟨i - 1, h⟩) else 0

/-- Freudenthal–Kuhn barycentric coordinates on `[0, 1]^k` ordered by permutation `σ`. -/
def freudenthalBarycentric {k : ℕ} (x : Fin k → ℝ) (σ : Equiv.Perm (Fin k))
    (r : Fin (k + 1)) : ℝ := freudenthalCoord x σ r.val - freudenthalCoord x σ (r.val + 1)

theorem freudenthalBarycentric_def {k : ℕ} (x : Fin k → ℝ) (σ : Equiv.Perm (Fin k))
    (r : Fin (k + 1)) : freudenthalBarycentric x σ r =
      (if r.val = 0 then 1 else if h : r.val - 1 < k then x (σ ⟨r.val - 1, h⟩) else 0) -
        (if h : r.val < k then x (σ ⟨r.val, h⟩) else 0) := by
  simp [freudenthalBarycentric, freudenthalCoord]

@[simp, grind =] theorem sum_freudenthalBarycentric {k : ℕ} (x : Fin k → ℝ)
    (σ : Equiv.Perm (Fin k)) : ∑ r : Fin (k + 1), freudenthalBarycentric x σ r = 1 := by
  change ∑ r : Fin (k + 1), (freudenthalCoord x σ r.val - freudenthalCoord x σ (r.val + 1)) = 1
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ freudenthalCoord x σ i - freudenthalCoord x σ (i + 1)),
    Finset.sum_range_sub' (freudenthalCoord x σ) (k + 1)]; simp [freudenthalCoord]

theorem freudenthalBarycentric_nonneg {k : ℕ} (x : Fin k → ℝ) (σ : Equiv.Perm (Fin k))
    (h1 : ∀ j : Fin k, x (σ j) ≤ 1) (h0 : ∀ j : Fin k, 0 ≤ x (σ j))
    (hdesc : ∀ i j : Fin k, i ≤ j → x (σ j) ≤ x (σ i)) (r : Fin (k + 1)) :
    0 ≤ freudenthalBarycentric x σ r := by
  rw [freudenthalBarycentric_def, sub_nonneg]; by_cases hr0 : r.val = 0
  · by_cases hk : 0 < k <;> simp [hr0, hk, h1]
  · have hr1 : r.val - 1 < k := by omega
    by_cases hrk : r.val < k <;> simp only [hr0, hr1, hrk, ↓reduceIte, ↓reduceDIte]
    · exact hdesc ⟨r.val - 1, hr1⟩ ⟨r.val, hrk⟩ (Fin.mk_le_mk.mpr (Nat.sub_le r.val 1))
    · exact h0 ⟨r.val - 1, hr1⟩

private theorem card_fin_lt {k m : ℕ} (hm : m ≤ k) :
    (Finset.univ.filter fun i : Fin k ↦ i.val < m).card = m := by
  let emb : Fin m ↪ Fin k := ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩,
    fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  rw [show (Finset.univ.filter fun i : Fin k ↦ i.val < m) =
      (Finset.univ : Finset (Fin m)).map emb by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩,
    Finset.card_map, Finset.card_fin]

private theorem fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

/-- The `r`-th unit-cube vertex of the Freudenthal simplex ordered by `σ`. -/
def freudenthalVertex {k : ℕ} (σ : Equiv.Perm (Fin k)) (r : Fin (k + 1)) : Fin k → Fin 2 :=
  fun j ↦ if (σ.symm j).val < r.val then 1 else 0

theorem freudenthalVertex_def {k : ℕ} (σ : Equiv.Perm (Fin k)) (r : Fin (k + 1)) :
    freudenthalVertex σ r = fun j ↦ if (σ.symm j).val < r.val then 1 else 0 := by rfl

@[simp, grind =] theorem freudenthalVertex_apply {k : ℕ} (σ : Equiv.Perm (Fin k))
    (r : Fin (k + 1)) (j : Fin k) :
    freudenthalVertex σ r j = if (σ.symm j).val < r.val then 1 else 0 := by rfl

theorem freudenthalVertex_injective {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Function.Injective (freudenthalVertex σ) := by
  intro r₁ r₂ h
  have hsum (r : Fin (k + 1)) :
      (Finset.univ.filter fun j : Fin k ↦ freudenthalVertex σ r j = 1).card = r.val := by
    rw [show (Finset.univ.filter fun j : Fin k ↦ freudenthalVertex σ r j = 1) =
        (Finset.univ.filter fun i : Fin k ↦ i.val < r.val).map σ.toEmbedding by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, freudenthalVertex_apply,
        Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun h1 ↦ ⟨σ.symm j, by by_contra hn; simp [hn] at h1, Equiv.apply_symm_apply σ j⟩,
        fun ⟨i, hi, heq⟩ ↦ by simp [← heq, hi]⟩,
      Finset.card_map, card_fin_lt (Nat.le_of_lt_succ r.isLt)]
  have he := congrArg (fun v ↦ (Finset.univ.filter fun j : Fin k ↦ v j = 1).card) h
  rw [hsum r₁, hsum r₂] at he; exact Fin.ext he

private noncomputable def cubeUpper {k : ℕ} (x : Fin k → ℝ) (v : Fin k → Fin 2) : ℝ :=
  Finset.min' (insert (1 : ℝ) (Finset.image x (Finset.univ.filter fun j ↦ v j = 1)))
    (Finset.insert_nonempty _ _)

private noncomputable def cubeLower {k : ℕ} (x : Fin k → ℝ) (v : Fin k → Fin 2) : ℝ :=
  Finset.max' (insert (0 : ℝ) (Finset.image x (Finset.univ.filter fun j ↦ v j = 0)))
    (Finset.insert_nonempty _ _)

private theorem cubeUpper_le_one {k : ℕ} (x : Fin k → ℝ) (v : Fin k → Fin 2) :
    cubeUpper x v ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)

private theorem zero_le_cubeLower {k : ℕ} (x : Fin k → ℝ) (v : Fin k → Fin 2) :
    0 ≤ cubeLower x v := Finset.le_max' _ _ (Finset.mem_insert_self _ _)

private theorem cubeUpper_le_of_mem {k : ℕ} (x : Fin k → ℝ) {v : Fin k → Fin 2} {j : Fin k}
    (hj : v j = 1) : cubeUpper x v ≤ x j := Finset.min'_le _ _ (Finset.mem_insert_of_mem
  (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))

private theorem le_cubeLower_of_mem {k : ℕ} (x : Fin k → ℝ) {v : Fin k → Fin 2} {j : Fin k}
    (hj : v j = 0) : x j ≤ cubeLower x v := Finset.le_max' _ _ (Finset.mem_insert_of_mem
  (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))

private theorem le_cubeUpper {k : ℕ} (x : Fin k → ℝ) (v : Fin k → Fin 2) {c : ℝ} (hc1 : c ≤ 1)
    (hc : ∀ j : Fin k, v j = 1 → c ≤ x j) : c ≤ cubeUpper x v :=
  Finset.le_min' _ _ _ fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | himg; · exact hc1
    · rcases Finset.mem_image.mp himg with ⟨j, hj, rfl⟩; exact hc j (Finset.mem_filter.mp hj).2

private theorem cubeLower_le {k : ℕ} (x : Fin k → ℝ) (v : Fin k → Fin 2) {c : ℝ} (h0c : 0 ≤ c)
    (hc : ∀ j : Fin k, v j = 0 → x j ≤ c) : cubeLower x v ≤ c :=
  Finset.max'_le _ _ _ fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | himg; · exact h0c
    · rcases Finset.mem_image.mp himg with ⟨j, hj, rfl⟩; exact hc j (Finset.mem_filter.mp hj).2

private theorem cubeUpper_mem {k : ℕ} (x : Fin k → ℝ) (v : Fin k → Fin 2) :
    cubeUpper x v = 1 ∨ ∃ j : Fin k, v j = 1 ∧ cubeUpper x v = x j := by
  rcases Finset.mem_insert.mp (Finset.min'_mem _ (Finset.insert_nonempty (1 : ℝ) _)) with
    h1 | himg; · exact Or.inl h1
  · rcases Finset.mem_image.mp himg with ⟨j, hj, hx⟩
    exact Or.inr ⟨j, (Finset.mem_filter.mp hj).2, hx.symm⟩

private theorem cubeLower_mem {k : ℕ} (x : Fin k → ℝ) (v : Fin k → Fin 2) :
    cubeLower x v = 0 ∨ ∃ j : Fin k, v j = 0 ∧ cubeLower x v = x j := by
  rcases Finset.mem_insert.mp (Finset.max'_mem _ (Finset.insert_nonempty (0 : ℝ) _)) with
    h0 | himg; · exact Or.inl h0
  · rcases Finset.mem_image.mp himg with ⟨j, hj, hx⟩
    exact Or.inr ⟨j, (Finset.mem_filter.mp hj).2, hx.symm⟩

/-- Permutation-invariant Lovász / Kuhn barycentric corner weight on `[0, 1]^k`. -/
noncomputable def cubeCornerWeight {k : ℕ} (x : Fin k → ℝ) (v : Fin k → Fin 2) : ℝ :=
  max 0 (cubeUpper x v - cubeLower x v)

theorem cubeCornerWeight_def {k : ℕ} (x : Fin k → ℝ) (v : Fin k → Fin 2) :
    cubeCornerWeight x v = max 0
      (Finset.min' (insert (1 : ℝ) (Finset.image x (Finset.univ.filter fun j ↦ v j = 1)))
        (Finset.insert_nonempty _ _) -
       Finset.max' (insert (0 : ℝ) (Finset.image x (Finset.univ.filter fun j ↦ v j = 0)))
        (Finset.insert_nonempty _ _)) := by rfl

theorem cubeCornerWeight_nonneg {k : ℕ} (x : Fin k → ℝ) (v : Fin k → Fin 2) :
    0 ≤ cubeCornerWeight x v := le_max_left _ _

theorem abs_cubeCornerWeight_sub_le {k : ℕ} (x y : Fin k → ℝ) (v : Fin k → Fin 2) :
    |cubeCornerWeight x v - cubeCornerWeight y v| ≤ 2 * ‖x - y‖ := by
  have hc (a b : Fin k → ℝ) (j : Fin k) : |a j - b j| ≤ ‖a - b‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (a - b) j
  have hu (a b : Fin k → ℝ) : cubeUpper a v ≤ cubeUpper b v + ‖a - b‖ := by
    rcases cubeUpper_mem b v with h1 | ⟨j, hj, _⟩
    · rw [h1]; linarith [cubeUpper_le_one a v, norm_nonneg (a - b)]
    · linarith [cubeUpper_le_of_mem a hj, (abs_le.mp (hc a b j)).2]
  have hl (a b : Fin k → ℝ) : cubeLower a v ≤ cubeLower b v + ‖a - b‖ := by
    rcases cubeLower_mem a v with h0 | ⟨j, hj, _⟩
    · rw [h0]; linarith [zero_le_cubeLower b v, norm_nonneg (a - b)]
    · linarith [le_cubeLower_of_mem b hj, (abs_le.mp (hc a b j)).2]
  have hup : |cubeUpper x v - cubeUpper y v| ≤ ‖x - y‖ := abs_le.mpr
    ⟨by have h := hu y x; rw [norm_sub_rev] at h; linarith, by linarith [hu x y]⟩
  have hlo : |cubeLower x v - cubeLower y v| ≤ ‖x - y‖ := abs_le.mpr
    ⟨by have h := hl y x; rw [norm_sub_rev] at h; linarith, by linarith [hl x y]⟩
  have hb := abs_le.mp <| calc |(cubeUpper x v - cubeLower x v) - (cubeUpper y v - cubeLower y v)|
      = |(cubeUpper x v - cubeUpper y v) + (cubeLower y v - cubeLower x v)| := by ring_nf
    _ ≤ |cubeUpper x v - cubeUpper y v| + |cubeLower y v - cubeLower x v| := abs_add_le _ _
    _ ≤ 2 * ‖x - y‖ := by
      rw [abs_sub_comm (cubeLower y v)]; linarith [abs_le.mp hup, abs_le.mp hlo]
  rw [cubeCornerWeight, cubeCornerWeight, abs_le]
  rcases le_total 0 (cubeUpper x v - cubeLower x v) with hx | hx <;>
    rcases le_total 0 (cubeUpper y v - cubeLower y v) with hy | hy <;>
    simp only [max_eq_right, max_eq_left, hx, hy] <;>
    exact ⟨by linarith [norm_nonneg (x - y)], by linarith [norm_nonneg (x - y)]⟩

theorem cubeCornerWeight_freudenthalVertex {k : ℕ} {x : Fin k → ℝ}
    (hx : ∀ j : Fin k, x j ∈ Set.Icc (0 : ℝ) 1) {σ : Equiv.Perm (Fin k)}
    (hdesc : Antitone (x ∘ σ)) (r : Fin (k + 1)) :
    cubeCornerWeight x (freudenthalVertex σ r) = freudenthalBarycentric x σ r := by
  have hup : cubeUpper x (freudenthalVertex σ r) = freudenthalCoord x σ r.val := by
    by_cases hr0 : r.val = 0
    · simp only [freudenthalCoord, hr0, ↓reduceIte]
      exact le_antisymm (cubeUpper_le_one x _) (le_cubeUpper x _ le_rfl fun j hj ↦ by
        simp [freudenthalVertex_apply, hr0] at hj)
    · have hrk : r.val - 1 < k := by omega
      have hlast : freudenthalVertex σ r (σ ⟨r.val - 1, hrk⟩) = 1 := by
        simp [freudenthalVertex_apply, show r.val - 1 < r.val by omega]
      simp only [freudenthalCoord, hr0, hrk, ↓reduceIte, ↓reduceDIte]
      refine le_antisymm (cubeUpper_le_of_mem x hlast) (le_cubeUpper x _ (hx _).2 fun j hj ↦ ?_)
      have hj1 : (σ.symm j).val < r.val := by
        by_contra hnot; simp [freudenthalVertex_apply, hnot] at hj
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        hdesc (show σ.symm j ≤ ⟨r.val - 1, hrk⟩ from Nat.le_pred_of_lt hj1)
  have hlo : cubeLower x (freudenthalVertex σ r) = freudenthalCoord x σ (r.val + 1) := by
    simp only [freudenthalCoord, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    by_cases hrk : r.val < k <;> simp only [hrk, ↓reduceDIte]
    · refine le_antisymm (cubeLower_le x _ (hx _).1 fun j hj ↦ ?_)
        (le_cubeLower_of_mem x (by simp [freudenthalVertex_apply] :
          freudenthalVertex σ r (σ ⟨r.val, hrk⟩) = 0))
      have hj0 : ¬ (σ.symm j).val < r.val := fun h ↦ by simp [freudenthalVertex_apply, h] at hj
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        hdesc (show ⟨r.val, hrk⟩ ≤ σ.symm j from Nat.le_of_not_lt hj0)
    · refine le_antisymm (cubeLower_le x _ le_rfl fun j hj ↦ ?_) (zero_le_cubeLower _ _)
      have hlt : (σ.symm j).val < r.val := by have := (σ.symm j).isLt; omega
      simp [freudenthalVertex_apply, hlt] at hj
  rw [cubeCornerWeight, hup, hlo]
  exact max_eq_right (freudenthalBarycentric_nonneg x σ (fun _ ↦ (hx _).2) (fun _ ↦ (hx _).1)
    (fun _ _ hij ↦ hdesc hij) r)

theorem cubeCornerWeight_eq_zero_of_notMem_range {k : ℕ} (x : Fin k → ℝ)
    {σ : Equiv.Perm (Fin k)} (hdesc : Antitone (x ∘ σ)) {v : Fin k → Fin 2}
    (hv : v ∉ Set.range (freudenthalVertex σ)) : cubeCornerWeight x v = 0 := by
  let A := Finset.univ.filter fun i : Fin k ↦ v (σ i) = 1
  let r : ℕ := A.card; let B := Finset.univ.filter fun i : Fin k ↦ i.val < r
  have hBr : B.card = r := card_fin_lt ((Finset.card_filter_le _ _).trans (by simp))
  have hne : A ≠ B := fun hAB ↦ hv ⟨⟨r, Nat.lt_succ_of_le
    ((Finset.card_filter_le _ _).trans (by simp))⟩, by
      ext j; have hm : σ.symm j ∈ A ↔ σ.symm j ∈ B := by rw [hAB]
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply] at hm
      rcases fin_two_cases (v j) with h0 | h1
      · have hn : ¬ (σ.symm j).val < r := fun h ↦ absurd (hm.mpr h) (by simp [h0])
        simp [freudenthalVertex_apply, hn, h0]
      · simp [freudenthalVertex_apply, hm.mp h1, h1]⟩
  obtain ⟨i₁, hi1A, hi1B⟩ := Finset.not_subset.mp
    fun h ↦ hne (Finset.eq_of_subset_of_card_le h (by rw [hBr]))
  obtain ⟨i₀, hi0B, hi0A⟩ := Finset.not_subset.mp
    fun h ↦ hne (Finset.eq_of_subset_of_card_le h (by rw [hBr])).symm
  simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi1A hi1B hi0B hi0A
  have hxle : x (σ i₁) ≤ x (σ i₀) := hdesc (Fin.le_def.mpr (by omega))
  exact max_eq_left <| by
    linarith [cubeUpper_le_of_mem x hi1A,
      le_cubeLower_of_mem x ((fin_two_cases (v (σ i₀))).resolve_right hi0A)]

/-- Lovász / Kuhn multilinear-equivalent piecewise-affine interpolant on `[0, 1]^k`. -/
noncomputable def unitCubeCubeInterp {k : ℕ} (yUnit : (Fin k → Fin 2) → ℝ)
    (x : Fin k → ℝ) : ℝ := ∑ v : Fin k → Fin 2, cubeCornerWeight x v * yUnit v

theorem unitCubeCubeInterp_def {k : ℕ} (yUnit : (Fin k → Fin 2) → ℝ) (x : Fin k → ℝ) :
    unitCubeCubeInterp yUnit x = ∑ v : Fin k → Fin 2, cubeCornerWeight x v * yUnit v := by rfl

theorem unitCubeCubeInterp_eq_simplexInterp {k : ℕ} (yUnit : (Fin k → Fin 2) → ℝ)
    {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Set.Icc (0 : ℝ) 1)
    {σ : Equiv.Perm (Fin k)} (hdesc : Antitone (x ∘ σ)) :
    unitCubeCubeInterp yUnit x =
      simplexInterp (freudenthalBarycentric x σ) (yUnit ∘ freudenthalVertex σ) := by
  rw [unitCubeCubeInterp_def, simplexInterp_def]
  have hzero : ∀ v ∈ (Finset.univ : Finset (Fin k → Fin 2)),
      v ∉ Finset.univ.image (freudenthalVertex σ) → cubeCornerWeight x v * yUnit v = 0 :=
    fun v _ hv ↦ by
      rw [cubeCornerWeight_eq_zero_of_notMem_range x hdesc
        fun ⟨r, hr⟩ ↦ hv (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩), zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (freudenthalVertex σ))) hzero,
    Finset.sum_image fun _ _ _ _ h ↦ freudenthalVertex_injective σ h]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [cubeCornerWeight_freudenthalVertex hx hdesc r]; rfl

theorem unitCubeSimplexInterp_perm_independent {k : ℕ} (yUnit : (Fin k → Fin 2) → ℝ)
    {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Set.Icc (0 : ℝ) 1)
    {σ₁ σ₂ : Equiv.Perm (Fin k)} (h₁ : Antitone (x ∘ σ₁)) (h₂ : Antitone (x ∘ σ₂)) :
    simplexInterp (freudenthalBarycentric x σ₁) (yUnit ∘ freudenthalVertex σ₁) =
      simplexInterp (freudenthalBarycentric x σ₂) (yUnit ∘ freudenthalVertex σ₂) := by
  rw [← unitCubeCubeInterp_eq_simplexInterp yUnit hx h₁,
    ← unitCubeCubeInterp_eq_simplexInterp yUnit hx h₂]

/-- Fast `O(k log k)` evaluation of the Freudenthal–Kuhn interpolant via `Tuple.sortDesc`. -/
noncomputable def unitCubeEvalFast {k : ℕ} (yUnit : (Fin k → Fin 2) → ℝ) (x : Fin k → ℝ) : ℝ :=
  simplexInterp (freudenthalBarycentric x (Tuple.sortDesc x))
    (yUnit ∘ freudenthalVertex (Tuple.sortDesc x))

theorem unitCubeEvalFast_eq_unitCubeCubeInterp {k : ℕ} (yUnit : (Fin k → Fin 2) → ℝ)
    {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Set.Icc (0 : ℝ) 1) :
    unitCubeEvalFast yUnit x = unitCubeCubeInterp yUnit x := by
  rw [unitCubeEvalFast, unitCubeCubeInterp_eq_simplexInterp yUnit hx (Tuple.antitone_sortDesc x)]

theorem unitCubeCubeInterp_add {k : ℕ} (y₁ y₂ : (Fin k → Fin 2) → ℝ) (x : Fin k → ℝ) :
    unitCubeCubeInterp (y₁ + y₂) x = unitCubeCubeInterp y₁ x + unitCubeCubeInterp y₂ x := by
  simp only [unitCubeCubeInterp_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem unitCubeCubeInterp_smul {k : ℕ} (c : ℝ) (yUnit : (Fin k → Fin 2) → ℝ) (x : Fin k → ℝ) :
    unitCubeCubeInterp (c • yUnit) x = c * unitCubeCubeInterp yUnit x := by
  simp only [unitCubeCubeInterp_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem unitCubeCubeInterp_const {k : ℕ} (c : ℝ) {x : Fin k → ℝ}
    (hx : ∀ j : Fin k, x j ∈ Set.Icc (0 : ℝ) 1) : unitCubeCubeInterp (fun _ ↦ c) x = c := by
  rw [unitCubeCubeInterp_eq_simplexInterp (fun _ ↦ c) hx (Tuple.antitone_sortDesc x)]
  exact simplexInterp_const _ c (sum_freudenthalBarycentric _ _)

theorem le_unitCubeCubeInterp {k : ℕ} (yUnit : (Fin k → Fin 2) → ℝ) {m : ℝ}
    (hm : ∀ v, m ≤ yUnit v) {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Set.Icc (0 : ℝ) 1) :
    m ≤ unitCubeCubeInterp yUnit x := by
  rw [unitCubeCubeInterp_eq_simplexInterp yUnit hx (Tuple.antitone_sortDesc x)]
  exact le_simplexInterp _ _ m (freudenthalBarycentric_nonneg x _ (fun _ ↦ (hx _).2)
    (fun _ ↦ (hx _).1) (fun _ _ hij ↦ Tuple.antitone_sortDesc x hij))
    (sum_freudenthalBarycentric _ _) (fun _ ↦ hm _)

theorem unitCubeCubeInterp_le {k : ℕ} (yUnit : (Fin k → Fin 2) → ℝ) {M : ℝ}
    (hM : ∀ v, yUnit v ≤ M) {x : Fin k → ℝ} (hx : ∀ j : Fin k, x j ∈ Set.Icc (0 : ℝ) 1) :
    unitCubeCubeInterp yUnit x ≤ M := by
  rw [unitCubeCubeInterp_eq_simplexInterp yUnit hx (Tuple.antitone_sortDesc x)]
  exact simplexInterp_le _ _ M (freudenthalBarycentric_nonneg x _ (fun _ ↦ (hx _).2)
    (fun _ ↦ (hx _).1) (fun _ _ hij ↦ Tuple.antitone_sortDesc x hij))
    (sum_freudenthalBarycentric _ _) (fun _ ↦ hM _)

/-- Lattice corner `b + v` in `LatticeCell k L` for box `b : Fin k → Fin (L - 1)` and corner
offset `v : Fin k → Fin 2`. -/
def latticeBoxCorner {k L : ℕ} (b : Fin k → Fin (L - 1)) (v : Fin k → Fin 2) : LatticeCell k L :=
  fun j ↦ ⟨(b j).val + (v j).val, by have := (b j).isLt; have := (v j).isLt; omega⟩

@[simp, grind =] theorem latticeBoxCorner_apply {k L : ℕ} (b : Fin k → Fin (L - 1))
    (v : Fin k → Fin 2) (j : Fin k) :
    (latticeBoxCorner b v j : ℕ) = (b j).val + (v j).val := by rfl

theorem latticeBoxCorner_injective {k L : ℕ} (b : Fin k → Fin (L - 1)) :
    Function.Injective (latticeBoxCorner b) := fun _ _ h ↦ funext fun j ↦ by
  have hj := congrArg (fun g : LatticeCell k L ↦ (g j).val) h
  simp only [latticeBoxCorner_apply] at hj; exact Fin.ext (by omega)

/-- Closed unit lattice box `\prod_j [b_j, b_j + 1]`. -/
def boxSet {k L : ℕ} (b : Fin k → Fin (L - 1)) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun j ↦ Set.Icc (b j : ℝ) ((b j : ℝ) + 1)

theorem mem_boxSet_iff {k L : ℕ} {b : Fin k → Fin (L - 1)} {x : Fin k → ℝ} :
    x ∈ boxSet b ↔ ∀ j : Fin k, (b j : ℝ) ≤ x j ∧ x j ≤ (b j : ℝ) + 1 := by
  simp only [boxSet, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]

theorem isClosed_boxSet {k L : ℕ} (b : Fin k → Fin (L - 1)) : IsClosed (boxSet b) :=
  isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Local Freudenthal–Kuhn interpolant on box `b`. -/
noncomputable def boxInterp (k L : ℕ) (yHat : LatticeCell k L → ℝ) (b : Fin k → Fin (L - 1))
    (x : Fin k → ℝ) : ℝ :=
  unitCubeCubeInterp (fun v ↦ yHat (latticeBoxCorner b v)) (fun j ↦ x j - (b j : ℝ))

theorem boxInterp_def (k L : ℕ) (yHat : LatticeCell k L → ℝ) (b : Fin k → Fin (L - 1))
    (x : Fin k → ℝ) : boxInterp k L yHat b x =
      unitCubeCubeInterp (fun v ↦ yHat (latticeBoxCorner b v)) (fun j ↦ x j - (b j : ℝ)) := by rfl

private theorem cubeCornerWeight_zero_at_zero {k : ℕ} {u : Fin k → ℝ} {v : Fin k → Fin 2}
    {j : Fin k} (hu : u j = 0) (hv : v j = 1) : cubeCornerWeight u v = 0 :=
  max_eq_left (by linarith [cubeUpper_le_of_mem u hv, zero_le_cubeLower u v])

private theorem cubeCornerWeight_zero_at_one {k : ℕ} {u : Fin k → ℝ} {v : Fin k → Fin 2}
    {j : Fin k} (hu : u j = 1) (hv : v j = 0) : cubeCornerWeight u v = 0 :=
  max_eq_left (by linarith [cubeUpper_le_one u v, le_cubeLower_of_mem u hv])

private theorem cubeUpper_le_cubeUpper {k : ℕ} {w1 w2 : Fin k → ℝ} {v1 v2 : Fin k → Fin 2}
    (h : ∀ j, v2 j = 1 → (v1 j = 1 ∧ w1 j = w2 j) ∨ w2 j = 1) :
    cubeUpper w1 v1 ≤ cubeUpper w2 v2 :=
  le_cubeUpper w2 v2 (cubeUpper_le_one w1 v1) fun j hj ↦ by
    rcases h j hj with ⟨hv, hw⟩ | hw
    · rw [← hw]; exact cubeUpper_le_of_mem w1 hv
    · rw [hw]; exact cubeUpper_le_one w1 v1

private theorem cubeLower_le_cubeLower {k : ℕ} {w1 w2 : Fin k → ℝ} {v1 v2 : Fin k → Fin 2}
    (h : ∀ j, v1 j = 0 → (v2 j = 0 ∧ w1 j = w2 j) ∨ w1 j = 0) :
    cubeLower w1 v1 ≤ cubeLower w2 v2 :=
  cubeLower_le w1 v1 (zero_le_cubeLower w2 v2) fun j hj ↦ by
    rcases h j hj with ⟨hv, hw⟩ | hw
    · rw [hw]; exact le_cubeLower_of_mem w2 hv
    · rw [hw]; exact zero_le_cubeLower w2 v2

theorem boxInterp_eq_of_mem_inter {k L : ℕ} (yHat : LatticeCell k L → ℝ)
    {b b' : Fin k → Fin (L - 1)} {x : Fin k → ℝ} (hb : x ∈ boxSet b) (hb' : x ∈ boxSet b') :
    boxInterp k L yHat b x = boxInterp k L yHat b' x := by
  rw [mem_boxSet_iff] at hb hb'
  let flipFun : (Fin k → Fin 2) → (Fin k → Fin 2) :=
    fun v j ↦ if b j = b' j then v j else 1 - v j
  have hflip : Function.Involutive flipFun := fun v ↦ funext fun j ↦ by
    by_cases hj : b j = b' j; · simp [flipFun, hj]
    · simp only [flipFun, hj, ↓reduceIte]; rcases fin_two_cases (v j) with h | h <;> simp [h]
  let flip : (Fin k → Fin 2) ≃ (Fin k → Fin 2) := ⟨flipFun, flipFun, hflip, hflip⟩
  have flip_apply (w) (j) : flip w j = if b j = b' j then w j else 1 - w j := rfl
  let u : Fin k → ℝ := fun j ↦ x j - (b j : ℝ); let u' : Fin k → ℝ := fun j ↦ x j - (b' j : ℝ)
  have hstep : ∀ j : Fin k, b j ≠ b' j → ((b j : ℕ) + 1 = (b' j : ℕ) ∧ u j = 1 ∧ u' j = 0) ∨
      ((b' j : ℕ) + 1 = (b j : ℕ) ∧ u j = 0 ∧ u' j = 1) := by
    intro j hj; rcases lt_trichotomy (b j : ℕ) (b' j : ℕ) with hlt | heq | hgt
    · have hc : (b j : ℝ) + 1 ≤ (b' j : ℝ) := by exact_mod_cast hlt
      have hx1 : x j = (b j : ℝ) + 1 := le_antisymm (hb j).2 (hc.trans (hb' j).1)
      have hbc : (b j : ℝ) + 1 = (b' j : ℝ) := le_antisymm hc (hx1 ▸ (hb' j).1)
      exact Or.inl ⟨by exact_mod_cast hbc, by simp [u, hx1], by simp [u', hx1, hbc]⟩
    · exact absurd (Fin.ext heq) hj
    · have hc : (b' j : ℝ) + 1 ≤ (b j : ℝ) := by exact_mod_cast hgt
      have hx0 : x j = (b j : ℝ) := le_antisymm ((hb' j).2.trans hc) (hb j).1
      have hbc : (b' j : ℝ) + 1 = (b j : ℝ) := le_antisymm hc (hx0 ▸ (hb' j).2)
      exact Or.inr ⟨by exact_mod_cast hbc, by simp [u, hx0], by simp [u', hx0, ← hbc]⟩
  rw [boxInterp_def, boxInterp_def, unitCubeCubeInterp_def, unitCubeCubeInterp_def]
  conv_rhs => rw [← Equiv.sum_comp flip]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hmatch : ∀ j : Fin k, b j ≠ b' j →
      (((b j : ℕ) + 1 = (b' j : ℕ) ∧ v j = 1) ∨ ((b' j : ℕ) + 1 = (b j : ℕ) ∧ v j = 0))
  · have hcorner : latticeBoxCorner b v = latticeBoxCorner b' (flip v) := by
      ext j; simp only [latticeBoxCorner_apply, flip_apply]
      by_cases hj : b j = b' j; · simp [hj]
      · rcases hmatch j hj with ⟨h1, hv1⟩ | ⟨h1, hv0⟩ <;> simp [*]
    have hup : cubeUpper u v = cubeUpper u' (flip v) := le_antisymm
      (cubeUpper_le_cubeUpper fun j hj1 ↦ by
        rw [flip_apply] at hj1; by_cases hbj : b j = b' j
        · exact Or.inl ⟨by simpa [hbj] using hj1, by simp [u, u', hbj]⟩
        · rcases hmatch j hbj with ⟨_, hv1⟩ | ⟨h1, _⟩
          · simp [hbj, hv1] at hj1
          · exact Or.inr ((hstep j hbj).resolve_left (by omega)).2.2)
      (cubeUpper_le_cubeUpper fun j hj1 ↦ by
        rw [flip_apply]; by_cases hbj : b j = b' j
        · exact Or.inl ⟨by simp [hbj, hj1], by simp [u, u', hbj]⟩
        · rcases hmatch j hbj with ⟨h1, _⟩ | ⟨_, hv0⟩
          · exact Or.inr ((hstep j hbj).resolve_right (by omega)).2.1
          · simp [hv0] at hj1)
    have hlo : cubeLower u v = cubeLower u' (flip v) := le_antisymm
      (cubeLower_le_cubeLower fun j hj0 ↦ by
        rw [flip_apply]; by_cases hbj : b j = b' j
        · exact Or.inl ⟨by simp [hbj, hj0], by simp [u, u', hbj]⟩
        · rcases hmatch j hbj with ⟨_, hv1⟩ | ⟨h1, _⟩
          · simp [hv1] at hj0
          · exact Or.inr ((hstep j hbj).resolve_left (by omega)).2.1)
      (cubeLower_le_cubeLower fun j hj0 ↦ by
        rw [flip_apply] at hj0; by_cases hbj : b j = b' j
        · exact Or.inl ⟨by simpa [hbj] using hj0, by simp [u, u', hbj]⟩
        · rcases hmatch j hbj with ⟨h1, _⟩ | ⟨_, hv0⟩
          · exact Or.inr ((hstep j hbj).resolve_right (by omega)).2.2
          · simp [hbj, hv0] at hj0)
    change cubeCornerWeight u v * yHat (latticeBoxCorner b v) =
      cubeCornerWeight u' (flip v) * yHat (latticeBoxCorner b' (flip v))
    rw [hcorner, show cubeCornerWeight u v = cubeCornerWeight u' (flip v) by
      simp [cubeCornerWeight, hup, hlo]]
  · push Not at hmatch; rcases hmatch with ⟨j, hj, hnot⟩
    change cubeCornerWeight u v * yHat (latticeBoxCorner b v) =
      cubeCornerWeight u' (flip v) * yHat (latticeBoxCorner b' (flip v))
    rcases hstep j hj with ⟨hba, hu1, hu'0⟩ | ⟨hab, hu0, hu'1⟩
    · have hv0 : v j = 0 := (fin_two_cases (v j)).resolve_right (hnot.1 hba)
      rw [cubeCornerWeight_zero_at_one hu1 hv0, cubeCornerWeight_zero_at_zero hu'0
        (by simp [flip_apply, hj, hv0]), zero_mul, zero_mul]
    · have hv1 : v j = 1 := (fin_two_cases (v j)).resolve_left (hnot.2 hab)
      rw [cubeCornerWeight_zero_at_zero hu0 hv1, cubeCornerWeight_zero_at_one hu'1
        (by simp [flip_apply, hj, hv1]), zero_mul, zero_mul]

/-- Canonical grid-box index covering `x ∈ [0, L - 1]^k`. -/
noncomputable def gridBoxIndex {k L : ℕ} (hL : 2 ≤ L) (x : Fin k → ℝ) : Fin k → Fin (L - 1) :=
  fun j ↦ ⟨(max 0 (min ⌊x j⌋ ((L : ℤ) - 2))).toNat, by omega⟩

theorem mem_boxSet_gridBoxIndex {k L : ℕ} (hL : 2 ≤ L) {x : Fin k → ℝ}
    (hx : x ∈ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) ((L : ℝ) - 1)) :
    x ∈ boxSet (gridBoxIndex hL x) := by
  rw [mem_boxSet_iff]; intro j; have hxj := Set.mem_Icc.mp (hx j (Set.mem_univ j))
  have hnn : 0 ≤ min ⌊x j⌋ ((L : ℤ) - 2) := le_min (Int.floor_nonneg.mpr hxj.1) (by omega)
  have hcast : ((gridBoxIndex hL x j : ℕ) : ℝ) = ((min ⌊x j⌋ ((L : ℤ) - 2) : ℤ) : ℝ) := by
    simp only [gridBoxIndex]; rw [max_eq_right hnn]; exact_mod_cast Int.toNat_of_nonneg hnn
  rw [hcast]; by_cases htop : ⌊x j⌋ ≤ (L : ℤ) - 2
  · rw [min_eq_left htop]; exact ⟨Int.floor_le (x j), (Int.lt_floor_add_one (x j)).le⟩
  · rw [min_eq_right (le_of_not_ge htop)]
    have hge : ((L : ℤ) - 1 : ℝ) ≤ (⌊x j⌋ : ℝ) := by
      exact_mod_cast (by omega : (L : ℤ) - 1 ≤ ⌊x j⌋)
    have hle := hge.trans (Int.floor_le (x j)); push_cast at hle ⊢
    rw [le_antisymm hxj.2 hle]; exact ⟨by linarith, by linarith⟩

/-- Global multi-cell piecewise-affine Freudenthal–Kuhn cube interpolant on `[0, L - 1]^k`. -/
noncomputable def latticeCubeInterp (k L : ℕ) (hL : 2 ≤ L) (yHat : LatticeCell k L → ℝ)
    (x : Fin k → ℝ) : ℝ := boxInterp k L yHat (gridBoxIndex hL x) x

theorem latticeCubeInterp_def (k L : ℕ) (hL : 2 ≤ L) (yHat : LatticeCell k L → ℝ)
    (x : Fin k → ℝ) :
    latticeCubeInterp k L hL yHat x = boxInterp k L yHat (gridBoxIndex hL x) x := by rfl

theorem latticeCubeInterp_eq_boxInterp {k L : ℕ} (hL : 2 ≤ L) (yHat : LatticeCell k L → ℝ)
    {b : Fin k → Fin (L - 1)} {x : Fin k → ℝ} (hb : x ∈ boxSet b) :
    latticeCubeInterp k L hL yHat x = boxInterp k L yHat b x := by
  have hx : x ∈ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) ((L : ℝ) - 1) := fun j _ ↦ by
    have hbj := (mem_boxSet_iff.mp hb) j
    have hlt' : ((b j : ℝ) + 1) ≤ (L : ℝ) - 1 := by
      have : ((b j).val + 1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (b j).isLt
      rwa [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at this
    exact ⟨(Nat.cast_nonneg _).trans hbj.1, hbj.2.trans hlt'⟩
  exact boxInterp_eq_of_mem_inter yHat (mem_boxSet_gridBoxIndex hL hx) hb

theorem latticeCubeInterp_latticeCell {k L : ℕ} (hL : 2 ≤ L) (yHat : LatticeCell k L → ℝ)
    (g : LatticeCell k L) : latticeCubeInterp k L hL yHat (fun j ↦ (g j : ℝ)) = yHat g := by
  let b : Fin k → Fin (L - 1) :=
    fun j ↦ if hj : (g j).val < L - 1 then ⟨(g j).val, hj⟩ else ⟨L - 2, by omega⟩
  let v : Fin k → Fin 2 := fun j ↦ if (g j).val < L - 1 then 0 else 1
  have hgv : latticeBoxCorner b v = g := by
    ext j; simp only [latticeBoxCorner_apply, b, v]; by_cases hj : (g j).val < L - 1
    · simp [hj]
    · have := (g j).isLt; simp [hj]; omega
  have hguv (j : Fin k) : (g j : ℝ) - (b j : ℝ) = (v j : ℝ) := by
    have h0 := congrArg (fun c : LatticeCell k L ↦ (c j).val) hgv
    rw [latticeBoxCorner_apply] at h0
    have : ((g j : ℕ) : ℝ) = (b j : ℝ) + (v j : ℝ) := by exact_mod_cast h0.symm
    linarith
  have hx : (fun j ↦ (g j : ℝ)) ∈ boxSet b := mem_boxSet_iff.mpr fun j ↦ by
    have hv1 : (v j : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (v j).isLt
    exact ⟨by linarith [hguv j, (Nat.cast_nonneg _ : (0 : ℝ) ≤ (v j : ℝ))],
      by linarith [hguv j, hv1]⟩
  rw [latticeCubeInterp_eq_boxInterp hL yHat hx, boxInterp_def, unitCubeCubeInterp_def,
    show (fun j ↦ (g j : ℝ) - (b j : ℝ)) = fun j ↦ (v j : ℝ) from funext hguv,
    Fintype.sum_eq_single v]
  · have hup : cubeUpper (fun j ↦ (v j : ℝ)) v = 1 :=
      le_antisymm (cubeUpper_le_one _ _) (le_cubeUpper _ _ le_rfl fun j hj ↦ by simp [hj])
    have hlo : cubeLower (fun j ↦ (v j : ℝ)) v = 0 :=
      le_antisymm (cubeLower_le _ _ le_rfl fun j hj ↦ by simp [hj]) (zero_le_cubeLower _ _)
    rw [show cubeCornerWeight (fun j ↦ (v j : ℝ)) v = 1 by simp [cubeCornerWeight, hup, hlo],
      one_mul, hgv]
  · intro w hne; obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    rcases fin_two_cases (v j) with hv0 | hv1
    · rw [cubeCornerWeight_zero_at_zero (by simp [hv0])
        ((fin_two_cases (w j)).resolve_left fun h ↦ hj (h.trans hv0.symm)), zero_mul]
    · rw [cubeCornerWeight_zero_at_one (by simp [hv1])
        ((fin_two_cases (w j)).resolve_right fun h ↦ hj (h.trans hv1.symm)), zero_mul]

theorem latticeCubeInterp_add {k L : ℕ} (hL : 2 ≤ L) (y₁ y₂ : LatticeCell k L → ℝ)
    (x : Fin k → ℝ) : latticeCubeInterp k L hL (y₁ + y₂) x =
      latticeCubeInterp k L hL y₁ x + latticeCubeInterp k L hL y₂ x := by
  rw [latticeCubeInterp_def, latticeCubeInterp_def, latticeCubeInterp_def,
    boxInterp_def, boxInterp_def, boxInterp_def]; exact unitCubeCubeInterp_add _ _ _

theorem latticeCubeInterp_smul {k L : ℕ} (hL : 2 ≤ L) (c : ℝ) (yHat : LatticeCell k L → ℝ)
    (x : Fin k → ℝ) : latticeCubeInterp k L hL (c • yHat) x =
      c * latticeCubeInterp k L hL yHat x := by
  rw [latticeCubeInterp_def, latticeCubeInterp_def, boxInterp_def, boxInterp_def]
  exact unitCubeCubeInterp_smul c _ _

private theorem mem_unitCube_of_gridBoxIndex {k L : ℕ} (hL : 2 ≤ L) {x : Fin k → ℝ}
    (hx : x ∈ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) ((L : ℝ) - 1)) :
    ∀ j : Fin k, x j - (gridBoxIndex hL x j : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hb := mem_boxSet_iff.mp (mem_boxSet_gridBoxIndex hL hx)
  exact fun j ↦ ⟨by linarith [(hb j).1], by linarith [(hb j).2]⟩

theorem latticeCubeInterp_const {k L : ℕ} (hL : 2 ≤ L) (c : ℝ) {x : Fin k → ℝ}
    (hx : x ∈ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) ((L : ℝ) - 1)) :
    latticeCubeInterp k L hL (fun _ ↦ c) x = c :=
  unitCubeCubeInterp_const c (mem_unitCube_of_gridBoxIndex hL hx)

theorem le_latticeCubeInterp {k L : ℕ} (hL : 2 ≤ L) (yHat : LatticeCell k L → ℝ) {m : ℝ}
    (hm : ∀ g, m ≤ yHat g) {x : Fin k → ℝ}
    (hx : x ∈ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) ((L : ℝ) - 1)) :
    m ≤ latticeCubeInterp k L hL yHat x :=
  le_unitCubeCubeInterp _ (fun _ ↦ hm _) (mem_unitCube_of_gridBoxIndex hL hx)

theorem latticeCubeInterp_le {k L : ℕ} (hL : 2 ≤ L) (yHat : LatticeCell k L → ℝ) {M : ℝ}
    (hM : ∀ g, yHat g ≤ M) {x : Fin k → ℝ}
    (hx : x ∈ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) ((L : ℝ) - 1)) :
    latticeCubeInterp k L hL yHat x ≤ M :=
  unitCubeCubeInterp_le _ (fun _ ↦ hM _) (mem_unitCube_of_gridBoxIndex hL hx)

private theorem boxInterp_lipschitzWith {k L : ℕ} (yHat : LatticeCell k L → ℝ)
    (b : Fin k → Fin (L - 1)) : LipschitzWith
      ⟨2 * ∑ g : LatticeCell k L, |yHat g|, by positivity⟩ (boxInterp k L yHat b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, boxInterp_def, boxInterp_def, unitCubeCubeInterp_def, unitCubeCubeInterp_def,
    ← Finset.sum_sub_distrib]
  have hsum_le : |∑ v : Fin k → Fin 2, (cubeCornerWeight (fun j ↦ x j - (b j : ℝ)) v *
      yHat (latticeBoxCorner b v) - cubeCornerWeight (fun j ↦ y j - (b j : ℝ)) v *
      yHat (latticeBoxCorner b v))| ≤ ∑ v : Fin k → Fin 2, (2 * ‖x - y‖) *
        |yHat (latticeBoxCorner b v)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    rw [← sub_mul, abs_mul]
    have hcw := abs_cubeCornerWeight_sub_le
      (fun j ↦ x j - (b j : ℝ)) (fun j ↦ y j - (b j : ℝ)) v
    rw [show (fun j ↦ x j - (b j : ℝ)) - (fun j ↦ y j - (b j : ℝ)) = x - y by ext j; simp] at hcw
    exact mul_le_mul_of_nonneg_right hcw (abs_nonneg _)
  have hsub : ∑ v : Fin k → Fin 2, |yHat (latticeBoxCorner b v)| ≤
      ∑ g : LatticeCell k L, |yHat g| := by
    rw [← Finset.sum_image (f := fun g ↦ |yHat g|)
      (fun _ _ _ _ h ↦ latticeBoxCorner_injective b h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
  refine hsum_le.trans ?_; rw [← Finset.mul_sum, dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq
    (by change 2 * ‖x - y‖ * ∑ g : LatticeCell k L, |yHat g| =
      (2 * ∑ g : LatticeCell k L, |yHat g|) * ‖x - y‖; ring)

/-- Global Lipschitz continuity of `latticeCubeInterp` on `[0, L - 1]^k` via
`FiniteElement.lipschitzOnWith_of_finite_closed_cover`. -/
theorem latticeCubeInterp_lipschitzOn {k L : ℕ} (hL : 2 ≤ L) (yHat : LatticeCell k L → ℝ) :
    LipschitzOnWith ⟨2 * ∑ g : LatticeCell k L, |yHat g|, by positivity⟩
      (latticeCubeInterp k L hL yHat)
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) ((L : ℝ) - 1)) := by
  refine FiniteElement.lipschitzOnWith_of_finite_closed_cover
    (convex_pi fun _ _ ↦ convex_Icc 0 ((L : ℝ) - 1)) Finset.univ boxSet
    (latticeCubeInterp k L hL yHat) ⟨2 * ∑ g : LatticeCell k L, |yHat g|, by positivity⟩
    (fun b _ ↦ isClosed_boxSet b)
    (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨gridBoxIndex hL x, Finset.mem_univ _,
      mem_boxSet_gridBoxIndex hL hx⟩)
    fun b _ ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [latticeCubeInterp_eq_boxInterp hL yHat hx.2, latticeCubeInterp_eq_boxInterp hL yHat hy.2]
  exact (boxInterp_lipschitzWith yHat b).dist_le_mul x y

theorem latticeCubeInterp_continuousOn {k L : ℕ} (hL : 2 ≤ L) (yHat : LatticeCell k L → ℝ) :
    ContinuousOn (latticeCubeInterp k L hL yHat)
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) ((L : ℝ) - 1)) :=
  (latticeCubeInterp_lipschitzOn hL yHat).continuousOn

/-- Step 7 global continuous piecewise-affine ROD response surface on `[-a, a]^k`. -/
noncomputable def rodCubeInterp (a : ℝ) (k L : ℕ) (hL : 2 ≤ L) (yHat : LatticeCell k L → ℝ)
    (z : Fin k → ℝ) : ℝ :=
  latticeCubeInterp k L hL yHat (fun j ↦ ((L : ℝ) - 1) * (z j + a) / (2 * a))

theorem rodCubeInterp_def (a : ℝ) (k L : ℕ) (hL : 2 ≤ L) (yHat : LatticeCell k L → ℝ)
    (z : Fin k → ℝ) : rodCubeInterp a k L hL yHat z =
      latticeCubeInterp k L hL yHat (fun j ↦ ((L : ℝ) - 1) * (z j + a) / (2 * a)) := by rfl

theorem rodCubeInterp_gridPoint {a : ℝ} (ha : 0 < a) (k L : ℕ) (hL : 2 ≤ L)
    (yHat : LatticeCell k L → ℝ) (g : LatticeCell k L) :
    rodCubeInterp a k L hL yHat (fun j ↦ gridPoint a L (g j)) = yHat g := by
  have hden : (L : ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (by omega : 1 < L))).ne'
  have hcoord : (fun j : Fin k ↦ ((L : ℝ) - 1) * (gridPoint a L (g j) + a) / (2 * a)) =
      fun j ↦ (g j : ℝ) := by
    ext j; rw [gridPoint_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    field_simp [ha.ne', hden]; ring
  rw [rodCubeInterp_def, hcoord, latticeCubeInterp_latticeCell]

theorem rodCubeInterp_add (a : ℝ) (k L : ℕ) (hL : 2 ≤ L) (y₁ y₂ : LatticeCell k L → ℝ)
    (z : Fin k → ℝ) : rodCubeInterp a k L hL (y₁ + y₂) z =
      rodCubeInterp a k L hL y₁ z + rodCubeInterp a k L hL y₂ z :=
  latticeCubeInterp_add hL y₁ y₂ _

theorem rodCubeInterp_smul (a : ℝ) (k L : ℕ) (hL : 2 ≤ L) (c : ℝ) (yHat : LatticeCell k L → ℝ)
    (z : Fin k → ℝ) : rodCubeInterp a k L hL (c • yHat) z = c * rodCubeInterp a k L hL yHat z :=
  latticeCubeInterp_smul hL c yHat _

private theorem scaleToLattice_mapsTo {a : ℝ} (ha : 0 < a) (k L : ℕ) (hL : 2 ≤ L) :
    Set.MapsTo (fun (z : Fin k → ℝ) j ↦ ((L : ℝ) - 1) * (z j + a) / (2 * a))
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-a) a)
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (0 : ℝ) ((L : ℝ) - 1)) := by
  intro z hz j _; have hzj := Set.mem_Icc.mp (hz j (Set.mem_univ j))
  have hL1 : (0 : ℝ) ≤ (L : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ L))
  exact ⟨div_nonneg (mul_nonneg hL1 (by linarith)) (by linarith),
    (div_le_iff₀ (by linarith)).mpr (by nlinarith)⟩

theorem rodCubeInterp_const {a : ℝ} (ha : 0 < a) (k L : ℕ) (hL : 2 ≤ L) (c : ℝ)
    {z : Fin k → ℝ} (hz : z ∈ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-a) a) :
    rodCubeInterp a k L hL (fun _ ↦ c) z = c :=
  latticeCubeInterp_const hL c (scaleToLattice_mapsTo ha k L hL hz)

theorem le_rodCubeInterp {a : ℝ} (ha : 0 < a) (k L : ℕ) (hL : 2 ≤ L)
    (yHat : LatticeCell k L → ℝ) {m : ℝ} (hm : ∀ g, m ≤ yHat g) {z : Fin k → ℝ}
    (hz : z ∈ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-a) a) :
    m ≤ rodCubeInterp a k L hL yHat z :=
  le_latticeCubeInterp hL yHat hm (scaleToLattice_mapsTo ha k L hL hz)

theorem rodCubeInterp_le {a : ℝ} (ha : 0 < a) (k L : ℕ) (hL : 2 ≤ L)
    (yHat : LatticeCell k L → ℝ) {M : ℝ} (hM : ∀ g, yHat g ≤ M) {z : Fin k → ℝ}
    (hz : z ∈ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-a) a) :
    rodCubeInterp a k L hL yHat z ≤ M :=
  latticeCubeInterp_le hL yHat hM (scaleToLattice_mapsTo ha k L hL hz)

theorem rodCubeInterp_lipschitzOn {a : ℝ} (ha : 0 < a) (k L : ℕ) (hL : 2 ≤ L)
    (yHat : LatticeCell k L → ℝ) :
    let K : ℝ≥0 := ⟨2 * ∑ g : LatticeCell k L, |yHat g|, by positivity⟩ *
      ⟨((L : ℝ) - 1) / (2 * a),
        div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ L))) (by linarith)⟩
    LipschitzOnWith K (rodCubeInterp a k L hL yHat)
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-a) a) := by
  have hk_nn : 0 ≤ ((L : ℝ) - 1) / (2 * a) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ L))) (by linarith)
  have hscale : LipschitzWith ⟨((L : ℝ) - 1) / (2 * a), hk_nn⟩
      (fun (z : Fin k → ℝ) j ↦ ((L : ℝ) - 1) * (z j + a) / (2 * a)) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, show (fun j ↦ ((L : ℝ) - 1) * (z₁ j + a) / (2 * a)) -
        (fun j ↦ ((L : ℝ) - 1) * (z₂ j + a) / (2 * a)) =
        (((L : ℝ) - 1) / (2 * a)) • (z₁ - z₂) by ext j; simp; field_simp [ha.ne']; ring]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk_nn]; rfl
  exact (latticeCubeInterp_lipschitzOn hL yHat).comp hscale.lipschitzOnWith
    (scaleToLattice_mapsTo ha k L hL)

theorem rodCubeInterp_continuousOn {a : ℝ} (ha : 0 < a) (k L : ℕ) (hL : 2 ≤ L)
    (yHat : LatticeCell k L → ℝ) : ContinuousOn (rodCubeInterp a k L hL yHat)
      (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-a) a) :=
  (rodCubeInterp_lipschitzOn ha k L hL yHat).continuousOn

/-- Evaluation weight matrix for `latticeCubeInterp` at sample points `xPts`. -/
noncomputable def latticeCubeEvalMatrix {ι : Type*} (k L : ℕ) (hL : 2 ≤ L)
    (xPts : ι → Fin k → ℝ) : Matrix ι (LatticeCell k L) ℝ :=
  Matrix.of fun i g ↦ ∑ v : Fin k → Fin 2,
    if latticeBoxCorner (gridBoxIndex hL (xPts i)) v = g then
      cubeCornerWeight (fun j ↦ xPts i j - (gridBoxIndex hL (xPts i) j : ℝ)) v else 0

theorem latticeCubeEvalMatrix_mulVec {ι : Type*} (k L : ℕ) (hL : 2 ≤ L)
    (xPts : ι → Fin k → ℝ) (yHat : LatticeCell k L → ℝ) (i : ι) :
    (latticeCubeEvalMatrix k L hL xPts).mulVec yHat i =
      latticeCubeInterp k L hL yHat (xPts i) := by
  simp only [Matrix.mulVec, dotProduct, latticeCubeEvalMatrix, Matrix.of_apply,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Evaluation weight matrix for `rodCubeInterp` at sample points `zPts`. -/
noncomputable def rodCubeEvalMatrix {ι : Type*} (a : ℝ) (k L : ℕ) (hL : 2 ≤ L)
    (zPts : ι → Fin k → ℝ) : Matrix ι (LatticeCell k L) ℝ :=
  latticeCubeEvalMatrix k L hL (fun i j ↦ ((L : ℝ) - 1) * (zPts i j + a) / (2 * a))

theorem rodCubeEvalMatrix_mulVec {ι : Type*} (a : ℝ) (k L : ℕ) (hL : 2 ≤ L)
    (zPts : ι → Fin k → ℝ) (yHat : LatticeCell k L → ℝ) (i : ι) :
    (rodCubeEvalMatrix a k L hL zPts).mulVec yHat i = rodCubeInterp a k L hL yHat (zPts i) :=
  latticeCubeEvalMatrix_mulVec k L hL _ yHat i

end FreudenthalInterpolation

end Papers.arxiv_2607_26219
