module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolaj M. Glazunov, "On optimization on ravine functions. Minkowski-Cohn moduli surface in Cohn
parameterization", arXiv:2604.23871, https://arxiv.org/abs/2604.23871. Original paper copyright
(c) 2026 Nikolaj M. Glazunov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Rectangles, Open and Closed Sets, and Homeomorphisms (`arXiv:2604.23871`, §1)

Formalization of the introductory definitions of Section 1 of Nikolaj M. Glazunov,
*"On optimization on ravine functions. Minkowski-Cohn moduli surface in Cohn parameterization"*,
`arXiv:2604.23871` (lines 86–102).

## Main declarations

- **Rectangles**: `closedRectangle`, `closedRectangle_def`, `mem_closedRectangle_iff`,
  `isClosed_closedRectangle`, `isCompact_closedRectangle`, `convex_closedRectangle`,
  `nonempty_closedRectangle_iff`, `openRectangle`, `openRectangle_def`, `mem_openRectangle_iff`,
  `isOpen_openRectangle`, `convex_openRectangle`, `openRectangle_subset_closedRectangle`,
  `nonempty_openRectangle_iff`.
- **Topological characterizations**: `isOpen_euclidean_iff_forall_mem_openRectangle`,
  `isClosed_euclidean_iff_compl_openRectangle`, `homeomorph_iff_exists_inverse`.

## Source correspondence

All references are to `Revine_Functions_Preprint1_v2.tex`
(`arXiv:2604.23871`):
- Example and open/closed set definitions (lines 88–96): `closedRectangle`, `openRectangle`,
  `isOpen_euclidean_iff_forall_mem_openRectangle`, `isClosed_euclidean_iff_compl_openRectangle`.
- Homeomorphism definition (lines 98–102): `homeomorph_iff_exists_inverse`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2604_23871

/-- The closed rectangle $[a_1, b_1] \times \cdots \times [a_n, b_n] \subseteq \mathbb{R}^n$. -/
def closedRectangle {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

/-- Definitional unfolding of `closedRectangle`. -/
lemma closedRectangle_def {n : ℕ} (a b : Fin n → ℝ) :
    closedRectangle a b = {x | ∀ i, x i ∈ Set.Icc (a i) (b i)} := rfl

/-- Coordinate membership characterization for `closedRectangle`. -/
@[simp, grind =]
lemma mem_closedRectangle_iff {n : ℕ} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedRectangle a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := Iff.rfl

/-- Every `closedRectangle` is closed in $\mathbb{R}^n$. -/
lemma isClosed_closedRectangle {n : ℕ} (a b : Fin n → ℝ) : IsClosed (closedRectangle a b) := by
  have heq : closedRectangle a b =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Icc (a i) (b i) := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- Every `closedRectangle` is compact in $\mathbb{R}^n$. -/
lemma isCompact_closedRectangle {n : ℕ} (a b : Fin n → ℝ) : IsCompact (closedRectangle a b) := by
  let R : ℝ := ∑ i : Fin n, max |a i| |b i|
  refine isCompact_of_isClosed_isBounded (isClosed_closedRectangle a b)
    (isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx ↦ ?_⟩)
  rw [mem_closedRectangle_iff] at hx
  have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ i : Fin n, (max |a i| |b i|) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_le_sq, abs_abs,
            abs_of_nonneg (le_trans (abs_nonneg (a i)) (le_max_left _ _))]
          have hlo := (hx i).1
          have hhi := (hx i).2
          have hlo_bd : -max |a i| |b i| ≤ a i := by
            linarith [neg_abs_le (a i), le_max_left |a i| |b i|]
          have hhi_bd : b i ≤ max |a i| |b i| :=
            le_trans (le_abs_self _) (le_max_right _ _)
          exact abs_le.mpr ⟨hlo_bd.trans hlo, hhi.trans hhi_bd⟩
      _ ≤ (∑ i : Fin n, max |a i| |b i|) ^ 2 := by
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦
            le_trans (abs_nonneg _) (le_max_left _ _)
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ le_trans (abs_nonneg _) (le_max_left _ _)
  rw [← abs_of_nonneg (norm_nonneg x), ← abs_of_nonneg hR]
  exact sq_le_sq.mp hsq

/-- Every `closedRectangle` is convex. -/
lemma convex_closedRectangle {n : ℕ} (a b : Fin n → ℝ) : Convex ℝ (closedRectangle a b) := by
  intro x hx y hy c d hc hd hcd i
  rw [mem_closedRectangle_iff] at hx hy
  simp only [Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have ha1 : c * a i ≤ c * x i := mul_le_mul_of_nonneg_left (hx i).1 hc
  have ha2 : d * a i ≤ d * y i := mul_le_mul_of_nonneg_left (hy i).1 hd
  have hb1 : c * x i ≤ c * b i := mul_le_mul_of_nonneg_left (hx i).2 hc
  have hb2 : d * y i ≤ d * b i := mul_le_mul_of_nonneg_left (hy i).2 hd
  have hca : (c + d) * a i = a i := by rw [hcd, one_mul]
  have hcb : (c + d) * b i = b i := by rw [hcd, one_mul]
  exact ⟨by linarith, by linarith⟩

/-- A `closedRectangle a b` is nonempty if and only if `a i ≤ b i` for every `i`. -/
lemma nonempty_closedRectangle_iff {n : ℕ} {a b : Fin n → ℝ} :
    (closedRectangle a b).Nonempty ↔ ∀ i, a i ≤ b i := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact (mem_closedRectangle_iff.mp hx i).1.trans (mem_closedRectangle_iff.mp hx i).2
  · intro h
    exact ⟨WithLp.toLp 2 a, mem_closedRectangle_iff.mpr fun i ↦ ⟨le_rfl, h i⟩⟩

/-- The open rectangle $(a_1, b_1) \times \cdots \times (a_n, b_n) \subseteq \mathbb{R}^n$. -/
def openRectangle {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ Set.Ioo (a i) (b i)}

/-- Definitional unfolding of `openRectangle`. -/
lemma openRectangle_def {n : ℕ} (a b : Fin n → ℝ) :
    openRectangle a b = {x | ∀ i, x i ∈ Set.Ioo (a i) (b i)} := rfl

/-- Coordinate membership characterization for `openRectangle`. -/
@[simp, grind =]
lemma mem_openRectangle_iff {n : ℕ} {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ openRectangle a b ↔ ∀ i, a i < x i ∧ x i < b i := Iff.rfl

/-- Every `openRectangle` is open in $\mathbb{R}^n$. -/
lemma isOpen_openRectangle {n : ℕ} (a b : Fin n → ℝ) : IsOpen (openRectangle a b) := by
  have heq : openRectangle a b =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Set.Ioo (a i) (b i) := by
    ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- Every `openRectangle` is convex. -/
lemma convex_openRectangle {n : ℕ} (a b : Fin n → ℝ) : Convex ℝ (openRectangle a b) := by
  intro x hx y hy c d hc hd hcd i
  rw [mem_openRectangle_iff] at hx hy
  simp only [Set.mem_Ioo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hd1 : d = 1 := by linarith
    subst hd1
    simpa using hy i
  · have ha1 : c * a i < c * x i := mul_lt_mul_of_pos_left (hx i).1 hc_pos
    have ha2 : d * a i ≤ d * y i := mul_le_mul_of_nonneg_left (hy i).1.le hd
    have hb1 : c * x i < c * b i := mul_lt_mul_of_pos_left (hx i).2 hc_pos
    have hb2 : d * y i ≤ d * b i := mul_le_mul_of_nonneg_left (hy i).2.le hd
    have hca : (c + d) * a i = a i := by rw [hcd, one_mul]
    have hcb : (c + d) * b i = b i := by rw [hcd, one_mul]
    exact ⟨by linarith, by linarith⟩

/-- Every `openRectangle` is contained in the corresponding `closedRectangle`. -/
lemma openRectangle_subset_closedRectangle {n : ℕ} (a b : Fin n → ℝ) :
    openRectangle a b ⊆ closedRectangle a b :=
  fun _ hx i ↦ Set.Ioo_subset_Icc_self (hx i)

/-- An `openRectangle a b` is nonempty if and only if `a i < b i` for every `i`. -/
lemma nonempty_openRectangle_iff {n : ℕ} {a b : Fin n → ℝ} :
    (openRectangle a b).Nonempty ↔ ∀ i, a i < b i := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact (mem_openRectangle_iff.mp hx i).1.trans (mem_openRectangle_iff.mp hx i).2
  · intro h
    refine ⟨WithLp.toLp 2 fun i ↦ (a i + b i) / 2, mem_openRectangle_iff.mpr fun i ↦ ?_⟩
    exact ⟨by linarith [h i], by linarith [h i]⟩

/-- A subset $U \subseteq \mathbb{R}^n$ is open if and only if every $x \in U$ is contained in an
open rectangle $R \subseteq U$. -/
theorem isOpen_euclidean_iff_forall_mem_openRectangle {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    IsOpen U ↔ ∀ x ∈ U, ∃ a b : Fin n → ℝ, x ∈ openRectangle a b ∧ openRectangle a b ⊆ U := by
  constructor
  · intro hU x hx
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hx
    let δ : ℝ := r / ((n : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨fun i ↦ x i - δ, fun i ↦ x i + δ, mem_openRectangle_iff.mpr fun i ↦ ⟨by linarith,
      by linarith⟩, fun y hy ↦ hr_sub ?_⟩
    rw [mem_openRectangle_iff] at hy
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖y - x‖ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin n, ‖(y - x) i‖ ^ 2
          ≤ ∑ _i : Fin n, δ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [PiLp.sub_apply, Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_pos hδ_pos]
            exact (abs_lt.mpr ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩).le
        _ = (n : ℝ) * δ ^ 2 := by simp
        _ < r ^ 2 := by
            dsimp [δ]
            have hn : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by nlinarith
            calc (n : ℝ) * (r / ((n : ℝ) + 1)) ^ 2
                = ((n : ℝ) * r ^ 2) / ((n : ℝ) + 1) ^ 2 := by rw [div_pow, mul_div_assoc']
              _ < (((n : ℝ) + 1) ^ 2 * r ^ 2) / ((n : ℝ) + 1) ^ 2 :=
                  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hn (sq_pos_of_pos hr_pos))
                    (by positivity)
              _ = r ^ 2 := mul_div_cancel_left₀ _ (by positivity)
    rw [← abs_of_nonneg (norm_nonneg (y - x)), ← abs_of_pos hr_pos]
    exact sq_lt_sq.mp hsq
  · intro h
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨a, b, hxR, hRU⟩ := h x hx
    exact ⟨openRectangle a b, hRU, isOpen_openRectangle a b, hxR⟩

/-- A subset $V \subseteq \mathbb{R}^n$ is closed if and only if every point outside $V$ is
contained in an open rectangle disjoint from $V$. -/
theorem isClosed_euclidean_iff_compl_openRectangle {n : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin n))} :
    IsClosed V ↔
      ∀ x ∉ V, ∃ a b : Fin n → ℝ, x ∈ openRectangle a b ∧ Disjoint (openRectangle a b) V := by
  rw [← isOpen_compl_iff, isOpen_euclidean_iff_forall_mem_openRectangle]
  refine forall₂_congr fun x _ ↦ exists₂_congr fun a b ↦ and_congr_right fun _ ↦ ?_
  rw [Set.subset_compl_iff_disjoint_right]

/-- A map $f : E \to F$ induces a homeomorphism $E \simeq_t F$ if and only if $f$ is continuous,
bijective, and admits a continuous two-sided inverse $g : F \to E$. -/
theorem homeomorph_iff_exists_inverse {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E → F) :
    (∃ e : E ≃ₜ F, (e : E → F) = f) ↔
      Function.Bijective f ∧ Continuous f ∧
        ∃ g : F → E, Function.LeftInverse g f ∧ Function.RightInverse g f ∧ Continuous g := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.bijective, e.continuous, e.symm, e.left_inv, e.right_inv, e.symm.continuous⟩
  · rintro ⟨_, hf_cont, g, hleft, hright, hg_cont⟩
    exact ⟨⟨⟨f, g, hleft, hright⟩, hf_cont, hg_cont⟩, rfl⟩

end Papers.arxiv_2604_23871
