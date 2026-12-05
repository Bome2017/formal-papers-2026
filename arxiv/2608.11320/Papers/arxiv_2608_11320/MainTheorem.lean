module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Anqi Li, Dor Minzer, "An FKN
   Theorem for the Binary Grassmann Scheme", arXiv:2608.11320 (v1),
   https://arxiv.org/abs/2608.11320v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GrassmannDegreeOne
public import Papers.arxiv_2608_11320.GlobalHypercontractivity
public import Papers.arxiv_2608_11320.ZoomingIn

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Positivity

/-!
# Exact Degree-1 Classification, Main Grassmann FKN Theorem, and Degree-2 Construction

This module completes the formalization of Yuval Filmus, Anqi Li, and Dor Minzer,
*An FKN Theorem for the Binary Grassmann Scheme*, `arXiv:2608.11320v1`, under standard Lean
axioms:

- **Exact degree-1 classification**: `Papers.arxiv_2608_11320.boolean_degree_one_exact`.
- **Boolean rounding**: `Papers.arxiv_2608_11320.boolRound` and its characterization as the
  closest `{0, 1}`-valued rounding (`boolRound_closest`).
- **Main Grassmann FKN theorem**: `Papers.arxiv_2608_11320.main_theorem`,
  along with the joint non-vacuity witness `Papers.arxiv_2608_11320.main_theorem_nonvacuous`.
- **Section 4 degree-2 Boolean counterexample**:
  `Papers.arxiv_2608_11320.deg2CounterexamplePoint`,
  `Papers.arxiv_2608_11320.deg2CounterexampleHyperplane`,
  `Papers.arxiv_2608_11320.deg2CounterexampleFun`, and proofs of the incidence equivalence
  $x(i) \in W(j) \iff i = j$, Booleanity, degree-$2$ membership in $J_{\le 2}$, and
  non-triviality.

## Main declarations

- `Papers.arxiv_2608_11320.boolean_degree_one_exact`: exact Filmus–Ihringer degree-$1$
  classification.
- `Papers.arxiv_2608_11320.boolRound`: nearest-Boolean rounding $G(L) = 1_{g(L) > 1/2}$.
- `Papers.arxiv_2608_11320.main_theorem`: main FKN theorem for the binary Grassmann scheme.
- `Papers.arxiv_2608_11320.main_theorem_nonvacuous`: non-degenerate standing-hypothesis
  witness for `main_theorem`.
- `Papers.arxiv_2608_11320.deg2CounterexamplePoint`,
  `Papers.arxiv_2608_11320.deg2CounterexampleHyperplane`,
  `Papers.arxiv_2608_11320.deg2CounterexampleFun`: Section 4 degree-$2$ Boolean construction.

## Source correspondence

- `main.tex` (`arXiv:2608.11320v1`):
  - Section 1.1 (`main.tex:135-141`): `boolean_degree_one_exact`.
  - Section 1.2 (`main.tex:147-158`) & Section 3.4 (`main.tex:548-670`): `boolRound`,
    `main_theorem`.
  - Section 4 (`main.tex:674-681`): `deg2CounterexamplePoint`, `deg2CounterexampleHyperplane`,
    `deg2CounterexampleFun`, `deg2CounterexamplePoint_mem_hyperplane_iff`,
    `deg2CounterexampleFun_zero_or_one`, `deg2CounterexampleFun_mem_inclSubspace_two`.

## Formalization notes

None in this module (see `Papers/arxiv_2608_11320/README.md` for Section 3.3 boundary notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_11320

open scoped BigOperators Finset
open GrassmannScheme

section ExactAndRounding

/-- Exact Filmus–Ihringer classification of degree-$1$ Boolean functions on the binary Grassmann
scheme (`\label{thm:exact}`, `main.tex:135-141`). -/
theorem boolean_degree_one_exact {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓn : 2 ≤ Module.finrank (ZMod 2) V - ℓ)
    {f : Space (ZMod 2) V ℓ} (hf_bool : ∀ L, f L = 0 ∨ f L = 1)
    (hf_deg : f ∈ inclSubspace (F := ZMod 2) (V := V) ℓ 1) :
    ∃ h : Space (ZMod 2) V ℓ,
      (h = f ∨ h = WithLp.toLp 2 (fun L ↦ 1 - f L)) ∧
      (h = 0 ∨
        (∃ x : V, x ≠ 0 ∧ h = pointIndicator (F := ZMod 2) x ℓ) ∨
        (∃ W : Submodule (ZMod 2) V,
          Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
          h = hyperplaneIndicator (F := ZMod 2) W ℓ) ∨
        (∃ (x : V) (W : Submodule (ZMod 2) V),
          Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V ∧
          x ∉ W ∧
          h = pointIndicator (F := ZMod 2) x ℓ + hyperplaneIndicator (F := ZMod 2) W ℓ)) :=
  GrassmannScheme.boolean_degree_one_classification hℓ (by omega) hf_bool hf_deg

/-- Rounding of a real-valued function on $\mathcal{G}_\ell(V)$ to the nearest Boolean value in
$\{0, 1\}$ (`main.tex:157`, `main.tex:630`). -/
def boolRound {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {ℓ : ℕ}
    (g : Grassmannian (ZMod 2) ℓ V → ℝ) (L : Grassmannian (ZMod 2) ℓ V) : ℝ :=
  if (1 / 2 : ℝ) < g L then 1 else 0

/-- Definitional unfolding of `boolRound`. -/
theorem boolRound_def {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {ℓ : ℕ}
    (g : Grassmannian (ZMod 2) ℓ V → ℝ) (L : Grassmannian (ZMod 2) ℓ V) :
    boolRound g L = if (1 / 2 : ℝ) < g L then 1 else 0 := by
  rfl

/-- `boolRound g L` always lies in `{0, 1}`. -/
theorem boolRound_zero_or_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {ℓ : ℕ}
    (g : Grassmannian (ZMod 2) ℓ V → ℝ) (L : Grassmannian (ZMod 2) ℓ V) :
    boolRound g L = 0 ∨ boolRound g L = 1 := by
  rw [boolRound_def]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `boolRound g L` minimizes distance to `g L` among values in `{0, 1}`. -/
theorem boolRound_closest {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {ℓ : ℕ}
    (g : Grassmannian (ZMod 2) ℓ V → ℝ) (L : Grassmannian (ZMod 2) ℓ V) :
    ∀ y : ℝ, y = 0 ∨ y = 1 → |g L - boolRound g L| ≤ |g L - y| := by
  intro y hy
  rw [boolRound_def]
  split_ifs with hgt
  · rcases hy with rfl | rfl
    · rw [sub_zero, abs_of_pos (by linarith : 0 < g L), abs_le]
      constructor <;> linarith
    · exact le_rfl
  · rcases hy with rfl | rfl
    · exact le_rfl
    · have hle : g L ≤ 1 / 2 := le_of_not_gt hgt
      rw [sub_zero, abs_le]
      have h1 : g L - 1 ≤ 0 := by linarith
      rw [abs_of_nonpos h1]
      constructor <;> linarith

end ExactAndRounding

section HeavyFunctionBounds

private lemma prob_point_and_hyperplane_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < Module.finrank (ZMod 2) V)
    {x : V} (hx0 : x ≠ 0) {W : Submodule (ZMod 2) V}
    (hW : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V) :
    expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
        pointIndicator (F := ZMod 2) x ℓ L * hyperplaneIndicator (F := ZMod 2) W ℓ L) ≤
      3 * (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) *
        (((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
          ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) := by
  classical
  set n := Module.finrank (ZMod 2) V
  have hn2 : 2 ≤ n := by omega
  have h2l : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ
  have h2nl : (2 : ℝ) ≤ (2 : ℝ) ^ (n - ℓ) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (n - ℓ) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2n1 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2n : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn2
  have hp_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1) :=
    div_nonneg (by linarith) (by linarith)
  have hq_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ (n - ℓ) - 1) / ((2 : ℝ) ^ n - 1) :=
    div_nonneg (by linarith) (by linarith)
  by_cases hxW : x ∈ W
  · have hsum : (∑ L : Grassmannian (ZMod 2) ℓ V,
        pointIndicator (F := ZMod 2) x ℓ L * hyperplaneIndicator (F := ZMod 2) W ℓ L) =
        ((qBinom 2 (n - 2) (ℓ - 1) : ℕ) : ℝ) := by
      rw [← card_grassmannian_mem_and_le_hyperplane hℓ hx0 hW hxW, ← Finset.sum_boole]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      by_cases hxL : x ∈ L.submodule <;> by_cases hLW : L.submodule ≤ W <;> simp [hxL, hLW]
    have hexp_eq : expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
          pointIndicator (F := ZMod 2) x ℓ L * hyperplaneIndicator (F := ZMod 2) W ℓ L) =
        ((qBinom 2 (n - 2) (ℓ - 1) : ℕ) : ℝ) / ((qBinom 2 n ℓ : ℕ) : ℝ) := by
      rw [expect_def, hsum, card_grassmannian, ZMod.card 2, mul_comm, div_eq_mul_inv]
    have hr1 : ((qBinom 2 (n - 1) (ℓ - 1) : ℕ) : ℝ) / ((qBinom 2 n ℓ : ℕ) : ℝ) =
        ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1) :=
      qBinom_step_ratio hℓ hℓn.le
    have hr2 : ((qBinom 2 (n - 2) (ℓ - 1) : ℕ) : ℝ) /
          ((qBinom 2 (n - 1) (ℓ - 1) : ℕ) : ℝ) =
        ((2 : ℝ) ^ (n - ℓ) - 1) / ((2 : ℝ) ^ (n - 1) - 1) := by
      simpa [show (n - 1) - (ℓ - 1) = n - ℓ by omega,
        show (n - 1) - 1 = n - 2 by omega] using
        qBinom_le_hyperplane_ratio (n := n - 1) (k := ℓ - 1) (by omega) (by omega)
    have hq_mid : ((qBinom 2 (n - 1) (ℓ - 1) : ℕ) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.qBinom_pos 2 (by omega : ℓ - 1 ≤ n - 1))).ne'
    have hlhs : ((qBinom 2 (n - 2) (ℓ - 1) : ℕ) : ℝ) / ((qBinom 2 n ℓ : ℕ) : ℝ) =
        (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1)) *
          (((2 : ℝ) ^ (n - ℓ) - 1) / ((2 : ℝ) ^ (n - 1) - 1)) := by
      rw [← hr1, ← hr2]
      field_simp [hq_mid]
    rw [hexp_eq, hlhs,
      show 3 * (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1)) *
          (((2 : ℝ) ^ (n - ℓ) - 1) / ((2 : ℝ) ^ n - 1)) =
        (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1)) *
          (3 * (((2 : ℝ) ^ (n - ℓ) - 1) / ((2 : ℝ) ^ n - 1))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hp_nn
    have hrat : ((2 : ℝ) ^ (n - ℓ) - 1) / ((2 : ℝ) ^ (n - 1) - 1) ≤
        3 * (((2 : ℝ) ^ (n - ℓ) - 1) / ((2 : ℝ) ^ n - 1)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
      have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        rw [← pow_succ', show n - 1 + 1 = n by omega]
      have h3 : (2 : ℝ) ^ n - 1 ≤ 3 * ((2 : ℝ) ^ (n - 1) - 1) := by linarith
      nlinarith
    exact hrat
  · have hzero : expect (fun L : Grassmannian (ZMod 2) ℓ V ↦
        pointIndicator (F := ZMod 2) x ℓ L * hyperplaneIndicator (F := ZMod 2) W ℓ L) = 0 := by
      rw [expect_def]
      have hsum0 : ∑ L : Grassmannian (ZMod 2) ℓ V,
          pointIndicator (F := ZMod 2) x ℓ L * hyperplaneIndicator (F := ZMod 2) W ℓ L = 0 := by
        refine Finset.sum_eq_zero fun L _ ↦ ?_
        by_cases hxL : x ∈ L.submodule
        · have hnot : ¬ L.submodule ≤ W := fun hle ↦ hxW (hle hxL)
          rw [hyperplaneIndicator_apply_of_not_le hnot, mul_zero]
        · rw [pointIndicator_apply_of_notMem hxL, zero_mul]
      rw [hsum0, mul_zero]
    rw [hzero]
    exact mul_nonneg (mul_nonneg (by norm_num) hp_nn) hq_nn

private lemma l2NormSq_g_sub_boolRound_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < Module.finrank (ZMod 2) V)
    (𝒳 : Finset V) (hX : ∀ x ∈ 𝒳, x ≠ 0)
    (𝒲 : Finset (Submodule (ZMod 2) V))
    (hW : ∀ W ∈ 𝒲, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V) :
    let g : Grassmannian (ZMod 2) ℓ V → ℝ :=
      fun L ↦ zPoints (ℓ := ℓ) 𝒳 L + zHyperplanes (ℓ := ℓ) 𝒲 L
    l2NormSq (fun L ↦ g L - boolRound g L) ≤
      3 * (expect (zPoints (ℓ := ℓ) 𝒳) + expect (zHyperplanes (ℓ := ℓ) 𝒲)) ^ 2 := by
  classical
  intro g
  have hnat : ∀ L : Grassmannian (ZMod 2) ℓ V, ∃ k : ℕ, g L = (k : ℝ) := by
    intro L
    refine ⟨(𝒳.filter fun x ↦ x ∈ L.submodule).card +
      (𝒲.filter fun W ↦ L.submodule ≤ W).card, ?_⟩
    change zPoints (ℓ := ℓ) 𝒳 L + zHyperplanes (ℓ := ℓ) 𝒲 L = _
    rw [zPoints_eq_card_filter, zHyperplanes_eq_card_filter, Nat.cast_add]
  have hpt : ∀ L : Grassmannian (ZMod 2) ℓ V,
      (g L - boolRound g L) ^ 2 ≤ g L * (g L - 1) := by
    intro L
    obtain ⟨k, hk⟩ := hnat L
    rw [boolRound_def, hk]
    rcases k with _ | _ | m
    · norm_num
    · norm_num
    · have hgt : (1 / 2 : ℝ) < ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
      simp only [hgt, ↓reduceIte]
      have hm : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) - 1 := by
        push_cast; linarith
      nlinarith
  have hsq_le : l2NormSq (fun L ↦ g L - boolRound g L) ≤
      expect (fun L ↦ zPoints (ℓ := ℓ) 𝒳 L * (zPoints (ℓ := ℓ) 𝒳 L - 1)) +
        expect (fun L ↦ zHyperplanes (ℓ := ℓ) 𝒲 L * (zHyperplanes (ℓ := ℓ) 𝒲 L - 1)) +
        2 * expect (fun L ↦ zPoints (ℓ := ℓ) 𝒳 L * zHyperplanes (ℓ := ℓ) 𝒲 L) := by
    have hexp_eq : expect (fun L ↦ g L * (g L - 1)) =
        expect (fun L ↦ zPoints (ℓ := ℓ) 𝒳 L * (zPoints (ℓ := ℓ) 𝒳 L - 1)) +
          expect (fun L ↦ zHyperplanes (ℓ := ℓ) 𝒲 L * (zHyperplanes (ℓ := ℓ) 𝒲 L - 1)) +
          2 * expect (fun L ↦ zPoints (ℓ := ℓ) 𝒳 L * zHyperplanes (ℓ := ℓ) 𝒲 L) := by
      have hfun : (fun L ↦ g L * (g L - 1)) =
          fun L ↦ zPoints (ℓ := ℓ) 𝒳 L * (zPoints (ℓ := ℓ) 𝒳 L - 1) +
            zHyperplanes (ℓ := ℓ) 𝒲 L * (zHyperplanes (ℓ := ℓ) 𝒲 L - 1) +
            2 * (zPoints (ℓ := ℓ) 𝒳 L * zHyperplanes (ℓ := ℓ) 𝒲 L) := by
        ext L; dsimp only [g]; ring
      rw [hfun, expect_add, expect_add, expect_smul]
    rw [l2NormSq_def, ← hexp_eq]
    exact expect_mono hpt
  have hZX : expect (fun L ↦ zPoints (ℓ := ℓ) 𝒳 L * (zPoints (ℓ := ℓ) 𝒳 L - 1)) ≤
      (expect (zPoints (ℓ := ℓ) 𝒳)) ^ 2 := by
    have hfun : (fun L ↦ zPoints (ℓ := ℓ) 𝒳 L * (zPoints (ℓ := ℓ) 𝒳 L - 1)) =
        fun L ↦ (zPoints (ℓ := ℓ) 𝒳 L) ^ 2 - zPoints (ℓ := ℓ) 𝒳 L := by
      ext L; ring
    rw [hfun, expect_sub]
    linarith [second_moment_points hℓn.le 𝒳 hX]
  have hZW : expect (fun L ↦ zHyperplanes (ℓ := ℓ) 𝒲 L * (zHyperplanes (ℓ := ℓ) 𝒲 L - 1)) ≤
      (expect (zHyperplanes (ℓ := ℓ) 𝒲)) ^ 2 := by
    have hfun : (fun L ↦ zHyperplanes (ℓ := ℓ) 𝒲 L * (zHyperplanes (ℓ := ℓ) 𝒲 L - 1)) =
        fun L ↦ (zHyperplanes (ℓ := ℓ) 𝒲 L) ^ 2 - zHyperplanes (ℓ := ℓ) 𝒲 L := by
      ext L; ring
    rw [hfun, expect_sub]
    linarith [second_moment_hyperplanes hℓn.le 𝒲 hW]
  have hZXW : expect (fun L ↦ zPoints (ℓ := ℓ) 𝒳 L * zHyperplanes (ℓ := ℓ) 𝒲 L) ≤
      3 * expect (zPoints (ℓ := ℓ) 𝒳) * expect (zHyperplanes (ℓ := ℓ) 𝒲) := by
    have hsum : expect (fun L ↦ zPoints (ℓ := ℓ) 𝒳 L * zHyperplanes (ℓ := ℓ) 𝒲 L) =
        ∑ x ∈ 𝒳, ∑ W ∈ 𝒲, expect (fun L ↦
          pointIndicator (F := ZMod 2) x ℓ L * hyperplaneIndicator (F := ZMod 2) W ℓ L) := by
      have hfun : (fun L : Grassmannian (ZMod 2) ℓ V ↦
            zPoints (ℓ := ℓ) 𝒳 L * zHyperplanes (ℓ := ℓ) 𝒲 L) =
          fun L ↦ ∑ x ∈ 𝒳, ∑ W ∈ 𝒲,
            pointIndicator (F := ZMod 2) x ℓ L * hyperplaneIndicator (F := ZMod 2) W ℓ L := by
        ext L
        rw [zPoints_def, zHyperplanes_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
      rw [hfun, expect_sum_finset]
      exact Finset.sum_congr rfl fun x _ ↦ expect_sum_finset 𝒲 _
    set p := ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)
    set q := ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
      ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)
    rw [hsum, expect_zPoints hℓ hℓn.le 𝒳 hX, expect_zHyperplanes hℓn.le 𝒲 hW]
    calc ∑ x ∈ 𝒳, ∑ W ∈ 𝒲, expect (fun L ↦
          pointIndicator (F := ZMod 2) x ℓ L * hyperplaneIndicator (F := ZMod 2) W ℓ L)
        ≤ ∑ _x ∈ 𝒳, ∑ _W ∈ 𝒲, 3 * p * q := Finset.sum_le_sum fun x hx ↦
            Finset.sum_le_sum fun W hWm ↦ prob_point_and_hyperplane_le hℓ hℓn (hX x hx) (hW W hWm)
      _ = (𝒳.card : ℝ) * ((𝒲.card : ℝ) * (3 * p * q)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
      _ = 3 * ((𝒳.card : ℝ) * p) * ((𝒲.card : ℝ) * q) := by ring
  have hZX_sq : 0 ≤ (expect (zPoints (ℓ := ℓ) 𝒳)) ^ 2 := sq_nonneg _
  have hZW_sq : 0 ≤ (expect (zHyperplanes (ℓ := ℓ) 𝒲)) ^ 2 := sq_nonneg _
  linarith

private lemma l2NormSq_three_add_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {ℓ : ℕ} (a b c : Grassmannian (ZMod 2) ℓ V → ℝ) :
    l2NormSq (fun L ↦ a L + b L + c L) ≤ 3 * l2NormSq a + 3 * l2NormSq b + 3 * l2NormSq c := by
  simp only [l2NormSq_def, ← expect_smul, ← expect_add]
  refine expect_mono fun L ↦ ?_
  nlinarith [sq_nonneg (a L - b L), sq_nonneg (b L - c L), sq_nonneg (c L - a L)]

private lemma pow_sub_one_div_le_pow_inv {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ n - 1) ≤ ((2 : ℝ) ^ (n - k))⁻¹ := by
  have hk2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hn2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hkn_pow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hkn
  have hmul_pow : (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  rw [div_le_iff₀ (by linarith), inv_eq_one_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  nlinarith

private lemma main_theorem_of_expect_le_half :
    ∀ {δ : ℝ}, 0 < δ → ∃ ε > 0, ∃ T : ℕ,
      2 ≤ T ∧
      ∀ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] {ℓ : ℕ},
        ℓ < Module.finrank (ZMod 2) V →
        T ≤ ℓ → T ≤ Module.finrank (ZMod 2) V - ℓ →
        ∀ {f : Space (ZMod 2) V ℓ}, (∀ L, f L = 0 ∨ f L = 1) →
          expect ⇑f ≤ 1 / 2 →
          l2NormSq ⇑(f - projLeOne ℓ f) ≤ ε * variance ⇑f →
          ∃ (𝒳 : Finset V) (𝒲 : Finset (Submodule (ZMod 2) V)),
            (∀ x ∈ 𝒳, x ≠ 0) ∧
            (∀ W ∈ 𝒲, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V) ∧
            let g : Grassmannian (ZMod 2) ℓ V → ℝ :=
              fun L ↦ zPoints (ℓ := ℓ) 𝒳 L + zHyperplanes (ℓ := ℓ) 𝒲 L
            l2NormSq (fun L ↦ f L - g L) ≤ δ * variance ⇑f ∧
            variance ⇑f ≤ δ ∧
            l2NormSq (fun L ↦ g L - boolRound g L) ≤ 12288 * (variance ⇑f) ^ 2 := by
  classical
  intro δ hδ
  let δ₀ : ℝ := min δ (1 / 8)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀_le_δ : δ₀ ≤ δ := min_le_left _ _
  obtain ⟨Ch, hCh, hh_close⟩ := l2Norm_hEta_le
  let δ' : ℝ := min (1 / 8) (min (δ₀ / 150528) ((δ₀ / (48 * Ch ^ 2)) ^ 8))
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'_le_eighth : δ' ≤ 1 / 8 := min_le_left _ _
  have hδ'_lt_one : δ' < 1 := lt_of_le_of_lt hδ'_le_eighth (by norm_num)
  have hδ'_le_lin : δ' ≤ δ₀ / 150528 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'_le_pow : δ' ≤ (δ₀ / (48 * Ch ^ 2)) ^ 8 := (min_le_right _ _).trans (min_le_right _ _)
  let ξ : ℝ := min (1 / 2) (δ₀ / 48)
  have hξ_pos : 0 < ξ := by positivity
  have hξ_lt_one : ξ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hξ_le : ξ ≤ δ₀ / 48 := min_le_right _ _
  let ε_h : ℝ := δ₀ / 48
  have hε_h : 0 < ε_h := by positivity
  obtain ⟨T₁, ε₁, hε₁, hmost⟩ := most_are_close_to_1 hδ'_pos hδ'_lt_one hξ_pos hξ_lt_one
  obtain ⟨T₂, hh_T⟩ := hh_close hε_h
  obtain ⟨ε₃, hε₃, T₃, habs⟩ := almost_constant_absolute hδ'_pos
  let m : ℝ := min ε₁ (min ε_h ε₃)
  have hm_pos : 0 < m := by positivity
  let ε : ℝ := m ^ 2
  have hε_pos : 0 < ε := by positivity
  let T : ℕ := max (max T₁ (max T₂ T₃)) 2
  refine ⟨ε, hε_pos, T, le_max_right _ _, ?_⟩
  intro V _ _ _ ℓ hℓn_lt hTℓ hTnℓ f hf_bool hhalf hclose
  have hℓ : 1 ≤ ℓ := by omega
  have hℓn : ℓ ≤ Module.finrank (ZMod 2) V := hℓn_lt.le
  have hT₁_l : T₁ ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTℓ
  have hT₁_n : T₁ ≤ Module.finrank (ZMod 2) V - ℓ :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTnℓ
  have hT₂_l : T₂ ≤ ℓ :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hTℓ
  have hT₂_n : T₂ ≤ Module.finrank (ZMod 2) V - ℓ :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hTnℓ
  have hT₃_l : T₃ ≤ ℓ :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hTℓ
  have hT₃_n : T₃ ≤ Module.finrank (ZMod 2) V - ℓ :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hTnℓ
  by_cases hvar0 : variance ⇑f = 0
  · have hexp_zero : expect ⇑f = 0 := by
      have hexp_le := expect_le_two_mul_variance_of_boolean hℓn hf_bool hhalf
      have hexp_nn : 0 ≤ expect ⇑f :=
        expect_nonneg fun L ↦ by rcases hf_bool L with h | h <;> linarith only [h]
      linarith only [hexp_le, hexp_nn, hvar0]
    have hf0 := eq_zero_of_boolean_expect_eq_zero hℓn hf_bool hexp_zero
    refine ⟨∅, ∅, fun _ hx ↦ absurd hx (Finset.notMem_empty _),
      fun _ hW ↦ absurd hW (Finset.notMem_empty _), ?_, ?_, ?_⟩
    · have hzero : (fun L : Grassmannian (ZMod 2) ℓ V ↦
          f L - (zPoints (ℓ := ℓ) ∅ L + zHyperplanes (ℓ := ℓ) ∅ L)) = 0 := by
        ext L; simp [zPoints_def, zHyperplanes_def, hf0 L]
      rw [hzero, l2NormSq_zero, hvar0, mul_zero]
    · rw [hvar0]; exact hδ.le
    · change l2NormSq (fun L ↦
        (zPoints (ℓ := ℓ) ∅ L + zHyperplanes (ℓ := ℓ) ∅ L) -
          boolRound (fun L ↦ zPoints (ℓ := ℓ) ∅ L + zHyperplanes (ℓ := ℓ) ∅ L) L) ≤ _
      have hsub0 : (fun L : Grassmannian (ZMod 2) ℓ V ↦
          (zPoints (ℓ := ℓ) ∅ L + zHyperplanes (ℓ := ℓ) ∅ L) -
            boolRound (fun L ↦ zPoints (ℓ := ℓ) ∅ L + zHyperplanes (ℓ := ℓ) ∅ L) L) = 0 := by
        ext L; simp [zPoints_def, zHyperplanes_def, boolRound_def]
      rw [hsub0, l2NormSq_zero, hvar0]; positivity
  · have hf_nn : ∀ L, 0 ≤ f L := fun L ↦ by rcases hf_bool L with h | h <;> linarith only [h]
    have hexp_le_two_var : expect ⇑f ≤ 2 * variance ⇑f :=
      expect_le_two_mul_variance_of_boolean hℓn hf_bool hhalf
    have hl2_f_sq : (l2Norm ⇑f) ^ 2 = expect ⇑f := by
      rw [l2Norm_sq, l2NormSq_eq_expect_of_boolean hf_bool]
    have hl2_close_m : l2Norm ⇑(f - projLeOne ℓ f) ≤ m * l2Norm ⇑f := by
      have hsq : (l2Norm ⇑(f - projLeOne ℓ f)) ^ 2 ≤ (m * l2Norm ⇑f) ^ 2 := by
        rw [l2Norm_sq, mul_pow, hl2_f_sq]
        have hvar_le : variance ⇑f ≤ expect ⇑f := variance_le_expect_of_boolean hℓn hf_bool
        exact hclose.trans (mul_le_mul_of_nonneg_left hvar_le hε_pos.le)
      exact le_of_pow_le_pow_left₀ (by decide) (mul_nonneg hm_pos.le (l2Norm_nonneg _)) hsq
    have hl2_close_1 : l2Norm ⇑(f - projLeOne ℓ f) ≤ ε₁ * l2Norm ⇑f :=
      hl2_close_m.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (l2Norm_nonneg _))
    have hl2_close_h : l2Norm ⇑(f - projLeOne ℓ f) ≤ ε_h * l2Norm ⇑f :=
      hl2_close_m.trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) (l2Norm_nonneg _))
    have hl1_close_3 : l1Norm ⇑(f - projLeOne ℓ f) ≤ ε₃ := by
      have hl2_f_le1 : l2Norm ⇑f ≤ 1 := by
        have h1 : (l2Norm ⇑f) ^ 2 ≤ 1 ^ 2 := by
          rw [hl2_f_sq, one_pow]
          exact expect_le_one hℓn fun L ↦ by rcases hf_bool L with h | h <;> linarith only [h]
        exact le_of_pow_le_pow_left₀ (by decide) (by norm_num) h1
      calc l1Norm ⇑(f - projLeOne ℓ f)
          ≤ l2Norm ⇑(f - projLeOne ℓ f) := l1Norm_le_l2Norm hℓn _
        _ ≤ m * l2Norm ⇑f := hl2_close_m
        _ ≤ ε₃ * 1 := mul_le_mul ((min_le_right _ _).trans (min_le_right _ _))
            hl2_f_le1 (l2Norm_nonneg _) hε₃.le
        _ = ε₃ := mul_one _
    have hexp_le_delta' : expect ⇑f ≤ δ' := by
      have hdich := habs hT₃_l hT₃_n hf_bool (projLeOne_mem f) hl1_close_3
      exact hdich.resolve_right (by linarith only [hhalf, hδ'_le_eighth])
    have hvar_le_delta : variance ⇑f ≤ δ :=
      (variance_le_expect_of_boolean hℓn hf_bool).trans
        (hexp_le_delta'.trans (hδ'_le_lin.trans (by linarith only [hδ₀_pos, hδ₀_le_δ])))
    have h2l : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ
    have h2nl : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (Module.finrank (ZMod 2) V) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
    have hp_nn : 0 ≤ ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) :=
      div_nonneg (by linarith only [h2l]) (by linarith only [h2n])
    have hq_nn : 0 ≤ ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
        ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1) :=
      div_nonneg (by linarith only [h2nl]) (by linarith only [h2n])
    let 𝒳 := XEta (⇑f) (1 - 2 * δ')
    let 𝒲 := WEta (⇑f) (1 - 2 * δ')
    have hX0 : ∀ x ∈ 𝒳, x ≠ 0 := fun _ hx ↦ XEta_ne_zero hx
    have hWdim : ∀ W ∈ 𝒲, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V :=
      fun _ hW ↦ WEta_finrank hW
    let g : Grassmannian (ZMod 2) ℓ V → ℝ :=
      fun L ↦ zPoints (ℓ := ℓ) 𝒳 L + zHyperplanes (ℓ := ℓ) 𝒲 L
    let G := boolRound g
    have hg_nat : ∀ L : Grassmannian (ZMod 2) ℓ V, ∃ k : ℕ, g L = (k : ℝ) := fun L ↦ by
      refine ⟨(𝒳.filter fun x ↦ x ∈ L.submodule).card +
        (𝒲.filter fun W ↦ L.submodule ≤ W).card, ?_⟩
      change zPoints (ℓ := ℓ) 𝒳 L + zHyperplanes (ℓ := ℓ) 𝒲 L = _
      rw [zPoints_eq_card_filter, zHyperplanes_eq_card_filter, Nat.cast_add]
    let f₁ : Grassmannian (ZMod 2) ℓ V → ℝ :=
      fun L ↦ if eventEta (⇑f) δ' L then f L else 0
    let f₂ : Grassmannian (ZMod 2) ℓ V → ℝ :=
      fun L ↦ if eventEta (⇑f) (1 - 2 * δ') L then f L else 0
    have heq3 : l2NormSq (fun L ↦ f L - f₁ L) ≤
        (2 * ε_h + 2 * Ch ^ 2 * δ' ^ ((1 : ℝ) / 8)) * expect ⇑f := by
      have hh := hh_T hT₂_l hT₂_n hδ'_pos hf_bool hl2_close_h
      have hsub_eq : (fun L ↦ f L - f₁ L) = ⇑(hEta (⇑f) δ') := by
        ext L; dsimp only [f₁]
        split_ifs with hE
        · rw [hEta_apply_of hE, sub_self]
        · rw [hEta_apply_not hE, sub_zero]
      have hsq1 : l2NormSq ⇑(hEta (⇑f) δ') ≤
          (Real.sqrt ε_h + Ch * δ' ^ ((1 : ℝ) / 16)) ^ 2 * expect ⇑f := by
        rw [← l2Norm_sq, ← hl2_f_sq, ← mul_pow]
        exact pow_le_pow_left₀ (l2Norm_nonneg _) hh 2
      have hpow16 : (δ' ^ ((1 : ℝ) / 16)) ^ 2 = δ' ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast (δ' ^ ((1 : ℝ) / 16)) 2, ← Real.rpow_mul hδ'_pos.le]
        norm_num
      have hsq2 : (Real.sqrt ε_h + Ch * δ' ^ ((1 : ℝ) / 16)) ^ 2 ≤
          2 * ε_h + 2 * Ch ^ 2 * δ' ^ ((1 : ℝ) / 8) := by
        have hcross : 0 ≤ (Real.sqrt ε_h - Ch * δ' ^ ((1 : ℝ) / 16)) ^ 2 := sq_nonneg _
        nlinarith only [hcross, Real.sq_sqrt hε_h.le, hpow16]
      rw [hsub_eq]
      exact hsq1.trans (mul_le_mul_of_nonneg_right hsq2 (expect_nonneg hf_nn))
    have heq4 : l2NormSq (fun L ↦ f₁ L - f₂ L) ≤ 2 * ξ * expect ⇑f := by
      have hmost' := hmost hT₁_l hT₁_n hf_bool hl2_close_1
      let SX := diffXEta (⇑f) δ' (1 - 2 * δ')
      let SW := diffWEta (⇑f) δ' (1 - 2 * δ')
      have hpt : ∀ L : Grassmannian (ZMod 2) ℓ V,
          (f₁ L - f₂ L) ^ 2 ≤ zPoints (ℓ := ℓ) SX L + zHyperplanes (ℓ := ℓ) SW L := by
        intro L; dsimp only [f₁, f₂]
        have hnn : 0 ≤ zPoints (ℓ := ℓ) SX L + zHyperplanes (ℓ := ℓ) SW L :=
          add_nonneg (zPoints_nonneg SX L) (zHyperplanes_nonneg SW L)
        by_cases hE2 : eventEta (⇑f) (1 - 2 * δ') L
        · have hE1 : eventEta (⇑f) δ' L := eventEta_mono (by linarith only [hδ'_le_eighth]) hE2
          simp only [hE1, hE2, ↓reduceIte, sub_self, zero_pow (by decide : 2 ≠ 0)]
          exact hnn
        · by_cases hE1 : eventEta (⇑f) δ' L
          · simp only [hE1, hE2, ↓reduceIte, sub_zero]
            have hle1 : (f L) ^ 2 ≤ 1 := by
              rcases hf_bool L with h | h <;> simp [h]
            refine hle1.trans ?_
            rcases eventEta_iff.mp hE1 with ⟨x, hx, hxL⟩ | ⟨W, hW, hLW⟩
            · have hx_not : x ∉ XEta (⇑f) (1 - 2 * δ') := fun hx2 ↦
                hE2 (eventEta_iff.mpr (Or.inl ⟨x, hx2, hxL⟩))
              have hx_diff : x ∈ SX := mem_diffXEta.mpr ⟨hx, hx_not⟩
              have hz1 : 1 ≤ zPoints (ℓ := ℓ) SX L := by
                rw [zPoints_eq_card_filter]
                have hpos : 0 < (SX.filter fun y ↦ y ∈ L.submodule).card :=
                  Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx_diff, hxL⟩⟩
                exact_mod_cast hpos
              linarith only [hz1, zHyperplanes_nonneg SW L]
            · have hW_not : W ∉ WEta (⇑f) (1 - 2 * δ') := fun hW2 ↦
                hE2 (eventEta_iff.mpr (Or.inr ⟨W, hW2, hLW⟩))
              have hW_diff : W ∈ SW := mem_diffWEta.mpr ⟨hW, hW_not⟩
              have hz1 : 1 ≤ zHyperplanes (ℓ := ℓ) SW L := by
                rw [zHyperplanes_eq_card_filter]
                have hpos : 0 < (SW.filter fun U ↦ L.submodule ≤ U).card :=
                  Finset.card_pos.mpr ⟨W, Finset.mem_filter.mpr ⟨hW_diff, hLW⟩⟩
                exact_mod_cast hpos
              linarith only [hz1, zPoints_nonneg SX L]
          · simp only [hE1, hE2, ↓reduceIte, sub_self, zero_pow (by decide : 2 ≠ 0)]
            exact hnn
      have hSX_exp : expect (zPoints (ℓ := ℓ) SX) ≤ ξ * expect ⇑f := by
        rw [expect_zPoints hℓ hℓn SX (fun x hx ↦ XEta_ne_zero (diffXEta_subset _ _ _ hx))]
        have hrat := pow_sub_one_div_le_pow_inv hℓ hℓn
        have hcoef_nn : 0 ≤ ξ * expect ⇑f * (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) :=
          mul_nonneg (mul_nonneg hξ_pos.le (expect_nonneg hf_nn)) (by positivity)
        calc (SX.card : ℝ) * (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1))
            ≤ (ξ * expect ⇑f * (2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ)) *
                ((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ))⁻¹ :=
              mul_le_mul hmost'.1 hrat hp_nn hcoef_nn
          _ = ξ * expect ⇑f := by
              rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      have hSW_exp : expect (zHyperplanes (ℓ := ℓ) SW) ≤ ξ * expect ⇑f := by
        rw [expect_zHyperplanes hℓn SW (fun W hW ↦ WEta_finrank (diffWEta_subset _ _ _ hW))]
        have hrat := pow_sub_one_div_le_pow_inv (n := Module.finrank (ZMod 2) V)
          (k := Module.finrank (ZMod 2) V - ℓ) (by omega) (Nat.sub_le _ _)
        rw [Nat.sub_sub_self hℓn] at hrat
        have hcoef_nn : 0 ≤ ξ * expect ⇑f * (2 : ℝ) ^ ℓ :=
          mul_nonneg (mul_nonneg hξ_pos.le (expect_nonneg hf_nn)) (by positivity)
        calc (SW.card : ℝ) * (((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
              ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1))
            ≤ (ξ * expect ⇑f * (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ)⁻¹ :=
              mul_le_mul hmost'.2 hrat hq_nn hcoef_nn
          _ = ξ * expect ⇑f := by
              rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      calc l2NormSq (fun L ↦ f₁ L - f₂ L)
          = expect (fun L ↦ (f₁ L - f₂ L) ^ 2) := l2NormSq_def _
        _ ≤ expect (fun L ↦ zPoints (ℓ := ℓ) SX L + zHyperplanes (ℓ := ℓ) SW L) :=
            expect_mono hpt
        _ = expect (zPoints (ℓ := ℓ) SX) + expect (zHyperplanes (ℓ := ℓ) SW) := expect_add _ _
        _ ≤ ξ * expect ⇑f + ξ * expect ⇑f := add_le_add hSX_exp hSW_exp
        _ = 2 * ξ * expect ⇑f := by ring
    have hX_prob := card_XEta_mul_prob_le hℓ hℓn hf_bool hhalf hδ'_le_eighth
    have hW_prob := card_WEta_mul_prob_le hℓn_lt hf_bool hhalf hδ'_le_eighth
    have hg_G : l2NormSq (fun L ↦ g L - G L) ≤ 3072 * (expect ⇑f) ^ 2 := by
      have h1 := l2NormSq_g_sub_boolRound_le hℓ hℓn_lt 𝒳 hX0 𝒲 hWdim
      have hEZ_sum : expect (zPoints (ℓ := ℓ) 𝒳) + expect (zHyperplanes (ℓ := ℓ) 𝒲) ≤
          32 * expect ⇑f := by
        rw [expect_zPoints hℓ hℓn 𝒳 hX0, expect_zHyperplanes hℓn 𝒲 hWdim]
        exact (add_le_add hX_prob hW_prob).trans_eq (by ring)
      have hEZ_nn : 0 ≤ expect (zPoints (ℓ := ℓ) 𝒳) + expect (zHyperplanes (ℓ := ℓ) 𝒲) :=
        add_nonneg (expect_nonneg fun L ↦ zPoints_nonneg 𝒳 L)
          (expect_nonneg fun L ↦ zHyperplanes_nonneg 𝒲 L)
      have hsq : (expect (zPoints (ℓ := ℓ) 𝒳) + expect (zHyperplanes (ℓ := ℓ) 𝒲)) ^ 2 ≤
          (32 * expect ⇑f) ^ 2 := pow_le_pow_left₀ hEZ_nn hEZ_sum 2
      calc l2NormSq (fun L ↦ g L - G L)
          ≤ 3 * (expect (zPoints (ℓ := ℓ) 𝒳) + expect (zHyperplanes (ℓ := ℓ) 𝒲)) ^ 2 := h1
        _ ≤ 3 * (32 * expect ⇑f) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 3072 * (expect ⇑f) ^ 2 := by ring
    have hG_f2 : l2NormSq (fun L ↦ G L - f₂ L) ≤ 64 * δ' * expect ⇑f := by
      have hf2_eq : ∀ L, f₂ L = f L * G L := by
        intro L; dsimp only [f₂, G, boolRound]
        have hevent_iff : (1 / 2 : ℝ) < g L ↔ eventEta (⇑f) (1 - 2 * δ') L := by
          constructor
          · intro hgt
            by_contra hno
            have hzX : zPoints (ℓ := ℓ) 𝒳 L = 0 := by
              rw [zPoints_def]
              refine Finset.sum_eq_zero fun x hx ↦ pointIndicator_apply_of_notMem fun hxL ↦
                hno (eventEta_iff.mpr (Or.inl ⟨x, hx, hxL⟩))
            have hzW : zHyperplanes (ℓ := ℓ) 𝒲 L = 0 := by
              rw [zHyperplanes_def]
              refine Finset.sum_eq_zero fun W hW ↦ hyperplaneIndicator_apply_of_not_le fun hLW ↦
                hno (eventEta_iff.mpr (Or.inr ⟨W, hW, hLW⟩))
            have hg0 : g L = 0 := by dsimp only [g]; rw [hzX, hzW, add_zero]
            linarith only [hgt, hg0]
          · intro hE
            have h1 : 1 ≤ g L := by
              rcases eventEta_iff.mp hE with ⟨x, hx, hxL⟩ | ⟨W, hW, hLW⟩
              · have hx1 : 1 ≤ zPoints (ℓ := ℓ) 𝒳 L := by
                  rw [zPoints_eq_card_filter]
                  have hpos : 0 < (𝒳.filter fun y ↦ y ∈ L.submodule).card :=
                    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxL⟩⟩
                  exact_mod_cast hpos
                have hznn := zHyperplanes_nonneg 𝒲 L
                dsimp only [g]; linarith only [hx1, hznn]
              · have hW1 : 1 ≤ zHyperplanes (ℓ := ℓ) 𝒲 L := by
                  rw [zHyperplanes_eq_card_filter]
                  have hpos : 0 < (𝒲.filter fun U ↦ L.submodule ≤ U).card :=
                    Finset.card_pos.mpr ⟨W, Finset.mem_filter.mpr ⟨hW, hLW⟩⟩
                  exact_mod_cast hpos
                have hznn := zPoints_nonneg 𝒳 L
                dsimp only [g]; linarith only [hW1, hznn]
            linarith only [h1]
        by_cases hE : eventEta (⇑f) (1 - 2 * δ') L
        · have hgt := hevent_iff.mpr hE
          simp only [hE, hgt, ↓reduceIte, mul_one]
        · have hngt : ¬ (1 / 2 : ℝ) < g L := mt hevent_iff.mp hE
          simp only [hE, hngt, ↓reduceIte, mul_zero]
      have hG_le_g : ∀ L, G L ≤ g L := fun L ↦ by
        dsimp only [G, boolRound]
        split_ifs with hgt
        · obtain ⟨k, hk⟩ := hg_nat L
          have hk0 : k ≠ 0 := by
            intro hk0; subst hk0; norm_num at hk; linarith only [hgt, hk]
          have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
          linarith only [hk, h1]
        · exact add_nonneg (zPoints_nonneg 𝒳 L) (zHyperplanes_nonneg 𝒲 L)
      have hpt : ∀ L, (G L - f₂ L) ^ 2 ≤
          (1 - f L) * zPoints (ℓ := ℓ) 𝒳 L + (1 - f L) * zHyperplanes (ℓ := ℓ) 𝒲 L := fun L ↦ by
        rw [hf2_eq L]
        have h1 : (G L - f L * G L) ^ 2 = (1 - f L) * G L := by
          rcases hf_bool L with h | h <;> rcases boolRound_zero_or_one g L with hG | hG <;>
            simp [G, h, hG]
        have h1f_nn : 0 ≤ 1 - f L := by rcases hf_bool L with h | h <;> linarith only [h]
        rw [h1]
        calc (1 - f L) * G L ≤ (1 - f L) * g L := mul_le_mul_of_nonneg_left (hG_le_g L) h1f_nn
          _ = (1 - f L) * zPoints (ℓ := ℓ) 𝒳 L + (1 - f L) * zHyperplanes (ℓ := ℓ) 𝒲 L := by
              dsimp only [g]; ring
      have hX_rem : expect (fun L ↦ (1 - f L) * zPoints (ℓ := ℓ) 𝒳 L) ≤ 32 * δ' * expect ⇑f := by
        have hsum : expect (fun L ↦ (1 - f L) * zPoints (ℓ := ℓ) 𝒳 L) =
            (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) *
              ∑ x ∈ 𝒳, (1 - muPoint (⇑f) x) := by
          have hfun : (fun L ↦ (1 - f L) * zPoints (ℓ := ℓ) 𝒳 L) =
              fun L ↦ ∑ x ∈ 𝒳, (1 - f L) * pointIndicator (F := ZMod 2) x ℓ L := by
            ext L; rw [zPoints_def, Finset.mul_sum]
          rw [hfun, expect_sum_finset, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [expect_mul_pointIndicator hℓ hℓn _ (hX0 x hx),
            muPoint_one_sub hℓ hℓn _ (hX0 x hx)]
        have hsum_le : ∑ x ∈ 𝒳, (1 - muPoint (⇑f) x) ≤ (𝒳.card : ℝ) * (2 * δ') := by
          calc ∑ x ∈ 𝒳, (1 - muPoint (⇑f) x)
              ≤ ∑ _x ∈ 𝒳, (2 * δ') := Finset.sum_le_sum fun x hx ↦ by
                  linarith only [(mem_XEta.mp hx).2]
            _ = (𝒳.card : ℝ) * (2 * δ') := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [hsum]
        calc _ ≤ (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) *
              ((𝒳.card : ℝ) * (2 * δ')) := mul_le_mul_of_nonneg_left hsum_le hp_nn
          _ = 2 * δ' * ((𝒳.card : ℝ) *
                (((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1))) := by ring
          _ ≤ 2 * δ' * (16 * expect ⇑f) :=
              mul_le_mul_of_nonneg_left hX_prob (by positivity)
          _ = 32 * δ' * expect ⇑f := by ring
      have hW_rem : expect (fun L ↦ (1 - f L) * zHyperplanes (ℓ := ℓ) 𝒲 L) ≤
          32 * δ' * expect ⇑f := by
        have hsum : expect (fun L ↦ (1 - f L) * zHyperplanes (ℓ := ℓ) 𝒲 L) =
            (((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
              ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) *
              ∑ W ∈ 𝒲, (1 - muHyperplane (⇑f) W) := by
          have hfun : (fun L ↦ (1 - f L) * zHyperplanes (ℓ := ℓ) 𝒲 L) =
              fun L ↦ ∑ W ∈ 𝒲, (1 - f L) * hyperplaneIndicator (F := ZMod 2) W ℓ L := by
            ext L; rw [zHyperplanes_def, Finset.mul_sum]
          rw [hfun, expect_sum_finset, Finset.mul_sum]
          refine Finset.sum_congr rfl fun W hW ↦ ?_
          rw [expect_mul_hyperplaneIndicator hℓn _ (hWdim W hW),
            muHyperplane_one_sub hℓn_lt _ (hWdim W hW)]
        have hsum_le : ∑ W ∈ 𝒲, (1 - muHyperplane (⇑f) W) ≤ (𝒲.card : ℝ) * (2 * δ') := by
          calc ∑ W ∈ 𝒲, (1 - muHyperplane (⇑f) W)
              ≤ ∑ _W ∈ 𝒲, (2 * δ') := Finset.sum_le_sum fun W hW ↦ by
                  linarith only [(mem_WEta.mp hW).2]
            _ = (𝒲.card : ℝ) * (2 * δ') := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [hsum]
        calc _ ≤ (((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
                ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1)) *
              ((𝒲.card : ℝ) * (2 * δ')) := mul_le_mul_of_nonneg_left hsum_le hq_nn
          _ = 2 * δ' * ((𝒲.card : ℝ) * (((2 : ℝ) ^ (Module.finrank (ZMod 2) V - ℓ) - 1) /
                ((2 : ℝ) ^ (Module.finrank (ZMod 2) V) - 1))) := by ring
          _ ≤ 2 * δ' * (16 * expect ⇑f) :=
              mul_le_mul_of_nonneg_left hW_prob (by positivity)
          _ = 32 * δ' * expect ⇑f := by ring
      calc l2NormSq (fun L ↦ G L - f₂ L)
          = expect (fun L ↦ (G L - f₂ L) ^ 2) := l2NormSq_def _
        _ ≤ expect (fun L ↦
              (1 - f L) * zPoints (ℓ := ℓ) 𝒳 L + (1 - f L) * zHyperplanes (ℓ := ℓ) 𝒲 L) :=
            expect_mono hpt
        _ = expect (fun L ↦ (1 - f L) * zPoints (ℓ := ℓ) 𝒳 L) +
              expect (fun L ↦ (1 - f L) * zHyperplanes (ℓ := ℓ) 𝒲 L) := expect_add _ _
        _ ≤ 32 * δ' * expect ⇑f + 32 * δ' * expect ⇑f := add_le_add hX_rem hW_rem
        _ = 64 * δ' * expect ⇑f := by ring
    have heq5 : l2NormSq (fun L ↦ f₂ L - g L) ≤ 6272 * δ' * expect ⇑f := by
      rw [l2NormSq_sub_comm]
      have hsplit : (fun L ↦ g L - f₂ L) = fun L ↦ (g L - G L) + (G L - f₂ L) := by
        ext L; ring
      have hE_sq : (expect ⇑f) ^ 2 ≤ δ' * expect ⇑f := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hexp_le_delta' (expect_nonneg hf_nn)
      have hg_G' : l2NormSq (fun L ↦ g L - G L) ≤ 3072 * δ' * expect ⇑f :=
        hg_G.trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hE_sq (by norm_num))
      calc l2NormSq (fun L ↦ g L - f₂ L)
          ≤ 2 * l2NormSq (fun L ↦ g L - G L) + 2 * l2NormSq (fun L ↦ G L - f₂ L) := by
            rw [hsplit]; exact l2NormSq_add_le_two_mul _ _
        _ ≤ 2 * (3072 * δ' * expect ⇑f) + 2 * (64 * δ' * expect ⇑f) :=
            add_le_add (mul_le_mul_of_nonneg_left hg_G' (by norm_num))
              (mul_le_mul_of_nonneg_left hG_f2 (by norm_num))
        _ = 6272 * δ' * expect ⇑f := by ring
    have hfg_exp : l2NormSq (fun L ↦ f L - g L) ≤ (δ₀ / 2) * expect ⇑f := by
      have hsplit : (fun L ↦ f L - g L) =
          fun L ↦ (f L - f₁ L) + (f₁ L - f₂ L) + (f₂ L - g L) := by
        ext L; ring
      have hrpow_bound : 6 * Ch ^ 2 * δ' ^ ((1 : ℝ) / 8) ≤ δ₀ / 8 := by
        have hpow8 : ((δ₀ / (48 * Ch ^ 2)) ^ 8) ^ ((1 : ℝ) / 8) = δ₀ / (48 * Ch ^ 2) := by
          rw [← Real.rpow_natCast (δ₀ / (48 * Ch ^ 2)) 8,
            ← Real.rpow_mul (by positivity : 0 ≤ δ₀ / (48 * Ch ^ 2))]
          norm_num
        have hle := Real.rpow_le_rpow hδ'_pos.le hδ'_le_pow (by positivity : (0 : ℝ) ≤ 1 / 8)
        rw [hpow8] at hle
        calc 6 * Ch ^ 2 * δ' ^ ((1 : ℝ) / 8)
            ≤ 6 * Ch ^ 2 * (δ₀ / (48 * Ch ^ 2)) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = δ₀ / 8 := by field_simp [hCh.ne']; norm_num
      have hconst_le : 3 * (2 * ε_h + 2 * Ch ^ 2 * δ' ^ ((1 : ℝ) / 8)) +
          3 * (2 * ξ) + 3 * (6272 * δ') ≤ δ₀ / 2 := by
        have h1 : 6 * ε_h = δ₀ / 8 := by dsimp [ε_h]; ring
        have h2 : 6 * ξ ≤ δ₀ / 8 := by linarith only [hξ_le]
        have h3 : 18816 * δ' ≤ δ₀ / 8 := by linarith only [hδ'_le_lin]
        linarith only [h1, h2, h3, hrpow_bound]
      have hsum3 := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left heq3 (by norm_num : (0 : ℝ) ≤ 3))
          (mul_le_mul_of_nonneg_left heq4 (by norm_num : (0 : ℝ) ≤ 3)))
        (mul_le_mul_of_nonneg_left heq5 (by norm_num : (0 : ℝ) ≤ 3))
      calc l2NormSq (fun L ↦ f L - g L)
          ≤ 3 * l2NormSq (fun L ↦ f L - f₁ L) + 3 * l2NormSq (fun L ↦ f₁ L - f₂ L) +
              3 * l2NormSq (fun L ↦ f₂ L - g L) := by
            rw [hsplit]; exact l2NormSq_three_add_le _ _ _
        _ ≤ (3 * (2 * ε_h + 2 * Ch ^ 2 * δ' ^ ((1 : ℝ) / 8)) +
              3 * (2 * ξ) + 3 * (6272 * δ')) * expect ⇑f := by
            linarith only [hsum3]
        _ ≤ (δ₀ / 2) * expect ⇑f :=
            mul_le_mul_of_nonneg_right hconst_le (expect_nonneg hf_nn)
    have hfg_var : l2NormSq (fun L ↦ f L - g L) ≤ δ * variance ⇑f :=
      calc l2NormSq (fun L ↦ f L - g L)
          ≤ (δ₀ / 2) * expect ⇑f := hfg_exp
        _ ≤ (δ₀ / 2) * (2 * variance ⇑f) :=
            mul_le_mul_of_nonneg_left hexp_le_two_var (by positivity)
        _ = δ₀ * variance ⇑f := by ring
        _ ≤ δ * variance ⇑f := mul_le_mul_of_nonneg_right hδ₀_le_δ (variance_nonneg ⇑f)
    have hgG_var : l2NormSq (fun L ↦ g L - G L) ≤ 12288 * (variance ⇑f) ^ 2 := by
      have hsq : (expect ⇑f) ^ 2 ≤ (2 * variance ⇑f) ^ 2 :=
        pow_le_pow_left₀ (expect_nonneg hf_nn) hexp_le_two_var 2
      calc l2NormSq (fun L ↦ g L - G L)
          ≤ 3072 * (expect ⇑f) ^ 2 := hg_G
        _ ≤ 3072 * (2 * variance ⇑f) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 12288 * (variance ⇑f) ^ 2 := by ring
    exact ⟨𝒳, 𝒲, hX0, hWdim, hfg_var, hvar_le_delta, hgG_var⟩

end HeavyFunctionBounds

section MainTheorem

/-- **Main FKN theorem for the binary Grassmann scheme** (`\label{thm:main}`, `main.tex:147-158`):
there exists an absolute constant `C > 0` such that for all `δ > 0`, there exist `ε > 0` and
`T : ℕ` such that for every finite-dimensional $\mathbb{F}_2$-vector space `V` and every
$\ell < \dim V$ with $\ell, \dim V - \ell \ge T$, any Boolean function
$f \colon \sqbinom{V}{\ell} \to \{0, 1\}$ satisfying
$\|f - P_{\le 1} f\|_2^2 \le \varepsilon\,\mathrm{var}(f)$ satisfies $\mathrm{var}(f) \le \delta$,
and there exist nonzero points $\mathcal{X} \subseteq V \setminus \{0\}$ and hyperplanes
$\mathcal{W}$ such that $g(L) = \sum_{x \in \mathcal{X}} 1_{x \in L} +
\sum_{W \in \mathcal{W}} 1_{L \le W}$ satisfies either $\|f - g\|_2^2 \le \delta\,\mathrm{var}(f)$
or $\|(1 - f) - g\|_2^2 \le \delta\,\mathrm{var}(f)$, and
$\|g - G\|_2^2 \le C\,\mathrm{var}(f)^2$ where $G = \mathrm{boolRound}(g)$. -/
theorem main_theorem :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → ∃ ε > 0, ∃ T : ℕ,
      ∀ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] {ℓ : ℕ},
        ℓ < Module.finrank (ZMod 2) V →
        T ≤ ℓ → T ≤ Module.finrank (ZMod 2) V - ℓ →
        ∀ {f : Space (ZMod 2) V ℓ}, (∀ L, f L = 0 ∨ f L = 1) →
          l2NormSq ⇑(f - projLeOne ℓ f) ≤ ε * variance ⇑f →
          ∃ (𝒳 : Finset V) (𝒲 : Finset (Submodule (ZMod 2) V)),
            (∀ x ∈ 𝒳, x ≠ 0) ∧
            (∀ W ∈ 𝒲, Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V) ∧
            let g : Grassmannian (ZMod 2) ℓ V → ℝ :=
              fun L ↦ zPoints (ℓ := ℓ) 𝒳 L + zHyperplanes (ℓ := ℓ) 𝒲 L
            let G := boolRound g
            (l2NormSq (fun L ↦ f L - g L) ≤ δ * variance ⇑f ∨
              l2NormSq (fun L ↦ (1 - f L) - g L) ≤ δ * variance ⇑f) ∧
            variance ⇑f ≤ δ ∧
            l2NormSq (fun L ↦ g L - G L) ≤ C * (variance ⇑f) ^ 2 := by
  refine ⟨12288, by norm_num, fun {δ} hδ ↦ ?_⟩
  obtain ⟨ε, hε, T, hT2, hhalf⟩ := main_theorem_of_expect_le_half hδ
  refine ⟨ε, hε, T, fun {V} _ _ _ {ℓ} hℓn_lt hTℓ hTnℓ {f} hf_bool hclose ↦ ?_⟩
  by_cases hf_half : expect ⇑f ≤ 1 / 2
  · obtain ⟨𝒳, 𝒲, hX0, hWdim, hfg, hvar, hgG⟩ :=
      hhalf hℓn_lt hTℓ hTnℓ hf_bool hf_half hclose
    exact ⟨𝒳, 𝒲, hX0, hWdim, Or.inl hfg, hvar, hgG⟩
  · let f' : Space (ZMod 2) V ℓ := WithLp.toLp 2 fun L ↦ 1 - f L
    have hf'_bool : ∀ L, f' L = 0 ∨ f' L = 1 := fun L ↦ by
      rcases hf_bool L with h | h <;> [right; left] <;> simp [f', h]
    have hf'_half : expect ⇑f' ≤ 1 / 2 := by
      have hex : expect ⇑f' = 1 - expect ⇑f := expect_one_sub hℓn_lt.le ⇑f
      linarith
    have hvar_eq : variance ⇑f' = variance ⇑f := variance_one_sub hℓn_lt.le ⇑f
    have hclose' : l2NormSq ⇑(f' - projLeOne ℓ f') ≤ ε * variance ⇑f' := by
      have hproj : projLeOne ℓ f' = WithLp.toLp 2 fun L ↦ 1 - projLeOne ℓ f L :=
        projLeOne_one_sub (by omega : 1 ≤ ℓ) f
      have hsq : l2NormSq ⇑(f' - projLeOne ℓ f') = l2NormSq ⇑(f - projLeOne ℓ f) := by
        rw [l2NormSq_def, l2NormSq_def]
        congr 1; ext L
        change (f' L - projLeOne ℓ f' L) ^ 2 = (f L - projLeOne ℓ f L) ^ 2
        rw [hproj]
        change ((1 - f L) - (1 - projLeOne ℓ f L)) ^ 2 = (f L - projLeOne ℓ f L) ^ 2
        ring
      rwa [hsq, hvar_eq]
    obtain ⟨𝒳, 𝒲, hX0, hWdim, hfg', hvar', hgG'⟩ :=
      hhalf hℓn_lt hTℓ hTnℓ hf'_bool hf'_half hclose'
    rw [hvar_eq] at hfg' hvar' hgG'
    exact ⟨𝒳, 𝒲, hX0, hWdim, Or.inr hfg', hvar', hgG'⟩

/-- Joint non-vacuity of the hypotheses of `main_theorem`: for every `T : ℕ` and `ε ≥ 0`,
there exist dimensions `ℓ < n` with `ℓ, n - ℓ ≥ T` and a non-constant Boolean function
$f \colon \sqbinom{\mathbb{F}_2^n}{\ell} \to \{0, 1\}$ with $\mathrm{var}(f) > 0$ and
$\|f - P_{\le 1} f\|_2^2 \le \varepsilon\,\mathrm{var}(f)$ (witnessed by a point indicator
in $J_{\le 1}$). -/
theorem main_theorem_nonvacuous (T : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (n ℓ : ℕ) (f : Space (ZMod 2) (Fin n → ZMod 2) ℓ),
      ℓ < n ∧ T ≤ ℓ ∧ T ≤ n - ℓ ∧
      (∀ L, f L = 0 ∨ f L = 1) ∧ 0 < variance ⇑f ∧
      l2NormSq ⇑(f - projLeOne ℓ f) ≤ ε * variance ⇑f := by
  let ℓ := max T 2
  let n := 2 * ℓ
  have hℓ : 2 ≤ ℓ := le_max_right _ _
  have hn_eq : n = 2 * ℓ := rfl
  have hn_pos : 0 < n := by rw [hn_eq]; omega
  have hℓn_lt : ℓ < n := by rw [hn_eq]; omega
  have hTn : T ≤ n - ℓ := by
    rw [hn_eq, show 2 * ℓ - ℓ = ℓ by omega]
    exact le_max_left _ _
  let e₀ : Fin n → ZMod 2 := Pi.single ⟨0, hn_pos⟩ 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have hv := congrFun h ⟨0, hn_pos⟩
    simp [e₀] at hv
  let f : Space (ZMod 2) (Fin n → ZMod 2) ℓ := pointIndicator (F := ZMod 2) e₀ ℓ
  have hdim : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := Module.finrank_fin_fun (ZMod 2)
  have hexp : expect ⇑f = ((2 : ℝ) ^ ℓ - 1) / ((2 : ℝ) ^ n - 1) := by
    change expect (fun L ↦ pointIndicator (F := ZMod 2) e₀ ℓ L) = _
    rw [expect_point_indicator (V := Fin n → ZMod 2) (le_trans (by decide : 1 ≤ 2) hℓ)
      (by rw [hdim]; exact hℓn_lt.le) he₀, hdim]
  have h2l : (4 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ
  have h2n : (2 : ℝ) ^ ℓ < (2 : ℝ) ^ n :=
    pow_lt_pow_right₀ (by norm_num) hℓn_lt
  have hexp_pos : 0 < expect ⇑f := by
    rw [hexp]; exact div_pos (by linarith) (by linarith)
  have hexp_lt_one : expect ⇑f < 1 := by
    rw [hexp, div_lt_one (by linarith)]; linarith
  have hvar_pos : 0 < variance ⇑f := by
    rw [variance_eq_expect_mul_one_sub_of_boolean (by rw [hdim]; exact hℓn_lt.le)
      (pointIndicator_zero_or_one e₀ ℓ)]
    exact mul_pos hexp_pos (by linarith)
  have hf_deg : f ∈ inclSubspace (F := ZMod 2) (V := Fin n → ZMod 2) ℓ 1 :=
    pointIndicator_mem_inclSubspace_one he₀ ℓ
  have hclose : l2NormSq ⇑(f - projLeOne ℓ f) ≤ ε * variance ⇑f := by
    rw [projLeOne_eq_self_of_mem hf_deg, sub_self]
    change l2NormSq (0 : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) → ℝ) ≤ _
    rw [l2NormSq_zero]
    exact mul_nonneg hε hvar_pos.le
  exact ⟨n, ℓ, f, hℓn_lt, le_max_left _ _, hTn,
    pointIndicator_zero_or_one e₀ ℓ, hvar_pos, hclose⟩

end MainTheorem

section DegreeTwoCounterexample

/-- Point $x(i) = e_i \in \mathbb{F}_2^n$ of the Section 4 degree-$2$ construction
(`main.tex:676`). -/
def deg2CounterexamplePoint {n : ℕ} (i : Fin n) : Fin n → ZMod 2 :=
  Pi.single i 1

/-- Definitional unfolding of `deg2CounterexamplePoint`. -/
theorem deg2CounterexamplePoint_def {n : ℕ} (i : Fin n) :
    deg2CounterexamplePoint i = Pi.single i 1 := by
  rfl

/-- Every point `deg2CounterexamplePoint i` is nonzero. -/
theorem deg2CounterexamplePoint_ne_zero {n : ℕ} (i : Fin n) :
    deg2CounterexamplePoint i ≠ 0 := by
  intro h
  have hv := congrFun h i
  simp [deg2CounterexamplePoint_def] at hv

/-- Hyperplane $W(i) = \{x \in \mathbb{F}_2^n : \sum_{j \ne i} x_j = 0\}$ of the Section 4
degree-$2$ construction (`main.tex:678`). -/
def deg2CounterexampleHyperplane {n : ℕ} (i : Fin n) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {x | ∑ j ∈ Finset.univ.erase i, x j = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ j ∈ Finset.univ.erase i, (x j + y j) = 0
    change ∑ j ∈ Finset.univ.erase i, x j = 0 at hx
    change ∑ j ∈ Finset.univ.erase i, y j = 0 at hy
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  smul_mem' c {x} hx := by
    change ∑ j ∈ Finset.univ.erase i, c * x j = 0
    change ∑ j ∈ Finset.univ.erase i, x j = 0 at hx
    rw [← Finset.mul_sum, hx, mul_zero]

/-- Definitional unfolding of `deg2CounterexampleHyperplane`. -/
theorem deg2CounterexampleHyperplane_def {n : ℕ} (i : Fin n) :
    (deg2CounterexampleHyperplane i : Set (Fin n → ZMod 2)) =
      {x | ∑ j ∈ Finset.univ.erase i, x j = 0} := by
  rfl

/-- Membership characterization for `deg2CounterexampleHyperplane`. -/
@[simp, grind =]
theorem mem_deg2CounterexampleHyperplane_iff {n : ℕ} (i : Fin n) (x : Fin n → ZMod 2) :
    x ∈ deg2CounterexampleHyperplane i ↔ ∑ j ∈ Finset.univ.erase i, x j = 0 := by
  rfl

/-- Incidence equivalence $x(i) \in W(j) \iff i = j$ (`main.tex:674-678`). -/
theorem deg2CounterexamplePoint_mem_hyperplane_iff {n : ℕ} (i j : Fin n) :
    deg2CounterexamplePoint i ∈ deg2CounterexampleHyperplane j ↔ i = j := by
  rw [mem_deg2CounterexampleHyperplane_iff, deg2CounterexamplePoint_def]
  by_cases hij : i = j
  · subst hij
    have h0 : ∑ k ∈ Finset.univ.erase i, (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1 _
    simp [h0]
  · have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have h1 : ∑ k ∈ Finset.univ.erase j, (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) k = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        exact Pi.single_eq_of_ne hki _
      · intro hi_not
        exact absurd hi_mem hi_not
    simp [hij, h1]

/-- For $2 \le n$, each `deg2CounterexampleHyperplane i` is a hyperplane of
$\mathbb{F}_2^n$. -/
theorem deg2CounterexampleHyperplane_finrank {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    Module.finrank (ZMod 2) (deg2CounterexampleHyperplane i) + 1 =
      Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
  have hne : ∃ j : Fin n, j ≠ i := by
    by_cases hi0 : i.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
  obtain ⟨j, hji⟩ := hne
  let lin : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ ∑ k ∈ Finset.univ.erase i, x k
      map_add' := fun x y ↦ by
        change ∑ k ∈ Finset.univ.erase i, (x k + y k) =
          (∑ k ∈ Finset.univ.erase i, x k) + ∑ k ∈ Finset.univ.erase i, y k
        rw [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        change ∑ k ∈ Finset.univ.erase i, c * x k = c * ∑ k ∈ Finset.univ.erase i, x k
        rw [← Finset.mul_sum] }
  have hker : LinearMap.ker lin = deg2CounterexampleHyperplane i := by
    ext x; rfl
  have hsurj : LinearMap.range lin = ⊤ := by
    rw [eq_top_iff]
    intro c _
    by_cases hc : c = 0
    · subst hc; exact Submodule.zero_mem _
    · have hc1 : c = 1 := by
        fin_cases c
        · exact absurd rfl hc
        · rfl
      subst hc1
      refine ⟨deg2CounterexamplePoint j, ?_⟩
      change ∑ k ∈ Finset.univ.erase i, deg2CounterexamplePoint j k = 1
      rw [Finset.sum_eq_single j]
      · simp [deg2CounterexamplePoint_def]
      · intro k _ hkj; simp [deg2CounterexamplePoint_def, hkj]
      · intro hj_not; exact absurd (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hj_not
  have hrk := LinearMap.finrank_range_add_finrank_ker lin
  rw [hsurj, finrank_top, Module.finrank_self, hker] at hrk
  omega

/-- Degree-$2$ Boolean counterexample function
$f(L) = \sum_{i = 1}^n \mathbf{1}_{x(i) \in L \le W(i)}$ (`main.tex:680-681`). -/
def deg2CounterexampleFun {n : ℕ} (ℓ : ℕ) : Space (ZMod 2) (Fin n → ZMod 2) ℓ :=
  WithLp.toLp 2 fun L ↦ ∑ i : Fin n,
    pointIndicator (F := ZMod 2) (deg2CounterexamplePoint i) ℓ L *
      hyperplaneIndicator (F := ZMod 2) (deg2CounterexampleHyperplane i) ℓ L

/-- Definitional unfolding of `deg2CounterexampleFun`. -/
theorem deg2CounterexampleFun_def {n : ℕ} (ℓ : ℕ) :
    deg2CounterexampleFun (n := n) ℓ =
      WithLp.toLp 2 fun L ↦ ∑ i : Fin n,
        pointIndicator (F := ZMod 2) (deg2CounterexamplePoint i) ℓ L *
          hyperplaneIndicator (F := ZMod 2) (deg2CounterexampleHyperplane i) ℓ L := by
  rfl

/-- Coordinate evaluation of `deg2CounterexampleFun`. -/
@[simp, grind =]
theorem deg2CounterexampleFun_apply {n : ℕ} (ℓ : ℕ)
    (L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2)) :
    deg2CounterexampleFun (n := n) ℓ L =
      ∑ i : Fin n,
        pointIndicator (F := ZMod 2) (deg2CounterexamplePoint i) ℓ L *
          hyperplaneIndicator (F := ZMod 2) (deg2CounterexampleHyperplane i) ℓ L := by
  rfl

/-- `deg2CounterexampleFun ℓ` is `{0, 1}`-valued for all `n` and `ℓ` (`main.tex:681`). -/
theorem deg2CounterexampleFun_zero_or_one {n : ℕ} (ℓ : ℕ)
    (L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2)) :
    deg2CounterexampleFun (n := n) ℓ L = 0 ∨ deg2CounterexampleFun (n := n) ℓ L = 1 := by
  classical
  rw [deg2CounterexampleFun_apply]
  by_cases hex : ∃ i : Fin n,
      deg2CounterexamplePoint i ∈ L.submodule ∧ L.submodule ≤ deg2CounterexampleHyperplane i
  · obtain ⟨i₀, hi₀_pt, hi₀_hyp⟩ := hex
    right
    rw [Finset.sum_eq_single i₀]
    · rw [pointIndicator_apply_of_mem hi₀_pt, hyperplaneIndicator_apply_of_le hi₀_hyp, mul_one]
    · intro j _ hji
      by_cases hj_pt : deg2CounterexamplePoint j ∈ L.submodule
      · have hnot : ¬ L.submodule ≤ deg2CounterexampleHyperplane j := fun hle ↦
          hji ((deg2CounterexamplePoint_mem_hyperplane_iff i₀ j).mp (hle hi₀_pt)).symm
        rw [hyperplaneIndicator_apply_of_not_le hnot, mul_zero]
      · rw [pointIndicator_apply_of_notMem hj_pt, zero_mul]
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  · left
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi_pt : deg2CounterexamplePoint i ∈ L.submodule
    · have hnot : ¬ L.submodule ≤ deg2CounterexampleHyperplane i := fun hle ↦
        hex ⟨i, hi_pt, hle⟩
      rw [hyperplaneIndicator_apply_of_not_le hnot, mul_zero]
    · rw [pointIndicator_apply_of_notMem hi_pt, zero_mul]

private lemma point_and_hyperplane_mem_inclSubspace_two {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {x : V} (hx : x ≠ 0)
    {W : Submodule (ZMod 2) V} (hW : Module.finrank (ZMod 2) W + 1 = Module.finrank (ZMod 2) V)
    (hxW : x ∈ W) :
    (WithLp.toLp 2 fun L : Grassmannian (ZMod 2) ℓ V ↦
      pointIndicator (F := ZMod 2) x ℓ L * hyperplaneIndicator (F := ZMod 2) W ℓ L) ∈
      inclSubspace (F := ZMod 2) (V := V) ℓ 2 := by
  classical
  let span2 (y : V) (hy : y ∉ W) : Grassmannian (ZMod 2) 2 V :=
    ⟨(ZMod 2 ∙ x) ⊔ (ZMod 2 ∙ y), Module.Finite.of_finite, by
      have hyx : y ∉ ZMod 2 ∙ x := fun hm ↦
        hy ((Submodule.span_singleton_le_iff_mem _ _).mpr hxW hm)
      rw [Submodule.finrank_sup_span_singleton hyx, finrank_span_singleton hx]⟩
  let c : ℝ := ((2 : ℝ) ^ (ℓ - 1))⁻¹
  let w : Space (ZMod 2) V 2 := WithLp.toLp 2 fun I ↦
    ∑ y ∈ Finset.univ.filter (fun y : V ↦ y ∉ W),
      if (ZMod 2 ∙ x) ⊔ (ZMod 2 ∙ y) = I.submodule then c else 0
  have hwt : ∀ L : Grassmannian (ZMod 2) ℓ V, inclOpAdj (F := ZMod 2) (V := V) 2 ℓ w L =
      ((Finset.univ.filter fun y : V ↦
        y ∉ W ∧ x ∈ L.submodule ∧ y ∈ L.submodule).card : ℝ) * c := by
    intro L
    rw [inclOpAdj_apply_filter]
    have hswap : (∑ I ∈ Finset.univ.filter
          (fun I : Grassmannian (ZMod 2) 2 V ↦ I.submodule ≤ L.submodule),
          w I) =
        ∑ y ∈ Finset.univ.filter (fun y : V ↦ y ∉ W),
          ∑ I ∈ Finset.univ.filter
            (fun I : Grassmannian (ZMod 2) 2 V ↦ I.submodule ≤ L.submodule),
            if (ZMod 2 ∙ x) ⊔ (ZMod 2 ∙ y) = I.submodule then c else 0 := by
      simp only [w]
      exact Finset.sum_comm
    rw [hswap]
    have heach : ∀ y ∈ Finset.univ.filter (fun y : V ↦ y ∉ W),
        (∑ I ∈ Finset.univ.filter
            (fun I : Grassmannian (ZMod 2) 2 V ↦ I.submodule ≤ L.submodule),
          if (ZMod 2 ∙ x) ⊔ (ZMod 2 ∙ y) = I.submodule then c else 0) =
          if x ∈ L.submodule ∧ y ∈ L.submodule then c else 0 := by
      intro y hy
      have hyW : y ∉ W := (Finset.mem_filter.mp hy).2
      let I₀ := span2 y hyW
      have hI₀_sub : I₀.submodule = (ZMod 2 ∙ x) ⊔ (ZMod 2 ∙ y) := rfl
      have hiff : I₀.submodule ≤ L.submodule ↔ x ∈ L.submodule ∧ y ∈ L.submodule := by
        rw [hI₀_sub, sup_le_iff, Submodule.span_singleton_le_iff_mem,
          Submodule.span_singleton_le_iff_mem]
      by_cases hxy : x ∈ L.submodule ∧ y ∈ L.submodule
      · have hI₀_mem : I₀ ∈ Finset.univ.filter
            (fun I : Grassmannian (ZMod 2) 2 V ↦ I.submodule ≤ L.submodule) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiff.mpr hxy⟩
        simp only [hxy]
        rw [Finset.sum_eq_single I₀]
        · simp [hI₀_sub]
        · intro I _ hIne
          rw [ite_eq_right_iff]; intro heq
          exact absurd (Grassmannian.ext (hI₀_sub.trans heq)) hIne.symm
        · intro hno; exact absurd hI₀_mem hno
      · simp only [hxy, ↓reduceIte]
        refine Finset.sum_eq_zero fun I hI ↦ ?_
        rw [ite_eq_right_iff]; intro heq
        have hle : I₀.submodule ≤ L.submodule := by
          rw [hI₀_sub, heq]
          exact (Finset.mem_filter.mp hI).2
        exact absurd (hiff.mp hle) hxy
    rw [Finset.sum_congr rfl heach, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  have hfun_eq : (WithLp.toLp 2 fun L : Grassmannian (ZMod 2) ℓ V ↦
        pointIndicator (F := ZMod 2) x ℓ L * hyperplaneIndicator (F := ZMod 2) W ℓ L) =
      pointIndicator (F := ZMod 2) x ℓ - inclOpAdj (F := ZMod 2) (V := V) 2 ℓ w := by
    ext L
    change pointIndicator (F := ZMod 2) x ℓ L * hyperplaneIndicator (F := ZMod 2) W ℓ L =
      pointIndicator (F := ZMod 2) x ℓ L - inclOpAdj (F := ZMod 2) (V := V) 2 ℓ w L
    rw [hwt L]
    by_cases hxL : x ∈ L.submodule
    · by_cases hLW : L.submodule ≤ W
      · have hcard0 : (Finset.univ.filter fun y : V ↦
            y ∉ W ∧ x ∈ L.submodule ∧ y ∈ L.submodule).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y _ hy
          exact hy.1 (hLW hy.2.2)
        rw [hcard0, Nat.cast_zero, zero_mul, sub_zero, pointIndicator_apply_of_mem hxL,
          hyperplaneIndicator_apply_of_le hLW, mul_one]
      · have hsup_top : L.submodule ⊔ W = ⊤ := by
          have hlt : W < L.submodule ⊔ W := lt_of_le_of_ne le_sup_right fun heq ↦
            hLW (heq ▸ le_sup_left)
          exact Submodule.eq_top_of_finrank_eq (by
            have := Submodule.finrank_lt_finrank_of_lt hlt
            have := Submodule.finrank_le (L.submodule ⊔ W)
            omega)
        have hinf_dim : Module.finrank (ZMod 2) ↥(L.submodule ⊓ W) = ℓ - 1 := by
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq L.submodule W
          rw [hsup_top, finrank_top, L.finrank_submodule] at hmod
          omega
        let sL := Finset.univ.filter fun y : V ↦ y ∈ L.submodule
        have hsL_card : sL.card = 2 ^ ℓ := by
          have hbij : sL.card = Fintype.card ↥L.submodule := by
            refine Finset.card_bij (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
          rw [hbij, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2, L.finrank_submodule]
        have hsLW_card : (sL.filter fun y : V ↦ y ∈ W).card = 2 ^ (ℓ - 1) := by
          have hbij : (sL.filter fun y : V ↦ y ∈ W).card = Fintype.card ↥(L.submodule ⊓ W) := by
            refine Finset.card_bij (fun y hy ↦ ⟨y, by
                have h := Finset.mem_filter.mp hy
                exact ⟨(Finset.mem_filter.mp h.1).2, h.2⟩⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, y.2.1⟩, y.2.2⟩, rfl⟩)
          rw [hbij, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2, hinf_dim]
        have hsplit_card :=
          Finset.card_filter_add_card_filter_not (p := fun y : V ↦ y ∈ W) (s := sL)
        have hcard_not : (Finset.univ.filter fun y : V ↦
            y ∉ W ∧ x ∈ L.submodule ∧ y ∈ L.submodule).card = 2 ^ (ℓ - 1) := by
          have heq_f : Finset.univ.filter (fun y : V ↦ y ∉ W ∧ x ∈ L.submodule ∧ y ∈ L.submodule) =
              sL.filter (fun y : V ↦ y ∉ W) := by
            ext y; simp [sL, hxL, and_comm]
          rw [heq_f]
          have hpow2 : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
            rw [← pow_succ', show ℓ - 1 + 1 = ℓ by omega]
          omega
        rw [hcard_not, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity),
          pointIndicator_apply_of_mem hxL, hyperplaneIndicator_apply_of_not_le hLW, mul_zero,
          sub_self]
    · have hcard0 : (Finset.univ.filter fun y : V ↦
          y ∉ W ∧ x ∈ L.submodule ∧ y ∈ L.submodule).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hy
        exact hxL hy.2.1
      rw [hcard0, Nat.cast_zero, zero_mul, sub_zero, pointIndicator_apply_of_notMem hxL, zero_mul]
  rw [hfun_eq]
  refine Submodule.sub_mem _ ?_ ⟨w, rfl⟩
  exact inclSubspace_mono (by decide : 1 ≤ 2) hℓ (pointIndicator_mem_inclSubspace_one hx ℓ)

/-- `deg2CounterexampleFun ℓ` lies in the degree-$2$ inclusion subspace `inclSubspace ℓ 2`
for all `2 ≤ ℓ ≤ n` (`main.tex:681`). -/
theorem deg2CounterexampleFun_mem_inclSubspace_two {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓn : ℓ ≤ n) :
    deg2CounterexampleFun (n := n) ℓ ∈
      inclSubspace (F := ZMod 2) (V := Fin n → ZMod 2) ℓ 2 := by
  have hn2 : 2 ≤ n := le_trans hℓ hℓn
  have hsum : deg2CounterexampleFun (n := n) ℓ =
      ∑ i : Fin n, WithLp.toLp 2 fun L : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) ↦
        pointIndicator (F := ZMod 2) (deg2CounterexamplePoint i) ℓ L *
          hyperplaneIndicator (F := ZMod 2) (deg2CounterexampleHyperplane i) ℓ L := by
    ext L
    rw [deg2CounterexampleFun_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  exact point_and_hyperplane_mem_inclSubspace_two hℓ (deg2CounterexamplePoint_ne_zero i)
    (deg2CounterexampleHyperplane_finrank hn2 i)
    ((deg2CounterexamplePoint_mem_hyperplane_iff i i).mpr rfl)

private lemma exists_le_and_le_and_finrank_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] {u a : Submodule (ZMod 2) V} (hua : u ≤ a) (d : ℕ)
    (hd : d ≤ Module.finrank (ZMod 2) a - Module.finrank (ZMod 2) u) :
    ∃ w : Submodule (ZMod 2) V, u ≤ w ∧ w ≤ a ∧
      Module.finrank (ZMod 2) w = Module.finrank (ZMod 2) u + d := by
  induction d with
  | zero => exact ⟨u, le_rfl, hua, rfl⟩
  | succ d ih =>
    obtain ⟨w, huw, hwa, hdimw⟩ := ih (Nat.le_of_succ_le hd)
    have hnot : ¬ a ≤ w := fun haw ↦ by
      have := Submodule.finrank_mono haw
      omega
    obtain ⟨v, hva, hvw⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
    refine ⟨w ⊔ (ZMod 2 ∙ v), huw.trans le_sup_left,
      sup_le hwa ((Submodule.span_singleton_le_iff_mem _ _).mpr hva), ?_⟩
    rw [Submodule.finrank_sup_span_singleton hvw, hdimw, add_assoc]

/-- For `2 ≤ ℓ < n`, `deg2CounterexampleFun ℓ` attains both `0` and `1` and is therefore
non-constant. -/
theorem deg2CounterexampleFun_nontrivial {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓn : ℓ < n) :
    (∃ L, deg2CounterexampleFun (n := n) ℓ L = 1) ∧
      (∃ L, deg2CounterexampleFun (n := n) ℓ L = 0) := by
  classical
  have hn2 : 2 ≤ n := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hx0_mem : deg2CounterexamplePoint i₀ ∈ deg2CounterexampleHyperplane i₀ :=
    (deg2CounterexamplePoint_mem_hyperplane_iff i₀ i₀).mpr rfl
  have hW0_dim : Module.finrank (ZMod 2) (deg2CounterexampleHyperplane i₀) = n - 1 := by
    have h := deg2CounterexampleHyperplane_finrank hn2 i₀
    rw [Module.finrank_fin_fun] at h
    omega
  obtain ⟨L₁, hxL₁, hLW₁, hdim_L₁⟩ := exists_le_and_le_and_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hx0_mem) (ℓ - 1) (by
      rw [hW0_dim, finrank_span_singleton (deg2CounterexamplePoint_ne_zero i₀)]
      omega)
  have hdim_L₁' : Module.finrank (ZMod 2) L₁ = ℓ := by
    rw [hdim_L₁, finrank_span_singleton (deg2CounterexamplePoint_ne_zero i₀)]; omega
  let G₁ : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) := ⟨L₁, Module.Finite.of_finite, hdim_L₁'⟩
  have hG₁_val : deg2CounterexampleFun (n := n) ℓ G₁ = 1 := by
    rw [deg2CounterexampleFun_apply, Finset.sum_eq_single i₀]
    · rw [pointIndicator_apply_of_mem ((Submodule.span_singleton_le_iff_mem _ _).mp hxL₁),
        hyperplaneIndicator_apply_of_le hLW₁, mul_one]
    · intro j _ hji
      by_cases hj_pt : deg2CounterexamplePoint j ∈ G₁.submodule
      · have hnot : ¬ G₁.submodule ≤ deg2CounterexampleHyperplane j := fun hle ↦
          hji ((deg2CounterexamplePoint_mem_hyperplane_iff i₀ j).mp
            (hle ((Submodule.span_singleton_le_iff_mem _ _).mp hxL₁))).symm
        rw [hyperplaneIndicator_apply_of_not_le hnot, mul_zero]
      · rw [pointIndicator_apply_of_notMem hj_pt, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  let U : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    (ZMod 2 ∙ deg2CounterexamplePoint i₀) ⊔ (ZMod 2 ∙ deg2CounterexamplePoint i₁)
  have hU_dim : Module.finrank (ZMod 2) U = 2 := by
    have hnot : deg2CounterexamplePoint i₁ ∉ ZMod 2 ∙ deg2CounterexamplePoint i₀ := by
      intro hm
      have hmem0 := (Submodule.span_singleton_le_iff_mem _ _).mpr
        ((deg2CounterexamplePoint_mem_hyperplane_iff i₀ i₀).mpr rfl) hm
      exact hi01 ((deg2CounterexamplePoint_mem_hyperplane_iff i₁ i₀).mp hmem0).symm
    rw [Submodule.finrank_sup_span_singleton hnot,
      finrank_span_singleton (deg2CounterexamplePoint_ne_zero i₀)]
  obtain ⟨L₀, hUL₀, _, hdim_L₀⟩ := exists_le_and_le_and_finrank_eq (le_top : U ≤ ⊤) (ℓ - 2)
    (by rw [finrank_top, Module.finrank_fin_fun, hU_dim]; omega)
  have hdim_L₀' : Module.finrank (ZMod 2) L₀ = ℓ := by rw [hdim_L₀, hU_dim]; omega
  let G₀ : Grassmannian (ZMod 2) ℓ (Fin n → ZMod 2) := ⟨L₀, Module.Finite.of_finite, hdim_L₀'⟩
  have hG₀_val : deg2CounterexampleFun (n := n) ℓ G₀ = 0 := by
    rw [deg2CounterexampleFun_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : ¬ G₀.submodule ≤ deg2CounterexampleHyperplane i := by
      intro hle
      have hx0_in : deg2CounterexamplePoint i₀ ∈ deg2CounterexampleHyperplane i :=
        hle (hUL₀ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      have hx1_in : deg2CounterexamplePoint i₁ ∈ deg2CounterexampleHyperplane i :=
        hle (hUL₀ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      have e0 := (deg2CounterexamplePoint_mem_hyperplane_iff i₀ i).mp hx0_in
      have e1 := (deg2CounterexamplePoint_mem_hyperplane_iff i₁ i).mp hx1_in
      exact hi01 (e0.trans e1.symm)
    rw [hyperplaneIndicator_apply_of_not_le hnot, mul_zero]
  exact ⟨⟨G₁, hG₁_val⟩, ⟨G₀, hG₀_val⟩⟩

end DegreeTwoCounterexample

end Papers.arxiv_2608_11320
