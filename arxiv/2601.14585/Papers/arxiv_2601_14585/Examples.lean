module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakamigawa, "Star Decompositions of
   a Cyclic Polygon", arXiv:2601.14585, https://arxiv.org/abs/2601.14585. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14585.FlipUniqueness

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases

/-!
# Examples, Counterexample Family, and Non-Vacuity Witnesses

Formalization of concrete cyclic polygon examples and counterexamples from Tomoki Nakamigawa,
*Star Decompositions of a Cyclic Polygon* (`arXiv:2601.14585`):

1. **Section 3 remark (`scr2512.tex`, line 648; `fig_diagonal_flip`)**:
   a double star `(S₁, S₂)` of two `2`-stars on 8 regular circle vertices whose diagonal flip
   produces a `3`-star and a `1`-star (`exists_doubleStar_two_kStars_flip_ne_k`).
2. **Section 4.1 infinite family (`scr2512.tex`, lines 654–665;
   `fig_example_no_star_decomposition`)**:
   for every `n ≥ 7`, an `n`-vertex cyclic polygon `noStarDecompPoly n hn` with rotation number
   `2` and `(n - 6) * (n - 1) / 2` linkable pairs (so `p - (n - 2r)(n - 2r - 1)/2 = n - 7 ≥ 0`)
   that admits no star decomposition.
3. **Non-vacuity witnesses (`convexSquare`, `exists_nontrivial_maximalStarDecomp`)**:
   the convex square on `4` vertices with a diagonal `{s(regPt 4 0, regPt 4 2)}`, witnessing
   that the joint hypotheses of `thm_num_diagonals` and `thm_flip_uniqueness` are satisfied
   non-trivially.

## Main declarations

- `CyclicPolygon.regPt`, `CyclicPolygon.regPt_injective`, `CyclicPolygon.angleDiff_regPt`,
  `CyclicPolygon.isStrictCyclicTriple_regPt`:
  regular `n`-gon points on `Circle` and their angular and cyclic-order characterizations.
- `CyclicPolygon.exists_doubleStar_two_kStars_flip_ne_k`:
  diagonal flip of a double star of two `2`-stars yielding a `3`-star and a `1`-star.
- `CyclicPolygon.noStarDecompPoly`, `CyclicPolygon.noStarDecompPoly_card_vertices`,
  `CyclicPolygon.noStarDecompPoly_rotationNumber`,
  `CyclicPolygon.noStarDecompPoly_card_linkablePairs`,
  `CyclicPolygon.noStarDecompPoly_diag_formula`,
  `CyclicPolygon.noStarDecompPoly_not_admits_starDecomp`:
  Section 4.1 family admitting no star decomposition despite `p - (n - 2r)(n - 2r - 1)/2 = n - 7`.
- `CyclicPolygon.convexSquare`, `CyclicPolygon.convexSquare_isMaximalStarDecomp`,
  `CyclicPolygon.exists_nontrivial_maximalStarDecomp`:
  convex square maximal star decomposition and non-vacuity witness.

## Source correspondence

- `scr2512.tex` (`arXiv:2601.14585`, Sections 3 and 4.1):
  - Section 3 remark (L648, `fig_diagonal_flip`):
    `CyclicPolygon.exists_doubleStar_two_kStars_flip_ne_k`.
  - Section 4.1 example (L654–665, `fig_example_no_star_decomposition`):
    `CyclicPolygon.noStarDecompPoly` and its four property theorems.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_14585

open Real Set

namespace CyclicPolygon

section RegularNGon

/-- The `i`-th vertex `Circle.exp (2π * i / n)` of a regular `n`-gon on `Circle`. -/
@[expose] noncomputable def regPt (n : ℕ) (i : Fin n) : Circle :=
  Circle.exp (2 * Real.pi * (i : ℝ) / (n : ℝ))

/-- Definitional equation for `CyclicPolygon.regPt`. -/
lemma regPt_def (n : ℕ) (i : Fin n) :
    regPt n i = Circle.exp (2 * Real.pi * (i : ℝ) / (n : ℝ)) := rfl

private lemma angleDiff_eq_of_exp_mul' {x y : Circle} {θ : ℝ} (h₀ : 0 ≤ θ) (h₂ : θ < 2 * Real.pi)
    (hexp : Circle.exp θ * x = y) : Circle.angleDiff x y = θ := by
  have heq : Circle.exp (Circle.angleDiff x y) = Circle.exp θ :=
    mul_right_cancel ((Circle.exp_angleDiff_mul (x := x) (y := y)).trans hexp.symm)
  exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
    ⟨Circle.angleDiff_nonneg x y, Circle.angleDiff_lt_two_pi x y⟩ ⟨h₀, h₂⟩ heq

/-- `regPt n` maps `Fin n` injectively into `Circle`. -/
theorem regPt_injective (n : ℕ) : Function.Injective (regPt n) := by
  intro i j hij
  have hn_nat : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.isLt
  have hn : (0 : ℝ) < n := by exact_mod_cast hn_nat
  have hi0 : 0 ≤ 2 * Real.pi * (i : ℝ) / (n : ℝ) := by positivity
  have hi2 : 2 * Real.pi * (i : ℝ) / (n : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hn]
    have : (i : ℝ) < n := by exact_mod_cast i.isLt
    nlinarith [Real.pi_pos]
  have hj0 : 0 ≤ 2 * Real.pi * (j : ℝ) / (n : ℝ) := by positivity
  have hj2 : 2 * Real.pi * (j : ℝ) / (n : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hn]
    have : (j : ℝ) < n := by exact_mod_cast j.isLt
    nlinarith [Real.pi_pos]
  have hinj := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
  have heq : 2 * Real.pi * (i : ℝ) / (n : ℝ) = 2 * Real.pi * (j : ℝ) / (n : ℝ) :=
    hinj ⟨hi0, hi2⟩ ⟨hj0, hj2⟩ hij
  have hreal : (i : ℝ) = (j : ℝ) := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hmul := congrArg (· * (n : ℝ)) heq
    rw [div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne'] at hmul
    exact mul_left_cancel₀ hpi hmul
  exact Fin.ext (by exact_mod_cast hreal)

/-- Counterclockwise angular separation between two vertices of a regular `n`-gon. -/
theorem angleDiff_regPt {n : ℕ} (i j : Fin n) :
    Circle.angleDiff (regPt n i) (regPt n j) =
      2 * Real.pi * (((j.1 + n - i.1) % n : ℕ) : ℝ) / (n : ℝ) := by
  have hn_nat : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.isLt
  have hn : (0 : ℝ) < n := by exact_mod_cast hn_nat
  set k : ℕ := (j.1 + n - i.1) % n
  have hk_lt : k < n := Nat.mod_lt _ hn_nat
  have hk0 : 0 ≤ 2 * Real.pi * (k : ℝ) / (n : ℝ) := by positivity
  have hk2 : 2 * Real.pi * (k : ℝ) / (n : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hn]
    have : (k : ℝ) < n := by exact_mod_cast hk_lt
    nlinarith [Real.pi_pos]
  refine angleDiff_eq_of_exp_mul' hk0 hk2 ?_
  rw [regPt_def, regPt_def, ← Circle.exp_add]
  rcases le_or_gt i.1 j.1 with hij | hji
  · have hk_eq : k = j.1 - i.1 := by
      dsimp only [k]
      rw [show j.1 + n - i.1 = (j.1 - i.1) + n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hsum : (k : ℝ) + (i.1 : ℝ) = (j.1 : ℝ) := by
      have : k + i.1 = j.1 := by omega
      exact_mod_cast this
    congr 1
    calc
      2 * Real.pi * (k : ℝ) / (n : ℝ) + 2 * Real.pi * (i.1 : ℝ) / (n : ℝ)
          = 2 * Real.pi * ((k : ℝ) + (i.1 : ℝ)) / (n : ℝ) := by ring
      _ = 2 * Real.pi * (j.1 : ℝ) / (n : ℝ) := by rw [hsum]
  · have hk_eq : k = j.1 + n - i.1 := by
      dsimp only [k]
      exact Nat.mod_eq_of_lt (by omega)
    have hsum : (k : ℝ) + (i.1 : ℝ) = (j.1 : ℝ) + (n : ℝ) := by
      have : k + i.1 = j.1 + n := by omega
      exact_mod_cast this
    have harg : 2 * Real.pi * (k : ℝ) / (n : ℝ) + 2 * Real.pi * (i.1 : ℝ) / (n : ℝ) =
        2 * Real.pi * (j.1 : ℝ) / (n : ℝ) + 2 * Real.pi := by
      calc
        2 * Real.pi * (k : ℝ) / (n : ℝ) + 2 * Real.pi * (i.1 : ℝ) / (n : ℝ)
            = 2 * Real.pi * ((k : ℝ) + (i.1 : ℝ)) / (n : ℝ) := by ring
        _ = 2 * Real.pi * ((j.1 : ℝ) + (n : ℝ)) / (n : ℝ) := by rw [hsum]
        _ = 2 * Real.pi * (j.1 : ℝ) / (n : ℝ) + 2 * Real.pi := by field_simp [hn.ne']
    rw [harg, Circle.exp_add_two_pi]

/-- Strict cyclic order of three regular `n`-gon vertices in terms of modular offsets. -/
theorem isStrictCyclicTriple_regPt {n : ℕ} (i j k : Fin n) :
    Circle.IsStrictCyclicTriple (regPt n i) (regPt n j) (regPt n k) ↔
      (j.1 + n - i.1) % n < (k.1 + n - i.1) % n ∧ 0 < (j.1 + n - i.1) % n := by
  have hn_nat : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.isLt
  have hn : (0 : ℝ) < n := by exact_mod_cast hn_nat
  rw [Circle.isStrictCyclicTriple_iff_angleDiff_lt, angleDiff_regPt, angleDiff_regPt]
  have hfac : 0 < 2 * Real.pi / (n : ℝ) := by positivity
  have h1 : ∀ a : ℕ, 0 < 2 * Real.pi * (a : ℝ) / (n : ℝ) ↔ 0 < a := fun a ↦ by
    rw [show 2 * Real.pi * (a : ℝ) / (n : ℝ) = (a : ℝ) * (2 * Real.pi / (n : ℝ)) by ring,
      mul_pos_iff_of_pos_right hfac]
    exact Nat.cast_pos
  have h2 : ∀ a b : ℕ, 2 * Real.pi * (a : ℝ) / (n : ℝ) < 2 * Real.pi * (b : ℝ) / (n : ℝ) ↔
      a < b := fun a b ↦ by
    rw [show 2 * Real.pi * (a : ℝ) / (n : ℝ) = (a : ℝ) * (2 * Real.pi / (n : ℝ)) by ring,
      show 2 * Real.pi * (b : ℝ) / (n : ℝ) = (b : ℝ) * (2 * Real.pi / (n : ℝ)) by ring,
      mul_lt_mul_iff_left₀ hfac]
    exact Nat.cast_lt
  rw [h1, h2, and_comm]

private noncomputable def regCyclicPolygon {n m : ℕ} (hm : 0 < m) (ι : Fin m → Fin n)
    (hι : Function.Injective ι) (nxt prv : Fin m → Fin m)
    (hnp : ∀ i, nxt (prv i) = i) (hpn : ∀ i, prv (nxt i) = i)
    (hanti : ∀ i, Circle.IsStrictCyclicTriple
      (regPt n (ι (prv i))) (regPt n (ι i)) (regPt n (ι (nxt i)))) : CyclicPolygon := by
  classical
  have hinj : Function.Injective (fun i ↦ regPt n (ι i)) := (regPt_injective n).comp hι
  refine
    { vertices := Finset.univ.image (fun i ↦ regPt n (ι i))
      edges := Finset.univ.image (fun i ↦ (regPt n (ι i), regPt n (ι (nxt i))))
      nonempty := ⟨regPt n (ι ⟨0, hm⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      edges_subset := ?_
      indeg_eq_one := ?_
      outdeg_eq_one := ?_
      anticlockwise := ?_ }
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨regPt n (ι (prv i)), Finset.mem_image.mpr ⟨prv i, Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [hnp i]
    · intro u hu
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu
      obtain ⟨hj1, hj2⟩ := Prod.mk.inj hj
      have hj2' : nxt j = i := hinj hj2
      have hji : j = prv i := by rw [← hpn j, hj2']
      rw [← hj1, hji]
  · intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨regPt n (ι (nxt i)), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    intro w hw
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw
    obtain ⟨hj1, hj2⟩ := Prod.mk.inj hj
    have hji : j = i := hinj hj1
    rw [← hj2, hji]
  · intro u v w huv hvw
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp huv
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvw
    obtain ⟨hj1, hj2⟩ := Prod.mk.inj hj
    obtain ⟨hi1, hi2⟩ := Prod.mk.inj hi
    have hnxt_eq : nxt j = i := hinj (hj2.trans hi1.symm)
    have hj_eq : j = prv i := by rw [← hpn j, hnxt_eq]
    rw [← hj1, ← hi1, ← hi2, hj_eq]
    exact hanti i

private lemma mem_regCyclicPolygon_vertices {n m : ℕ} (hm : 0 < m) (ι : Fin m → Fin n)
    (hι : Function.Injective ι) (nxt prv : Fin m → Fin m)
    (hnp : ∀ i, nxt (prv i) = i) (hpn : ∀ i, prv (nxt i) = i)
    (hanti : ∀ i, Circle.IsStrictCyclicTriple
      (regPt n (ι (prv i))) (regPt n (ι i)) (regPt n (ι (nxt i)))) (x : Circle) :
    x ∈ (regCyclicPolygon hm ι hι nxt prv hnp hpn hanti).vertices ↔
      ∃ i : Fin m, regPt n (ι i) = x := by
  classical
  change x ∈ Finset.univ.image (fun i ↦ regPt n (ι i)) ↔ _
  simp

private lemma mem_regCyclicPolygon_edges {n m : ℕ} (hm : 0 < m) (ι : Fin m → Fin n)
    (hι : Function.Injective ι) (nxt prv : Fin m → Fin m)
    (hnp : ∀ i, nxt (prv i) = i) (hpn : ∀ i, prv (nxt i) = i)
    (hanti : ∀ i, Circle.IsStrictCyclicTriple
      (regPt n (ι (prv i))) (regPt n (ι i)) (regPt n (ι (nxt i)))) (e : Circle × Circle) :
    e ∈ (regCyclicPolygon hm ι hι nxt prv hnp hpn hanti).edges ↔
      ∃ i : Fin m, (regPt n (ι i), regPt n (ι (nxt i))) = e := by
  classical
  change e ∈ Finset.univ.image (fun i ↦ (regPt n (ι i), regPt n (ι (nxt i)))) ↔ _
  simp

private lemma regCyclicPolygon_card_vertices {n m : ℕ} (hm : 0 < m) (ι : Fin m → Fin n)
    (hι : Function.Injective ι) (nxt prv : Fin m → Fin m)
    (hnp : ∀ i, nxt (prv i) = i) (hpn : ∀ i, prv (nxt i) = i)
    (hanti : ∀ i, Circle.IsStrictCyclicTriple
      (regPt n (ι (prv i))) (regPt n (ι i)) (regPt n (ι (nxt i)))) :
    (regCyclicPolygon hm ι hι nxt prv hnp hpn hanti).vertices.card = m := by
  classical
  have hinj : Function.Injective (fun i ↦ regPt n (ι i)) := (regPt_injective n).comp hι
  change (Finset.univ.image (fun i ↦ regPt n (ι i))).card = m
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

private lemma regCyclicPolygon_next {n m : ℕ} (hm : 0 < m) (ι : Fin m → Fin n)
    (hι : Function.Injective ι) (nxt prv : Fin m → Fin m)
    (hnp : ∀ i, nxt (prv i) = i) (hpn : ∀ i, prv (nxt i) = i)
    (hanti : ∀ i, Circle.IsStrictCyclicTriple
      (regPt n (ι (prv i))) (regPt n (ι i)) (regPt n (ι (nxt i)))) (i : Fin m) :
    (regCyclicPolygon hm ι hι nxt prv hnp hpn hanti).next (regPt n (ι i)) =
      regPt n (ι (nxt i)) :=
  (eq_next_of_edge_mem ((mem_regCyclicPolygon_edges hm ι hι nxt prv hnp hpn hanti _).mpr
    ⟨i, rfl⟩)).symm

private lemma regCyclicPolygon_prev {n m : ℕ} (hm : 0 < m) (ι : Fin m → Fin n)
    (hι : Function.Injective ι) (nxt prv : Fin m → Fin m)
    (hnp : ∀ i, nxt (prv i) = i) (hpn : ∀ i, prv (nxt i) = i)
    (hanti : ∀ i, Circle.IsStrictCyclicTriple
      (regPt n (ι (prv i))) (regPt n (ι i)) (regPt n (ι (nxt i)))) (i : Fin m) :
    (regCyclicPolygon hm ι hι nxt prv hnp hpn hanti).prev (regPt n (ι i)) =
      regPt n (ι (prv i)) :=
  (eq_prev_of_edge_mem ((mem_regCyclicPolygon_edges hm ι hι nxt prv hnp hpn hanti _).mpr
    ⟨prv i, by rw [hnp i]⟩)).symm

private lemma card_openArc_regCyclicPolygon {n m : ℕ} (hm : 0 < m) (ι : Fin m → Fin n)
    (hι : Function.Injective ι) (nxt prv : Fin m → Fin m)
    (hnp : ∀ i, nxt (prv i) = i) (hpn : ∀ i, prv (nxt i) = i)
    (hanti : ∀ i, Circle.IsStrictCyclicTriple
      (regPt n (ι (prv i))) (regPt n (ι i)) (regPt n (ι (nxt i))))
    (a b : Fin n) :
    (openArc (regCyclicPolygon hm ι hι nxt prv hnp hpn hanti).vertices
      (regPt n a) (regPt n b)).card =
      (Finset.univ.filter fun j : Fin m ↦
        ((ι j).1 + n - a.1) % n < (b.1 + n - a.1) % n ∧
          0 < ((ι j).1 + n - a.1) % n).card := by
  classical
  have hinj : Function.Injective (fun j ↦ regPt n (ι j)) := (regPt_injective n).comp hι
  have heq :
      openArc (regCyclicPolygon hm ι hι nxt prv hnp hpn hanti).vertices
          (regPt n a) (regPt n b) =
        (Finset.univ.filter fun j : Fin m ↦
          ((ι j).1 + n - a.1) % n < (b.1 + n - a.1) % n ∧
            0 < ((ι j).1 + n - a.1) % n).image (fun j ↦ regPt n (ι j)) := by
    ext x
    simp only [mem_openArc_iff, mem_regCyclicPolygon_vertices hm ι hι nxt prv hnp hpn hanti,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, htr⟩
      exact ⟨j, (isStrictCyclicTriple_regPt a (ι j) b).mp htr, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, (isStrictCyclicTriple_regPt a (ι j) b).mpr hj⟩
  rw [heq, Finset.card_image_of_injective _ hinj]

end RegularNGon

section DiagonalFlipRemark

private lemma MutuallyIndependent.disjoint_edges {A B : CyclicPolygon}
    (h : MutuallyIndependent A B) : Disjoint A.edges B.edges := by
  rw [Finset.disjoint_left]
  intro ⟨a, b⟩ ha hb
  have hbA : b ∈ A.vertices := (A.edges_subset _ ha).2
  have hbB : b ∈ B.vertices := (B.edges_subset _ hb).2
  have hpA : A.prev b = a := (eq_prev_of_edge_mem ha).symm
  have hpB : B.prev b = a := (eq_prev_of_edge_mem hb).symm
  exact h b hbA hbB (areOverlapped_iff_endpoints.mpr ⟨rfl, Or.inl (hpA.trans hpB.symm)⟩)

private def flipRemarkIdx₁ : Fin 5 → Fin 8 := ![0, 4, 7, 3, 6]
private def flipRemarkIdx₂ : Fin 5 → Fin 8 := ![4, 0, 2, 5, 1]

private lemma flipRemarkIdx₁_inj : Function.Injective flipRemarkIdx₁ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [flipRemarkIdx₁]

private lemma flipRemarkIdx₂_inj : Function.Injective flipRemarkIdx₂ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [flipRemarkIdx₂]

private lemma flipRemark_anti₁ (i : Fin 5) :
    Circle.IsStrictCyclicTriple (regPt 8 (flipRemarkIdx₁ (i - 1)))
      (regPt 8 (flipRemarkIdx₁ i)) (regPt 8 (flipRemarkIdx₁ (i + 1))) := by
  fin_cases i <;> rw [isStrictCyclicTriple_regPt] <;> decide

private lemma flipRemark_anti₂ (i : Fin 5) :
    Circle.IsStrictCyclicTriple (regPt 8 (flipRemarkIdx₂ (i - 1)))
      (regPt 8 (flipRemarkIdx₂ i)) (regPt 8 (flipRemarkIdx₂ (i + 1))) := by
  fin_cases i <;> rw [isStrictCyclicTriple_regPt] <;> decide

/-- **Section 3 remark (`scr2512.tex` line 648, `fig_diagonal_flip`)**: there exists a double star
`(S₁, S₂)` of two `2`-stars whose diagonal flip along a linkable pair produces a `3`-star `S₁'`
and a `1`-star `S₂'`. -/
theorem exists_doubleStar_two_kStars_flip_ne_k :
    ∃ (S₁ S₂ S₁' S₂' : CyclicPolygon) (u₁ u₂ v₁ v₂ : Circle),
      S₁.IsKStar 2 ∧ S₂.IsKStar 2 ∧ IsDoubleStar S₁ S₂ u₁ u₂ ∧
      IsLinkableBetween S₁ S₂ v₁ v₂ ∧ IsDoubleStar S₁' S₂' v₁ v₂ ∧
      (∀ x, x ∈ S₁'.vertices ∨ x ∈ S₂'.vertices ↔ x ∈ S₁.vertices ∨ x ∈ S₂.vertices) ∧
      (∀ e, e ∈ S₁'.edges ∨ e ∈ S₂'.edges ↔
        ((e ∈ S₁.edges ∨ e ∈ S₂.edges) ∧ e ≠ (u₁, u₂) ∧ e ≠ (u₂, u₁)) ∨
          e = (v₁, v₂) ∨ e = (v₂, v₁)) ∧
      S₁'.IsKStar 3 ∧ S₂'.IsKStar 1 := by
  classical
  let nxt5 : Fin 5 → Fin 5 := fun i ↦ i + 1
  let prv5 : Fin 5 → Fin 5 := fun i ↦ i - 1
  have hnp5 : ∀ i : Fin 5, nxt5 (prv5 i) = i := fun i ↦ sub_add_cancel i 1
  have hpn5 : ∀ i : Fin 5, prv5 (nxt5 i) = i := fun i ↦ add_sub_cancel_right i 1
  let S₁ : CyclicPolygon :=
    regCyclicPolygon (by omega) flipRemarkIdx₁ flipRemarkIdx₁_inj nxt5 prv5 hnp5 hpn5
      flipRemark_anti₁
  let S₂ : CyclicPolygon :=
    regCyclicPolygon (by omega) flipRemarkIdx₂ flipRemarkIdx₂_inj nxt5 prv5 hnp5 hpn5
      flipRemark_anti₂
  have hS₁_k : S₁.IsKStar 2 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [regCyclicPolygon_card_vertices]
    · intro e he
      obtain ⟨i, rfl⟩ := (mem_regCyclicPolygon_edges (by omega) flipRemarkIdx₁
        flipRemarkIdx₁_inj nxt5 prv5 hnp5 hpn5 flipRemark_anti₁ _).mp he
      rw [edgeLength_eq_openArc_add_one]
      dsimp only
      rw [card_openArc_regCyclicPolygon]
      have hcard1 :
          (Finset.univ.filter fun j : Fin 5 ↦
            ((flipRemarkIdx₁ j).1 + 8 - (flipRemarkIdx₁ i).1) % 8 <
              ((flipRemarkIdx₁ (nxt5 i)).1 + 8 - (flipRemarkIdx₁ i).1) % 8 ∧
              0 < ((flipRemarkIdx₁ j).1 + 8 - (flipRemarkIdx₁ i).1) % 8).card = 1 := by
        fin_cases i <;> decide
      omega
  have hS₂_k : S₂.IsKStar 2 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [regCyclicPolygon_card_vertices]
    · intro e he
      obtain ⟨i, rfl⟩ := (mem_regCyclicPolygon_edges (by omega) flipRemarkIdx₂
        flipRemarkIdx₂_inj nxt5 prv5 hnp5 hpn5 flipRemark_anti₂ _).mp he
      rw [edgeLength_eq_openArc_add_one]
      dsimp only
      rw [card_openArc_regCyclicPolygon]
      have hcard1 :
          (Finset.univ.filter fun j : Fin 5 ↦
            ((flipRemarkIdx₂ j).1 + 8 - (flipRemarkIdx₂ i).1) % 8 <
              ((flipRemarkIdx₂ (nxt5 i)).1 + 8 - (flipRemarkIdx₂ i).1) % 8 ∧
              0 < ((flipRemarkIdx₂ j).1 + 8 - (flipRemarkIdx₂ i).1) % 8).card = 1 := by
        fin_cases i <;> decide
      omega
  have hindep : MutuallyIndependent S₁ S₂ := by
    intro v hv1 hv2 hov
    obtain ⟨i, rfl⟩ := (mem_regCyclicPolygon_vertices (by omega) flipRemarkIdx₁
      flipRemarkIdx₁_inj nxt5 prv5 hnp5 hpn5 flipRemark_anti₁ _).mp hv1
    obtain ⟨j, hj⟩ := (mem_regCyclicPolygon_vertices (by omega) flipRemarkIdx₂
      flipRemarkIdx₂_inj nxt5 prv5 hnp5 hpn5 flipRemark_anti₂ _).mp hv2
    have hij : flipRemarkIdx₂ j = flipRemarkIdx₁ i := regPt_injective 8 hj
    have hs1p : S₁.prev (regPt 8 (flipRemarkIdx₁ i)) = regPt 8 (flipRemarkIdx₁ (prv5 i)) :=
      regCyclicPolygon_prev _ _ _ _ _ _ _ _ i
    have hs1n : S₁.next (regPt 8 (flipRemarkIdx₁ i)) = regPt 8 (flipRemarkIdx₁ (nxt5 i)) :=
      regCyclicPolygon_next _ _ _ _ _ _ _ _ i
    have hs2p : S₂.prev (regPt 8 (flipRemarkIdx₂ j)) = regPt 8 (flipRemarkIdx₂ (prv5 j)) :=
      regCyclicPolygon_prev _ _ _ _ _ _ _ _ j
    have hs2n : S₂.next (regPt 8 (flipRemarkIdx₂ j)) = regPt 8 (flipRemarkIdx₂ (nxt5 j)) :=
      regCyclicPolygon_next _ _ _ _ _ _ _ _ j
    rw [hs1p, hs1n, ← hj, hs2p, hs2n, areOverlapped_iff_endpoints, isStrictCyclicTriple_regPt,
      isStrictCyclicTriple_regPt] at hov
    rcases hov.2 with heq | htr1 | htr2
    · have hid := regPt_injective 8 heq
      fin_cases i <;> fin_cases j <;> revert hij hid <;> decide
    · fin_cases i <;> fin_cases j <;> revert hij htr1 <;> decide
    · fin_cases i <;> fin_cases j <;> revert hij htr2 <;> decide
  set u₁ : Circle := regPt 8 0
  set u₂ : Circle := regPt 8 4
  set v₁ : Circle := regPt 8 6
  set v₂ : Circle := regPt 8 2
  have h12 : (u₁, u₂) ∈ S₁.edges :=
    (mem_regCyclicPolygon_edges (by omega) flipRemarkIdx₁ flipRemarkIdx₁_inj nxt5 prv5 hnp5 hpn5
      flipRemark_anti₁ _).mpr ⟨0, rfl⟩
  have h21 : (u₂, u₁) ∈ S₂.edges :=
    (mem_regCyclicPolygon_edges (by omega) flipRemarkIdx₂ flipRemarkIdx₂_inj nxt5 prv5 hnp5 hpn5
      flipRemark_anti₂ _).mpr ⟨0, rfl⟩
  have h60 : (v₁, u₁) ∈ S₁.edges :=
    (mem_regCyclicPolygon_edges (by omega) flipRemarkIdx₁ flipRemarkIdx₁_inj nxt5 prv5 hnp5 hpn5
      flipRemark_anti₁ _).mpr ⟨4, rfl⟩
  have h02 : (u₁, v₂) ∈ S₂.edges :=
    (mem_regCyclicPolygon_edges (by omega) flipRemarkIdx₂ flipRemarkIdx₂_inj nxt5 prv5 hnp5 hpn5
      flipRemark_anti₂ _).mpr ⟨1, rfl⟩
  have hDS : IsDoubleStar S₁ S₂ u₁ u₂ :=
    isDoubleStar_iff.mpr ⟨⟨2, hS₁_k⟩, ⟨2, hS₂_k⟩, hindep, h12, h21⟩
  have hv : IsLinkableBetween S₁ S₂ v₁ v₂ := by
    refine ⟨(S₁.edges_subset _ h60).1, (S₂.edges_subset _ h02).2, ?_, ?_⟩
    · change Circle.IsStrictCyclicTriple (S₁.next (regPt 8 (flipRemarkIdx₁ 4))) v₂
        (S₁.prev (regPt 8 (flipRemarkIdx₁ 4)))
      rw [regCyclicPolygon_next, regCyclicPolygon_prev, isStrictCyclicTriple_regPt]
      decide
    · change Circle.IsStrictCyclicTriple (S₂.next (regPt 8 (flipRemarkIdx₂ 2))) v₁
        (S₂.prev (regPt 8 (flipRemarkIdx₂ 2)))
      rw [regCyclicPolygon_next, regCyclicPolygon_prev, isStrictCyclicTriple_regPt]
      decide
  obtain ⟨S₁', S₂', hDS', hE₁, hE₂, hV, hE⟩ := la_diagonal_flip_explicit hDS hv
  have hS₂'_edges : S₂'.edges = {(v₂, v₁), (v₁, u₁), (u₁, v₂)} := by
    rw [hE₂, flipEdges_def, pathEdges_eq_singleton_of_edge ⟨2, hS₁_k⟩ h60,
      pathEdges_eq_singleton_of_edge ⟨2, hS₂_k⟩ h02]
    ext e
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  have hv₂_ne_v₁ : v₂ ≠ v₁ := fun h ↦ absurd (regPt_injective 8 h) (by decide)
  have hv₂_ne_u₁ : v₂ ≠ u₁ := fun h ↦ absurd (regPt_injective 8 h) (by decide)
  have hv₁_ne_u₁ : v₁ ≠ u₁ := fun h ↦ absurd (regPt_injective 8 h) (by decide)
  have hS₂'_card_edges : S₂'.edges.card = 3 := by
    rw [hS₂'_edges, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h ↦ hv₁_ne_u₁ (Prod.ext_iff.mp h).1
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact hv₂_ne_v₁ h
      · exact hv₂_ne_u₁ h
  have hDS'_prop := isDoubleStar_iff.mp hDS'
  have hS₂'_k : S₂'.IsKStar 1 := by
    obtain ⟨k₂, hk₂⟩ := hDS'_prop.2.1
    have hcard3 : S₂'.vertices.card = 3 := S₂'.card_edges_eq.symm.trans hS₂'_card_edges
    have hk2_eq : k₂ = 1 := by have := hk₂.2.1; omega
    exact hk2_eq ▸ hk₂
  have hdisj12 : Disjoint S₁.edges S₂.edges := hindep.disjoint_edges
  have hcard_12 : (S₁.edges ∪ S₂.edges).card = 10 := by
    rw [Finset.card_union_of_disjoint hdisj12, S₁.card_edges_eq, S₂.card_edges_eq,
      regCyclicPolygon_card_vertices, regCyclicPolygon_card_vertices]
  have hu_ne : (u₁, u₂) ≠ (u₂, u₁) := fun h ↦
    absurd (regPt_injective 8 (Prod.ext_iff.mp h).1) (by decide)
  have hu_sub : {(u₁, u₂), (u₂, u₁)} ⊆ S₁.edges ∪ S₂.edges := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he1
    · exact Finset.mem_union_left _ h12
    · rw [Finset.mem_singleton.mp he1]
      exact Finset.mem_union_right _ h21
  have hcard_sdiff : ((S₁.edges ∪ S₂.edges) \ {(u₁, u₂), (u₂, u₁)}).card = 8 := by
    rw [Finset.card_sdiff_of_subset hu_sub, hcard_12, Finset.card_pair hu_ne]
  have hv_not12 : (v₁, v₂) ∉ S₁.edges ∪ S₂.edges := by
    intro hmem
    obtain ⟨hv₁_n2, hv₂_n1, _⟩ := hv.notMem_vertices ⟨2, hS₁_k⟩ ⟨2, hS₂_k⟩
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact hv₂_n1 (S₁.edges_subset _ h1).2
    · exact hv₁_n2 (S₂.edges_subset _ h2).1
  have hv_not21 : (v₂, v₁) ∉ S₁.edges ∪ S₂.edges := by
    intro hmem
    obtain ⟨hv₁_n2, hv₂_n1, _⟩ := hv.notMem_vertices ⟨2, hS₁_k⟩ ⟨2, hS₂_k⟩
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact hv₂_n1 (S₁.edges_subset _ h1).1
    · exact hv₁_n2 (S₂.edges_subset _ h2).2
  have hdisj_ins : Disjoint ((S₁.edges ∪ S₂.edges) \ {(u₁, u₂), (u₂, u₁)})
      {(v₁, v₂), (v₂, v₁)} := by
    rw [Finset.disjoint_right]
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he1
    · exact fun h ↦ hv_not12 (Finset.sdiff_subset h)
    · rw [Finset.mem_singleton.mp he1]
      exact fun h ↦ hv_not21 (Finset.sdiff_subset h)
  have hcard_union' : (S₁'.edges ∪ S₂'.edges).card = 10 := by
    rw [hE, Finset.card_union_of_disjoint hdisj_ins, hcard_sdiff,
      Finset.card_pair (fun h ↦ hv₂_ne_v₁ (Prod.ext_iff.mp h).1.symm)]
  have hdisj12' : Disjoint S₁'.edges S₂'.edges := hDS'_prop.2.2.1.disjoint_edges
  have hS₁'_card_edges : S₁'.edges.card = 7 := by
    rw [Finset.card_union_of_disjoint hdisj12', hS₂'_card_edges] at hcard_union'
    omega
  have hS₁'_k : S₁'.IsKStar 3 := by
    obtain ⟨k₁, hk₁⟩ := hDS'_prop.1
    have hcard7 : S₁'.vertices.card = 7 := S₁'.card_edges_eq.symm.trans hS₁'_card_edges
    have hk1_eq : k₁ = 3 := by have := hk₁.2.1; omega
    exact hk1_eq ▸ hk₁
  refine ⟨S₁, S₂, S₁', S₂', u₁, u₂, v₁, v₂, hS₁_k, hS₂_k, hDS, hv, hDS', ?_, ?_, hS₁'_k, hS₂'_k⟩
  · intro x
    have hx := Finset.ext_iff.mp hV x
    simpa only [Finset.mem_union] using hx
  · intro e
    have he := Finset.ext_iff.mp hE e
    simpa only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      not_or] using he

end DiagonalFlipRemark

section NoStarDecompFamily

private lemma mod_sub_of_le {n a b : ℕ} (ha : a < n) (hba : b ≤ a) :
    (a + n - b) % n = a - b := by
  rw [show a + n - b = (a - b) + n by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private lemma mod_sub_of_lt {n a b : ℕ} (hb : b < n) (hab : a < b) :
    (a + n - b) % n = a + n - b :=
  Nat.mod_eq_of_lt (by omega)

private lemma mod_sub_eq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + n - b) % n = if b ≤ a then a - b else a + n - b := by
  split_ifs with h
  · exact mod_sub_of_le ha h
  · exact mod_sub_of_lt hb (by omega)

private def noStarNext (n : ℕ) (hn : 7 ≤ n) (i : Fin n) : Fin n :=
  if h0 : i.1 = 0 then ⟨3, by omega⟩
  else if h1 : i.1 = 1 then ⟨2, by omega⟩
  else if h2 : i.1 = 2 then ⟨n - 1, by omega⟩
  else if hnm2 : i.1 = n - 2 then ⟨1, by omega⟩
  else if hnm1 : i.1 = n - 1 then ⟨0, by omega⟩
  else ⟨i.1 + 1, Nat.add_lt_of_lt_sub (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) hnm1)⟩

private def noStarPrev (n : ℕ) (hn : 7 ≤ n) (i : Fin n) : Fin n :=
  if h0 : i.1 = 0 then ⟨n - 1, by omega⟩
  else if h1 : i.1 = 1 then ⟨n - 2, by omega⟩
  else if h2 : i.1 = 2 then ⟨1, by omega⟩
  else if h3 : i.1 = 3 then ⟨0, by omega⟩
  else if hnm1 : i.1 = n - 1 then ⟨2, by omega⟩
  else ⟨i.1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)
    (Nat.le_of_lt i.isLt)⟩

private lemma noStarNext_val {n : ℕ} (hn : 7 ≤ n) (i : Fin n) :
    (noStarNext n hn i).1 =
      if i.1 = 0 then 3
      else if i.1 = 1 then 2
      else if i.1 = 2 then n - 1
      else if i.1 = n - 2 then 1
      else if i.1 = n - 1 then 0
      else i.1 + 1 := by
  dsimp only [noStarNext]
  split_ifs <;> rfl

private lemma noStarPrev_val {n : ℕ} (hn : 7 ≤ n) (i : Fin n) :
    (noStarPrev n hn i).1 =
      if i.1 = 0 then n - 1
      else if i.1 = 1 then n - 2
      else if i.1 = 2 then 1
      else if i.1 = 3 then 0
      else if i.1 = n - 1 then 2
      else i.1 - 1 := by
  dsimp only [noStarPrev]
  split_ifs <;> rfl

private lemma noStarNext_eq_0 {n : ℕ} (hn : 7 ≤ n) {i : Fin n} (h : i.1 = 0) :
    (noStarNext n hn i).1 = 3 := by
  rw [noStarNext_val, ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

private lemma noStarNext_eq_1 {n : ℕ} (hn : 7 ≤ n) {i : Fin n} (h : i.1 = 1) :
    (noStarNext n hn i).1 = 2 := by
  rw [noStarNext_val, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

private lemma noStarNext_eq_2 {n : ℕ} (hn : 7 ≤ n) {i : Fin n} (h : i.1 = 2) :
    (noStarNext n hn i).1 = n - 1 := by
  rw [noStarNext_val, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

private lemma noStarNext_eq_nm2 {n : ℕ} (hn : 7 ≤ n) {i : Fin n} (h : i.1 = n - 2) :
    (noStarNext n hn i).1 = 1 := by
  rw [noStarNext_val, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

private lemma noStarNext_eq_nm1 {n : ℕ} (hn : 7 ≤ n) {i : Fin n} (h : i.1 = n - 1) :
    (noStarNext n hn i).1 = 0 := by
  rw [noStarNext_val, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

private lemma noStarNext_eq_other {n : ℕ} (hn : 7 ≤ n) {i : Fin n}
    (h0 : i.1 ≠ 0) (h1 : i.1 ≠ 1) (h2 : i.1 ≠ 2) (hnm2 : i.1 ≠ n - 2) (hnm1 : i.1 ≠ n - 1) :
    (noStarNext n hn i).1 = i.1 + 1 := by
  rw [noStarNext_val, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h0),
    ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1), ite_eq_right_iff.mpr (fun h' ↦ absurd h' h2),
    ite_eq_right_iff.mpr (fun h' ↦ absurd h' hnm2), ite_eq_right_iff.mpr (fun h' ↦ absurd h' hnm1)]

private lemma noStarPrev_eq_0 {n : ℕ} (hn : 7 ≤ n) {i : Fin n} (h : i.1 = 0) :
    (noStarPrev n hn i).1 = n - 1 := by
  rw [noStarPrev_val, ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

private lemma noStarPrev_eq_1 {n : ℕ} (hn : 7 ≤ n) {i : Fin n} (h : i.1 = 1) :
    (noStarPrev n hn i).1 = n - 2 := by
  rw [noStarPrev_val, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

private lemma noStarPrev_eq_2 {n : ℕ} (hn : 7 ≤ n) {i : Fin n} (h : i.1 = 2) :
    (noStarPrev n hn i).1 = 1 := by
  rw [noStarPrev_val, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

private lemma noStarPrev_eq_3 {n : ℕ} (hn : 7 ≤ n) {i : Fin n} (h : i.1 = 3) :
    (noStarPrev n hn i).1 = 0 := by
  rw [noStarPrev_val, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

private lemma noStarPrev_eq_nm1 {n : ℕ} (hn : 7 ≤ n) {i : Fin n} (h : i.1 = n - 1) :
    (noStarPrev n hn i).1 = 2 := by
  rw [noStarPrev_val, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

private lemma noStarPrev_eq_other {n : ℕ} (hn : 7 ≤ n) {i : Fin n}
    (h0 : i.1 ≠ 0) (h1 : i.1 ≠ 1) (h2 : i.1 ≠ 2) (h3 : i.1 ≠ 3) (hnm1 : i.1 ≠ n - 1) :
    (noStarPrev n hn i).1 = i.1 - 1 := by
  rw [noStarPrev_val, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h0),
    ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1), ite_eq_right_iff.mpr (fun h' ↦ absurd h' h2),
    ite_eq_right_iff.mpr (fun h' ↦ absurd h' h3), ite_eq_right_iff.mpr (fun h' ↦ absurd h' hnm1)]

private lemma noStarNext_noStarPrev {n : ℕ} (hn : 7 ≤ n) (i : Fin n) :
    noStarNext n hn (noStarPrev n hn i) = i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases h0 : i.1 = 0
  · exact (noStarNext_eq_nm1 hn (noStarPrev_eq_0 hn h0)).trans h0.symm
  by_cases h1 : i.1 = 1
  · exact (noStarNext_eq_nm2 hn (noStarPrev_eq_1 hn h1)).trans h1.symm
  by_cases h2 : i.1 = 2
  · exact (noStarNext_eq_1 hn (noStarPrev_eq_2 hn h2)).trans h2.symm
  by_cases h3 : i.1 = 3
  · exact (noStarNext_eq_0 hn (noStarPrev_eq_3 hn h3)).trans h3.symm
  by_cases hnm1 : i.1 = n - 1
  · exact (noStarNext_eq_2 hn (noStarPrev_eq_nm1 hn hnm1)).trans hnm1.symm
  have hp := noStarPrev_eq_other hn h0 h1 h2 h3 hnm1
  rw [noStarNext_eq_other hn (by omega) (by omega) (by omega) (by omega) (by omega), hp]
  omega

private lemma noStarPrev_noStarNext {n : ℕ} (hn : 7 ≤ n) (i : Fin n) :
    noStarPrev n hn (noStarNext n hn i) = i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases h0 : i.1 = 0
  · exact (noStarPrev_eq_3 hn (noStarNext_eq_0 hn h0)).trans h0.symm
  by_cases h1 : i.1 = 1
  · exact (noStarPrev_eq_2 hn (noStarNext_eq_1 hn h1)).trans h1.symm
  by_cases h2 : i.1 = 2
  · exact (noStarPrev_eq_nm1 hn (noStarNext_eq_2 hn h2)).trans h2.symm
  by_cases hnm2 : i.1 = n - 2
  · exact (noStarPrev_eq_1 hn (noStarNext_eq_nm2 hn hnm2)).trans hnm2.symm
  by_cases hnm1 : i.1 = n - 1
  · exact (noStarPrev_eq_0 hn (noStarNext_eq_nm1 hn hnm1)).trans hnm1.symm
  have hnx := noStarNext_eq_other hn h0 h1 h2 hnm2 hnm1
  rw [noStarPrev_eq_other hn (by omega) (by omega) (by omega) (by omega) (by omega), hnx]
  omega

private lemma noStar_anti {n : ℕ} (hn : 7 ≤ n) (i : Fin n) :
    Circle.IsStrictCyclicTriple (regPt n (noStarPrev n hn i)) (regPt n i)
      (regPt n (noStarNext n hn i)) := by
  rw [isStrictCyclicTriple_regPt]
  have hi := i.isLt
  rw [mod_sub_eq hi (noStarPrev n hn i).isLt,
    mod_sub_eq (noStarNext n hn i).isLt (noStarPrev n hn i).isLt]
  by_cases h0 : i.1 = 0
  · rw [noStarPrev_eq_0 hn h0, noStarNext_eq_0 hn h0, h0]; split_ifs <;> omega
  by_cases h1 : i.1 = 1
  · rw [noStarPrev_eq_1 hn h1, noStarNext_eq_1 hn h1, h1]; split_ifs <;> omega
  by_cases h2 : i.1 = 2
  · rw [noStarPrev_eq_2 hn h2, noStarNext_eq_2 hn h2, h2]; split_ifs <;> omega
  by_cases h3 : i.1 = 3
  · rw [noStarPrev_eq_3 hn h3,
      noStarNext_eq_other hn (by omega) (by omega) (by omega) (by omega) (by omega), h3]
    split_ifs <;> omega
  by_cases hnm2 : i.1 = n - 2
  · rw [noStarPrev_eq_other hn (by omega) (by omega) (by omega) (by omega) (by omega),
      noStarNext_eq_nm2 hn hnm2, hnm2]
    split_ifs <;> omega
  by_cases hnm1 : i.1 = n - 1
  · rw [noStarPrev_eq_nm1 hn hnm1, noStarNext_eq_nm1 hn hnm1, hnm1]; split_ifs <;> omega
  rw [noStarPrev_eq_other hn h0 h1 h2 h3 hnm1, noStarNext_eq_other hn h0 h1 h2 hnm2 hnm1]
  split_ifs <;> omega

/-- **Section 4.1 infinite family (`scr2512.tex` lines 654–665)**: for every `n ≥ 7`, the
`n`-vertex cyclic polygon on `regPt n` with directed edges `p₁p₂, p₂p_{n-1}, p_{n-1}p₀, p₀p₃,
p₃p₄, …, p_{n-3}p_{n-2}, p_{n-2}p₁`. -/
noncomputable def noStarDecompPoly (n : ℕ) (hn : 7 ≤ n) : CyclicPolygon :=
  regCyclicPolygon (by omega) id Function.injective_id (noStarNext n hn) (noStarPrev n hn)
    (noStarNext_noStarPrev hn) (noStarPrev_noStarNext hn) (noStar_anti hn)

/-- The cyclic polygon `noStarDecompPoly n hn` has `n` vertices. -/
theorem noStarDecompPoly_card_vertices {n : ℕ} (hn : 7 ≤ n) :
    (noStarDecompPoly n hn).vertices.card = n :=
  regCyclicPolygon_card_vertices (by omega) id Function.injective_id (noStarNext n hn)
    (noStarPrev n hn) (noStarNext_noStarPrev hn) (noStarPrev_noStarNext hn) (noStar_anti hn)

private lemma noStarNext_offset {n : ℕ} (hn : 7 ≤ n) (i : Fin n) :
    ((noStarNext n hn i).1 + n - i.1) % n =
      if i.1 = 0 then 3
      else if i.1 = 1 then 1
      else if i.1 = 2 then n - 3
      else if i.1 = n - 2 then 3
      else if i.1 = n - 1 then 1
      else 1 := by
  rw [noStarNext_val]
  have hi := i.isLt
  split_ifs
  · rw [mod_sub_of_le (by omega) (by omega)]; omega
  · rw [mod_sub_of_le (by omega) (by omega)]; omega
  · rw [mod_sub_of_le (by omega) (by omega)]; omega
  · rw [mod_sub_of_lt (by omega) (by omega)]; omega
  · rw [mod_sub_of_lt (by omega) (by omega)]; omega
  · rw [mod_sub_of_le (by omega) (by omega)]; omega

/-- The cyclic polygon `noStarDecompPoly n hn` has rotation number `2`. -/
theorem noStarDecompPoly_rotationNumber {n : ℕ} (hn : 7 ≤ n) :
    (noStarDecompPoly n hn).rotationNumber = 2 := by
  set P := noStarDecompPoly n hn
  have hsum_nat : ∑ i : Fin n, ((noStarNext n hn i).1 + n - i.1) % n = 2 * n := by
    let g : ℕ → ℕ := fun k ↦
      if k = 0 then 3 else if k = 1 then 1 else if k = 2 then n - 3
      else if k = n - 2 then 3 else if k = n - 1 then 1 else 1
    have hfun : (fun i : Fin n ↦ ((noStarNext n hn i).1 + n - i.1) % n) =
      fun i : Fin n ↦ g i.1 := by
      ext i; exact noStarNext_offset hn i
    rw [hfun, Fin.sum_univ_eq_sum_range g]
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive g (by omega : 0 ≤ 3) (by omega : 3 ≤
      n),
      ← Finset.sum_Ico_consecutive g (by omega : 3 ≤ n - 2) (by omega : n - 2 ≤ n)]
    have h03 : ∑ k ∈ Finset.Ico 0 3, g k = n + 1 := by
      have hg0 : g 0 = 3 := rfl
      have hg1 : g 1 = 1 := rfl
      have hg2 : g 2 = n - 3 := rfl
      have hIco03 : Finset.Ico 0 3 = {0, 1, 2} := by decide
      rw [hIco03, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, hg0, hg1, hg2]
      omega
    have h3n2 : ∑ k ∈ Finset.Ico 3 (n - 2), g k = n - 5 := by
      have hc : ∀ k ∈ Finset.Ico 3 (n - 2), g k = 1 := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        dsimp [g]
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      omega
    have hn2n : ∑ k ∈ Finset.Ico (n - 2) n, g k = 4 := by
      have hsplit : Finset.Ico (n - 2) n = {n - 2, n - 1} := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hg1 : g (n - 2) = 3 := by dsimp [g]; split_ifs <;> omega
      have hg2 : g (n - 1) = 1 := by dsimp [g]; split_ifs <;> omega
      rw [hsplit, Finset.sum_pair (by omega), hg1, hg2]
    omega
  have hsum_ext : ∑ v ∈ P.vertices, P.exteriorAngle v = 2 * Real.pi * ((2 : ℕ) : ℝ) := by
    rw [P.sum_exteriorAngle_eq_sum_angleDiff_next]
    classical
    have hV : P.vertices = Finset.univ.image (regPt n) := by
      ext x
      have hm := mem_regCyclicPolygon_vertices (by omega) id Function.injective_id
        (noStarNext n hn) (noStarPrev n hn) (noStarNext_noStarPrev hn)
        (noStarPrev_noStarNext hn) (noStar_anti hn) x
      change x ∈ (regCyclicPolygon (by omega) id Function.injective_id (noStarNext n hn)
        (noStarPrev n hn) (noStarNext_noStarPrev hn) (noStarPrev_noStarNext hn)
        (noStar_anti hn)).vertices ↔ _
      rw [hm]
      simp [Finset.mem_image]
    rw [hV, Finset.sum_image (fun a _ b _ h ↦ regPt_injective n h)]
    have hterm : ∀ i : Fin n, Circle.angleDiff (regPt n i) (P.next (regPt n i)) =
        (2 * Real.pi / (n : ℝ)) * (((((noStarNext n hn i).1 + n - i.1) % n : ℕ) : ℝ)) := by
      intro i
      rw [show P.next (regPt n i) = regPt n (noStarNext n hn i) from
        regCyclicPolygon_next (by omega) id Function.injective_id (noStarNext n hn)
          (noStarPrev n hn) (noStarNext_noStarPrev hn) (noStarPrev_noStarNext hn)
          (noStar_anti hn) i, angleDiff_regPt]
      ring
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← Finset.mul_sum, ← Nat.cast_sum, hsum_nat]
    push_cast
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne]
  exact P.rotationNumber_eq_of_sum_exteriorAngle (by omega) hsum_ext

private lemma noStar_wedge_iff {n : ℕ} (hn : 7 ≤ n) (i j : Fin n) :
    Circle.IsStrictCyclicTriple (regPt n (noStarNext n hn i)) (regPt n j)
      (regPt n (noStarPrev n hn i)) ↔
      (if i.1 = 0 then 4 ≤ j.1 ∧ j.1 ≤ n - 2
       else if i.1 = 1 then 3 ≤ j.1 ∧ j.1 ≤ n - 3
       else if i.1 = 2 then j.1 = 0
       else if i.1 = 3 then 5 ≤ j.1 ∧ j.1 ≤ n - 1
       else if i.1 = n - 2 then 2 ≤ j.1 ∧ j.1 ≤ n - 4
       else if i.1 = n - 1 then j.1 = 1
       else j.1 ≠ i.1 - 1 ∧ j.1 ≠ i.1 ∧ j.1 ≠ i.1 + 1) := by
  rw [isStrictCyclicTriple_regPt]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h0 : i.1 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), noStarNext_eq_0 hn h0, noStarPrev_eq_0 hn h0,
      mod_sub_eq hj (by omega), mod_sub_eq (by omega) (by omega)]
    split_ifs <;> omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
  by_cases h1 : i.1 = 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), noStarNext_eq_1 hn h1, noStarPrev_eq_1 hn h1,
      mod_sub_eq hj (by omega), mod_sub_eq (by omega) (by omega)]
    split_ifs <;> omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
  by_cases h2 : i.1 = 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), noStarNext_eq_2 hn h2, noStarPrev_eq_2 hn h2,
      mod_sub_eq hj (by omega), mod_sub_eq (by omega) (by omega)]
    split_ifs <;> omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
  by_cases h3 : i.1 = 3
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h3 h),
      noStarNext_eq_other hn (by omega) (by omega) (by omega) (by omega) (by omega),
      noStarPrev_eq_3 hn h3, h3, mod_sub_eq hj (by omega), mod_sub_eq (by omega) (by omega)]
    split_ifs <;> omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h3)]
  by_cases hnm2 : i.1 = n - 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnm2 h), noStarNext_eq_nm2 hn hnm2,
      noStarPrev_eq_other hn (by omega) (by omega) (by omega) (by omega) (by omega),
      hnm2, mod_sub_eq hj (by omega), mod_sub_eq (by omega) (by omega)]
    split_ifs <;> omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm2)]
  by_cases hnm1 : i.1 = n - 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnm1 h), noStarNext_eq_nm1 hn hnm1,
      noStarPrev_eq_nm1 hn hnm1, mod_sub_eq hj (by omega), mod_sub_eq (by omega) (by omega)]
    split_ifs <;> omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm1), noStarNext_eq_other hn h0 h1 h2 hnm2 hnm1,
    noStarPrev_eq_other hn h0 h1 h2 h3 hnm1,
    mod_sub_eq hj (by omega), mod_sub_eq (by omega) (by omega)]
  split_ifs <;> omega

private lemma noStarDecompPoly_isLinkable_iff {n : ℕ} (hn : 7 ≤ n) {i j : Fin n}
    (hij : i.1 < j.1) :
    (noStarDecompPoly n hn).IsLinkable (regPt n i) (regPt n j) ↔
      (i.1 = 0 ∧ 4 ≤ j.1 ∧ j.1 ≤ n - 3) ∨
      (i.1 = 1 ∧ 4 ≤ j.1 ∧ j.1 ≤ n - 3) ∨
      (3 ≤ i.1 ∧ i.1 + 2 ≤ j.1 ∧ j.1 ≤ n - 2) := by
  set P := noStarDecompPoly n hn
  have hvi : regPt n i ∈ P.vertices :=
    (mem_regCyclicPolygon_vertices (by omega) id Function.injective_id (noStarNext n hn)
      (noStarPrev n hn) (noStarNext_noStarPrev hn) (noStarPrev_noStarNext hn)
      (noStar_anti hn) _).mpr ⟨i, rfl⟩
  have hvj : regPt n j ∈ P.vertices :=
    (mem_regCyclicPolygon_vertices (by omega) id Function.injective_id (noStarNext n hn)
      (noStarPrev n hn) (noStarNext_noStarPrev hn) (noStarPrev_noStarNext hn)
      (noStar_anti hn) _).mpr ⟨j, rfl⟩
  rw [isLinkable_iff]
  simp only [hvi, hvj, true_and]
  have hni : P.next (regPt n i) = regPt n (noStarNext n hn i) :=
    regCyclicPolygon_next (by omega) id Function.injective_id (noStarNext n hn)
      (noStarPrev n hn) (noStarNext_noStarPrev hn) (noStarPrev_noStarNext hn) (noStar_anti hn) i
  have hpi : P.prev (regPt n i) = regPt n (noStarPrev n hn i) :=
    regCyclicPolygon_prev (by omega) id Function.injective_id (noStarNext n hn)
      (noStarPrev n hn) (noStarNext_noStarPrev hn) (noStarPrev_noStarNext hn) (noStar_anti hn) i
  have hnj : P.next (regPt n j) = regPt n (noStarNext n hn j) :=
    regCyclicPolygon_next (by omega) id Function.injective_id (noStarNext n hn)
      (noStarPrev n hn) (noStarNext_noStarPrev hn) (noStarPrev_noStarNext hn) (noStar_anti hn) j
  have hpj : P.prev (regPt n j) = regPt n (noStarPrev n hn j) :=
    regCyclicPolygon_prev (by omega) id Function.injective_id (noStarNext n hn)
      (noStarPrev n hn) (noStarNext_noStarPrev hn) (noStarPrev_noStarNext hn) (noStar_anti hn) j
  rw [hni, hpi, hnj, hpj, noStar_wedge_iff hn i j, noStar_wedge_iff hn j i]
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  split_ifs <;> omega

private lemma noStarDecompPoly_not_isLinkable_two {n : ℕ} (hn : 7 ≤ n) (w : Circle) :
    ¬ (noStarDecompPoly n hn).IsLinkable (regPt n ⟨2, by omega⟩) w := by
  intro hlink
  obtain ⟨j, rfl⟩ := (mem_regCyclicPolygon_vertices (by omega) id Function.injective_id
    (noStarNext n hn) (noStarPrev n hn) (noStarNext_noStarPrev hn) (noStarPrev_noStarNext hn)
    (noStar_anti hn) _).mp hlink.2.1
  have hlt : (⟨2, by omega⟩ : Fin n).1 ≠ j.1 := fun h ↦ hlink.ne (congrArg (regPt n) (Fin.ext h))
  rcases lt_or_gt_of_ne hlt with h2j | hj2
  · have h := (noStarDecompPoly_isLinkable_iff hn h2j).mp hlink
    dsimp at h
    omega
  · have h := (noStarDecompPoly_isLinkable_iff hn hj2).mp hlink.symm
    dsimp at h
    omega

private lemma noStarDecompPoly_not_isLinkable_last {n : ℕ} (hn : 7 ≤ n) (w : Circle) :
    ¬ (noStarDecompPoly n hn).IsLinkable (regPt n ⟨n - 1, by omega⟩) w := by
  intro hlink
  obtain ⟨j, rfl⟩ := (mem_regCyclicPolygon_vertices (by omega) id Function.injective_id
    (noStarNext n hn) (noStarPrev n hn) (noStarNext_noStarPrev hn) (noStarPrev_noStarNext hn)
    (noStar_anti hn) _).mp hlink.2.1
  have hne : j.1 ≠ (⟨n - 1, by omega⟩ : Fin n).1 :=
    fun h ↦ hlink.symm.ne (congrArg (regPt n) (Fin.ext h))
  have hj_lt := j.isLt
  have hjn : j.1 < (⟨n - 1, by omega⟩ : Fin n).1 := by dsimp at hne ⊢; omega
  have h := (noStarDecompPoly_isLinkable_iff hn hjn).mp hlink.symm
  dsimp at h
  omega

/-- Exact count of linkable pairs `(n - 6) * (n - 1) / 2` for `noStarDecompPoly n hn`. -/
theorem noStarDecompPoly_card_linkablePairs {n : ℕ} (hn : 7 ≤ n) :
    (noStarDecompPoly n hn).linkablePairs.card = (n - 6) * (n - 1) / 2 := by
  classical
  set P := noStarDecompPoly n hn
  let A₀ : Finset (ℕ × ℕ) := (Finset.Icc 4 (n - 3)).image fun j ↦ (0, j)
  let A₁ : Finset (ℕ × ℕ) := (Finset.Icc 4 (n - 3)).image fun j ↦ (1, j)
  let A₂ : Finset (ℕ × ℕ) :=
    (Finset.Icc 5 (n - 2)).biUnion fun j ↦ (Finset.Icc 3 (j - 2)).image fun i ↦ (i, j)
  let pairs : Finset (ℕ × ℕ) := A₀ ∪ A₁ ∪ A₂
  have hpairs_mem : ∀ p : ℕ × ℕ, p ∈ pairs ↔
      (p.1 = 0 ∧ 4 ≤ p.2 ∧ p.2 ≤ n - 3) ∨
      (p.1 = 1 ∧ 4 ≤ p.2 ∧ p.2 ≤ n - 3) ∨
      (3 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 ≤ n - 2) := by
    intro ⟨a, b⟩
    simp only [pairs, A₀, A₁, A₂, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_Icc, Prod.ext_iff]
    constructor
    · rintro ((⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩) | ⟨j, hj, i, hi, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, hj⟩
      · exact Or.inr (Or.inl ⟨rfl, hj⟩)
      · exact Or.inr (Or.inr ⟨hi.1, by omega, hj.2⟩)
    · rintro (⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨ha, hab, hb⟩)
      · exact Or.inl (Or.inl ⟨b, hb, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨b, hb, rfl, rfl⟩)
      · exact Or.inr ⟨b, ⟨by omega, hb⟩, a, ⟨ha, by omega⟩, rfl, rfl⟩
  have hpairs_lt : ∀ p ∈ pairs, p.1 < p.2 ∧ p.1 < n ∧ p.2 < n := by
    intro ⟨a, b⟩ hp
    rcases (hpairs_mem (a, b)).mp hp with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨ha, hab, hb⟩ <;> omega
  let f : ℕ × ℕ → Sym2 Circle := fun p ↦
    if h : p.1 < n ∧ p.2 < n then s(regPt n ⟨p.1, h.1⟩, regPt n ⟨p.2, h.2⟩)
    else s(regPt n ⟨0, by omega⟩, regPt n ⟨0, by omega⟩)
  have hbij : P.linkablePairs = pairs.image f := by
    ext d
    simp only [mem_linkablePairs_iff, Finset.mem_image]
    constructor
    · rintro ⟨u, v, rfl, hlink⟩
      obtain ⟨i, rfl⟩ := (mem_regCyclicPolygon_vertices (by omega) id Function.injective_id
        (noStarNext n hn) (noStarPrev n hn) (noStarNext_noStarPrev hn)
        (noStarPrev_noStarNext hn) (noStar_anti hn) _).mp hlink.1
      obtain ⟨j, rfl⟩ := (mem_regCyclicPolygon_vertices (by omega) id Function.injective_id
        (noStarNext n hn) (noStarPrev n hn) (noStarNext_noStarPrev hn)
        (noStarPrev_noStarNext hn) (noStar_anti hn) _).mp hlink.2.1
      have hne : i.1 ≠ j.1 := fun h ↦ hlink.ne (congrArg (regPt n) (Fin.ext h))
      rcases lt_or_gt_of_ne hne with hij | hji
      · refine ⟨(i.1, j.1), (hpairs_mem (i.1, j.1)).mpr
          ((noStarDecompPoly_isLinkable_iff hn hij).mp hlink), ?_⟩
        simp [f, i.isLt, j.isLt]
      · refine ⟨(j.1, i.1), (hpairs_mem (j.1, i.1)).mpr
          ((noStarDecompPoly_isLinkable_iff hn hji).mp hlink.symm), ?_⟩
        simp [f, i.isLt, j.isLt, Sym2.eq_swap]
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hlt, hp1, hp2⟩ := hpairs_lt p hp
      have hf : f p = s(regPt n ⟨p.1, hp1⟩, regPt n ⟨p.2, hp2⟩) := by simp [f, hp1, hp2]
      rw [hf]
      exact ⟨regPt n ⟨p.1, hp1⟩, regPt n ⟨p.2, hp2⟩, rfl,
        (noStarDecompPoly_isLinkable_iff hn hlt).mpr ((hpairs_mem p).mp hp)⟩
  have hinj : Set.InjOn f (pairs : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hlt₁, ha₁, hb₁⟩ := hpairs_lt p₁ hp₁
    obtain ⟨hlt₂, ha₂, hb₂⟩ := hpairs_lt p₂ hp₂
    have hf₁ : f p₁ = s(regPt n ⟨p₁.1, ha₁⟩, regPt n ⟨p₁.2, hb₁⟩) := by simp [f, ha₁, hb₁]
    have hf₂ : f p₂ = s(regPt n ⟨p₂.1, ha₂⟩, regPt n ⟨p₂.2, hb₂⟩) := by simp [f, ha₂, hb₂]
    rw [hf₁, hf₂] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : (⟨p₁.1, ha₁⟩ : Fin n).1 = (⟨p₂.1, ha₂⟩ : Fin n).1 :=
        congrArg Fin.val (regPt_injective n h1)
      have h2' : (⟨p₁.2, hb₁⟩ : Fin n).1 = (⟨p₂.2, hb₂⟩ : Fin n).1 :=
        congrArg Fin.val (regPt_injective n h2)
      exact Prod.ext h1' h2'
    · have h1' : (⟨p₁.1, ha₁⟩ : Fin n).1 = (⟨p₂.2, hb₂⟩ : Fin n).1 :=
        congrArg Fin.val (regPt_injective n h1)
      have h2' : (⟨p₁.2, hb₁⟩ : Fin n).1 = (⟨p₂.1, ha₂⟩ : Fin n).1 :=
        congrArg Fin.val (regPt_injective n h2)
      dsimp at h1' h2'
      omega
  have hdisj01 : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_left]
    intro p h0 h1
    obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp h0
    obtain ⟨j₁, _, h⟩ := Finset.mem_image.mp h1
    have := (Prod.ext_iff.mp h).1
    omega
  have hdisj012 : Disjoint (A₀ ∪ A₁) A₂ := by
    rw [Finset.disjoint_left]
    intro p h01 h2
    simp only [A₀, A₁, A₂, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_Icc] at h01 h2
    obtain ⟨j, _, i, hi, rfl⟩ := h2
    rcases h01 with ⟨j₀, _, h⟩ | ⟨j₁, _, h⟩
    · have := (Prod.ext_iff.mp h).1; omega
    · have := (Prod.ext_iff.mp h).1; omega
  have hA₀_card : A₀.card = n - 6 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).2), Nat.card_Icc]
    omega
  have hA₁_card : A₁.card = n - 6 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).2), Nat.card_Icc]
    omega
  have hA₂_card : A₂.card = (n - 5) * (n - 6) / 2 := by
    have hdisj_fib : Set.Pairwise ((Finset.Icc 5 (n - 2)) : Set ℕ) fun j₁ j₂ ↦
        Disjoint ((Finset.Icc 3 (j₁ - 2)).image fun i ↦ (i, j₁))
          ((Finset.Icc 3 (j₂ - 2)).image fun i ↦ (i, j₂)) := by
      intro j₁ _ j₂ _ hj
      rw [Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      exact hj (Prod.ext_iff.mp h).2.symm
    rw [Finset.card_biUnion hdisj_fib]
    have hfib : ∀ j ∈ Finset.Icc 5 (n - 2),
        ((Finset.Icc 3 (j - 2)).image fun i ↦ (i, j)).card = j - 4 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).1), Nat.card_Icc]
      omega
    rw [Finset.sum_congr rfl hfib]
    have hsum_eq : ∑ j ∈ Finset.Icc 5 (n - 2), (j - 4) = ∑ k ∈ Finset.range (n - 5), k := by
      have h1 : Finset.Ico 0 (n - 5) = insert 0 (Finset.Ico 1 (n - 5)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hr : ∑ k ∈ Finset.range (n - 5), k = ∑ k ∈ Finset.Ico 1 (n - 5), k := by
        rw [← Nat.Ico_zero_eq_range, h1, Finset.sum_insert (by simp), zero_add]
      have h0 : ∑ j ∈ Finset.Icc 5 (n - 2), (j - 4) = ∑ k ∈ Finset.Ico 1 (n - 5), k := by
        refine Finset.sum_nbij' (fun j ↦ j - 4) (fun k ↦ k + 4) ?_ ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ico]; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
        · intro j hj; rw [Finset.mem_Icc] at hj; omega
        · intro k hk; rw [Finset.mem_Ico] at hk; omega
        · intro j _; rfl
      rw [h0, hr]
    rw [hsum_eq, Finset.sum_range_id, show n - 5 - 1 = n - 6 by omega]
  have hpairs_card : pairs.card = (n - 6) + (n - 6) + (n - 5) * (n - 6) / 2 := by
    rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
      hA₀_card, hA₁_card, hA₂_card]
  have h2dvd : 2 * ((n - 5) * (n - 6) / 2) = (n - 5) * (n - 6) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (n - 5)))
  have hmul : 2 * pairs.card = (n - 6) * (n - 1) := by
    rw [hpairs_card]
    calc
      2 * ((n - 6) + (n - 6) + (n - 5) * (n - 6) / 2)
          = 4 * (n - 6) + 2 * ((n - 5) * (n - 6) / 2) := by ring
      _ = 4 * (n - 6) + (n - 5) * (n - 6) := by rw [h2dvd]
      _ = (n - 6) * (n - 1) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
          have h1 : k + 7 - 6 = k + 1 := by omega
          have h2 : k + 7 - 5 = k + 2 := by omega
          have h3 : k + 7 - 1 = k + 6 := by omega
          rw [h1, h2, h3]; ring
  rw [hbij, Finset.card_image_of_injOn hinj]
  omega

/-- Excess diagonal formula `p - (n - 2r)(n - 2r - 1)/2 = n - 7 ≥ 0` for
`noStarDecompPoly n hn`. -/
theorem noStarDecompPoly_diag_formula {n : ℕ} (hn : 7 ≤ n) :
    (noStarDecompPoly n hn).linkablePairs.card -
      (n - 2 * 2) * (n - 2 * 2 - 1) / 2 = n - 7 := by
  rw [noStarDecompPoly_card_linkablePairs hn]
  have h2_num : 2 * ((n - 6) * (n - 1) / 2) = (n - 6) * (n - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 : k + 7 - 6 = k + 1 := by omega
    have h2 : k + 7 - 1 = k + 6 := by omega
    rw [h1, h2]
    have hprod : (k + 1) * (k + 6) = (k + 1) * k + 6 * (k + 1) := by ring
    have hev : Even ((k + 1) * (k + 6)) := by
      rw [hprod]
      exact (Nat.even_mul_pred_self (k + 1)).add (even_iff_two_dvd.mpr ⟨3 * (k + 1), by ring⟩)
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
  have h2_sub : 2 * ((n - 2 * 2) * (n - 2 * 2 - 1) / 2) = (n - 2 * 2) * (n - 2 * 2 - 1) := by
    have hsub : n - 2 * 2 - 1 = (n - 2 * 2) - 1 := rfl
    rw [hsub]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (n - 2 * 2)))
  have hdiff : (n - 6) * (n - 1) = (n - 2 * 2) * (n - 2 * 2 - 1) + 2 * (n - 7) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 : k + 7 - 6 = k + 1 := by omega
    have h2 : k + 7 - 1 = k + 6 := by omega
    have h3 : k + 7 - 2 * 2 = k + 3 := by omega
    have h5 : k + 7 - 7 = k := by omega
    rw [h1, h2, h3]; rw [show k + 3 - 1 = k + 2 by omega, h5]; ring
  omega

/-- **Section 4.1 counterexample (`scr2512.tex` lines 654–665)**: for every `n ≥ 7`,
`noStarDecompPoly n hn` admits no star decomposition. -/
theorem noStarDecompPoly_not_admits_starDecomp {n : ℕ} (hn : 7 ≤ n) :
    ∀ D : Finset (Sym2 Circle), ¬ (noStarDecompPoly n hn).IsStarDecomp D := by
  intro D hD
  set P := noStarDecompPoly n hn
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let in1 : Fin n := ⟨n - 1, by omega⟩
  have hm_edge : ∀ i : Fin n, (regPt n i, regPt n (noStarNext n hn i)) ∈ P.edges := fun i ↦
    (mem_regCyclicPolygon_edges (by omega) id Function.injective_id (noStarNext n hn)
      (noStarPrev n hn) (noStarNext_noStarPrev hn) (noStarPrev_noStarNext hn)
      (noStar_anti hn) _).mpr ⟨i, rfl⟩
  have h12 : (regPt n i1, regPt n i2) ∈ P.edges := by
    have hnext : noStarNext n hn i1 = i2 := Fin.ext (noStarNext_eq_1 hn rfl)
    exact hnext ▸ hm_edge i1
  have h2n1 : (regPt n i2, regPt n in1) ∈ P.edges := by
    have hnext : noStarNext n hn i2 = in1 := Fin.ext (noStarNext_eq_2 hn rfl)
    exact hnext ▸ hm_edge i2
  have hn10 : (regPt n in1, regPt n i0) ∈ P.edges := by
    have hnext : noStarNext n hn in1 = i0 := Fin.ext (noStarNext_eq_nm1 hn rfl)
    exact hnext ▸ hm_edge in1
  have hf1 : P.fNext D (regPt n i1, regPt n i2) = (regPt n i2, regPt n in1) := by
    refine (fNext_eq_iff hD.1 (mem_allEdges_iff.mpr (Or.inl h12))).mpr
      ⟨mem_allEdges_iff.mpr (Or.inl h2n1), P.anticlockwise _ _ _ h12 h2n1, ?_⟩
    intro x hx _
    exact noStarDecompPoly_not_isLinkable_two hn x
      (isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD.1 hx)))
  have hf2 : P.fNext D (regPt n i2, regPt n in1) = (regPt n in1, regPt n i0) := by
    refine (fNext_eq_iff hD.1 (mem_allEdges_iff.mpr (Or.inl h2n1))).mpr
      ⟨mem_allEdges_iff.mpr (Or.inl hn10), P.anticlockwise _ _ _ h2n1 hn10, ?_⟩
    intro x hx _
    exact noStarDecompPoly_not_isLinkable_last hn x
      (isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD.1 hx)))
  have h12_all : (regPt n i1, regPt n i2) ∈ P.allEdges D :=
    mem_allEdges_iff.mpr (Or.inl h12)
  obtain ⟨hC, hstar⟩ := hD.2 (regPt n i1, regPt n i2) h12_all
  set S := cycleOfEdges (P.orbit D (regPt n i1, regPt n i2)) hC
  have h12_S : (regPt n i1, regPt n i2) ∈ S.edges := mem_orbit_self h12_all
  have h2n1_S : (regPt n i2, regPt n in1) ∈ S.edges := by
    change (regPt n i2, regPt n in1) ∈ P.orbit D (regPt n i1, regPt n i2)
    rw [← hf1]
    exact fNext_mem_orbit hD.1 (mem_orbit_self h12_all)
  have hn10_S : (regPt n in1, regPt n i0) ∈ S.edges := by
    change (regPt n in1, regPt n i0) ∈ P.orbit D (regPt n i1, regPt n i2)
    rw [← hf2]
    exact fNext_mem_orbit hD.1 h2n1_S
  have hshare : EdgesSharePoint (regPt n i1, regPt n i2) (regPt n in1, regPt n i0) :=
    (isStar_iff_forall_edgesSharePoint.mp hstar) _ h12_S _ hn10_S
  rw [edgesSharePoint_def] at hshare
  have hne1 : regPt n i1 ≠ regPt n in1 := fun h ↦ by
    have := congrArg Fin.val (regPt_injective n h); dsimp [i1, in1] at this; omega
  have hne2 : regPt n i1 ≠ regPt n i0 := fun h ↦ by
    have := congrArg Fin.val (regPt_injective n h); dsimp [i1, i0] at this; omega
  have hne3 : regPt n i2 ≠ regPt n in1 := fun h ↦ by
    have := congrArg Fin.val (regPt_injective n h); dsimp [i2, in1] at this; omega
  have hne4 : regPt n i2 ≠ regPt n i0 := fun h ↦ by
    have := congrArg Fin.val (regPt_injective n h); dsimp [i2, i0] at this; omega
  rcases hshare with h | h | h | h | hsep
  · exact hne1 h
  · exact hne2 h
  · exact hne3 h
  · exact hne4 h
  · rw [Circle.separates_iff] at hsep
    rcases hsep with ⟨htr, _⟩ | ⟨htr, _⟩
    · rw [isStrictCyclicTriple_regPt] at htr
      have hm1 : (in1.1 + n - i1.1) % n = n - 2 := by
        have hval : in1.1 + n - i1.1 = (n - 2) + n := by dsimp [i1, in1]; omega
        rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (i2.1 + n - i1.1) % n = 1 := by
        dsimp [i1, i2]; rw [mod_sub_of_le (by omega) (by omega)]
      omega
    · rw [isStrictCyclicTriple_regPt] at htr
      have hm1 : (i0.1 + n - i1.1) % n = n - 1 := by
        have hval : i0.1 + n - i1.1 = n - 1 := by dsimp [i1, i0]; omega
        rw [hval, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (i2.1 + n - i1.1) % n = 1 := by
        dsimp [i1, i2]; rw [mod_sub_of_le (by omega) (by omega)]
      omega

end NoStarDecompFamily

section ConvexSquareWitness

private def nxt4 : Fin 4 → Fin 4 := fun i ↦ i + 1
private def prv4 : Fin 4 → Fin 4 := fun i ↦ i - 1

private lemma hnp4 (i : Fin 4) : nxt4 (prv4 i) = i := sub_add_cancel i 1
private lemma hpn4 (i : Fin 4) : prv4 (nxt4 i) = i := add_sub_cancel_right i 1

private lemma square_anti (i : Fin 4) :
    Circle.IsStrictCyclicTriple (regPt 4 (prv4 i)) (regPt 4 i) (regPt 4 (nxt4 i)) := by
  fin_cases i <;> rw [isStrictCyclicTriple_regPt] <;> decide

private def triIdx₁ : Fin 3 → Fin 4 := ![0, 1, 2]
private def triIdx₂ : Fin 3 → Fin 4 := ![2, 3, 0]

private lemma triIdx₁_inj : Function.Injective triIdx₁ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [triIdx₁]

private lemma triIdx₂_inj : Function.Injective triIdx₂ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [triIdx₂]

private lemma tri_anti₁ (i : Fin 3) :
    Circle.IsStrictCyclicTriple (regPt 4 (triIdx₁ (i - 1))) (regPt 4 (triIdx₁ i))
      (regPt 4 (triIdx₁ (i + 1))) := by
  fin_cases i <;> rw [isStrictCyclicTriple_regPt] <;> decide

private lemma tri_anti₂ (i : Fin 3) :
    Circle.IsStrictCyclicTriple (regPt 4 (triIdx₂ (i - 1))) (regPt 4 (triIdx₂ i))
      (regPt 4 (triIdx₂ (i + 1))) := by
  fin_cases i <;> rw [isStrictCyclicTriple_regPt] <;> decide

/-- The regular convex square on `4` vertices `regPt 4 0, regPt 4 1, regPt 4 2, regPt 4 3`. -/
noncomputable def convexSquare : CyclicPolygon :=
  regCyclicPolygon (by omega) id Function.injective_id nxt4 prv4 hnp4 hpn4 square_anti

private lemma convexSquare_next (i : Fin 4) : convexSquare.next (regPt 4 i) = regPt 4 (nxt4 i) :=
  regCyclicPolygon_next (by omega) id Function.injective_id nxt4 prv4 hnp4 hpn4 square_anti i

private lemma convexSquare_prev (i : Fin 4) : convexSquare.prev (regPt 4 i) = regPt 4 (prv4 i) :=
  regCyclicPolygon_prev (by omega) id Function.injective_id nxt4 prv4 hnp4 hpn4 square_anti i

/-- The convex square has `4` vertices. -/
theorem convexSquare_card_vertices : convexSquare.vertices.card = 4 :=
  regCyclicPolygon_card_vertices (by omega) id Function.injective_id nxt4 prv4 hnp4 hpn4
    square_anti

/-- The convex square has rotation number `1`. -/
theorem convexSquare_rotationNumber : convexSquare.rotationNumber = 1 := by
  have hsum_ext : ∑ v ∈ convexSquare.vertices, convexSquare.exteriorAngle v =
      2 * Real.pi * ((1 : ℕ) : ℝ) := by
    rw [convexSquare.sum_exteriorAngle_eq_sum_angleDiff_next]
    classical
    have hV : convexSquare.vertices = Finset.univ.image (regPt 4) := by
      ext x
      have hm := mem_regCyclicPolygon_vertices (by omega) id Function.injective_id nxt4 prv4 hnp4
        hpn4 square_anti x
      change x ∈ convexSquare.vertices ↔ _
      rw [convexSquare, hm]
      simp [Finset.mem_image]
    rw [hV, Finset.sum_image (fun a _ b _ h ↦ regPt_injective 4 h)]
    have hterm : ∀ i : Fin 4,
        Circle.angleDiff (regPt 4 i) (convexSquare.next (regPt 4 i)) = 2 * Real.pi / 4 := by
      intro i
      rw [convexSquare_next, angleDiff_regPt]
      have hm : ((nxt4 i).1 + 4 - i.1) % 4 = 1 := by
        fin_cases i <;> decide
      rw [hm]
      norm_num
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  exact convexSquare.rotationNumber_eq_of_sum_exteriorAngle (by omega) hsum_ext

/-- The convex square has `2` linkable pairs (the two opposite diagonals). -/
theorem convexSquare_card_linkablePairs : convexSquare.linkablePairs.card = 2 := by
  classical
  have hlink_iff : ∀ i j : Fin 4,
      convexSquare.IsLinkable (regPt 4 i) (regPt 4 j) ↔
        (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
    intro i j
    have hvi : regPt 4 i ∈ convexSquare.vertices :=
      (mem_regCyclicPolygon_vertices (by omega) id Function.injective_id nxt4 prv4 hnp4 hpn4
        square_anti _).mpr ⟨i, rfl⟩
    have hvj : regPt 4 j ∈ convexSquare.vertices :=
      (mem_regCyclicPolygon_vertices (by omega) id Function.injective_id nxt4 prv4 hnp4 hpn4
        square_anti _).mpr ⟨j, rfl⟩
    rw [isLinkable_iff]
    simp only [hvi, hvj, true_and]
    rw [convexSquare_next i, convexSquare_prev i, convexSquare_next j, convexSquare_prev j,
      isStrictCyclicTriple_regPt, isStrictCyclicTriple_regPt]
    fin_cases i <;> fin_cases j <;> decide
  have heq : convexSquare.linkablePairs =
      {s(regPt 4 0, regPt 4 2), s(regPt 4 1, regPt 4 3)} := by
    ext d
    simp only [mem_linkablePairs_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨u, v, rfl, huv⟩
      obtain ⟨i, rfl⟩ := (mem_regCyclicPolygon_vertices (by omega) id Function.injective_id nxt4
        prv4 hnp4 hpn4 square_anti _).mp huv.1
      obtain ⟨j, rfl⟩ := (mem_regCyclicPolygon_vertices (by omega) id Function.injective_id nxt4
        prv4 hnp4 hpn4 square_anti _).mp huv.2.1
      rcases (hlink_iff i j).mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr rfl
      · exact Or.inr Sym2.eq_swap
    · rintro (rfl | rfl)
      · exact ⟨regPt 4 0, regPt 4 2, rfl, (hlink_iff 0 2).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨regPt 4 1, regPt 4 3, rfl, (hlink_iff 1 3).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have hne : s(regPt 4 0, regPt 4 2) ≠ s(regPt 4 1, regPt 4 3) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      exact absurd (regPt_injective 4 h1) (by decide)
  rw [heq, Finset.card_pair hne]

/-- The diagonal set `{s(regPt 4 0, regPt 4 2)}` has cardinality `1`. -/
theorem convexSquare_diag_card :
    ({s(regPt 4 0, regPt 4 2)} : Finset (Sym2 Circle)).card = 1 :=
  Finset.card_singleton _

/-- The single diagonal `{s(regPt 4 0, regPt 4 2)}` gives a maximal star decomposition of the
convex square into two triangles (`1`-stars). -/
theorem convexSquare_isMaximalStarDecomp :
    convexSquare.IsMaximalStarDecomp {s(regPt 4 0, regPt 4 2)} := by
  classical
  let nxt3 : Fin 3 → Fin 3 := fun i ↦ i + 1
  let prv3 : Fin 3 → Fin 3 := fun i ↦ i - 1
  have hnp3 : ∀ i : Fin 3, nxt3 (prv3 i) = i := fun i ↦ sub_add_cancel i 1
  have hpn3 : ∀ i : Fin 3, prv3 (nxt3 i) = i := fun i ↦ add_sub_cancel_right i 1
  let T₁ : CyclicPolygon :=
    regCyclicPolygon (by omega) triIdx₁ triIdx₁_inj nxt3 prv3 hnp3 hpn3 tri_anti₁
  let T₂ : CyclicPolygon :=
    regCyclicPolygon (by omega) triIdx₂ triIdx₂_inj nxt3 prv3 hnp3 hpn3 tri_anti₂
  have hT₁_star : T₁.IsStar := by
    refine ⟨1, by omega, regCyclicPolygon_card_vertices _ _ _ _ _ _ _ _, ?_⟩
    intro e he
    obtain ⟨i, rfl⟩ := (mem_regCyclicPolygon_edges (by omega) triIdx₁ triIdx₁_inj nxt3 prv3 hnp3
      hpn3 tri_anti₁ _).mp he
    rw [edgeLength_eq_openArc_add_one]
    dsimp only
    rw [card_openArc_regCyclicPolygon]
    have h0 :
        (Finset.univ.filter fun j : Fin 3 ↦
          ((triIdx₁ j).1 + 4 - (triIdx₁ i).1) % 4 <
            ((triIdx₁ (nxt3 i)).1 + 4 - (triIdx₁ i).1) % 4 ∧
            0 < ((triIdx₁ j).1 + 4 - (triIdx₁ i).1) % 4).card = 0 := by
      fin_cases i <;> decide
    omega
  have hT₂_star : T₂.IsStar := by
    refine ⟨1, by omega, regCyclicPolygon_card_vertices _ _ _ _ _ _ _ _, ?_⟩
    intro e he
    obtain ⟨i, rfl⟩ := (mem_regCyclicPolygon_edges (by omega) triIdx₂ triIdx₂_inj nxt3 prv3 hnp3
      hpn3 tri_anti₂ _).mp he
    rw [edgeLength_eq_openArc_add_one]
    dsimp only
    rw [card_openArc_regCyclicPolygon]
    have h0 :
        (Finset.univ.filter fun j : Fin 3 ↦
          ((triIdx₂ j).1 + 4 - (triIdx₂ i).1) % 4 <
            ((triIdx₂ (nxt3 i)).1 + 4 - (triIdx₂ i).1) % 4 ∧
            0 < ((triIdx₂ j).1 + 4 - (triIdx₂ i).1) % 4).card = 0 := by
      fin_cases i <;> decide
    omega
  have hindep : MutuallyIndependent T₁ T₂ := by
    intro v hv1 hv2 hov
    obtain ⟨i, rfl⟩ := (mem_regCyclicPolygon_vertices (by omega) triIdx₁ triIdx₁_inj nxt3 prv3 hnp3
      hpn3 tri_anti₁ _).mp hv1
    obtain ⟨j, hj⟩ := (mem_regCyclicPolygon_vertices (by omega) triIdx₂ triIdx₂_inj nxt3 prv3 hnp3
      hpn3 tri_anti₂ _).mp hv2
    have hij : triIdx₂ j = triIdx₁ i := regPt_injective 4 hj
    have ht1p : T₁.prev (regPt 4 (triIdx₁ i)) = regPt 4 (triIdx₁ (prv3 i)) :=
      regCyclicPolygon_prev _ _ _ _ _ _ _ _ i
    have ht1n : T₁.next (regPt 4 (triIdx₁ i)) = regPt 4 (triIdx₁ (nxt3 i)) :=
      regCyclicPolygon_next _ _ _ _ _ _ _ _ i
    have ht2p : T₂.prev (regPt 4 (triIdx₂ j)) = regPt 4 (triIdx₂ (prv3 j)) :=
      regCyclicPolygon_prev _ _ _ _ _ _ _ _ j
    have ht2n : T₂.next (regPt 4 (triIdx₂ j)) = regPt 4 (triIdx₂ (nxt3 j)) :=
      regCyclicPolygon_next _ _ _ _ _ _ _ _ j
    rw [ht1p, ht1n, ← hj, ht2p, ht2n, areOverlapped_iff_endpoints, isStrictCyclicTriple_regPt,
      isStrictCyclicTriple_regPt] at hov
    rcases hov.2 with heq | htr1 | htr2
    · have hid := regPt_injective 4 heq
      fin_cases i <;> fin_cases j <;> revert hij hid <;> decide
    · fin_cases i <;> fin_cases j <;> revert hij htr1 <;> decide
    · fin_cases i <;> fin_cases j <;> revert hij htr2 <;> decide
  set D : Finset (Sym2 Circle) := {s(regPt 4 0, regPt 4 2)}
  have hD_sub : D ⊆ convexSquare.linkablePairs := by
    intro d hd
    rw [Finset.mem_singleton.mp hd, mem_linkablePairs_iff]
    refine ⟨regPt 4 0, regPt 4 2, rfl, ?_⟩
    have hv0 : regPt 4 0 ∈ convexSquare.vertices :=
      (mem_regCyclicPolygon_vertices (by omega) id Function.injective_id nxt4 prv4 hnp4 hpn4
        square_anti _).mpr ⟨0, rfl⟩
    have hv2 : regPt 4 2 ∈ convexSquare.vertices :=
      (mem_regCyclicPolygon_vertices (by omega) id Function.injective_id nxt4 prv4 hnp4 hpn4
        square_anti _).mpr ⟨2, rfl⟩
    rw [isLinkable_iff]
    refine ⟨hv0, hv2, ?_, ?_⟩
    · rw [convexSquare_next 0, convexSquare_prev 0, isStrictCyclicTriple_regPt]
      decide
    · rw [convexSquare_next 2, convexSquare_prev 2, isStrictCyclicTriple_regPt]
      decide
  have hfam : familyEdges {T₁, T₂} = convexSquare.allEdges D := by
    ext ⟨a, b⟩
    simp only [mem_familyEdges_iff, Finset.mem_insert, Finset.mem_singleton, mem_allEdges_iff,
      mem_directedDiags_iff, D]
    constructor
    · rintro ⟨T, rfl | rfl, hab⟩
      · obtain ⟨i, hi⟩ := (mem_regCyclicPolygon_edges (by omega) triIdx₁ triIdx₁_inj nxt3 prv3
          hnp3 hpn3 tri_anti₁ _).mp hab
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hi
        fin_cases i
        · exact Or.inl ((mem_regCyclicPolygon_edges (by omega) id Function.injective_id nxt4 prv4
            hnp4 hpn4 square_anti _).mpr ⟨0, rfl⟩)
        · exact Or.inl ((mem_regCyclicPolygon_edges (by omega) id Function.injective_id nxt4 prv4
            hnp4 hpn4 square_anti _).mpr ⟨1, rfl⟩)
        · exact Or.inr ⟨Sym2.eq_swap, fun h ↦ absurd (regPt_injective 4 h) (by decide)⟩
      · obtain ⟨i, hi⟩ := (mem_regCyclicPolygon_edges (by omega) triIdx₂ triIdx₂_inj nxt3 prv3
          hnp3 hpn3 tri_anti₂ _).mp hab
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hi
        fin_cases i
        · exact Or.inl ((mem_regCyclicPolygon_edges (by omega) id Function.injective_id nxt4 prv4
            hnp4 hpn4 square_anti _).mpr ⟨2, rfl⟩)
        · exact Or.inl ((mem_regCyclicPolygon_edges (by omega) id Function.injective_id nxt4 prv4
            hnp4 hpn4 square_anti _).mpr ⟨3, rfl⟩)
        · exact Or.inr ⟨rfl, fun h ↦ absurd (regPt_injective 4 h) (by decide)⟩
    · rintro (hab | ⟨hsim, hne⟩)
      · obtain ⟨i, hi⟩ := (mem_regCyclicPolygon_edges (by omega) id Function.injective_id nxt4 prv4
          hnp4 hpn4 square_anti _).mp hab
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hi
        fin_cases i
        · exact ⟨T₁, Or.inl rfl, (mem_regCyclicPolygon_edges (by omega) triIdx₁ triIdx₁_inj nxt3
            prv3 hnp3 hpn3 tri_anti₁ _).mpr ⟨0, rfl⟩⟩
        · exact ⟨T₁, Or.inl rfl, (mem_regCyclicPolygon_edges (by omega) triIdx₁ triIdx₁_inj nxt3
            prv3 hnp3 hpn3 tri_anti₁ _).mpr ⟨1, rfl⟩⟩
        · exact ⟨T₂, Or.inr rfl, (mem_regCyclicPolygon_edges (by omega) triIdx₂ triIdx₂_inj nxt3
            prv3 hnp3 hpn3 tri_anti₂ _).mpr ⟨0, rfl⟩⟩
        · exact ⟨T₂, Or.inr rfl, (mem_regCyclicPolygon_edges (by omega) triIdx₂ triIdx₂_inj nxt3
            prv3 hnp3 hpn3 tri_anti₂ _).mpr ⟨1, rfl⟩⟩
      · rcases Sym2.eq_iff.mp hsim with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨T₂, Or.inr rfl, (mem_regCyclicPolygon_edges (by omega) triIdx₂ triIdx₂_inj nxt3
            prv3 hnp3 hpn3 tri_anti₂ _).mpr ⟨2, rfl⟩⟩
        · exact ⟨T₁, Or.inl rfl, (mem_regCyclicPolygon_edges (by omega) triIdx₁ triIdx₁_inj nxt3
            prv3 hnp3 hpn3 tri_anti₁ _).mpr ⟨2, rfl⟩⟩
  have hF_indep : AreIndependent ({T₁, T₂} : Finset CyclicPolygon) := by
    intro A hA B hB hAB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact (hAB rfl).elim
    · exact hindep
    · exact mutuallyIndependent_symm.mp hindep
    · exact (hAB rfl).elim
  have hF_star : ∀ S ∈ ({T₁, T₂} : Finset CyclicPolygon), S.IsStar := by
    intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact hT₁_star
    · exact hT₂_star
  have hdecomp : convexSquare.IsStarDecomp D :=
    isStarDecomp_iff_exists_independent_partition.mpr ⟨hD_sub, {T₁, T₂}, hF_star, hfam, hF_indep⟩
  rw [isMaximalStarDecomp_iff_card_eq hdecomp, convexSquare_card_vertices,
    convexSquare_rotationNumber, convexSquare_card_linkablePairs, convexSquare_diag_card]

/-- **Non-vacuity witness**: there exists a cyclic polygon `P` admitting a maximal star
decomposition `D` with a diagonal `e ∈ D`, witnessing the joint hypotheses of
`thm_num_diagonals` and `thm_flip_uniqueness`. -/
theorem exists_nontrivial_maximalStarDecomp :
    ∃ (P : CyclicPolygon) (D : Finset (Sym2 Circle)) (e : Sym2 Circle),
      P.IsMaximalStarDecomp D ∧ e ∈ D :=
  ⟨convexSquare, {s(regPt 4 0, regPt 4 2)}, s(regPt 4 0, regPt 4 2),
    convexSquare_isMaximalStarDecomp, Finset.mem_singleton_self _⟩

end ConvexSquareWitness

end CyclicPolygon

end Papers.arxiv_2601_14585

