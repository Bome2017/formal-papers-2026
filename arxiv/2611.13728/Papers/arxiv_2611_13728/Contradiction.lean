module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Zinchenko, "Two Types of Cards in
   Kelly-Ulam Conjecture", arXiv:2611.13728 (v1), https://arxiv.org/abs/2611.13728v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13728.Switching

import Mathlib.Tactic

/-!
# Two Types of Cards in the Kelly–Ulam Conjecture: `R₁` Connectivity and Main Theorem

This module formalizes Section 8 (`R₁` connectivity: `l8.1`, `t8.2`, `t8.3`), Section 9
(contradiction with counterexample: `t9.1` and the `Option V` extension argument), and the Main
Theorem (`reconstructible_of_cardTypeCount_eq_two`) of Max Zinchenko, *Two Types of Cards in
Kelly-Ulam Conjecture* (`arXiv:2611.13728v1`).

## Main declarations

* `Papers.arxiv_2611_13728.lemma8_1`: eigenvector lifting `D₀ᵀ (D₁ g) = k₀ k₁ g` and
  `R₀ (D₁ g) = k₀ (D₁ g)` (`l8.1`).
* `Papers.arxiv_2611_13728.Counterexample.R1Graph`: graph of `R₁` on high vertices.
* `Papers.arxiv_2611_13728.R1Graph_connected`: connectedness of `R₁` (`t8.2`).
* `Papers.arxiv_2611_13728.Counterexample.R0Graph`: graph of `R₀` on low vertices.
* `Papers.arxiv_2611_13728.exists_S0_mem_of_R0Component`: every `R₀`-component meets `S₀`
  from every high vertex (`t8.3`).
* `Papers.arxiv_2611_13728.D2Mat_eq_zero_and_D3Mat_eq_zero`: `D₂ = 0` and `D₃ = 0` (`t9.1`).
* `Papers.arxiv_2611_13728.Counterexample.augmentedGraph`: regular extension `F` on `Option V`.
* `Papers.arxiv_2611_13728.no_counterexample_of_theta_nonpos`, `no_counterexample`:
  nonexistence of counterexamples.
* `Papers.arxiv_2611_13728.reconstructible_of_cardTypeCount_eq_two`: Main Theorem.

## Source correspondence

* Section 8 (`Ulam_s_conjecture________________.tex:1125-1244`): `lemma8_1` (`l8.1`),
  `R1Graph`, `R1Graph_connected` (`t8.2`), `R0Graph`, `exists_S0_mem_of_R0Component` (`t8.3`).
* Section 9 (`Ulam_s_conjecture________________.tex:1246-1329`):
  `D2Mat_eq_zero_and_D3Mat_eq_zero` (`t9.1`), `augmentedGraph`,
  `no_counterexample_of_theta_nonpos`, `no_counterexample`.
* Main Theorem (`Ulam_s_conjecture________________.tex:86-88`):
  `reconstructible_of_cardTypeCount_eq_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2611_13728

open SimpleGraph Matrix
open scoped Counterexample

section Helpers

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]

private lemma mem_lowFinset_iff' (ce : Counterexample G H) (x : V) :
    x ∈ ce.lowFinset ↔ G.degree x = ce.d := by
  rw [show ce.lowFinset = Finset.univ.filter fun v => G.degree v = ce.d from rfl]
  simp

private lemma mem_highFinset_iff' (ce : Counterexample G H) (x : V) :
    x ∈ ce.highFinset ↔ G.degree x = ce.d + 1 := by
  rw [show ce.highFinset = Finset.univ.filter fun v => G.degree v = ce.d + 1 from rfl]
  simp

private lemma sum_univ_eq_low_add_high' (ce : Counterexample G H) {α : Type*}
    [AddCommMonoid α] (φ : V → α) :
    ∑ u : V, φ u = (∑ v : ce.LowVert, φ v.1) + (∑ w : ce.HighVert, φ w.1) := by
  classical
  have hlow : ∑ v : ce.LowVert, φ v.1 = ∑ v ∈ ce.lowFinset, φ v := by
    have heq : ∑ v : ce.LowVert, φ v.1 = ∑ v : ce.lowFinset, φ v.1 :=
      Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl V) fun x =>
        (mem_lowFinset_iff' ce x).symm) _ _ fun _ => rfl
    rw [heq, Finset.sum_coe_sort ce.lowFinset φ]
  have hhigh : ∑ w : ce.HighVert, φ w.1 = ∑ w ∈ ce.highFinset, φ w := by
    have heq : ∑ w : ce.HighVert, φ w.1 = ∑ w : ce.highFinset, φ w.1 :=
      Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl V) fun x =>
        (mem_highFinset_iff' ce x).symm) _ _ fun _ => rfl
    rw [heq, Finset.sum_coe_sort ce.highFinset φ]
  have huniv : ce.lowFinset ∪ ce.highFinset = Finset.univ := by
    ext x
    simp only [Finset.mem_union, mem_lowFinset_iff', mem_highFinset_iff', Finset.mem_univ,
      iff_true]
    exact ce.degree_dichotomy x
  have hdisj : Disjoint ce.lowFinset ce.highFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_lowFinset_iff'] at hx1
    rw [mem_highFinset_iff'] at hx2
    omega
  rw [hlow, hhigh, ← Finset.sum_union hdisj, huniv]

private lemma R0Mat_row_sum' [DecidableEq V] (ce : Counterexample G H) (v : ce.LowVert) :
    ∑ v' : ce.LowVert, ce.R0Mat v v' = (ce.k0 : ℚ) := by
  have hcard : (Finset.univ.filter fun v' : ce.LowVert => v'.1 ∈ ce.R0 v.1).card =
      (ce.R0 v.1).card :=
    Finset.card_bij (fun v' _ => v'.1)
      (fun _ hv' => (Finset.mem_filter.mp hv').2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, ce.mem_R0_low hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  simp only [Counterexample.R0Mat_apply, Finset.sum_boole, hcard, ce.R0_card v.2]

private lemma R1Mat_row_sum' [DecidableEq V] (ce : Counterexample G H) (w : ce.HighVert) :
    ∑ w' : ce.HighVert, ce.R1Mat w w' = (ce.k1 : ℚ) := by
  have hcard : (Finset.univ.filter fun w' : ce.HighVert => w'.1 ∈ ce.R1 w.1).card =
      (ce.R1 w.1).card :=
    Finset.card_bij (fun w' _ => w'.1)
      (fun _ hw' => (Finset.mem_filter.mp hw').2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, ce.mem_R1_high hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  simp only [Counterexample.R1Mat_apply, Finset.sum_boole, hcard, ce.R1_card w.2]

section Nonneg
variable [DecidableEq V] (ce : Counterexample G H)

private lemma R0Mat_nn (v v' : ce.LowVert) : 0 ≤ ce.R0Mat v v' := by
  rw [Counterexample.R0Mat_apply]; split_ifs <;> norm_num

private lemma R1Mat_nn (w w' : ce.HighVert) : 0 ≤ ce.R1Mat w w' := by
  rw [Counterexample.R1Mat_apply]; split_ifs <;> norm_num

private lemma D0Mat_nn (v : ce.LowVert) (w : ce.HighVert) : 0 ≤ ce.D0Mat v w := by
  rw [Counterexample.D0Mat_apply]; split_ifs <;> norm_num

private lemma D1Mat_nn (v : ce.LowVert) (w : ce.HighVert) : 0 ≤ ce.D1Mat v w := by
  rw [Counterexample.D1Mat_apply]; split_ifs <;> norm_num

private lemma D2Mat_nn (v : ce.LowVert) (w : ce.HighVert) : 0 ≤ ce.D2Mat v w := by
  rw [Counterexample.D2Mat_apply]; split_ifs <;> norm_num

private lemma D3Mat_nn (v : ce.LowVert) (w : ce.HighVert) : 0 ≤ ce.D3Mat v w := by
  rw [Counterexample.D3Mat_apply]; split_ifs <;> norm_num

private lemma E0Mat_nn (v v' : ce.LowVert) : 0 ≤ ce.E0Mat v v' := by
  rw [Counterexample.E0Mat_apply]; split_ifs <;> norm_num

private lemma E1Mat_nn (w w' : ce.HighVert) : 0 ≤ ce.E1Mat w w' := by
  rw [Counterexample.E1Mat_apply]; split_ifs <;> norm_num

end Nonneg

end Helpers

section Section8

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]

/-- Assuming `θ ≤ 0`, if `R₁ g = k₁ g`, then `D₀ᵀ (D₁ g) = k₀ k₁ g` and
`R₀ (D₁ g) = k₀ (D₁ g)`. -/
theorem lemma8_1 [DecidableEq V] (ce : Counterexample G H) (hθ : ce.theta ≤ 0)
    (g : ce.HighVert → ℚ) (hg : ce.R1Mat *ᵥ g = (ce.k1 : ℚ) • g) :
    ce.D0Matᵀ *ᵥ (ce.D1Mat *ᵥ g) = ((ce.k0 * ce.k1 : ℕ) : ℚ) • g ∧
      ce.R0Mat *ᵥ (ce.D1Mat *ᵥ g) = (ce.k0 : ℚ) • (ce.D1Mat *ᵥ g) := by
  have hk0_pos : (0 : ℚ) < (ce.k0 : ℚ) := by exact_mod_cast ce.k0_pos
  have hk0_ne : (ce.k0 : ℚ) ≠ 0 := ne_of_gt hk0_pos
  let c : V → ℚ := fun u =>
    if hu : G.degree u = ce.d then -((ce.D1Mat *ᵥ g) ⟨u, hu⟩) / (ce.k0 : ℚ)
    else if hu' : G.degree u = ce.d + 1 then g ⟨u, hu'⟩
    else 0
  let W : V → ℚ := ∑ u : V, c u • zVec G (ce.alt u) u
  let A : Matrix V V ℚ := G.adjMatrix ℚ - (ce.theta : ℚ) • (1 : Matrix V V ℚ)
  have hterm : ∀ u : V,
      A *ᵥ (c u • zVec G (ce.alt u) u) =
        (if G.degree u = ce.d then (ce.k0 : ℚ) * c u else (ce.k1 : ℚ) * c u) •
          Pi.single u (1 : ℚ) -
          (if G.degree u = ce.d then 0 else c u • zVec G (ce.alt u) u) := by
    intro u
    rw [mulVec_smul]
    rcases ce.degree_dichotomy u with hu | hu
    · have heq := ce.eq_star_star_low hu
      change A *ᵥ zVec G (ce.alt u) u = (ce.k0 : ℚ) • Pi.single u (1 : ℚ) at heq
      rw [heq, hu]
      simp only [↓reduceIte, sub_zero, smul_smul, mul_comm]
    · have hne : G.degree u ≠ ce.d := by omega
      have heq := ce.eq_star_star_high hu
      have hA : A *ᵥ zVec G (ce.alt u) u =
          (ce.k1 : ℚ) • Pi.single u (1 : ℚ) - zVec G (ce.alt u) u := by
        have hsub : A = (G.adjMatrix ℚ - ((ce.theta : ℚ) - 1) • (1 : Matrix V V ℚ)) -
            (1 : Matrix V V ℚ) := by
          ext i j
          simp only [A, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
          ring
        rw [hsub, sub_mulVec, heq, one_mulVec]
      rw [hA, smul_sub, smul_smul]
      simp only [hne, ↓reduceIte, mul_comm]
  have hAW : A *ᵥ W = 0 := by
    ext y
    rw [Pi.zero_apply, mulVec_sum]
    simp_rw [hterm]
    have hsplit : (∑ u : V,
        ((if G.degree u = ce.d then (ce.k0 : ℚ) * c u else (ce.k1 : ℚ) * c u) •
          (Pi.single u (1 : ℚ) : V → ℚ) -
          if G.degree u = ce.d then 0 else c u • zVec G (ce.alt u) u)) y =
        (if G.degree y = ce.d then (ce.k0 : ℚ) * c y else (ce.k1 : ℚ) * c y) -
          ∑ w : ce.HighVert, g w * zVec G (ce.alt w.1) w.1 y := by
      rw [Finset.sum_sub_distrib, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
      congr 1
      · rw [Finset.sum_eq_single y]
        · simp
        · intro u _ huy; simp [huy.symm]
        · simp
      · rw [sum_univ_eq_low_add_high' ce]
        have hL0 : ∑ v : ce.LowVert,
            (if G.degree v.1 = ce.d then (0 : V → ℚ) else
              c v.1 • zVec G (ce.alt v.1) v.1) y = 0 := by
          refine Finset.sum_eq_zero fun v _ => ?_
          simp [v.2]
        rw [hL0, zero_add]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hne : G.degree w.1 ≠ ce.d := by have hw := w.2; omega
        have hcw : c w.1 = g w := by simp [c, w.2]
        simp [hne, hcw]
    rw [hsplit]
    rcases ce.degree_dichotomy y with hy | hy
    · have hcy : c y = -((ce.D1Mat *ᵥ g) ⟨y, hy⟩) / (ce.k0 : ℚ) := by simp [c, hy]
      have hsum : ∑ w : ce.HighVert, g w * zVec G (ce.alt w.1) w.1 y =
          -((ce.D1Mat *ᵥ g) ⟨y, hy⟩) := by
        simp only [mulVec, dotProduct, Counterexample.D1Mat_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [ce.zVec_alt_low_eq_ite w.1 hy]
        split_ifs <;> ring
      rw [hy]
      simp only [↓reduceIte, hcy, hsum]
      field_simp [hk0_ne]
      ring
    · have hne : G.degree y ≠ ce.d := by omega
      have hcy : c y = g ⟨y, hy⟩ := by simp [c, hy]
      have hsum : ∑ w : ce.HighVert, g w * zVec G (ce.alt w.1) w.1 y =
          (ce.R1Mat *ᵥ g) ⟨y, hy⟩ := by
        simp only [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hT := congrFun (congrFun ce.R1Mat_transpose ⟨y, hy⟩) w
        rw [Matrix.transpose_apply, Counterexample.R1Mat_apply] at hT
        rw [← hT, ce.zVec_alt_high_eq_ite w.1 hy, mul_comm]
      rw [hsum, hg, Pi.smul_apply, smul_eq_mul]
      simp only [hne, ↓reduceIte, hcy]
      ring
  have heig : G.adjMatrix ℚ *ᵥ W = (ce.theta : ℚ) • W := by
    rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hAW
  have hW : W = 0 := theta_not_eigenvalue ce hθ W heig
  obtain ⟨hR0, _, _, hD0T⟩ := lemma6_5 ce c hW
  have hresL : restrictLow ce c = -((ce.k0 : ℚ)⁻¹) • (ce.D1Mat *ᵥ g) := by
    ext v
    simp only [restrictLow_apply, Pi.smul_apply, smul_eq_mul, c, v.2, ↓reduceDIte]
    ring
  have hresH : restrictHigh ce c = g := by
    ext w
    simp [restrictHigh_apply, c, w.2]
  rw [hresL] at hR0
  rw [hresL, hresH] at hD0T
  constructor
  · have h1 := congrArg (fun f => -(ce.k0 : ℚ) • f) hD0T
    rw [← mulVec_smul, smul_smul, smul_smul] at h1
    have hc1 : -(ce.k0 : ℚ) * -(ce.k0 : ℚ)⁻¹ = 1 := by field_simp [hk0_ne]
    rw [hc1, one_smul] at h1
    rw [h1]
    ext w
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    ring
  · have h2 := congrArg (fun f => -(ce.k0 : ℚ) • f) hR0
    rw [← mulVec_smul, smul_smul, smul_smul] at h2
    have hc1 : -(ce.k0 : ℚ) * -(ce.k0 : ℚ)⁻¹ = 1 := by field_simp [hk0_ne]
    rw [hc1, one_smul] at h2
    rw [h2]
    ext v
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hk0_ne]

namespace Counterexample

/-- The graph of relation `R₁` on high vertices `U`. -/
noncomputable def R1Graph (ce : Counterexample G H) : SimpleGraph ce.HighVert where
  Adj w w' := w'.1 ∈ ce.R1 w.1
  symm := ⟨fun w w' h => (ce.lemma5_1_a_R1 w.2 w'.2).mp h⟩
  loopless := ⟨fun _ h => ce.mem_R1_ne h rfl⟩

theorem R1Graph_def (ce : Counterexample G H) :
    ce.R1Graph =
      { Adj := fun w w' => w'.1 ∈ ce.R1 w.1
        symm := ⟨fun w w' h => (ce.lemma5_1_a_R1 w.2 w'.2).mp h⟩
        loopless := ⟨fun _ h => ce.mem_R1_ne h rfl⟩ } := rfl

@[simp, grind =] theorem R1Graph_adj (ce : Counterexample G H) (w w' : ce.HighVert) :
    ce.R1Graph.Adj w w' ↔ w'.1 ∈ ce.R1 w.1 := Iff.rfl

/-- The graph of relation `R₀` on low vertices `L`. -/
noncomputable def R0Graph (ce : Counterexample G H) : SimpleGraph ce.LowVert where
  Adj v v' := v'.1 ∈ ce.R0 v.1
  symm := ⟨fun v v' h => (ce.lemma5_1_a_R0 v.2 v'.2).mp h⟩
  loopless := ⟨fun _ h => ce.mem_R0_ne h rfl⟩

theorem R0Graph_def (ce : Counterexample G H) :
    ce.R0Graph =
      { Adj := fun v v' => v'.1 ∈ ce.R0 v.1
        symm := ⟨fun v v' h => (ce.lemma5_1_a_R0 v.2 v'.2).mp h⟩
        loopless := ⟨fun _ h => ce.mem_R0_ne h rfl⟩ } := rfl

@[simp, grind =] theorem R0Graph_adj (ce : Counterexample G H) (v v' : ce.LowVert) :
    ce.R0Graph.Adj v v' ↔ v'.1 ∈ ce.R0 v.1 := Iff.rfl

end Counterexample

private lemma R1Graph_closed_eigenvector [DecidableEq V] (ce : Counterexample G H)
    (C : Finset ce.HighVert)
    (hC : ∀ w w' : ce.HighVert, ce.R1Graph.Adj w w' → (w ∈ C ↔ w' ∈ C)) :
    ce.R1Mat *ᵥ (fun w => if w ∈ C then (1 : ℚ) else 0) =
      (ce.k1 : ℚ) • (fun w => if w ∈ C then (1 : ℚ) else 0) := by
  ext w
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases hw : w ∈ C
  · simp only [hw, ↓reduceIte, mul_one]
    have hsum : ∑ w' : ce.HighVert,
        ce.R1Mat w w' * (if w' ∈ C then (1 : ℚ) else 0) = ∑ w' : ce.HighVert, ce.R1Mat w w' := by
      refine Finset.sum_congr rfl fun w' _ => ?_
      by_cases hadj : w'.1 ∈ ce.R1 w.1
      · have hw' : w' ∈ C := (hC w w' hadj).mp hw
        simp [hw']
      · simp [Counterexample.R1Mat_apply, hadj]
    rw [hsum, R1Mat_row_sum' ce w]
  · simp only [hw, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun w' _ => ?_
    by_cases hadj : w'.1 ∈ ce.R1 w.1
    · have hw' : w' ∉ C := fun h => hw ((hC w w' hadj).mpr h)
      simp [hw']
    · simp [Counterexample.R1Mat_apply, hadj]

private lemma R1Graph_closed_prop_i [DecidableEq V] (ce : Counterexample G H) (hθ : ce.theta ≤ 0)
    (C : Finset ce.HighVert)
    (hC : ∀ w w' : ce.HighVert, ce.R1Graph.Adj w w' → (w ∈ C ↔ w' ∈ C))
    (u : ce.LowVert) (hu : 0 < (ce.D1Mat *ᵥ fun w => if w ∈ C then (1 : ℚ) else 0) u)
    (w : ce.HighVert) (hw : w.1 ∈ ce.S0 u.1) : w ∈ C := by
  let g : ce.HighVert → ℚ := fun w' => if w' ∈ C then 1 else 0
  have hD0T := (lemma8_1 ce hθ g (R1Graph_closed_eigenvector ce C hC)).1
  by_contra hwC
  have hzero : (ce.D0Matᵀ *ᵥ (ce.D1Mat *ᵥ g)) w = 0 := by
    rw [hD0T]
    simp [g, hwC]
  have hg_nn : ∀ w' : ce.HighVert, 0 ≤ g w' := fun w' => by
    dsimp only [g]; split_ifs <;> norm_num
  have hφ_nn : ∀ v : ce.LowVert, 0 ≤ (ce.D1Mat *ᵥ g) v := fun v =>
    Finset.sum_nonneg fun w' _ => mul_nonneg (D1Mat_nn ce v w') (hg_nn w')
  have hnn : ∀ v : ce.LowVert, 0 ≤ ce.D0Mat v w * (ce.D1Mat *ᵥ g) v := fun v =>
    mul_nonneg (D0Mat_nn ce v w) (hφ_nn v)
  simp only [mulVec, dotProduct, Matrix.transpose_apply] at hzero
  have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hnn v).mp hzero u (Finset.mem_univ u)
  rw [Counterexample.D0Mat_apply] at hu0
  simp only [hw, ↓reduceIte, one_mul] at hu0
  linarith

private lemma R1Graph_closed_prop_ii [DecidableEq V] (ce : Counterexample G H) (hθ : ce.theta ≤ 0)
    (C : Finset ce.HighVert)
    (hC : ∀ w w' : ce.HighVert, ce.R1Graph.Adj w w' → (w ∈ C ↔ w' ∈ C))
    {u u' : ce.LowVert} (hu' : u'.1 ∈ ce.R0 u.1) :
    (ce.D1Mat *ᵥ fun w => if w ∈ C then (1 : ℚ) else 0) u =
      (ce.D1Mat *ᵥ fun w => if w ∈ C then (1 : ℚ) else 0) u' := by
  let φ := ce.D1Mat *ᵥ fun w => if w ∈ C then (1 : ℚ) else 0
  have hR0 : ce.R0Mat *ᵥ φ = (ce.k0 : ℚ) • φ :=
    (lemma8_1 ce hθ _ (R1Graph_closed_eigenvector ce C hC)).2
  have h6b := lemma6_6_b ce.R0Mat (ce.k0 : ℚ) ce.R0Mat_transpose (R0Mat_row_sum' ce) φ
  rw [hR0, dotProduct_smul, smul_eq_mul, sub_self, mul_zero] at h6b
  have hnn : ∀ v v' : ce.LowVert, 0 ≤ ce.R0Mat v v' * (φ v - φ v') ^ 2 := fun v v' =>
    mul_nonneg (R0Mat_nn ce v v') (sq_nonneg _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    Finset.sum_nonneg fun v' _ => hnn v v').mp h6b u (Finset.mem_univ u)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun v' _ => hnn u v').mp h1 u' (Finset.mem_univ u')
  rw [Counterexample.R0Mat_apply] at h2
  simp only [hu', ↓reduceIte, one_mul, sq_eq_zero_iff, sub_eq_zero] at h2
  exact h2

/-- Assuming `θ ≤ 0`, the graph `R₁` on `U` is connected. -/
theorem R1Graph_connected (ce : Counterexample G H) (hθ : ce.theta ≤ 0) :
    ce.R1Graph.Connected := by
  classical
  obtain ⟨w₀_val, hw₀_deg⟩ := ce.exists_high
  let w₀ : ce.HighVert := ⟨w₀_val, hw₀_deg⟩
  have hne : Nonempty ce.HighVert := ⟨w₀⟩
  refine ⟨fun w₁ w₂ => ?_⟩
  let C : Finset ce.HighVert := Finset.univ.filter fun w => ce.R1Graph.Reachable w₀ w
  let C' : Finset ce.HighVert := Finset.univ \ C
  have hC : ∀ w w' : ce.HighVert, ce.R1Graph.Adj w w' → (w ∈ C ↔ w' ∈ C) := by
    intro w w' hadj
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
  have hC' : ∀ w w' : ce.HighVert, ce.R1Graph.Adj w w' → (w ∈ C' ↔ w' ∈ C') := by
    intro w w' hadj
    simp only [C', Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact not_congr (hC w w' hadj)
  let g : ce.HighVert → ℚ := fun w => if w ∈ C then 1 else 0
  let g' : ce.HighVert → ℚ := fun w => if w ∈ C' then 1 else 0
  let φ : ce.LowVert → ℚ := ce.D1Mat *ᵥ g
  let φ' : ce.LowVert → ℚ := ce.D1Mat *ᵥ g'
  have hg_nn : ∀ w : ce.HighVert, 0 ≤ g w := fun w => by dsimp only [g]; split_ifs <;> norm_num
  have hg'_nn : ∀ w : ce.HighVert, 0 ≤ g' w := fun w => by dsimp only [g']; split_ifs <;> norm_num
  have hφ_nn : ∀ v : ce.LowVert, 0 ≤ φ v := fun v =>
    Finset.sum_nonneg fun w _ => mul_nonneg (D1Mat_nn ce v w) (hg_nn w)
  have hφ_sum : ∀ v : ce.LowVert, φ v + φ' v = (ce.delta : ℚ) := by
    intro v
    have hsum1 : g + g' = fun _ => (1 : ℚ) := by
      ext w
      simp only [Pi.add_apply, g, g', C', Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hw : w ∈ C <;> simp [hw]
    have hadd : φ v + φ' v = (ce.D1Mat *ᵥ (fun _ => (1 : ℚ))) v := by
      change (ce.D1Mat *ᵥ g + ce.D1Mat *ᵥ g') v = _
      rw [← mulVec_add, hsum1]
    rw [hadd]
    simp only [mulVec, dotProduct, mul_one, ce.D1Mat_row_sum v]
  let T : Set V := {x : V |
    (∃ hx : G.degree x = ce.d + 1, (⟨x, hx⟩ : ce.HighVert) ∈ C) ∨
    (∃ hx : G.degree x = ce.d, 0 < φ ⟨x, hx⟩)}
  have hstep : ∀ {a b : V}, a ∈ T → ce.switchingGraph.Adj a b → b ∈ T := by
    intro a b haT hadj
    rw [ce.switchingGraph_adj_iff_cases a b] at hadj
    rcases hadj with ⟨ha, hb, hr0⟩ | ⟨ha, hb, hr1⟩ | ⟨ha, hb, hs0 | hs1⟩ |
        ⟨ha, hb, hs0 | hs1⟩
    · have haφ : 0 < φ ⟨a, ha⟩ := by
        rcases haT with ⟨_, _⟩ | ⟨_, h⟩
        · exfalso; omega
        · exact h
      have heq := R1Graph_closed_prop_ii ce hθ C hC (u := ⟨a, ha⟩) (u' := ⟨b, hb⟩) hr0
      exact Or.inr ⟨hb, by rw [show φ ⟨b, hb⟩ = φ ⟨a, ha⟩ from heq.symm]; exact haφ⟩
    · have haC : (⟨a, ha⟩ : ce.HighVert) ∈ C := by
        rcases haT with ⟨_, h⟩ | ⟨_, _⟩
        · exact h
        · exfalso; omega
      exact Or.inl ⟨hb, by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at haC ⊢
        exact haC.trans (show ce.R1Graph.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hr1).reachable⟩
    · have haφ : 0 < φ ⟨a, ha⟩ := by
        rcases haT with ⟨_, _⟩ | ⟨_, h⟩
        · exfalso; omega
        · exact h
      exact Or.inl ⟨hb, R1Graph_closed_prop_i ce hθ C hC ⟨a, ha⟩ haφ ⟨b, hb⟩ hs0⟩
    · have haφ : 0 < φ ⟨a, ha⟩ := by
        rcases haT with ⟨_, _⟩ | ⟨_, h⟩
        · exfalso; omega
        · exact h
      refine Or.inl ⟨hb, ?_⟩
      by_contra hbC
      have hbC' : (⟨b, hb⟩ : ce.HighVert) ∈ C' :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbC⟩
      have haφ' : 0 < φ' ⟨a, ha⟩ := by
        have hnn : ∀ w : ce.HighVert, 0 ≤ ce.D1Mat ⟨a, ha⟩ w * g' w := fun w =>
          mul_nonneg (D1Mat_nn ce ⟨a, ha⟩ w) (hg'_nn w)
        have hterm : (1 : ℚ) = ce.D1Mat ⟨a, ha⟩ ⟨b, hb⟩ * g' ⟨b, hb⟩ := by
          simp [Counterexample.D1Mat_apply, hs1, g', hbC']
        have hle : (1 : ℚ) ≤ φ' ⟨a, ha⟩ := by
          rw [hterm]
          exact Finset.single_le_sum (fun w _ => hnn w)
            (Finset.mem_univ (⟨b, hb⟩ : ce.HighVert))
        linarith
      obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by rw [ce.S0_card ha]; exact ce.k0_pos)
      have hw₁_deg : G.degree w₁ = ce.d + 1 := ce.mem_S0_high hw₁
      have h1 := R1Graph_closed_prop_i ce hθ C hC ⟨a, ha⟩ haφ ⟨w₁, hw₁_deg⟩ hw₁
      have h2 := R1Graph_closed_prop_i ce hθ C' hC' ⟨a, ha⟩ haφ' ⟨w₁, hw₁_deg⟩ hw₁
      exact (Finset.mem_sdiff.mp h2).2 h1
    · have haC : (⟨a, ha⟩ : ce.HighVert) ∈ C := by
        rcases haT with ⟨_, h⟩ | ⟨_, _⟩
        · exact h
        · exfalso; omega
      refine Or.inr ⟨hb, ?_⟩
      by_contra hnot
      have hφ0 : φ ⟨b, hb⟩ = 0 := le_antisymm (not_lt.mp hnot) (hφ_nn ⟨b, hb⟩)
      have hdelta : (0 : ℚ) < (ce.delta : ℚ) := by exact_mod_cast ce.delta_pos
      have hbφ' : 0 < φ' ⟨b, hb⟩ := by linarith [hφ_sum ⟨b, hb⟩]
      have haC' := R1Graph_closed_prop_i ce hθ C' hC' ⟨b, hb⟩ hbφ' ⟨a, ha⟩ hs0
      exact (Finset.mem_sdiff.mp haC').2 haC
    · have haC : (⟨a, ha⟩ : ce.HighVert) ∈ C := by
        rcases haT with ⟨_, h⟩ | ⟨_, _⟩
        · exact h
        · exfalso; omega
      refine Or.inr ⟨hb, ?_⟩
      have hnn : ∀ w : ce.HighVert, 0 ≤ ce.D1Mat ⟨b, hb⟩ w * g w := fun w =>
        mul_nonneg (D1Mat_nn ce ⟨b, hb⟩ w) (hg_nn w)
      have hterm : (1 : ℚ) = ce.D1Mat ⟨b, hb⟩ ⟨a, ha⟩ * g ⟨a, ha⟩ := by
        simp [Counterexample.D1Mat_apply, hs1, g, haC]
      have hle : (1 : ℚ) ≤ φ ⟨b, hb⟩ := by
        rw [hterm]
        exact Finset.single_le_sum (fun w _ => hnn w)
          (Finset.mem_univ (⟨a, ha⟩ : ce.HighVert))
      linarith
  have hreach_T : ∀ {a x : V}, ce.switchingGraph.Walk a x → a ∈ T → x ∈ T := by
    intro a x p
    induction p with
    | nil => exact id
    | cons huv _ ih => exact fun h0 => ih (hstep h0 huv)
  have h_in_C : ∀ w : ce.HighVert, w ∈ C := by
    intro w
    obtain ⟨p⟩ := (switchingGraph_connected ce).preconnected w₀.1 w.1
    have hw₀T : w₀.1 ∈ T :=
      Or.inl ⟨w₀.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl w₀⟩⟩
    have hwT := hreach_T p hw₀T
    rcases hwT with ⟨_, h⟩ | ⟨_, _⟩
    · exact h
    · exfalso; have hw := w.2; omega
  have hreach_all : ∀ w : ce.HighVert, ce.R1Graph.Reachable w₀ w := fun w =>
    (Finset.mem_filter.mp (h_in_C w)).2
  exact (hreach_all w₁).symm.trans (hreach_all w₂)

private lemma R1Graph_eigen_const [DecidableEq V] (ce : Counterexample G H) (hθ : ce.theta ≤ 0)
    (φ : ce.HighVert → ℚ) (hφ : ce.R1Mat *ᵥ φ = (ce.k1 : ℚ) • φ)
    (w₁ w₂ : ce.HighVert) : φ w₁ = φ w₂ := by
  have h6b := lemma6_6_b ce.R1Mat (ce.k1 : ℚ) ce.R1Mat_transpose (R1Mat_row_sum' ce) φ
  rw [hφ, dotProduct_smul, smul_eq_mul, sub_self, mul_zero] at h6b
  have hnn : ∀ w w' : ce.HighVert, 0 ≤ ce.R1Mat w w' * (φ w - φ w') ^ 2 := fun w w' =>
    mul_nonneg (R1Mat_nn ce w w') (sq_nonneg _)
  have hadj : ∀ {w w' : ce.HighVert}, ce.R1Graph.Adj w w' → φ w = φ w' := by
    intro w w' hww'
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hnn a b).mp h6b w (Finset.mem_univ w)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn w b).mp h1 w' (Finset.mem_univ w')
    rw [Counterexample.R1Mat_apply] at h2
    simp only [show w'.1 ∈ ce.R1 w.1 from hww', ↓reduceIte, one_mul, sq_eq_zero_iff,
      sub_eq_zero] at h2
    exact h2
  obtain ⟨p⟩ := (R1Graph_connected ce hθ).preconnected w₁ w₂
  induction p with
  | nil => rfl
  | cons hab _ ih => exact (hadj hab).trans ih

/-- Assuming `θ ≤ 0`, for every connected component of `R₀` (represented by `v ∈ L`) and every
high vertex `w ∈ U`, there is `v'` in that `R₀`-component such that `w ∈ S₀(v')`. -/
theorem exists_S0_mem_of_R0Component (ce : Counterexample G H) (hθ : ce.theta ≤ 0)
    (v : ce.LowVert) (w : ce.HighVert) :
    ∃ v' : ce.LowVert, ce.R0Graph.Reachable v v' ∧ w.1 ∈ ce.S0 v'.1 := by
  classical
  let Li : Set ce.LowVert := {u | ce.R0Graph.Reachable v u}
  let χ : ce.LowVert → ℚ := fun u => if u ∈ Li then 1 else 0
  let φ : ce.HighVert → ℚ := ce.D0Matᵀ *ᵥ χ
  have hR0χ : ce.R0Mat *ᵥ χ = (ce.k0 : ℚ) • χ := by
    ext u
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    by_cases hu : u ∈ Li
    · have hχu : χ u = 1 := ite_eq_left_iff.mpr fun h => absurd hu h
      rw [hχu, mul_one]
      have hsum : ∑ u' : ce.LowVert, ce.R0Mat u u' * χ u' =
          ∑ u' : ce.LowVert, ce.R0Mat u u' := by
        refine Finset.sum_congr rfl fun u' _ => ?_
        by_cases hadj : u'.1 ∈ ce.R0 u.1
        · have hu' : u' ∈ Li := hu.trans (show ce.R0Graph.Adj u u' from hadj).reachable
          simp [χ, hu']
        · simp [Counterexample.R0Mat_apply, hadj]
      rw [hsum, R0Mat_row_sum' ce u]
    · have hχu : χ u = 0 := ite_eq_right_iff.mpr fun h => absurd h hu
      rw [hχu, mul_zero]
      refine Finset.sum_eq_zero fun u' _ => ?_
      by_cases hadj : u'.1 ∈ ce.R0 u.1
      · have hu' : u' ∉ Li := fun h =>
          hu (h.trans (show ce.R0Graph.Adj u u' from hadj).symm.reachable)
        simp [χ, hu']
      · simp [Counterexample.R0Mat_apply, hadj]
  have hT := congrArg Matrix.transpose ce.lemma5_1_b_mat
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
    ce.R0Mat_transpose, ce.R1Mat_transpose] at hT
  have hmul := congrArg (fun M : Matrix ce.HighVert ce.LowVert ℚ => M *ᵥ χ) hT
  simp only [add_mulVec, ← Matrix.mulVec_mulVec, smul_mulVec] at hmul
  change ce.D1Matᵀ *ᵥ (ce.R0Mat *ᵥ χ) + ce.R1Mat *ᵥ φ =
    (ce.k1 : ℚ) • φ + (ce.k0 : ℚ) • (ce.D1Matᵀ *ᵥ χ) at hmul
  rw [hR0χ, mulVec_smul] at hmul
  have hR1φ : ce.R1Mat *ᵥ φ = (ce.k1 : ℚ) • φ := by
    ext y
    have hy := congrFun hmul y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy ⊢
    linarith
  have hφ_const : ∀ y : ce.HighVert, φ y = φ w := fun y =>
    R1Graph_eigen_const ce hθ φ hR1φ y w
  have hsum_pos : 0 < ∑ y : ce.HighVert, φ y := by
    have hswap : ∑ y : ce.HighVert, φ y = ∑ u : ce.LowVert, (ce.k0 : ℚ) * χ u := by
      simp only [φ, mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [← Finset.sum_mul]
      rw [ce.D0Mat_row_sum u, mul_comm]
    rw [hswap]
    have hχ_nn : ∀ u : ce.LowVert, 0 ≤ χ u := fun u => by dsimp only [χ]; split_ifs <;> norm_num
    have hnn : ∀ u : ce.LowVert, 0 ≤ (ce.k0 : ℚ) * χ u := fun u =>
      mul_nonneg (by positivity) (hχ_nn u)
    have hv_pos : 0 < (ce.k0 : ℚ) * χ v := by
      have hv_mem : v ∈ Li := Reachable.refl v
      have hk0 : (0 : ℚ) < (ce.k0 : ℚ) := by exact_mod_cast ce.k0_pos
      simpa [χ, hv_mem] using hk0
    exact lt_of_lt_of_le hv_pos (Finset.single_le_sum (fun u _ => hnn u) (Finset.mem_univ v))
  have hsum_eq : ∑ y : ce.HighVert, φ y = (Fintype.card ce.HighVert : ℚ) * φ w := by
    calc ∑ y : ce.HighVert, φ y
        = ∑ _y : ce.HighVert, φ w := Finset.sum_congr rfl fun y _ => hφ_const y
      _ = (Fintype.card ce.HighVert : ℚ) * φ w := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hφw_pos : 0 < φ w := by
    rw [hsum_eq] at hsum_pos
    exact pos_of_mul_pos_right hsum_pos (Nat.cast_nonneg _)
  have hex : ∃ v' ∈ Finset.univ, ce.D0Mat v' w * χ v' ≠ 0 := by
    by_contra hno
    push Not at hno
    have h0 : φ w = 0 := by
      simp only [φ, mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_eq_zero fun u hu => hno u hu
    linarith
  obtain ⟨v', _, hv'⟩ := hex
  refine ⟨v', ?_, ?_⟩
  · by_contra hnot
    have hnot' : v' ∉ Li := hnot
    apply hv'
    simp [χ, hnot']
  · by_contra hnot
    apply hv'
    simp [Counterexample.D0Mat_apply, hnot]

end Section8

section Section9

variable {V : Type*} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]

private lemma D_entry_cases [DecidableEq V] (ce : Counterexample G H)
    (v : ce.LowVert) (w : ce.HighVert) :
    (ce.D0Mat v w = 1 ∧ ce.D1Mat v w = 0 ∧ ce.D2Mat v w = 0 ∧ ce.D3Mat v w = 0) ∨
    (ce.D0Mat v w = 0 ∧ ce.D1Mat v w = 1 ∧ ce.D2Mat v w = 0 ∧ ce.D3Mat v w = 0) ∨
    (ce.D0Mat v w = 0 ∧ ce.D1Mat v w = 0 ∧ ce.D2Mat v w = 1 ∧ ce.D3Mat v w = 0) ∨
    (ce.D0Mat v w = 0 ∧ ce.D1Mat v w = 0 ∧ ce.D2Mat v w = 0 ∧ ce.D3Mat v w = 1) := by
  simp only [Counterexample.D0Mat_apply, Counterexample.D1Mat_apply, Counterexample.D2Mat_apply,
    Counterexample.D3Mat_apply]
  by_cases hadj : G.Adj v.1 w.1
  · have hns1 : v.1 ∉ ce.S1 w.1 := fun h => ce.mem_S1_not_adj h hadj.symm
    by_cases hs0 : w.1 ∈ ce.S0 v.1
    · left; simp [hadj, hns1, hs0]
    · right; right; left; simp [hadj, hns1, hs0]
  · have hns0 : w.1 ∉ ce.S0 v.1 := fun h => hadj (ce.mem_S0_adj h)
    by_cases hs1 : v.1 ∈ ce.S1 w.1
    · right; left; simp [hadj, hns0, hs1]
    · right; right; right; simp [hadj, hns0, hs1]

private lemma step_D1_R0 [DecidableEq V] (ce : Counterexample G H)
    {v v' : ce.LowVert} {w : ce.HighVert} (hr0 : v'.1 ∈ ce.R0 v.1) (h1 : ce.D1Mat v w = 1) :
    ce.D0Mat v' w = 1 ∨ ce.D1Mat v' w = 1 := by
  have hr0' : v.1 ∈ ce.R0 v'.1 := (ce.lemma5_1_a_R0 v.2 v'.2).mp hr0
  have h51 := congrFun (congrFun ce.lemma5_1_b_mat v') w
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h51
  have hnn : ∀ u : ce.LowVert, 0 ≤ ce.R0Mat v' u * ce.D1Mat u w := fun u =>
    mul_nonneg (R0Mat_nn ce v' u) (D1Mat_nn ce u w)
  have hR0D1_ge : (1 : ℚ) ≤ ∑ u : ce.LowVert, ce.R0Mat v' u * ce.D1Mat u w := by
    have hR0 : ce.R0Mat v' v = 1 := by simp [Counterexample.R0Mat_apply, hr0']
    have hterm : (1 : ℚ) = ce.R0Mat v' v * ce.D1Mat v w := by rw [hR0, h1, mul_one]
    rw [hterm]
    exact Finset.single_le_sum (fun u _ => hnn u) (Finset.mem_univ v)
  have hD0R1_nn : 0 ≤ ∑ y : ce.HighVert, ce.D0Mat v' y * ce.R1Mat y w :=
    Finset.sum_nonneg fun y _ => mul_nonneg (D0Mat_nn ce v' y) (R1Mat_nn ce y w)
  have hpos : 0 < (ce.k1 : ℚ) * ce.D0Mat v' w + (ce.k0 : ℚ) * ce.D1Mat v' w := by linarith
  rcases D_entry_cases ce v' w with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ |
      ⟨h0, h1', _, _⟩ | ⟨h0, h1', _, _⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso; rw [h0, h1', mul_zero, mul_zero, add_zero] at hpos; linarith
  · exfalso; rw [h0, h1', mul_zero, mul_zero, add_zero] at hpos; linarith

private lemma step_D0_R0_not_D3 [DecidableEq V] (ce : Counterexample G H)
    {v v' : ce.LowVert} {w : ce.HighVert} (hr0 : v'.1 ∈ ce.R0 v.1) (h0 : ce.D0Mat v w = 1) :
    ce.D3Mat v' w = 0 := by
  have hp53a := congrFun (congrFun ce.prop5_3_a v) w
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hp53a
  have hD23 : ce.D2Mat v w + ce.D3Mat v w = 0 := by
    rcases D_entry_cases ce v w with ⟨_, _, h2, h3⟩ | ⟨h, _, _, _⟩ |
        ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
    · linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
  rw [hD23, mul_zero] at hp53a
  have hD0E1_nn : 0 ≤ ∑ y : ce.HighVert, ce.D0Mat v y * ce.E1Mat y w :=
    Finset.sum_nonneg fun y _ => mul_nonneg (D0Mat_nn ce v y) (E1Mat_nn ce y w)
  have hnn : ∀ u : ce.LowVert, 0 ≤ ce.R0Mat v u * ce.D3Mat u w := fun u =>
    mul_nonneg (R0Mat_nn ce v u) (D3Mat_nn ce u w)
  have hzero : ∑ u : ce.LowVert, ce.R0Mat v u * ce.D3Mat u w = 0 := by
    have hle := Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) => hnn u
    linarith
  have hv' := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hnn u).mp hzero v' (Finset.mem_univ v')
  rw [Counterexample.R0Mat_apply] at hv'
  simp only [hr0, ↓reduceIte, one_mul] at hv'
  exact hv'

private lemma step_D0_R1 [DecidableEq V] (ce : Counterexample G H)
    {v : ce.LowVert} {w w' : ce.HighVert} (hr1 : w'.1 ∈ ce.R1 w.1) (h0 : ce.D0Mat v w = 1) :
    ce.D0Mat v w' = 1 ∨ ce.D1Mat v w' = 1 := by
  have hr1' : w.1 ∈ ce.R1 w'.1 := (ce.lemma5_1_a_R1 w.2 w'.2).mp hr1
  have h51 := congrFun (congrFun ce.lemma5_1_b_mat v) w'
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h51
  have hnn : ∀ y : ce.HighVert, 0 ≤ ce.D0Mat v y * ce.R1Mat y w' := fun y =>
    mul_nonneg (D0Mat_nn ce v y) (R1Mat_nn ce y w')
  have hD0R1_ge : (1 : ℚ) ≤ ∑ y : ce.HighVert, ce.D0Mat v y * ce.R1Mat y w' := by
    have hR1 : ce.R1Mat w w' = 1 := by simp [Counterexample.R1Mat_apply, hr1]
    have hterm : (1 : ℚ) = ce.D0Mat v w * ce.R1Mat w w' := by rw [h0, hR1, mul_one]
    rw [hterm]
    exact Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ w)
  have hR0D1_nn : 0 ≤ ∑ u : ce.LowVert, ce.R0Mat v u * ce.D1Mat u w' :=
    Finset.sum_nonneg fun u _ => mul_nonneg (R0Mat_nn ce v u) (D1Mat_nn ce u w')
  have hpos : 0 < (ce.k1 : ℚ) * ce.D0Mat v w' + (ce.k0 : ℚ) * ce.D1Mat v w' := by linarith
  rcases D_entry_cases ce v w' with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ |
      ⟨h0', h1', _, _⟩ | ⟨h0', h1', _, _⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso; rw [h0', h1', mul_zero, mul_zero, add_zero] at hpos; linarith
  · exfalso; rw [h0', h1', mul_zero, mul_zero, add_zero] at hpos; linarith

private lemma step_D2_R1_not_D0_D1 [DecidableEq V] (ce : Counterexample G H)
    {v : ce.LowVert} {w w' : ce.HighVert} (hr1 : w'.1 ∈ ce.R1 w.1) (h2 : ce.D2Mat v w = 1) :
    ce.D0Mat v w' = 0 ∧ ce.D1Mat v w' = 0 := by
  have hr1' : w.1 ∈ ce.R1 w'.1 := (ce.lemma5_1_a_R1 w.2 w'.2).mp hr1
  constructor
  · by_contra hnot
    have h0 : ce.D0Mat v w' = 1 := by
      rcases D_entry_cases ce v w' with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
      · exact h
      · exact absurd h hnot
      · exact absurd h hnot
      · exact absurd h hnot
    rcases step_D0_R1 ce hr1' h0 with h | h <;>
      rcases D_entry_cases ce v w with ⟨h', _, h2', _⟩ | ⟨_, h', h2', _⟩ |
          ⟨h0', h1', _, _⟩ | ⟨h0', h1', h2', _⟩ <;> linarith
  · have hp53b := congrFun (congrFun ce.prop5_3_b v) w'
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hp53b
    have hnn : ∀ y : ce.HighVert, 0 ≤ ce.D2Mat v y * ce.R1Mat y w' := fun y =>
      mul_nonneg (D2Mat_nn ce v y) (R1Mat_nn ce y w')
    have hD2R1_ge : (1 : ℚ) ≤ ∑ y : ce.HighVert, ce.D2Mat v y * ce.R1Mat y w' := by
      have hR1 : ce.R1Mat w w' = 1 := by simp [Counterexample.R1Mat_apply, hr1]
      have hterm : (1 : ℚ) = ce.D2Mat v w * ce.R1Mat w w' := by rw [h2, hR1, mul_one]
      rw [hterm]
      exact Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ w)
    have hE0D1_nn : 0 ≤ ∑ u : ce.LowVert, ce.E0Mat v u * ce.D1Mat u w' :=
      Finset.sum_nonneg fun u _ => mul_nonneg (E0Mat_nn ce v u) (D1Mat_nn ce u w')
    have hpos : 0 < (ce.k1 : ℚ) * (ce.D2Mat v w' + ce.D3Mat v w') := by linarith
    rcases D_entry_cases ce v w' with ⟨_, h1, h2', h3'⟩ | ⟨_, h1, h2', h3'⟩ |
        ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩
    · exact h1
    · exfalso; rw [h2', h3', add_zero, mul_zero] at hpos; linarith
    · exact h1
    · exact h1

/-- Assuming `θ ≤ 0`, `D₂ = 0` and `D₃ = 0`. -/
theorem D2Mat_eq_zero_and_D3Mat_eq_zero [DecidableEq V] (ce : Counterexample G H)
    (hθ : ce.theta ≤ 0) :
    ce.D2Mat = 0 ∧ ce.D3Mat = 0 := by
  have hD0_R0 : ∀ {v v' : ce.LowVert} {w : ce.HighVert},
      v'.1 ∈ ce.R0 v.1 → ce.D0Mat v w = 1 → ce.D0Mat v' w = 1 ∨ ce.D1Mat v' w = 1 := by
    intro v v' w hr0 h0
    by_contra hnot
    push Not at hnot
    have h3 : ce.D3Mat v' w = 0 := step_D0_R0_not_D3 ce hr0 h0
    have h2 : ce.D2Mat v' w = 1 := by
      rcases D_entry_cases ce v' w with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ |
          ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
      · exact absurd h hnot.1
      · exact absurd h hnot.2
      · exact h
      · linarith
    have hex_w0 : ∃ w₀ : ce.HighVert, ce.D0Mat v' w₀ = 1 := by
      by_contra hno
      push Not at hno
      have hsum : ∑ y : ce.HighVert, ce.D0Mat v' y = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        rcases D_entry_cases ce v' y with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ |
            ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
        · exact absurd h (hno y)
        · exact h
        · exact h
        · exact h
      rw [ce.D0Mat_row_sum v'] at hsum
      have hk0 : (0 : ℚ) < (ce.k0 : ℚ) := by exact_mod_cast ce.k0_pos
      linarith
    obtain ⟨w₀, hw₀⟩ := hex_w0
    have hwalk : ∀ {x y : ce.HighVert}, ce.R1Graph.Walk x y →
        ce.D0Mat v x = 1 → ce.D2Mat v' x = 1 → ce.D2Mat v' y = 1 := by
      intro x y p
      induction p with
      | nil => exact fun _ hx2 => hx2
      | @cons x' z _ hxy _ ih =>
        intro hx0 hx2
        have hy01 := step_D2_R1_not_D0_D1 ce hxy hx2
        have hx'0 : ce.D0Mat v z = 1 := by
          rcases step_D0_R1 ce hxy hx0 with h | h
          · exact h
          · exfalso
            rcases step_D1_R0 ce hr0 h with h' | h'
            · linarith [hy01.1]
            · linarith [hy01.2]
        have hy3 : ce.D3Mat v' z = 0 := step_D0_R0_not_D3 ce hr0 hx'0
        have hy2 : ce.D2Mat v' z = 1 := by
          rcases D_entry_cases ce v' z with ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ |
              ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩
          · linarith [hy01.1]
          · linarith [hy01.2]
          · exact h
          · linarith
        exact ih hx'0 hy2
    obtain ⟨p⟩ := (R1Graph_connected ce hθ).preconnected w w₀
    have h2w0 := hwalk p h0 h2
    rcases D_entry_cases ce v' w₀ with ⟨_, _, h2', _⟩ | ⟨h0', _, _, _⟩ |
        ⟨h0', _, _, _⟩ | ⟨h0', _, _, _⟩ <;> linarith
  have hclosed : ∀ {u u' : ce.LowVert} {w : ce.HighVert},
      ce.R0Graph.Adj u u' → (ce.D0Mat u w = 1 ∨ ce.D1Mat u w = 1) →
      (ce.D0Mat u' w = 1 ∨ ce.D1Mat u' w = 1) := by
    intro u u' w huu' h
    rcases h with h0 | h1
    · exact hD0_R0 huu' h0
    · exact step_D1_R0 ce huu' h1
  have hall : ∀ (v : ce.LowVert) (w : ce.HighVert), ce.D0Mat v w = 1 ∨ ce.D1Mat v w = 1 := by
    intro v w
    obtain ⟨v', hreach, hv'⟩ := exists_S0_mem_of_R0Component ce hθ v w
    have hD0v' : ce.D0Mat v' w = 1 := by simp [Counterexample.D0Mat_apply, hv']
    obtain ⟨p⟩ := hreach.symm
    have hwalk0 : ∀ {a b : ce.LowVert}, ce.R0Graph.Walk a b →
        (ce.D0Mat a w = 1 ∨ ce.D1Mat a w = 1) → (ce.D0Mat b w = 1 ∨ ce.D1Mat b w = 1) := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hab _ ih => exact fun h => ih (hclosed hab h)
    exact hwalk0 p (Or.inl hD0v')
  constructor
  · ext v w
    rw [Matrix.zero_apply]
    rcases hall v w with h | h <;>
      rcases D_entry_cases ce v w with ⟨_, _, h2, _⟩ | ⟨_, _, h2, _⟩ |
          ⟨h0', h1', _, _⟩ | ⟨h0', h1', _, _⟩ <;> linarith
  · ext v w
    rw [Matrix.zero_apply]
    rcases hall v w with h | h <;>
      rcases D_entry_cases ce v w with ⟨_, _, _, h3⟩ | ⟨_, _, _, h3⟩ |
          ⟨h0', h1', _, _⟩ | ⟨h0', h1', _, _⟩ <;> linarith

namespace Counterexample

/-- The `(d + 1)`-regular graph `F` on `Option V` obtained by adjoining a new vertex `none`
adjacent precisely to the low vertices `{some v | G.degree v = ce.d}`. -/
def augmentedGraph (ce : Counterexample G H) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | none, none => False
    | none, some x => G.degree x = ce.d
    | some x, none => G.degree x = ce.d
    | some x, some y => G.Adj x y
  symm := ⟨fun a b h => by cases a <;> cases b <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun a h => by
    cases a with | none => exact h | some x => exact G.loopless.irrefl x h⟩

theorem augmentedGraph_def (ce : Counterexample G H) :
    ce.augmentedGraph =
      { Adj := fun a b => match a, b with
          | none, none => False
          | none, some x => G.degree x = ce.d
          | some x, none => G.degree x = ce.d
          | some x, some y => G.Adj x y
        symm := ⟨fun a b h => by cases a <;> cases b <;> first | exact h | exact h.symm⟩
        loopless := ⟨fun a h => by
          cases a with | none => exact h | some x => exact G.loopless.irrefl x h⟩ } := rfl

@[simp, grind =] theorem augmentedGraph_adj_none_some (ce : Counterexample G H) (x : V) :
    ce.augmentedGraph.Adj none (some x) ↔ G.degree x = ce.d := Iff.rfl

@[simp, grind =] theorem augmentedGraph_adj_some_none (ce : Counterexample G H) (x : V) :
    ce.augmentedGraph.Adj (some x) none ↔ G.degree x = ce.d := Iff.rfl

@[simp, grind =] theorem augmentedGraph_adj_some_some (ce : Counterexample G H) (x y : V) :
    ce.augmentedGraph.Adj (some x) (some y) ↔ G.Adj x y := Iff.rfl

theorem augmentedGraph_adj_none_none (ce : Counterexample G H) :
    ¬ ce.augmentedGraph.Adj none none := id

end Counterexample

private lemma low_neighbor_card_of_high (ce : Counterexample G H)
    {w : V} (hw : G.degree w = ce.d + 1) :
    (Finset.univ.filter fun v : V => G.Adj w v ∧ G.degree v = ce.d).card = ce.c := by
  classical
  have hsplit : (G.neighborFinset w).card =
      (Finset.univ.filter fun v : V => G.Adj w v ∧ G.degree v = ce.d).card +
      (Finset.univ.filter fun v : V => G.Adj w v ∧ G.degree v = ce.d + 1).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v
      simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases ce.degree_dichotomy v with hd | hd
      · exact ⟨fun h => Or.inl ⟨h, hd⟩, by tauto⟩
      · exact ⟨fun h => Or.inr ⟨h, hd⟩, by tauto⟩
    · rw [Finset.disjoint_left]; intro v hv1 hv2; simp at hv1 hv2; omega
  rw [card_neighborFinset_eq_degree, hw, ce.e_spec w hw] at hsplit
  have hc_def : ce.c = ce.d + 1 - ce.e := rfl
  rw [hc_def]
  omega

private lemma low_neighbor_card_of_low (ce : Counterexample G H)
    {v : V} (hv : G.degree v = ce.d) :
    (Finset.univ.filter fun x : V => G.Adj v x ∧ G.degree x = ce.d).card = ce.d - ce.b := by
  classical
  have hsplit : (G.neighborFinset v).card =
      (Finset.univ.filter fun x : V => G.Adj v x ∧ G.degree x = ce.d).card +
      (Finset.univ.filter fun x : V => G.Adj v x ∧ G.degree x = ce.d + 1).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x
      simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases ce.degree_dichotomy x with hd | hd
      · exact ⟨fun h => Or.inl ⟨h, hd⟩, by tauto⟩
      · exact ⟨fun h => Or.inr ⟨h, hd⟩, by tauto⟩
    · rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; omega
  rw [card_neighborFinset_eq_degree, hv, ce.b_spec v hv] at hsplit
  omega

/-- No counterexample `(G, H)` can satisfy `θ ≤ 0`. -/
theorem no_counterexample_of_theta_nonpos (ce : Counterexample G H) (hθ : ce.theta ≤ 0) :
    False := by
  classical
  obtain ⟨hD2, hD3⟩ := D2Mat_eq_zero_and_D3Mat_eq_zero ce hθ
  have hp_def : ce.p = ce.lowFinset.card := rfl
  have hS0_eq : ∀ {v w : V}, G.degree v = ce.d → G.degree w = ce.d + 1 →
      (w ∈ ce.S0 v ↔ G.Adj v w) := by
    intro v w hv hw
    refine ⟨ce.mem_S0_adj, fun hadj => ?_⟩
    have h0 := congrFun (congrFun hD2 ⟨v, hv⟩) ⟨w, hw⟩
    rw [Counterexample.D2Mat_apply, Matrix.zero_apply] at h0
    by_contra hnot
    simp [hadj, hnot] at h0
  have hk0_eq_b : ce.k0 = ce.b := by
    obtain ⟨v, hv⟩ := ce.exists_low
    have hset : ce.S0 v = Finset.univ.filter fun w : V => G.Adj v w ∧ G.degree w = ce.d + 1 := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hw => ⟨ce.mem_S0_adj hw, ce.mem_S0_high hw⟩,
        fun ⟨hadj, hw⟩ => (hS0_eq hv hw).mpr hadj⟩
    have hc := congrArg Finset.card hset
    rwa [ce.S0_card hv, ce.b_spec v hv] at hc
  have hS1_eq : ∀ {w v : V}, G.degree w = ce.d + 1 → G.degree v = ce.d →
      (v ∈ ce.S1 w ↔ ¬ G.Adj w v) := by
    intro w v hw hv
    refine ⟨ce.mem_S1_not_adj, fun hnadj => ?_⟩
    have h0 := congrFun (congrFun hD3 ⟨v, hv⟩) ⟨w, hw⟩
    rw [Counterexample.D3Mat_apply, Matrix.zero_apply] at h0
    by_contra hnot
    simp [show ¬ G.Adj v w from fun h => hnadj h.symm, hnot] at h0
  have hk1_add_c : ce.k1 + ce.c = ce.p := by
    obtain ⟨w, hw⟩ := ce.exists_high
    have hsplit : ce.lowFinset.card =
        (Finset.univ.filter fun v : V => G.Adj w v ∧ G.degree v = ce.d).card +
        (ce.S1 w).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v
        rw [mem_lowFinset_iff' ce v]
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hv
          by_cases hadj : G.Adj w v
          · exact Or.inl ⟨hadj, hv⟩
          · exact Or.inr ((hS1_eq hw hv).mpr hadj)
        · rintro (⟨_, hv⟩ | hv)
          · exact hv
          · exact ce.mem_S1_low hv
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1
        exact ce.mem_S1_not_adj hv2 hv1.1
    rw [← hp_def, low_neighbor_card_of_high ce hw, ce.S1_card hw] at hsplit
    omega
  have hp_eq : ce.p = ce.d + 1 := by
    have h52 := ce.lemma5_2
    have hth : ce.theta = (ce.e : ℤ) - (ce.b : ℤ) := rfl
    have hc : ce.c = ce.d + 1 - ce.e := rfl
    have he := ce.e_le_d_add_one
    omega
  have hR0_eq : ∀ {u x : V}, G.degree u = ce.d → G.degree x = ce.d →
      (x ∈ ce.R0 u ↔ x ≠ u ∧ ¬ G.Adj u x) := by
    intro u x hu hx
    refine ⟨fun hxR => ⟨ce.mem_R0_ne hxR, ce.mem_R0_not_adj hxR⟩, fun ⟨hxne, hxnadj⟩ => ?_⟩
    let S : Finset V := ce.lowFinset \ insert u (G.neighborFinset u)
    have hsub : ce.R0 u ⊆ S := ce.R0_subset_low_nonneighbor u
    have hS_eq : S = (ce.lowFinset.erase u) \
        (Finset.univ.filter fun y : V => G.Adj u y ∧ G.degree y = ce.d) := by
      ext y
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, mem_neighborFinset, Finset.mem_erase,
        Finset.mem_filter, Finset.mem_univ, true_and, mem_lowFinset_iff' ce y]
      tauto
    have hsub2 : (Finset.univ.filter fun y : V => G.Adj u y ∧ G.degree y = ce.d) ⊆
        ce.lowFinset.erase u := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hy.1).symm, (mem_lowFinset_iff' ce y).mpr hy.2⟩
    have hScard : S.card = ce.b := by
      rw [hS_eq, Finset.card_sdiff_of_subset hsub2,
        Finset.card_erase_of_mem ((mem_lowFinset_iff' ce u).mpr hu),
        ← hp_def, low_neighbor_card_of_low ce hu]
      have hbe := ce.b_le_d
      omega
    have hcard_eq : (ce.R0 u).card = S.card := by rw [ce.R0_card hu, hScard, hk0_eq_b]
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq])
    rw [hEq]
    refine Finset.mem_sdiff.mpr ⟨(mem_lowFinset_iff' ce x).mpr hx, ?_⟩
    simp [Finset.mem_insert, mem_neighborFinset, hxne, hxnadj]
  have hR1_eq : ∀ {u' x' : V}, G.degree u' = ce.d + 1 → G.degree x' = ce.d + 1 →
      (x' ∈ ce.R1 u' ↔ G.Adj u' x') := by
    intro u' x' hu' hx'
    refine ⟨ce.mem_R1_adj, fun hadj => ?_⟩
    let S : Finset V := G.neighborFinset u' ∩ ce.highFinset
    have hsub : ce.R1 u' ⊆ S := ce.R1_subset_neighbor_high u'
    have hS_eq : S = Finset.univ.filter fun y : V => G.Adj u' y ∧ G.degree y = ce.d + 1 := by
      ext y
      simp only [S, Finset.mem_inter, mem_neighborFinset, mem_highFinset_iff' ce y,
        Finset.mem_filter, Finset.mem_univ, true_and]
    have hScard : S.card = ce.e := by rw [hS_eq, ce.e_spec u' hu']
    have hk1_eq_e : ce.k1 = ce.e := by
      have hc : ce.c = ce.d + 1 - ce.e := rfl
      have he := ce.e_le_d_add_one
      omega
    have hcard_eq : (ce.R1 u').card = S.card := by rw [ce.R1_card hu', hScard, hk1_eq_e]
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq])
    rw [hEq]
    exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u' x').mpr hadj,
      (mem_highFinset_iff' ce x').mpr hx'⟩
  have halt_adj : ∀ u x : V, (ce.alt u).Adj u x ↔ x ≠ u ∧ G.degree x = ce.d := by
    intro u x
    rcases ce.degree_dichotomy u with hu | hu
    · rcases ce.degree_dichotomy x with hx | hx
      · by_cases hxu : x = u
        · subst hxu; simp [SimpleGraph.irrefl]
        · by_cases hadj : G.Adj u x
          · have hns0 : x ∉ ce.S0 u := fun h => by have := ce.mem_S0_high h; omega
            have hal : (ce.alt u).Adj u x := by
              by_contra hnot
              exact hns0 ((ce.mem_S0 u x).mpr ⟨hadj, hnot⟩)
            simp [hxu, hx, hal]
          · have hr0 : x ∈ ce.R0 u := (hR0_eq hu hx).mpr ⟨hxu, hadj⟩
            simp [hxu, hx, ((ce.mem_R0 u x).mp hr0).2]
      · have hne : G.degree x ≠ ce.d := by omega
        simp only [hne, and_false, iff_false]
        intro hal
        by_cases hadj : G.Adj u x
        · exact ((ce.mem_S0 u x).mp ((hS0_eq hu hx).mpr hadj)).2 hal
        · have hnr0 : x ∉ ce.R0 u := fun h => by have := ce.mem_R0_low h; omega
          exact hnr0 ((ce.mem_R0 u x).mpr ⟨hadj, hal⟩)
    · rcases ce.degree_dichotomy x with hx | hx
      · have hxu : x ≠ u := fun h => by rw [h] at hx; omega
        simp only [hxu, ne_eq, not_false_eq_true, hx, and_true, iff_true]
        by_cases hadj : G.Adj u x
        · have hnr1 : x ∉ ce.R1 u := fun h => by have := ce.mem_R1_high h; omega
          by_contra hnot
          exact hnr1 ((ce.mem_R1 u x).mpr ⟨hadj, hnot⟩)
        · exact ((ce.mem_S1 u x).mp ((hS1_eq hu hx).mpr hadj)).2
      · have hne : G.degree x ≠ ce.d := by omega
        simp only [hne, and_false, iff_false]
        intro hal
        by_cases hadj : G.Adj u x
        · exact ((ce.mem_R1 u x).mp ((hR1_eq hu hx).mpr hadj)).2 hal
        · have hns1 : x ∉ ce.S1 u := fun h => by have := ce.mem_S1_low h; omega
          exact hns1 ((ce.mem_S1 u x).mpr ⟨hadj, hal⟩)
  let F : SimpleGraph (Option V) := ce.augmentedGraph
  have hF_reg : ∀ x : Option V, F.degree x = ce.d + 1 := by
    intro x
    rw [← card_neighborFinset_eq_degree]
    cases x with
    | none =>
      have hcard : (F.neighborFinset none).card = ce.lowFinset.card :=
        Finset.card_bij (fun a _ => match a with
            | some v => v
            | none => Classical.choose ce.exists_low)
          (fun a ha => by
            rw [mem_neighborFinset] at ha
            cases a with
            | none => exact False.elim (ce.augmentedGraph_adj_none_none ha)
            | some v =>
              exact (mem_lowFinset_iff' ce v).mpr ((ce.augmentedGraph_adj_none_some v).mp ha))
          (fun a ha b hb hab => by
            rw [mem_neighborFinset] at ha hb
            cases a with
            | none => exact False.elim (ce.augmentedGraph_adj_none_none ha)
            | some va =>
              cases b with
              | none => exact False.elim (ce.augmentedGraph_adj_none_none hb)
              | some vb => dsimp only at hab; subst hab; rfl)
          (fun v hv => ⟨some v, (mem_neighborFinset F none (some v)).mpr
            ((ce.augmentedGraph_adj_none_some v).mpr ((mem_lowFinset_iff' ce v).mp hv)), rfl⟩)
      rw [hcard, ← hp_def, hp_eq]
    | some v =>
      have hsplit : (F.neighborFinset (some v)).card =
          (F.neighborFinset (some v) ∩ {none}).card +
          (F.neighborFinset (some v) ∩ Finset.univ.image some).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext a
          cases a <;> simp
        · rw [Finset.disjoint_left]
          intro a ha1 ha2
          simp only [Finset.mem_inter, Finset.mem_singleton] at ha1
          simp [ha1.2] at ha2
      have h1 : (F.neighborFinset (some v) ∩ {none}).card =
          if G.degree v = ce.d then 1 else 0 := by
        by_cases hv : G.degree v = ce.d
        · have heq : F.neighborFinset (some v) ∩ {none} = {none} := by
            ext a
            simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_singleton]
            refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
            rw [h]; exact (ce.augmentedGraph_adj_some_none v).mpr hv
          rw [heq, Finset.card_singleton, ite_eq_left_iff.mpr fun h => absurd hv h]
        · have heq : F.neighborFinset (some v) ∩ {none} = ∅ := by
            ext a
            simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            intro ha hnone
            rw [hnone] at ha
            exact hv ((ce.augmentedGraph_adj_some_none v).mp ha)
          rw [heq, Finset.card_empty, ite_eq_right_iff.mpr fun h => absurd h hv]
      have h2 : (F.neighborFinset (some v) ∩ Finset.univ.image some).card = G.degree v := by
        rw [← card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun a _ => match a with
            | some y => y
            | none => v)
          (fun a ha => by
            simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_image, Finset.mem_univ,
              true_and] at ha
            rcases ha with ⟨hadj, y, rfl⟩
            exact (mem_neighborFinset G v y).mpr ((ce.augmentedGraph_adj_some_some v y).mp hadj))
          (fun a ha b hb hab => by
            simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
            rcases ha.2 with ⟨ya, rfl⟩
            rcases hb.2 with ⟨yb, rfl⟩
            dsimp only at hab; subst hab; rfl)
          (fun y hy => ⟨some y, by
            simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_image, Finset.mem_univ,
              true_and]
            exact ⟨(ce.augmentedGraph_adj_some_some v y).mpr ((mem_neighborFinset G v y).mp hy),
              ⟨y, rfl⟩⟩, rfl⟩)
      rw [hsplit, h1, h2]
      rcases ce.degree_dichotomy v with hv | hv
      · simp [hv]; omega
      · simp [hv]
  have hcard_none : Nonempty (card F none ≃g G) := by
    refine ⟨{
      toEquiv :=
        { toFun := fun x => match x with
            | ⟨some y, _⟩ => y
            | ⟨none, h⟩ => False.elim (h rfl)
          invFun := fun y => ⟨some y, Option.some_ne_none y⟩
          left_inv := fun x => by
            rcases x with ⟨a, ha⟩
            cases a with
            | none => exact False.elim (ha rfl)
            | some y => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := fun {a b} => by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        cases a with
        | none => exact False.elim (ha rfl)
        | some x =>
          cases b with
          | none => exact False.elim (hb rfl)
          | some y => exact ce.augmentedGraph_adj_some_some x y }⟩
  have hcard_some : ∀ u : V, Nonempty (card F (some u) ≃g ce.alt u) := by
    intro u
    refine ⟨{
      toEquiv :=
        { toFun := fun x => match x with
            | ⟨none, _⟩ => u
            | ⟨some y, _⟩ => y
          invFun := fun y =>
            if hy : y = u then ⟨none, fun h => by cases h⟩
            else ⟨some y, fun h => hy (Option.some.inj h)⟩
          left_inv := fun x => by
            rcases x with ⟨a, ha⟩
            cases a with
            | none => simp
            | some y =>
              have hyu : y ≠ u := fun h => ha (by rw [h])
              simp [hyu]
          right_inv := fun y => by
            by_cases hy : y = u <;> simp [hy] }
      map_rel_iff' := fun {a b} => by
        rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
        simp only [Equiv.coe_fn_mk, card_adj]
        cases a with
        | none =>
          cases b with
          | none =>
            dsimp only
            simp [SimpleGraph.irrefl]
          | some y =>
            have hyu : y ≠ u := fun h => hb (by rw [h])
            dsimp only
            rw [ce.augmentedGraph_adj_none_some, halt_adj u y]
            simp [hyu]
        | some x =>
          have hxu : x ≠ u := fun h => ha (by rw [h])
          cases b with
          | none =>
            dsimp only
            rw [ce.augmentedGraph_adj_some_none, (ce.alt u).adj_comm x u, halt_adj u x]
            simp [hxu]
          | some y =>
            have hyu : y ≠ u := fun h => hb (by rw [h])
            dsimp only
            rw [ce.augmentedGraph_adj_some_some]
            exact (ce.alt_mem u).2 x y hxu hyu }⟩
  have hcards_iso : ∀ a b : Option V, a ≠ none → b ≠ none →
      Nonempty (card F a ≃g card F b) := by
    intro a b ha hb
    cases a with
    | none => exact False.elim (ha rfl)
    | some u =>
      cases b with
      | none => exact False.elim (hb rfl)
      | some v =>
        obtain ⟨eu⟩ := hcard_some u
        obtain ⟨ev⟩ := hcard_some v
        obtain ⟨huH⟩ := ce.alt_iso_H u
        obtain ⟨hvH⟩ := ce.alt_iso_H v
        exact ⟨eu.trans (huH.trans (hvH.symm.trans ev.symm))⟩
  obtain ⟨u₀, _⟩ := ce.exists_low
  obtain ⟨e_none_u₀⟩ := card_iso_of_regular_of_cards_iso (ce.d + 1) hF_reg none hcards_iso
    (some u₀)
  obtain ⟨eG⟩ := hcard_none
  obtain ⟨eu₀⟩ := hcard_some u₀
  obtain ⟨eu₀H⟩ := ce.alt_iso_H u₀
  exact ce.not_iso.elim (eG.symm.trans (e_none_u₀.trans (eu₀.trans eu₀H)))

end Section9

/-- No counterexample `(G, H)` exists with `n ≥ 3`, `t(G) = 2`, `G ~ H`, and `G ≇ H`. -/
theorem no_counterexample {V : Type*} [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj] :
    IsEmpty (Counterexample G H) := by
  classical
  refine ⟨fun ce => ?_⟩
  by_cases hθ : ce.theta ≤ 0
  · exact no_counterexample_of_theta_nonpos ce hθ
  · have hθ' : ce.compl.theta ≤ 0 := by rw [ce.compl_theta]; omega
    exact no_counterexample_of_theta_nonpos ce.compl hθ'

/-- Every finite simple graph `G` with `|V| ≥ 3` and `t(G) = 2` isomorphism classes of
vertex-deleted cards is uniquely determined by its deck. -/
theorem reconstructible_of_cardTypeCount_eq_two {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hn : 3 ≤ Fintype.card V) (ht : cardTypeCount G = 2) (hsim : SameDeck G H) :
    Nonempty (G ≃g H) := by
  classical
  by_contra hno
  have hniso : IsEmpty (G ≃g H) := ⟨fun e => hno ⟨e⟩⟩
  exact (no_counterexample (G := G) (H := H)).false
    (Counterexample.ofHypotheses hn ht hsim hniso)

end Papers.arxiv_2611_13728

end
