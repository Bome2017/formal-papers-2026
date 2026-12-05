module

/- Source paper attribution (adapted work):
Authors: Rajat Adak, Yash Bakshi, L. Sunil Chandran, Saraswati Girish Nanoti
Title: Off-diagonal Rado number for $x+y+c=z$ and $x+qy=z$
Source: arXiv:2602.23954 (2026-02-27), https://arxiv.org/abs/2602.23954
Copyright © 2026 Rajat Adak, Yash Bakshi, L. Sunil Chandran, Saraswati Girish Nanoti.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties (see Section 5 of CC BY 4.0).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: Neither the original authors nor licensors endorse this work. -/
public import PaperLib.Combinatorics.Ramsey.OffDiagonalRado

/-!
# Off-Diagonal Rado System Definitions and Forcing API (`arXiv:2602.23954v1`)

Definitions, canonical carrier aliases, threshold bridges, and directional forcing lemmas for
*Off-diagonal Rado number for $x+y+c=z$ and $x+qy=z$* (`arXiv:2602.23954v1`, Sections 1 and 3).
-/

public section

namespace Papers.arxiv_2602_23954

open Combinatorics

/-! ### 1. Canonical Carrier Aliases and Schur Reductions -/

/-- Bundled integer linear equation `∑ i, coeffs i * x i = rhs` over `ℕ+`. -/
public abbrev LinearEquation := Combinatorics.LinearEquation

/-- Classical `r`-color Rado number `R(S, r) ∈ ℕ∞` on positive integers. -/
public noncomputable abbrev radoNumber := @Combinatorics.radoNumber

/-- Two-color off-diagonal Rado number `R(S₀, S₁) ∈ ℕ∞` on positive integers. -/
public noncomputable abbrev offDiagonalRadoNumber := @Combinatorics.offDiagRadoNumber

/-- Diagonal reduction: `offDiagonalRadoNumber E.solSet E.solSet = radoNumber E.solSet 2`. -/
theorem offDiagonalRadoNumber_self {ι : Type*} [Fintype ι] (E : LinearEquation ι) :
    offDiagonalRadoNumber E.solSet E.solSet = radoNumber E.solSet 2 :=
  Combinatorics.offDiagRadoNumber_self E.solSet

/-- Schur's linear equation `x₁ + x₂ - x₃ = 0` (`x₁ + x₂ = x₃`) in `Fin 3`. -/
public abbrev schurLinearEq := Combinatorics.schurLinearEq

/-- Exact evaluation `radoNumber schurLinearEq.solSet r = (Nat.schurNumber r : ℕ∞)`. -/
theorem radoNumber_schurLinearEq (r : ℕ) :
    radoNumber schurLinearEq.solSet r = (Nat.schurNumber r : ℕ∞) :=
  Combinatorics.radoNumber_schurLinearEq r

/-- Diagonal two-color off-diagonal Rado number of Schur's equation equals `5`. -/
theorem offDiagonalRadoNumber_schurLinearEq_eq_five :
    offDiagonalRadoNumber schurLinearEq.solSet schurLinearEq.solSet = 5 :=
  Combinatorics.offDiagRadoNumber_schurLinearEq_eq_five

/-! ### 2. Shifted Schur and Dilated Sum Equations -/

/-- Shifted Schur equation `x + y + c = z`, encoded as `1 * x + 1 * y + (-1) * z = -c`. -/
def shiftSchurEq (c : ℤ) : LinearEquation (Fin 3) := ⟨![1, 1, -1], -c⟩

/-- Definitional equality for `shiftSchurEq`. -/
theorem shiftSchurEq_def (c : ℤ) : shiftSchurEq c = ⟨![1, 1, -1], -c⟩ := by rfl

/-- Coefficient vector of `shiftSchurEq`. -/
@[simp] theorem shiftSchurEq_coeffs (c : ℤ) : (shiftSchurEq c).coeffs = ![1, 1, -1] := by rfl

/-- Right-hand side of `shiftSchurEq`. -/
@[simp] theorem shiftSchurEq_rhs (c : ℤ) : (shiftSchurEq c).rhs = -c := by rfl

/-- Solution-set membership characterization for `shiftSchurEq c`. -/
theorem mem_shiftSchurEq_solSet_iff {c : ℤ} {x : Fin 3 → ℕ+} :
    x ∈ (shiftSchurEq c).solSet ↔ ((x 0 : ℕ) : ℤ) + ((x 1 : ℕ) : ℤ) + c = ((x 2 : ℕ) : ℤ) := by
  rw [LinearEquation.mem_solSet_iff, shiftSchurEq_coeffs, shiftSchurEq_rhs, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_mul, neg_mul]; omega

/-- Specialization at `c = 0`: `shiftSchurEq 0 = schurLinearEq`. -/
theorem shiftSchurEq_zero : shiftSchurEq 0 = schurLinearEq := by ext j <;> simp

/-- Dilated sum equation `x + q * y = z`, encoded as `1 * x + q * y + (-1) * z = 0`. -/
def dilateSumEq (q : ℤ) : LinearEquation (Fin 3) := ⟨![1, q, -1], 0⟩

/-- Definitional equality for `dilateSumEq`. -/
theorem dilateSumEq_def (q : ℤ) : dilateSumEq q = ⟨![1, q, -1], 0⟩ := by rfl

/-- Coefficient vector of `dilateSumEq`. -/
@[simp] theorem dilateSumEq_coeffs (q : ℤ) : (dilateSumEq q).coeffs = ![1, q, -1] := by rfl

/-- Right-hand side of `dilateSumEq`. -/
@[simp] theorem dilateSumEq_rhs (q : ℤ) : (dilateSumEq q).rhs = 0 := by rfl

/-- Solution-set membership characterization for `dilateSumEq q`. -/
theorem mem_dilateSumEq_solSet_iff {q : ℤ} {x : Fin 3 → ℕ+} :
    x ∈ (dilateSumEq q).solSet ↔ ((x 0 : ℕ) : ℤ) + q * ((x 1 : ℕ) : ℤ) = ((x 2 : ℕ) : ℤ) := by
  rw [LinearEquation.mem_solSet_iff, dilateSumEq_coeffs, dilateSumEq_rhs, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_mul, neg_mul]; omega

/-- Specialization at `q = 1`: `dilateSumEq 1 = schurLinearEq`. -/
theorem dilateSumEq_one : dilateSumEq 1 = schurLinearEq := by ext j <;> simp

/-! ### 3. Off-Diagonal Rado Number and Avoiding Colorings -/

/-- Two-color off-diagonal Rado number `R_2(c, q)` for `x + y + c = z` and `x + q * y = z`. -/
noncomputable def offDiagRado (c q : ℤ) : ℕ∞ :=
  offDiagonalRadoNumber (shiftSchurEq c).solSet (dilateSumEq q).solSet

/-- Definitional equality for `offDiagRado`. -/
theorem offDiagRado_def (c q : ℤ) :
    offDiagRado c q =
      offDiagonalRadoNumber (shiftSchurEq c).solSet (dilateSumEq q).solSet := by rfl

/-- Schur specialization `offDiagRado 0 1 = 5`. -/
theorem offDiagRado_zero_one_eq_five : offDiagRado 0 1 = 5 := by
  rw [offDiagRado_def, shiftSchurEq_zero, dilateSumEq_one,
    offDiagonalRadoNumber_schurLinearEq_eq_five]

/-- Avoidance predicate: `χ` has no red `x + y + c = z` or blue `x + q * y = z` in `{1, ..., N}`. -/
def AvoidsRadoSystem (c q N : ℕ) (χ : ℕ → Fin 2) : Prop :=
  ¬ IsOffDiagColoring (shiftSchurEq (c : ℤ)).solSet (dilateSumEq (q : ℤ)).solSet N χ

/-- Definitional equality for `AvoidsRadoSystem`. -/
theorem avoidsRadoSystem_def (c q N : ℕ) (χ : ℕ → Fin 2) :
    AvoidsRadoSystem c q N χ =
      ¬ IsOffDiagColoring (shiftSchurEq (c : ℤ)).solSet (dilateSumEq (q : ℤ)).solSet N χ := by
  rfl

/-- Universal arithmetic characterization of `AvoidsRadoSystem c q N χ`. -/
theorem avoidsRadoSystem_iff_forall {c q N : ℕ} {χ : ℕ → Fin 2} :
    AvoidsRadoSystem c q N χ ↔
      (∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → z ≤ N → x + y + c = z → χ x = 0 → χ y = 0 → χ z ≠ 0) ∧
      (∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → y ≤ N → z ≤ N → x + q * y = z →
        χ x = 1 → χ y = 1 → χ z ≠ 1) := by
  rw [avoidsRadoSystem_def, isOffDiagColoring_iff, not_or]
  refine and_congr ⟨fun h x y z hx hy hz heq hcx hcy hcz ↦ ?_, fun h ⟨v, hvN, hvc, hvsol⟩ ↦ ?_⟩
    ⟨fun h x y z hx hy hyN hz heq hcx hcy hcz ↦ ?_, fun h ⟨w, hwN, hwc, hwsol⟩ ↦ ?_⟩
  · refine h ⟨![⟨x, hx⟩, ⟨y, hy⟩, ⟨z, by omega⟩], fun i ↦ by fin_cases i <;> dsimp <;> omega,
      fun i ↦ by fin_cases i <;> assumption, ?_⟩
    rw [mem_shiftSchurEq_solSet_iff]; dsimp; omega
  · rw [mem_shiftSchurEq_solSet_iff] at hvsol
    exact h (v 0 : ℕ) (v 1 : ℕ) (v 2 : ℕ) (v 0).pos (v 1).pos (hvN 2) (by omega)
      (hvc 0) (hvc 1) (hvc 2)
  · refine h ⟨![⟨x, hx⟩, ⟨y, hy⟩, ⟨z, by omega⟩], fun j ↦ ?_,
      fun j ↦ by fin_cases j <;> assumption, ?_⟩
    · fin_cases j
      · exact Nat.le_trans (Nat.le_add_right x (q * y)) (heq ▸ hz)
      · exact hyN
      · exact hz
    · rw [mem_dilateSumEq_solSet_iff]; dsimp; exact_mod_cast heq
  · rw [mem_dilateSumEq_solSet_iff] at hwsol
    exact h (w 0 : ℕ) (w 1 : ℕ) (w 2 : ℕ) (w 0).pos (w 1).pos (hwN 1) (hwN 2)
      (by exact_mod_cast hwsol) (hwc 0) (hwc 1) (hwc 2)

/-- Strict lower-bound criterion `(N : ℕ∞) < offDiagRado c q` from an avoiding coloring. -/
theorem lt_offDiagRado_of_avoids {c q N : ℕ} {χ : ℕ → Fin 2} (hχ : AvoidsRadoSystem c q N χ) :
    (N : ℕ∞) < offDiagRado (c : ℤ) (q : ℤ) := lt_offDiagRadoNumber_of_not_coloring hχ

/-- Inclusive lower-bound criterion `N + 1 ≤ offDiagRado c q` from an avoiding coloring. -/
theorem coe_add_one_le_offDiagRado_of_avoids {c q N : ℕ} {χ : ℕ → Fin 2}
    (hχ : AvoidsRadoSystem c q N χ) :
    ((N + 1 : ℕ) : ℕ∞) ≤ offDiagRado (c : ℤ) (q : ℤ) := coe_add_one_le_offDiagRadoNumber hχ

/-- Contradiction upper-bound criterion `offDiagRado c q ≤ N`. -/
theorem offDiagRado_le_coe_of_contradiction {c q N : ℕ} (hN : 1 ≤ N)
    (h : ∀ χ : ℕ → Fin 2, AvoidsRadoSystem c q N χ → False) :
    offDiagRado (c : ℤ) (q : ℤ) ≤ (N : ℕ∞) := offDiagRadoNumber_le_coe_of_contradiction hN h

/-- Infiniteness criterion `offDiagRado c q = ⊤` from avoiding colorings for all `N ≥ 1`. -/
theorem offDiagRado_eq_top_of_avoids {c q : ℕ}
    (h : ∀ N : ℕ, 1 ≤ N → ∃ χ : ℕ → Fin 2, AvoidsRadoSystem c q N χ) :
    offDiagRado (c : ℤ) (q : ℤ) = ⊤ := offDiagRadoNumber_eq_top_of_forall_coloring h

/-! ### 4. Directional Color Forcing API and Solution Witnesses -/

private lemma fin2_eq_zero {a : Fin 2} (h : a ≠ 1) : a = 0 := by fin_cases a <;> simp_all

/-- No monochromatic red (`0`) triple `(x, y, z)` satisfies `x + y + c = z` in `{1, ..., N}`. -/
theorem AvoidsRadoSystem.no_red_triple {c q N : ℕ} {χ : ℕ → Fin 2}
    (hχ : AvoidsRadoSystem c q N χ) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : z ≤ N)
    (heq : x + y + c = z) (hcx : χ x = 0) (hcy : χ y = 0) (hcz : χ z = 0) : False :=
  (avoidsRadoSystem_iff_forall.mp hχ).1 x y z hx hy hz heq hcx hcy hcz

/-- No monochromatic blue (`1`) triple `(x, y, z)` satisfies `x + q * y = z` in `{1, ..., N}`. -/
theorem AvoidsRadoSystem.no_blue_triple {c q N : ℕ} {χ : ℕ → Fin 2}
    (hχ : AvoidsRadoSystem c q N χ) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hyN : y ≤ N)
    (hz : z ≤ N) (heq : x + q * y = z) (hcx : χ x = 1) (hcy : χ y = 1) (hcz : χ z = 1) : False :=
  (avoidsRadoSystem_iff_forall.mp hχ).2 x y z hx hy hyN hz heq hcx hcy hcz

/-- If `x` and `y` are red and `x + y + c = z ≤ N`, then `z` is forced to be blue (`1`). -/
theorem AvoidsRadoSystem.force_blue_of_shift_z {c q N : ℕ} {χ : ℕ → Fin 2}
    (hχ : AvoidsRadoSystem c q N χ) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : z ≤ N)
    (heq : x + y + c = z) (hcx : χ x = 0) (hcy : χ y = 0) : χ z = 1 :=
  Fin.eq_one_of_ne_zero _ fun hcz ↦ hχ.no_red_triple hx hy hz heq hcx hcy hcz

/-- If `y` and `z` are red and `x + y + c = z ≤ N` (`1 ≤ x, y`), then `x` is blue (`1`). -/
theorem AvoidsRadoSystem.force_blue_of_shift_x {c q N : ℕ} {χ : ℕ → Fin 2}
    (hχ : AvoidsRadoSystem c q N χ) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : z ≤ N)
    (heq : x + y + c = z) (hcy : χ y = 0) (hcz : χ z = 0) : χ x = 1 :=
  Fin.eq_one_of_ne_zero _ fun hcx ↦ hχ.no_red_triple hx hy hz heq hcx hcy hcz

/-- If `x` and `z` are red and `x + y + c = z ≤ N` (`1 ≤ x, y`), then `y` is blue (`1`). -/
theorem AvoidsRadoSystem.force_blue_of_shift_y {c q N : ℕ} {χ : ℕ → Fin 2}
    (hχ : AvoidsRadoSystem c q N χ) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : z ≤ N)
    (heq : x + y + c = z) (hcx : χ x = 0) (hcz : χ z = 0) : χ y = 1 :=
  Fin.eq_one_of_ne_zero _ fun hcy ↦ hχ.no_red_triple hx hy hz heq hcx hcy hcz

/-- Diagonal shift forcing: if `z` is red and `x + x + c = z ≤ N` (`1 ≤ x`), then `x` is blue. -/
theorem AvoidsRadoSystem.force_blue_of_shift_diag {c q N : ℕ} {χ : ℕ → Fin 2}
    (hχ : AvoidsRadoSystem c q N χ) {x z : ℕ} (hx : 1 ≤ x) (hz : z ≤ N) (heq : x + x + c = z)
    (hcz : χ z = 0) : χ x = 1 :=
  Fin.eq_one_of_ne_zero _ fun hcx ↦ hχ.no_red_triple hx hx hz heq hcx hcx hcz

/-- If `x` and `y` are blue and `x + q * y = z ≤ N` (`1 ≤ x, y ≤ N`), then `z` is red (`0`). -/
theorem AvoidsRadoSystem.force_red_of_dilate_z {c q N : ℕ} {χ : ℕ → Fin 2}
    (hχ : AvoidsRadoSystem c q N χ) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hyN : y ≤ N)
    (hz : z ≤ N) (heq : x + q * y = z) (hcx : χ x = 1) (hcy : χ y = 1) : χ z = 0 :=
  fin2_eq_zero fun hcz ↦ hχ.no_blue_triple hx hy hyN hz heq hcx hcy hcz

/-- If `y` and `z` are blue and `x + q * y = z ≤ N` (`1 ≤ x, y ≤ N`), then `x` is red (`0`). -/
theorem AvoidsRadoSystem.force_red_of_dilate_x {c q N : ℕ} {χ : ℕ → Fin 2}
    (hχ : AvoidsRadoSystem c q N χ) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hyN : y ≤ N)
    (hz : z ≤ N) (heq : x + q * y = z) (hcy : χ y = 1) (hcz : χ z = 1) : χ x = 0 :=
  fin2_eq_zero fun hcx ↦ hχ.no_blue_triple hx hy hyN hz heq hcx hcy hcz

/-- If `x` and `z` are blue and `x + q * y = z ≤ N` (`1 ≤ x, y ≤ N`), then `y` is red (`0`). -/
theorem AvoidsRadoSystem.force_red_of_dilate_y {c q N : ℕ} {χ : ℕ → Fin 2}
    (hχ : AvoidsRadoSystem c q N χ) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hyN : y ≤ N)
    (hz : z ≤ N) (heq : x + q * y = z) (hcx : χ x = 1) (hcz : χ z = 1) : χ y = 0 :=
  fin2_eq_zero fun hcy ↦ hχ.no_blue_triple hx hy hyN hz heq hcx hcy hcz

/-- Diagonal dilation forcing: if `z` is blue and `x + q * x = z ≤ N` (`1 ≤ x`), then `x` is red. -/
theorem AvoidsRadoSystem.force_red_of_dilate_diag {c q N : ℕ} {χ : ℕ → Fin 2}
    (hχ : AvoidsRadoSystem c q N χ) {x z : ℕ} (hx : 1 ≤ x) (hz : z ≤ N) (heq : x + q * x = z)
    (hcz : χ z = 1) : χ x = 0 :=
  fin2_eq_zero fun hcx ↦ hχ.no_blue_triple hx hx (by omega) hz heq hcx hcx hcz

/-- Concrete solution and non-solution witnesses for `shiftSchurEq` and `dilateSumEq`. -/
theorem exists_nontrivial_linearEquation_solution_witnesses :
    (![1, 2, 5] : Fin 3 → ℕ+) ∈ (shiftSchurEq 2).solSet ∧
      (![1, 2, 4] : Fin 3 → ℕ+) ∉ (shiftSchurEq 2).solSet ∧
      (![2, 4, 14] : Fin 3 → ℕ+) ∈ (dilateSumEq 3).solSet ∧
      (![2, 4, 6] : Fin 3 → ℕ+) ∉ (dilateSumEq 3).solSet := by
  simp only [mem_shiftSchurEq_solSet_iff, mem_dilateSumEq_solSet_iff]; decide

end Papers.arxiv_2602_23954
