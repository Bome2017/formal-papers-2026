module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Kobos and Marin Varivoda, "A Complex Analogue of Spencer's Six Standard Deviations Theorem
and the Complex Banach--Mazur Distance", arXiv:2602.12868 (v1), https://arxiv.org/abs/2602.12868.
Original paper copyright (c) 2026 Tomasz Kobos and Marin Varivoda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_12868/README.md. -/

public import Papers.arxiv_2602_12868.ToricBodies

/-!
# Grid Symmetries and Four-Orbit Partition

Formalization of the six basic symmetries of the $9$-point grid
$\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$, open toric body coverability on finite
grid subsets, and the partition of all $126$ four-element grid subsets into four symmetry orbits
from Section 4 of Tomasz Kobos and Marin Varivoda, *A Complex Analogue of
Spencer's Six Standard Deviations Theorem and the Complex Banach--Mazur Distance*
(`arXiv:2602.12868v1`).

## Main declarations

- **Grid symmetries and coverability**: `Papers.arxiv_2602_12868.gridTransformEquiv`,
  `Papers.arxiv_2602_12868.gridTransformEquiv_zero`–`gridTransformEquiv_five`,
  `Papers.arxiv_2602_12868.gridTransformEquiv_symm_zero`–`gridTransformEquiv_symm_five`,
  `Papers.arxiv_2602_12868.IsGridCoverable`, `Papers.arxiv_2602_12868.isGridCoverable_def`,
  `Papers.arxiv_2602_12868.isGridCoverable_iff`,
  `Papers.arxiv_2602_12868.isGridCoverable_mono`,
  `Papers.arxiv_2602_12868.isGridCoverable_map_gridTransformEquiv`,
  `Papers.arxiv_2602_12868.isGridCoverable_map_gridTransformEquiv_symm`.
- **Orbit representatives and classes**: `Papers.arxiv_2602_12868.rep1Grid`–`rep4Grid`,
  `Papers.arxiv_2602_12868.rep1Grid_def`–`rep4Grid_def`,
  `Papers.arxiv_2602_12868.class1Grid`–`class4Grid`.
- **Classification, cardinalities, disjointness, and orbit propagation**:
  `Papers.arxiv_2602_12868.grid4_mem_classes`,
  `Papers.arxiv_2602_12868.exists_mem_class234_of_card_five`,
  `Papers.arxiv_2602_12868.class1Grid_inter_nonempty`,
  `Papers.arxiv_2602_12868.class1Grid_card`–`class4Grid_card`,
  `Papers.arxiv_2602_12868.disjoint_class1Grid_class2Grid`,
  `Papers.arxiv_2602_12868.disjoint_class1Grid_class3Grid`,
  `Papers.arxiv_2602_12868.disjoint_class1Grid_class4Grid`,
  `Papers.arxiv_2602_12868.disjoint_class2Grid_class3Grid`,
  `Papers.arxiv_2602_12868.disjoint_class2Grid_class4Grid`,
  `Papers.arxiv_2602_12868.disjoint_class3Grid_class4Grid`,
  `Papers.arxiv_2602_12868.isGridCoverable_rep1Grid`,
  `Papers.arxiv_2602_12868.isGridCoverable_of_mem_class1Grid`,
  `Papers.arxiv_2602_12868.not_isGridCoverable_of_mem_class2Grid`,
  `Papers.arxiv_2602_12868.not_isGridCoverable_of_mem_class3Grid`,
  `Papers.arxiv_2602_12868.not_isGridCoverable_of_mem_class4Grid`.
-/

namespace Papers.arxiv_2602_12868

@[expose] public section

/-! ### Grid Symmetries and Coverability -/

/-- The six basic symmetry transformations of the $9$-point grid
$\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ preserving coverability by a single open
toric body. -/
def gridTransformEquiv (k : Fin 6) : ZMod 3 × ZMod 3 ≃ ZMod 3 × ZMod 3 where
  toFun p := match k with
    | 0 => (p.1 + 1, p.2) | 1 => (p.1, p.2 + 1) | 2 => (p.2, p.1)
    | 3 => (-p.1, -p.2) | 4 => (-p.1, p.2 - p.1) | 5 => (p.1 - p.2, -p.2)
  invFun p := match k with
    | 0 => (p.1 - 1, p.2) | 1 => (p.1, p.2 - 1) | 2 => (p.2, p.1)
    | 3 => (-p.1, -p.2) | 4 => (-p.1, p.2 - p.1) | 5 => (p.1 - p.2, -p.2)
  left_inv p := by fin_cases k <;> ext <;> dsimp <;> ring
  right_inv p := by fin_cases k <;> ext <;> dsimp <;> ring

@[simp] theorem gridTransformEquiv_zero (p : ZMod 3 × ZMod 3) :
    gridTransformEquiv 0 p = (p.1 + 1, p.2) := rfl
@[simp] theorem gridTransformEquiv_one (p : ZMod 3 × ZMod 3) :
    gridTransformEquiv 1 p = (p.1, p.2 + 1) := rfl
@[simp] theorem gridTransformEquiv_two (p : ZMod 3 × ZMod 3) :
    gridTransformEquiv 2 p = (p.2, p.1) := rfl
@[simp] theorem gridTransformEquiv_three (p : ZMod 3 × ZMod 3) :
    gridTransformEquiv 3 p = (-p.1, -p.2) := rfl
@[simp] theorem gridTransformEquiv_four (p : ZMod 3 × ZMod 3) :
    gridTransformEquiv 4 p = (-p.1, p.2 - p.1) := rfl
@[simp] theorem gridTransformEquiv_five (p : ZMod 3 × ZMod 3) :
    gridTransformEquiv 5 p = (p.1 - p.2, -p.2) := rfl

@[simp] theorem gridTransformEquiv_symm_zero (p : ZMod 3 × ZMod 3) :
    (gridTransformEquiv 0).symm p = (p.1 - 1, p.2) := rfl
@[simp] theorem gridTransformEquiv_symm_one (p : ZMod 3 × ZMod 3) :
    (gridTransformEquiv 1).symm p = (p.1, p.2 - 1) := rfl
@[simp] theorem gridTransformEquiv_symm_two (p : ZMod 3 × ZMod 3) :
    (gridTransformEquiv 2).symm p = (p.2, p.1) := rfl
@[simp] theorem gridTransformEquiv_symm_three (p : ZMod 3 × ZMod 3) :
    (gridTransformEquiv 3).symm p = (-p.1, -p.2) := rfl
@[simp] theorem gridTransformEquiv_symm_four (p : ZMod 3 × ZMod 3) :
    (gridTransformEquiv 4).symm p = (-p.1, p.2 - p.1) := rfl
@[simp] theorem gridTransformEquiv_symm_five (p : ZMod 3 × ZMod 3) :
    (gridTransformEquiv 5).symm p = (p.1 - p.2, -p.2) := rfl

private lemma zmod3_cases (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

private lemma cInner_fin3 (x y : Fin 3 → ℂ) :
    cInner x y = x 0 * star (y 0) + x 1 * star (y 1) + x 2 * star (y 2) := by
  rw [cInner_def, Fin.sum_univ_three, add_assoc]

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma omega3_pow_mod_three (k : ℕ) : omega3 ^ (k % 3) = omega3 ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, omega3_cube, one_pow, one_mul]

private lemma omega3_zmod_pow_add (a b : ZMod 3) :
    omega3 ^ (a + b).val = omega3 ^ a.val * omega3 ^ b.val := by
  rw [ZMod.val_add, omega3_pow_mod_three, pow_add]

private lemma star_omega3_zmod_pow (a : ZMod 3) : star (omega3 ^ a.val) = omega3 ^ (-a).val := by
  rw [star_pow, star_omega3, ← pow_mul, ← omega3_pow_mod_three (2 * a.val)]
  congr 1; rcases zmod3_cases a with rfl | rfl | rfl <;> decide

private lemma omega3_mul_star_omega3 : omega3 * star omega3 = 1 := by
  rw [star_omega3, ← pow_succ', omega3_cube]

private lemma conj_omega3_zmod_pow_mul (a b : ZMod 3) :
    starRingEnd ℂ (omega3 ^ a.val) * starRingEnd ℂ (omega3 ^ b.val) =
      starRingEnd ℂ (omega3 ^ (a + b).val) := by
  rw [← map_mul, ← omega3_zmod_pow_add]

private lemma norm_omega3_pow_mul (c : ZMod 3) (z : ℂ) : ‖omega3 ^ c.val * z‖ = ‖z‖ := by
  rw [norm_mul, norm_pow, norm_omega3, one_pow, one_mul]

/-- Predicate asserting that a finite subset $S \subseteq \mathbb{Z}/3\mathbb{Z} \times
\mathbb{Z}/3\mathbb{Z}$ is covered by a single open toric body $B(a)$ with
$\|a\|_\infty \le 1$. -/
def IsGridCoverable (S : Finset (ZMod 3 × ZMod 3)) : Prop :=
  ∃ a : Fin 3 → ℂ, (∀ j, ‖a j‖ ≤ 1) ∧ ∀ p ∈ S, gridPoint p ∈ toricBody a

theorem isGridCoverable_def (S : Finset (ZMod 3 × ZMod 3)) :
    IsGridCoverable S =
      (∃ a : Fin 3 → ℂ, (∀ j, ‖a j‖ ≤ 1) ∧ ∀ p ∈ S, gridPoint p ∈ toricBody a) := rfl

@[simp, grind =] theorem isGridCoverable_iff {S : Finset (ZMod 3 × ZMod 3)} :
    IsGridCoverable S ↔
      ∃ a : Fin 3 → ℂ, (∀ j, ‖a j‖ ≤ 1) ∧ ∀ p ∈ S, gridPoint p ∈ toricBody a := Iff.rfl

/-- Coverability by a single open toric body is monotone downward under subset inclusion. -/
theorem isGridCoverable_mono {S T : Finset (ZMod 3 × ZMod 3)} (hST : S ⊆ T)
    (hT : IsGridCoverable T) : IsGridCoverable S :=
  let ⟨a, ha1, haS⟩ := hT; ⟨a, ha1, fun p hp ↦ haS p (hST hp)⟩

private lemma exists_norm_cInner_gridTransform (a : Fin 3 → ℂ) (ha1 : ∀ j, ‖a j‖ ≤ 1)
    (k : Fin 6) : ∃ a' : Fin 3 → ℂ, (∀ j, ‖a' j‖ ≤ 1) ∧ ∀ p,
      ‖cInner a' (toricPoint (gridPoint (gridTransformEquiv k p)))‖ =
        ‖cInner a (toricPoint (gridPoint p))‖ := by
  fin_cases k
  · refine ⟨![a 0, a 1 * omega3, a 2], fun j ↦ by fin_cases j <;> simp [ha1], fun p ↦ ?_⟩
    congr 1; simp only [cInner_fin3, toricPoint_gridPoint, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, star_one, mul_one]; dsimp [gridTransformEquiv]
    rw [omega3_zmod_pow_add, ZMod.val_one, pow_one, map_mul, mul_assoc (a 1),
      mul_left_comm omega3, show omega3 * starRingEnd ℂ omega3 = 1 from omega3_mul_star_omega3,
      mul_one]
  · refine ⟨![a 0, a 1, a 2 * omega3], fun j ↦ by fin_cases j <;> simp [ha1], fun p ↦ ?_⟩
    congr 1; simp only [cInner_fin3, toricPoint_gridPoint, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, star_one, mul_one]; dsimp [gridTransformEquiv]
    rw [omega3_zmod_pow_add, ZMod.val_one, pow_one, map_mul, mul_assoc (a 2),
      mul_left_comm omega3, show omega3 * starRingEnd ℂ omega3 = 1 from omega3_mul_star_omega3,
      mul_one]
  · refine ⟨![a 0, a 2, a 1], fun j ↦ by fin_cases j <;> simp [ha1], fun p ↦ ?_⟩
    congr 1; simp only [cInner_fin3, toricPoint_gridPoint, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, star_one, mul_one]; dsimp [gridTransformEquiv]; ring
  · refine ⟨fun j ↦ star (a j), fun j ↦ by simp [ha1 j], fun p ↦ ?_⟩
    rw [← norm_star]; congr 1; simp only [cInner_fin3, toricPoint_gridPoint, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, star_one, mul_one, star_add, star_mul, star_star]
    dsimp [gridTransformEquiv]; simp only [← star_omega3_zmod_pow, Complex.star_def]; ring
  · refine ⟨![a 1, a 0, a 2], fun j ↦ by fin_cases j <;> simp [ha1], fun p ↦ ?_⟩
    rw [← norm_omega3_pow_mul (-p.1), ← star_omega3_zmod_pow]; congr 1
    simp only [cInner_fin3, toricPoint_gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, star_one, mul_one]; dsimp [gridTransformEquiv]
    rw [mul_add, mul_add, mul_left_comm _ (a 0), conj_omega3_zmod_pow_mul, add_neg_cancel,
      ZMod.val_zero, pow_zero, map_one, mul_one, mul_left_comm _ (a 2), conj_omega3_zmod_pow_mul,
      show p.1 + (p.2 - p.1) = p.2 by ring]; ring
  · refine ⟨![a 2, a 1, a 0], fun j ↦ by fin_cases j <;> simp [ha1], fun p ↦ ?_⟩
    rw [← norm_omega3_pow_mul (-p.2), ← star_omega3_zmod_pow]; congr 1
    simp only [cInner_fin3, toricPoint_gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, star_one, mul_one]; dsimp [gridTransformEquiv]
    rw [mul_add, mul_add, mul_left_comm _ (a 0), conj_omega3_zmod_pow_mul, add_neg_cancel,
      ZMod.val_zero, pow_zero, map_one, mul_one, mul_left_comm _ (a 1), conj_omega3_zmod_pow_mul,
      show p.2 + (p.1 - p.2) = p.1 by ring]; ring

private lemma exists_norm_cInner_gridTransform_symm (a : Fin 3 → ℂ) (ha1 : ∀ j, ‖a j‖ ≤ 1)
    (k : Fin 6) : ∃ a' : Fin 3 → ℂ, (∀ j, ‖a' j‖ ≤ 1) ∧ ∀ p,
      ‖cInner a' (toricPoint (gridPoint ((gridTransformEquiv k).symm p)))‖ =
        ‖cInner a (toricPoint (gridPoint p))‖ := by
  have invol : ∀ j : Fin 6, (∀ p, (gridTransformEquiv j).symm p = gridTransformEquiv j p) →
      ∃ a' : Fin 3 → ℂ, (∀ i, ‖a' i‖ ≤ 1) ∧ ∀ p,
        ‖cInner a' (toricPoint (gridPoint ((gridTransformEquiv j).symm p)))‖ =
          ‖cInner a (toricPoint (gridPoint p))‖ := fun j hj ↦
    let ⟨a', ha'1, ha'⟩ := exists_norm_cInner_gridTransform a ha1 j
    ⟨a', ha'1, fun p ↦ by rw [hj p]; exact ha' p⟩
  fin_cases k
  · refine ⟨![a 0, a 1 * star omega3, a 2], fun j ↦ by fin_cases j <;> simp [ha1], fun p ↦ ?_⟩
    congr 1; simp only [cInner_fin3, toricPoint_gridPoint, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, star_one, mul_one]; dsimp [gridTransformEquiv]
    conv_rhs => rw [show p.1 = (p.1 - 1) + 1 by ring]
    rw [omega3_zmod_pow_add, ZMod.val_one, pow_one, map_mul]; ring
  · refine ⟨![a 0, a 1, a 2 * star omega3], fun j ↦ by fin_cases j <;> simp [ha1], fun p ↦ ?_⟩
    congr 1; simp only [cInner_fin3, toricPoint_gridPoint, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, star_one, mul_one]; dsimp [gridTransformEquiv]
    conv_rhs => rw [show p.2 = (p.2 - 1) + 1 by ring]
    rw [omega3_zmod_pow_add, ZMod.val_one, pow_one, map_mul]; ring
  all_goals exact invol _ fun _ ↦ rfl

/-- Applying any of the six grid symmetries preserves coverability by a single open toric body. -/
theorem isGridCoverable_map_gridTransformEquiv (k : Fin 6) (S : Finset (ZMod 3 × ZMod 3)) :
    IsGridCoverable (S.map (gridTransformEquiv k).toEmbedding) ↔ IsGridCoverable S := by
  constructor
  · rintro ⟨a, ha1, haS⟩; obtain ⟨a', ha'1, ha'⟩ := exists_norm_cInner_gridTransform_symm a ha1 k
    refine ⟨a', ha'1, fun p hp ↦ ?_⟩
    have hmem := haS (gridTransformEquiv k p) (Finset.mem_map_of_mem _ hp)
    rw [mem_toricBody_iff] at hmem ⊢
    have h := ha' (gridTransformEquiv k p); rw [(gridTransformEquiv k).symm_apply_apply p] at h
    rwa [h]
  · rintro ⟨a, ha1, haS⟩; obtain ⟨a', ha'1, ha'⟩ := exists_norm_cInner_gridTransform a ha1 k
    refine ⟨a', ha'1, fun q hq ↦ ?_⟩
    rcases Finset.mem_map.mp hq with ⟨p, hp, rfl⟩
    have hmem := haS p hp; rw [mem_toricBody_iff] at hmem ⊢; simp only [Equiv.coe_toEmbedding]
    rwa [ha' p]

/-- Applying the inverse of any of the six grid symmetries preserves coverability by a single open
toric body. -/
theorem isGridCoverable_map_gridTransformEquiv_symm (k : Fin 6) (S : Finset (ZMod 3 × ZMod 3)) :
    IsGridCoverable (S.map (gridTransformEquiv k).symm.toEmbedding) ↔ IsGridCoverable S := by
  have h : (S.map (gridTransformEquiv k).symm.toEmbedding).map
      (gridTransformEquiv k).toEmbedding = S := by ext p; simp
  rw [← isGridCoverable_map_gridTransformEquiv k
    (S.map (gridTransformEquiv k).symm.toEmbedding), h]

/-! ### Four-Orbit Partition of the 126 Four-Subsets -/

/-- Canonical representative of Class 1: $\{(0, 0), (0, 1), (1, 0), (1, 1)\}$. -/
def rep1Grid : Finset (ZMod 3 × ZMod 3) := {(0, 0), (0, 1), (1, 0), (1, 1)}
/-- Canonical representative of Class 2: $\{(0, 0), (1, 2), (2, 1), (1, 0)\}$. -/
def rep2Grid : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 2), (2, 1), (1, 0)}
/-- Canonical representative of Class 3: $\{(0, 0), (1, 0), (2, 0), (1, 1)\}$. -/
def rep3Grid : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 0), (2, 0), (1, 1)}
/-- Canonical representative of Class 4: $\{(1, 0), (2, 0), (0, 1), (0, 2)\}$. -/
def rep4Grid : Finset (ZMod 3 × ZMod 3) := {(1, 0), (2, 0), (0, 1), (0, 2)}

theorem rep1Grid_def : rep1Grid = {(0, 0), (0, 1), (1, 0), (1, 1)} := rfl
theorem rep2Grid_def : rep2Grid = {(0, 0), (1, 2), (2, 1), (1, 0)} := rfl
theorem rep3Grid_def : rep3Grid = {(0, 0), (1, 0), (2, 0), (1, 1)} := rfl
theorem rep4Grid_def : rep4Grid = {(1, 0), (2, 0), (0, 1), (0, 2)} := rfl

end

private def gridPtIdx (p : ZMod 3 × ZMod 3) : ℕ := p.1.val * 3 + p.2.val
private def idxToGridPt (i : ℕ) : ZMod 3 × ZMod 3 :=
  (((i / 3 : ℕ) : ZMod 3), ((i % 3 : ℕ) : ZMod 3))

private lemma gridPtIdx_lt (p : ZMod 3 × ZMod 3) : gridPtIdx p < 9 := by
  have := ZMod.val_lt p.1; have := ZMod.val_lt p.2; dsimp [gridPtIdx]; omega

private lemma idxToGridPt_gridPtIdx (p : ZMod 3 × ZMod 3) : idxToGridPt (gridPtIdx p) = p := by
  rcases p with ⟨a, b⟩
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
    decide

private lemma gridPtIdx_idxToGridPt {i : ℕ} (hi : i < 9) :
    gridPtIdx (idxToGridPt i) = i := by interval_cases i <;> decide

private def bitAt (m : ℕ) : ℕ → Bool
  | 0 => m % 2 == 1 | 1 => (m / 2) % 2 == 1 | 2 => (m / 4) % 2 == 1
  | 3 => (m / 8) % 2 == 1 | 4 => (m / 16) % 2 == 1 | 5 => (m / 32) % 2 == 1
  | 6 => (m / 64) % 2 == 1 | 7 => (m / 128) % 2 == 1 | _ => (m / 256) % 2 == 1

private def pow2 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | _ => 256

private lemma pow2_eq {i : ℕ} (hi : i < 9) : pow2 i = 2 ^ i := by interval_cases i <;> rfl

private lemma bitAt_eq_testBit (m : ℕ) {i : ℕ} (hi : i < 9) : bitAt m i = m.testBit i := by
  have htb : m.testBit i = ((m / 2 ^ i) % 2 == 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ i) with h | h <;> simp [h]
  rw [htb]; interval_cases i <;> simp [bitAt]

private def bitsToNat : List Bool → ℕ
  | [] => 0 | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private lemma testBit_bitsToNat (bs : List Bool) (i : ℕ) (hi : i < bs.length) :
    (bitsToNat bs).testBit i = bs[i] := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => cases b <;> simp [bitsToNat]
    | succ i =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [List.getElem_cons_succ, bitsToNat, Nat.testBit_succ]
      have hdiv : ((if b then 1 else 0) + 2 * bitsToNat bs) / 2 = bitsToNat bs := by
        cases b <;> dsimp <;> omega
      rw [hdiv]; exact ih i hi

private lemma bitsToNat_lt (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with | nil => simp [bitsToNat] | cons b bs ih =>
    cases b <;> simp [bitsToNat, pow_succ] <;> omega

private def maskOfFun9 (f : ℕ → Bool) : ℕ :=
  (if f 0 then 1 else 0) + 2 * ((if f 1 then 1 else 0) + 2 * ((if f 2 then 1 else 0) + 2 *
  ((if f 3 then 1 else 0) + 2 * ((if f 4 then 1 else 0) + 2 * ((if f 5 then 1 else 0) + 2 *
  ((if f 6 then 1 else 0) + 2 * ((if f 7 then 1 else 0) + 2 * (if f 8 then 1 else 0))))))))

private lemma maskOfFun9_eq_bitsToNat (f : ℕ → Bool) :
    maskOfFun9 f = bitsToNat [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8] := by
  simp [maskOfFun9, bitsToNat]

private lemma maskOfFun9_eq_sum (f : ℕ → Bool) :
    maskOfFun9 f = ∑ j : Fin 9, if f j.val then 2 ^ j.val else 0 := by
  simp only [maskOfFun9, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd, pow_zero, pow_one, Nat.reducePow, zero_add]
  have h2 : ∀ b : Bool, ∀ a c : ℕ, a * (if b then c else 0) = if b then a * c else 0 :=
    fun b _ _ ↦ by cases b <;> simp
  simp only [mul_add, h2]; ring

private lemma maskOfFun9_congr {f g : ℕ → Bool} (h : ∀ i < 9, f i = g i) :
    maskOfFun9 f = maskOfFun9 g := by
  simp only [maskOfFun9, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide)]

private lemma bitAt_maskOfFun9 (f : ℕ → Bool) {i : ℕ} (hi : i < 9) :
    bitAt (maskOfFun9 f) i = f i := by
  rw [bitAt_eq_testBit _ hi, maskOfFun9_eq_bitsToNat, testBit_bitsToNat _ i (by simpa using hi)]
  interval_cases i <;> rfl

private lemma maskOfFun9_lt (f : ℕ → Bool) : maskOfFun9 f < 512 := by
  rw [maskOfFun9_eq_bitsToNat]
  simpa using bitsToNat_lt [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8]

private def maskOf (S : Finset (ZMod 3 × ZMod 3)) : ℕ :=
  maskOfFun9 fun i ↦ decide (idxToGridPt i ∈ S)

private lemma bitAt_maskOf (S : Finset (ZMod 3 × ZMod 3)) (p : ZMod 3 × ZMod 3) :
    bitAt (maskOf S) (gridPtIdx p) = decide (p ∈ S) := by
  dsimp [maskOf]; rw [bitAt_maskOfFun9 _ (gridPtIdx_lt p), idxToGridPt_gridPtIdx]

private lemma maskOf_lt (S : Finset (ZMod 3 × ZMod 3)) : maskOf S < 512 := maskOfFun9_lt _

private def decodeMask (m : ℕ) : Finset (ZMod 3 × ZMod 3) :=
  (((List.range 9).filter fun i ↦ bitAt m i).map idxToGridPt).toFinset

private lemma mem_decodeMask {m : ℕ} {p : ZMod 3 × ZMod 3} :
    p ∈ decodeMask m ↔ bitAt m (gridPtIdx p) = true := by
  simp only [decodeMask, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨fun ⟨i, ⟨hi, hbit⟩, hp⟩ ↦ hp ▸ by simpa [gridPtIdx_idxToGridPt hi] using hbit,
    fun hp ↦ ⟨gridPtIdx p, ⟨gridPtIdx_lt p, hp⟩, idxToGridPt_gridPtIdx p⟩⟩

private lemma decodeMask_maskOf (S : Finset (ZMod 3 × ZMod 3)) : decodeMask (maskOf S) = S := by
  ext p; rw [mem_decodeMask, bitAt_maskOf, decide_eq_true_eq]

private lemma maskOf_decodeMask {m : ℕ} (hm : m < 512) : maskOf (decodeMask m) = m := by
  have hm_bits : maskOfFun9 (fun i ↦ bitAt m i) = m := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 9
    · rw [← bitAt_eq_testBit _ hk, bitAt_maskOfFun9 _ hk, bitAt_eq_testBit _ hk]
    · rw [Nat.testBit_lt_two_pow ((maskOfFun9_lt _).trans_le (Nat.pow_le_pow_right
          (by decide : 1 ≤ 2) (by omega : 9 ≤ k))),
        Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right
          (by decide : 1 ≤ 2) (by omega : 9 ≤ k)))]
  calc
    maskOf (decodeMask m) = maskOfFun9 (fun i ↦ bitAt m i) := by
      dsimp [maskOf]; refine maskOfFun9_congr fun i hi ↦ ?_
      rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_decodeMask, gridPtIdx_idxToGridPt hi]
    _ = m := hm_bits

private def natInvTransformIdx (k i : ℕ) : ℕ :=
  let a := i / 3; let b := i % 3
  match k with
  | 0 => ((a + 2) % 3) * 3 + b | 1 => a * 3 + (b + 2) % 3
  | 2 => b * 3 + a | 3 => ((3 - a) % 3) * 3 + (3 - b) % 3
  | 4 => ((3 - a) % 3) * 3 + (b + 3 - a) % 3 | _ => ((a + 3 - b) % 3) * 3 + (3 - b) % 3

private def natTransformIdx (k i : ℕ) : ℕ :=
  let a := i / 3; let b := i % 3
  match k with
  | 0 => ((a + 1) % 3) * 3 + b | 1 => a * 3 + (b + 1) % 3
  | 2 => b * 3 + a | 3 => ((3 - a) % 3) * 3 + (3 - b) % 3
  | 4 => ((3 - a) % 3) * 3 + (b + 3 - a) % 3 | _ => ((a + 3 - b) % 3) * 3 + (3 - b) % 3

private lemma natInvTransformIdx_eq (k : Fin 6) {i : ℕ} (hi : i < 9) :
    natInvTransformIdx k.val i = gridPtIdx ((gridTransformEquiv k).symm (idxToGridPt i)) := by
  fin_cases k <;> interval_cases i <;> decide

private lemma natTransformIdx_eq (k : Fin 6) {i : ℕ} (hi : i < 9) :
    natTransformIdx k.val i = gridPtIdx (gridTransformEquiv k (idxToGridPt i)) := by
  fin_cases k <;> interval_cases i <;> decide

private def maskTransform (k m : ℕ) : ℕ := maskOfFun9 fun i ↦ bitAt m (natInvTransformIdx k i)
private def maskTransformSymm (k m : ℕ) : ℕ := maskOfFun9 fun i ↦ bitAt m (natTransformIdx k i)
private lemma maskTransform_lt (k m : ℕ) : maskTransform k m < 512 := maskOfFun9_lt _

private lemma maskTransform_maskOf (k : Fin 6) (S : Finset (ZMod 3 × ZMod 3)) :
    maskOf (S.map (gridTransformEquiv k).toEmbedding) = maskTransform k.val (maskOf S) := by
  conv_lhs => dsimp only [maskOf]
  dsimp only [maskTransform]; refine maskOfFun9_congr fun i hi ↦ ?_
  rw [natInvTransformIdx_eq k hi, bitAt_maskOf, Bool.eq_iff_iff, decide_eq_true_iff,
    decide_eq_true_iff, Finset.mem_map_equiv]

private lemma maskTransformSymm_maskOf (k : Fin 6) (S : Finset (ZMod 3 × ZMod 3)) :
    maskOf (S.map (gridTransformEquiv k).symm.toEmbedding) =
      maskTransformSymm k.val (maskOf S) := by
  conv_lhs => dsimp only [maskOf]
  dsimp only [maskTransformSymm]; refine maskOfFun9_congr fun i hi ↦ ?_
  rw [natTransformIdx_eq k hi, bitAt_maskOf, Bool.eq_iff_iff, decide_eq_true_iff,
    decide_eq_true_iff, Finset.mem_map_equiv]; simp

private lemma decodeMask_maskTransform (k : Fin 6) {m : ℕ} (hm : m < 512) :
    decodeMask (maskTransform k.val m) = (decodeMask m).map (gridTransformEquiv k).toEmbedding := by
  have h : maskOf ((decodeMask m).map (gridTransformEquiv k).toEmbedding) =
      maskTransform k.val m := by rw [maskTransform_maskOf, maskOf_decodeMask hm]
  rw [← h, decodeMask_maskOf]

private def stepK (k : ℕ) (ms : List ℕ) : List ℕ := (ms ++ ms.map (maskTransform k)).eraseDups
private def stepAll (ms : List ℕ) : List ℕ :=
  stepK 5 (stepK 4 (stepK 3 (stepK 2 (stepK 1 (stepK 0 ms)))))
private def iterN : ℕ → (List ℕ → List ℕ) → List ℕ → List ℕ
  | 0, _, x => x | n + 1, f, x => f (iterN n f x)

private lemma mem_stepK {k : ℕ} {ms : List ℕ} {m : ℕ} (hm : m ∈ stepK k ms) :
    m ∈ ms ∨ ∃ m₀ ∈ ms, m = maskTransform k m₀ := by
  rw [stepK, List.mem_eraseDups, List.mem_append, List.mem_map] at hm
  exact hm.elim Or.inl fun ⟨m₀, hm₀, h⟩ ↦ Or.inr ⟨m₀, hm₀, h.symm⟩

private lemma mem_stepK_lt (k : ℕ) {ms : List ℕ} (hms : ∀ m ∈ ms, m < 512) :
    ∀ m ∈ stepK k ms, m < 512 := fun m hm ↦
  (mem_stepK hm).elim (hms m) fun ⟨m₀, _, heq⟩ ↦ heq ▸ maskTransform_lt k m₀

private lemma mem_stepAll_lt {ms : List ℕ} (hms : ∀ m ∈ ms, m < 512) :
    ∀ m ∈ stepAll ms, m < 512 :=
  mem_stepK_lt 5 (mem_stepK_lt 4 (mem_stepK_lt 3
    (mem_stepK_lt 2 (mem_stepK_lt 1 (mem_stepK_lt 0 hms)))))

private lemma iterN_stepAll_lt (m₀ : ℕ) (hm₀ : m₀ < 512) :
    ∀ n m, m ∈ iterN n stepAll [m₀] → m < 512 := by
  intro n; induction n with
  | zero => intro m hm; rw [iterN, List.mem_singleton] at hm; subst hm; exact hm₀
  | succ n ih => exact mem_stepAll_lt ih

private def rep1Mask : ℕ := 27
private def rep2Mask : ℕ := 169
private def rep3Mask : ℕ := 89
private def rep4Mask : ℕ := 78

private lemma maskOf_rep1Grid : maskOf rep1Grid = rep1Mask := by decide
private lemma maskOf_rep2Grid : maskOf rep2Grid = rep2Mask := by decide
private lemma maskOf_rep3Grid : maskOf rep3Grid = rep3Mask := by decide
private lemma maskOf_rep4Grid : maskOf rep4Grid = rep4Mask := by decide

private def class1Masks : List ℕ := iterN 3 stepAll [rep1Mask]
private def class2Masks : List ℕ := iterN 3 stepAll [rep2Mask]
private def class3Masks : List ℕ := iterN 4 stepAll [rep3Mask]
private def class4Masks : List ℕ := iterN 4 stepAll [rep4Mask]

private lemma class1Masks_eq : class1Masks =
    [27, 216, 54, 432, 325, 360, 390, 323, 368, 198, 232, 29, 408, 46, 269, 108, 404, 166, 83,
      202, 306, 195, 45, 389, 51, 353, 153] := by decide

private lemma class2Masks_eq : class2Masks =
    [169, 330, 282, 212, 163, 270, 116, 225, 92, 340, 298, 165, 86, 394, 417, 177, 85, 267] := by
  decide

private lemma class3Masks_eq : class3Masks =
    [89, 201, 178, 402, 23, 39, 184, 312, 329, 105, 420, 308, 263, 135, 480, 464, 337, 305, 226,
      106, 71, 456, 281, 401, 172, 204, 15, 120, 77, 294, 277, 142, 75, 150, 275, 102, 450, 452,
      60, 58, 141, 396, 57, 354, 99, 449, 114, 156, 300, 356, 210, 154, 147, 293] := by decide

private lemma class4Masks_eq : class4Masks =
    [78, 113, 149, 170, 393, 291, 228, 278, 209, 101, 418, 297, 139, 180, 344, 197, 53, 424, 43,
      387, 240, 338, 284, 332, 90, 326, 30] := by decide

private lemma class1Masks_lt : ∀ m ∈ class1Masks, m < 512 := iterN_stepAll_lt rep1Mask (by decide) 3
private lemma class2Masks_lt : ∀ m ∈ class2Masks, m < 512 := iterN_stepAll_lt rep2Mask (by decide) 3
private lemma class3Masks_lt : ∀ m ∈ class3Masks, m < 512 := iterN_stepAll_lt rep3Mask (by decide) 4
private lemma class4Masks_lt : ∀ m ∈ class4Masks, m < 512 := iterN_stepAll_lt rep4Mask (by decide) 4

private def finsetOfMasks (ms : List ℕ) : Finset (Finset (ZMod 3 × ZMod 3)) :=
  (ms.map decodeMask).toFinset

private lemma mem_finsetOfMasks {ms : List ℕ} (hlt : ∀ m ∈ ms, m < 512)
    {S : Finset (ZMod 3 × ZMod 3)} : S ∈ finsetOfMasks ms ↔ maskOf S ∈ ms := by
  simp only [finsetOfMasks, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨m, hm, h⟩ ↦ h ▸ by rwa [maskOf_decodeMask (hlt m hm)],
    fun hS ↦ ⟨maskOf S, hS, decodeMask_maskOf S⟩⟩

public section

/-- The $27$-element Class 1 orbit of $4$-element grid subsets. -/
def class1Grid : Finset (Finset (ZMod 3 × ZMod 3)) := finsetOfMasks class1Masks
/-- The $18$-element Class 2 orbit of $4$-element grid subsets. -/
def class2Grid : Finset (Finset (ZMod 3 × ZMod 3)) := finsetOfMasks class2Masks
/-- The $54$-element Class 3 orbit of $4$-element grid subsets. -/
def class3Grid : Finset (Finset (ZMod 3 × ZMod 3)) := finsetOfMasks class3Masks
/-- The $27$-element Class 4 orbit of $4$-element grid subsets. -/
def class4Grid : Finset (Finset (ZMod 3 × ZMod 3)) := finsetOfMasks class4Masks

end

private lemma mem_class1Grid_iff {S : Finset (ZMod 3 × ZMod 3)} :
    S ∈ class1Grid ↔ maskOf S ∈ class1Masks := mem_finsetOfMasks class1Masks_lt
private lemma mem_class2Grid_iff {S : Finset (ZMod 3 × ZMod 3)} :
    S ∈ class2Grid ↔ maskOf S ∈ class2Masks := mem_finsetOfMasks class2Masks_lt
private lemma mem_class3Grid_iff {S : Finset (ZMod 3 × ZMod 3)} :
    S ∈ class3Grid ↔ maskOf S ∈ class3Masks := mem_finsetOfMasks class3Masks_lt
private lemma mem_class4Grid_iff {S : Finset (ZMod 3 × ZMod 3)} :
    S ∈ class4Grid ↔ maskOf S ∈ class4Masks := mem_finsetOfMasks class4Masks_lt

private def elemNat (x : ℕ) : List ℕ → Bool
  | [] => false | y :: ys => if x == y then true else elemNat x ys

private lemma elemNat_filter_imp {x : ℕ} {p : ℕ → Bool} {xs : List ℕ}
    (h : elemNat x (xs.filter p) = true) : x ∈ xs := by
  have helem : ∀ l : List ℕ, elemNat x l = true → x ∈ l := fun l ↦ by
    induction l with
    | nil => simp [elemNat]
    | cons y ys ih =>
      dsimp [elemNat]; split_ifs with heq
      · simp [beq_iff_eq.mp heq]
      · exact fun h' ↦ List.mem_cons_of_mem y (ih h')
  exact (List.mem_filter.mp (helem _ h)).1

private def elemBucket (ms : List ℕ) : ℕ → Bool :=
  let b0 := ms.filter (fun m ↦ m % 8 == 0); let b1 := ms.filter (fun m ↦ m % 8 == 1)
  let b2 := ms.filter (fun m ↦ m % 8 == 2); let b3 := ms.filter (fun m ↦ m % 8 == 3)
  let b4 := ms.filter (fun m ↦ m % 8 == 4); let b5 := ms.filter (fun m ↦ m % 8 == 5)
  let b6 := ms.filter (fun m ↦ m % 8 == 6); let b7 := ms.filter (fun m ↦ m % 8 == 7)
  fun m ↦ match m % 8 with
    | 0 => elemNat m b0 | 1 => elemNat m b1 | 2 => elemNat m b2 | 3 => elemNat m b3
    | 4 => elemNat m b4 | 5 => elemNat m b5 | 6 => elemNat m b6 | _ => elemNat m b7

private lemma mem_of_elemBucket {ms : List ℕ} {m : ℕ} (h : elemBucket ms m = true) : m ∈ ms := by
  dsimp [elemBucket] at h; split at h <;> exact elemNat_filter_imp h

private def chooseAll (pred : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, acc => pred acc | _ + 1, 0, _, _ => true
  | k + 1, r + 1, p, acc =>
    chooseAll pred k r (2 * p) (acc + p) && chooseAll pred (k + 1) r (2 * p) acc

private lemma chooseAll_spec_aux (pred : ℕ → Bool) (T : Finset (Fin 9)) :
    ∀ r i : ℕ, i + r = 9 →
      chooseAll pred (T.filter fun j : Fin 9 ↦ i ≤ j.val).card r (2 ^ i)
        (∑ j ∈ T.filter (fun j : Fin 9 ↦ j.val < i), 2 ^ j.val) = true →
      pred (∑ j ∈ T, 2 ^ j.val) = true := by
  intro r; induction r with
  | zero =>
    intro i hi h; obtain rfl : i = 9 := by omega
    have hhi : T.filter (fun j : Fin 9 ↦ 9 ≤ j.val) = ∅ := by
      ext j; simp [not_le.mpr j.isLt]
    have hlo : T.filter (fun j : Fin 9 ↦ j.val < 9) = T := by ext j; simp
    rw [hhi, hlo, Finset.card_empty, chooseAll] at h; exact h
  | succ r ih =>
    intro i hi h; have hi9 : i < 9 := by omega
    let j₀ : Fin 9 := ⟨i, hi9⟩
    rcases eq_or_ne (T.filter fun j : Fin 9 ↦ i ≤ j.val).card 0 with hzero | hpos
    · have hemp := Finset.card_eq_zero.mp hzero
      have hlo : T.filter (fun j : Fin 9 ↦ j.val < i) = T := by
        ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hj; by_contra! hle
        have hmem : j ∈ T.filter (fun j : Fin 9 ↦ i ≤ j.val) := Finset.mem_filter.mpr ⟨hj, hle⟩
        rw [hemp] at hmem; simp at hmem
      rw [hzero, hlo, chooseAll] at h; exact h
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rw [hk, chooseAll, Bool.and_eq_true, show 2 * 2 ^ i = 2 ^ (i + 1) by rw [pow_succ]; ring] at h
      have hge_ne : ∀ j : Fin 9, j ≠ j₀ → (i ≤ j.val ↔ i + 1 ≤ j.val) := fun j hj ↦ by
        have : j.val ≠ i := fun hval ↦ hj (Fin.ext hval); omega
      have hlt_ne : ∀ j : Fin 9, j ≠ j₀ → (j.val < i + 1 ↔ j.val < i) := fun j hj ↦ by
        have : j.val ≠ i := fun hval ↦ hj (Fin.ext hval); omega
      by_cases hj₀ : j₀ ∈ T
      · have hins1 : T.filter (fun j : Fin 9 ↦ i ≤ j.val) =
            insert j₀ (T.filter fun j : Fin 9 ↦ i + 1 ≤ j.val) := by
          ext j; by_cases hj : j = j₀
          · subst hj; simp [hj₀, j₀]
          · simp [Finset.mem_filter, Finset.mem_insert, hj, hge_ne j hj]
        have hcard : (T.filter fun j : Fin 9 ↦ i + 1 ≤ j.val).card = k := by
          have hnot : j₀ ∉ T.filter (fun j : Fin 9 ↦ i + 1 ≤ j.val) := by simp [j₀]
          rw [hins1, Finset.card_insert_of_notMem hnot, Nat.succ_eq_add_one] at hk; omega
        have hins2 : T.filter (fun j : Fin 9 ↦ j.val < i + 1) =
            insert j₀ (T.filter fun j : Fin 9 ↦ j.val < i) := by
          ext j; by_cases hj : j = j₀
          · subst hj; simp [hj₀, j₀]
          · simp only [Finset.mem_filter, Finset.mem_insert, hj, false_or, hlt_ne j hj]
        have hsum : (∑ j ∈ T.filter (fun j : Fin 9 ↦ j.val < i + 1), 2 ^ j.val) =
            (∑ j ∈ T.filter (fun j : Fin 9 ↦ j.val < i), 2 ^ j.val) + 2 ^ i := by
          have hnot : j₀ ∉ T.filter (fun j : Fin 9 ↦ j.val < i) := by simp [j₀]
          rw [hins2, Finset.sum_insert hnot, add_comm]
        have h1 := h.1; rw [← hcard, ← hsum] at h1; exact ih (i + 1) (by omega) h1
      · have hfilt1 : T.filter (fun j : Fin 9 ↦ i + 1 ≤ j.val) =
            T.filter (fun j : Fin 9 ↦ i ≤ j.val) := by
          ext j; by_cases hj : j = j₀
          · subst hj; simp [hj₀]
          · simp only [Finset.mem_filter, hge_ne j hj]
        have hfilt2 : T.filter (fun j : Fin 9 ↦ j.val < i + 1) =
            T.filter (fun j : Fin 9 ↦ j.val < i) := by
          ext j; by_cases hj : j = j₀
          · subst hj; simp [hj₀]
          · simp only [Finset.mem_filter, hlt_ne j hj]
        have hcard : (T.filter fun j : Fin 9 ↦ i + 1 ≤ j.val).card = k + 1 := by
          rw [hfilt1]; exact hk
        have h2 := h.2; rw [← hcard, ← hfilt2] at h2; exact ih (i + 1) (by omega) h2

private lemma chooseAll_spec {pred : ℕ → Bool} {S : Finset (ZMod 3 × ZMod 3)} {k : ℕ}
    (hS : S.card = k) (hpred : chooseAll pred k 9 1 0 = true) : pred (maskOf S) = true := by
  let T : Finset (Fin 9) := Finset.univ.filter fun i : Fin 9 ↦ idxToGridPt i.val ∈ S
  have hTcard : T.card = k := by
    rw [← hS]; refine Finset.card_bij (fun i _ ↦ idxToGridPt i.val)
      (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (fun a _ b _ hab ↦ Fin.ext (by
        simpa [gridPtIdx_idxToGridPt a.isLt, gridPtIdx_idxToGridPt b.isLt] using
          congrArg gridPtIdx hab))
      (fun p hp ↦ ⟨⟨gridPtIdx p, gridPtIdx_lt p⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [idxToGridPt_gridPtIdx] using hp⟩,
        idxToGridPt_gridPtIdx p⟩)
  have hmask : maskOf S = ∑ j ∈ T, 2 ^ j.val := by
    rw [maskOf, maskOfFun9_eq_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hmask]
  have hfilt : (T.filter fun j : Fin 9 ↦ 0 ≤ j.val) = T := by ext j; simp
  have hlo : (T.filter fun j : Fin 9 ↦ j.val < 0) = ∅ := by ext j; simp
  exact chooseAll_spec_aux pred T 9 0 (by decide) (by simpa [hfilt, hTcard, hlo] using hpred)

private lemma maskOf_erase_eq_sub {S : Finset (ZMod 3 × ZMod 3)} {k : ℕ} (hk : k < 9)
    (hbit : bitAt (maskOf S) k = true) :
    maskOf (S.erase (idxToGridPt k)) = maskOf S - pow2 k := by
  have hp : idxToGridPt k ∈ S := by
    have h := hbit; rw [← gridPtIdx_idxToGridPt hk, bitAt_maskOf, decide_eq_true_eq] at h; exact h
  let k0 : Fin 9 := ⟨k, hk⟩
  have hsum : maskOf S = 2 ^ k + maskOf (S.erase (idxToGridPt k)) := by
    rw [maskOf, maskOfFun9_eq_sum, maskOf, maskOfFun9_eq_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
    simp only [k0, decide_eq_true_eq, hp, ↓reduceIte, Finset.mem_erase, ne_eq,
      not_true_eq_false, false_and, zero_add]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : idxToGridPt j.val ≠ idxToGridPt k := fun heq ↦
      (Finset.mem_erase.mp hj).1 (Fin.ext (by
        simpa [gridPtIdx_idxToGridPt j.isLt, gridPtIdx_idxToGridPt hk] using
          congrArg gridPtIdx heq))
    simp [hne]
  rw [pow2_eq hk]; omega

private lemma chooseMasks4_mem_classes :
    (let f1 := elemBucket class1Masks; let f2 := elemBucket class2Masks
    let f3 := elemBucket class3Masks; let f4 := elemBucket class4Masks
    chooseAll (fun m ↦ f1 m || f2 m || f3 m || f4 m) 4 9 1 0) = true := by
  rw [class1Masks_eq, class2Masks_eq, class3Masks_eq, class4Masks_eq]; decide

private lemma chooseMasks5_exists_class234 :
    (let f2 := elemBucket class2Masks; let f3 := elemBucket class3Masks
    let f4 := elemBucket class4Masks
    chooseAll (fun m ↦ [0, 1, 2, 3, 4, 5, 6, 7, 8].any fun k ↦
      bitAt m k && (let m' := m - pow2 k; f2 m' || f3 m' || f4 m')) 5 9 1 0) = true := by
  rw [class2Masks_eq, class3Masks_eq, class4Masks_eq]; decide

public section

/-- Every $4$-element subset of $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ belongs
to one of the four symmetry classes. -/
theorem grid4_mem_classes {S : Finset (ZMod 3 × ZMod 3)} (hS : S.card = 4) :
    S ∈ class1Grid ∨ S ∈ class2Grid ∨ S ∈ class3Grid ∨ S ∈ class4Grid := by
  have h := chooseAll_spec hS chooseMasks4_mem_classes
  simp only [Bool.or_eq_true] at h
  rw [mem_class1Grid_iff, mem_class2Grid_iff, mem_class3Grid_iff, mem_class4Grid_iff]
  rcases h with ((h1 | h2) | h3) | h4
  · exact Or.inl (mem_of_elemBucket h1)
  · exact Or.inr (Or.inl (mem_of_elemBucket h2))
  · exact Or.inr (Or.inr (Or.inl (mem_of_elemBucket h3)))
  · exact Or.inr (Or.inr (Or.inr (mem_of_elemBucket h4)))

/-- Every $5$-element subset of $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ contains
a $4$-element subset belonging to Class 2, Class 3, or Class 4. -/
theorem exists_mem_class234_of_card_five {S : Finset (ZMod 3 × ZMod 3)} (hS : S.card = 5) :
    ∃ T ⊆ S, T ∈ class2Grid ∨ T ∈ class3Grid ∨ T ∈ class4Grid := by
  have h := chooseAll_spec hS chooseMasks5_exists_class234
  rw [List.any_eq_true] at h; obtain ⟨k, hkmem, hk⟩ := h
  have hk9 : k < 9 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hkmem; omega
  rw [Bool.and_eq_true] at hk; simp only [Bool.or_eq_true] at hk
  refine ⟨S.erase (idxToGridPt k), Finset.erase_subset _ _, ?_⟩
  rw [mem_class2Grid_iff, mem_class3Grid_iff, mem_class4Grid_iff, maskOf_erase_eq_sub hk9 hk.1]
  rcases hk.2 with (h2 | h3) | h4
  · exact Or.inl (mem_of_elemBucket h2)
  · exact Or.inr (Or.inl (mem_of_elemBucket h3))
  · exact Or.inr (Or.inr (mem_of_elemBucket h4))

end

private def GridStep (S T : Finset (ZMod 3 × ZMod 3)) : Prop :=
  ∃ k : Fin 6, T = S.map (gridTransformEquiv k).toEmbedding

private lemma reflTransGen_of_mem_stepK (rep : Finset (ZMod 3 × ZMod 3)) (k : Fin 6)
    {ms : List ℕ} (hms : ∀ m ∈ ms, m < 512 ∧ Relation.ReflTransGen GridStep rep (decodeMask m)) :
    ∀ m ∈ stepK k.val ms, m < 512 ∧ Relation.ReflTransGen GridStep rep (decodeMask m) := by
  intro m hm; rcases mem_stepK hm with hm | ⟨m₀, hm₀, heq⟩
  · exact hms m hm
  · obtain ⟨hm₀lt, hm₀r⟩ := hms m₀ hm₀
    rw [heq]; refine ⟨maskTransform_lt k.val m₀, ?_⟩
    rw [decodeMask_maskTransform k hm₀lt]; exact Relation.ReflTransGen.tail hm₀r ⟨k, rfl⟩

private lemma reflTransGen_of_mem_iterN_stepAll (rep : Finset (ZMod 3 × ZMod 3)) :
    ∀ n m, m ∈ iterN n stepAll [maskOf rep] →
      m < 512 ∧ Relation.ReflTransGen GridStep rep (decodeMask m) := by
  intro n; induction n with
  | zero =>
    intro m hm; rw [iterN, List.mem_singleton] at hm; subst hm
    exact ⟨maskOf_lt rep, by rw [decodeMask_maskOf]⟩
  | succ n ih =>
    intro m hm; rw [iterN, stepAll] at hm
    have h0 := reflTransGen_of_mem_stepK rep 0 ih; have h1 := reflTransGen_of_mem_stepK rep 1 h0
    have h2 := reflTransGen_of_mem_stepK rep 2 h1; have h3 := reflTransGen_of_mem_stepK rep 3 h2
    have h4 := reflTransGen_of_mem_stepK rep 4 h3
    exact reflTransGen_of_mem_stepK rep 5 h4 m hm

private lemma isGridCoverable_iff_of_reflTransGen {S T : Finset (ZMod 3 × ZMod 3)}
    (h : Relation.ReflTransGen GridStep S T) : IsGridCoverable S ↔ IsGridCoverable T := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨k, rfl⟩; exact ih.trans (isGridCoverable_map_gridTransformEquiv k _).symm

private lemma class1Masks_rep1_inter_nonempty :
    ∀ m ∈ class1Masks, ∃ i ∈ List.range 9, bitAt rep1Mask i && bitAt m i := by
  rw [class1Masks_eq]; decide

private lemma class1Masks_map_symm_mem (k : Fin 6) :
    ∀ m ∈ class1Masks, maskTransformSymm k.val m ∈ class1Masks := by
  rw [class1Masks_eq]; fin_cases k <;> decide

private lemma class1Grid_rep1_inter_nonempty {T : Finset (ZMod 3 × ZMod 3)}
    (hT : T ∈ class1Grid) : (rep1Grid ∩ T).Nonempty := by
  rw [mem_class1Grid_iff] at hT
  obtain ⟨i, hi, hib⟩ := class1Masks_rep1_inter_nonempty (maskOf T) hT
  rw [List.mem_range] at hi; rw [Bool.and_eq_true] at hib
  refine ⟨idxToGridPt i, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · have h1 : bitAt (maskOf rep1Grid) (gridPtIdx (idxToGridPt i)) = true := by
      simpa [maskOf_rep1Grid, gridPtIdx_idxToGridPt hi] using hib.1
    rwa [bitAt_maskOf, decide_eq_true_eq] at h1
  · have h2 : bitAt (maskOf T) (gridPtIdx (idxToGridPt i)) = true := by
      simpa [gridPtIdx_idxToGridPt hi] using hib.2
    rwa [bitAt_maskOf, decide_eq_true_eq] at h2

private lemma class1Grid_map_symm_mem (k : Fin 6) {S : Finset (ZMod 3 × ZMod 3)}
    (hS : S ∈ class1Grid) : S.map (gridTransformEquiv k).symm.toEmbedding ∈ class1Grid := by
  rw [mem_class1Grid_iff] at hS ⊢; rw [maskTransformSymm_maskOf]
  exact class1Masks_map_symm_mem k (maskOf S) hS

private lemma card_finsetOfMasks {ms : List ℕ} (hlt : ∀ m ∈ ms, m < 512)
    (hnodup : ms.Nodup) : (finsetOfMasks ms).card = ms.length := by
  rw [finsetOfMasks, List.toFinset_card_of_nodup
    (hnodup.map_on fun m₁ hm₁ m₂ hm₂ h ↦ by
      have h' := congrArg maskOf h
      rwa [maskOf_decodeMask (hlt m₁ hm₁), maskOf_decodeMask (hlt m₂ hm₂)] at h'),
    List.length_map]

private lemma disjoint_finsetOfMasks {ms₁ ms₂ : List ℕ} (hlt₁ : ∀ m ∈ ms₁, m < 512)
    (hlt₂ : ∀ m ∈ ms₂, m < 512)
    (hdisj : (ms₁.all fun m ↦ !ms₂.contains m) = true) :
    Disjoint (finsetOfMasks ms₁) (finsetOfMasks ms₂) := by
  rw [Finset.disjoint_left]; intro S hS₁ hS₂
  rw [mem_finsetOfMasks hlt₁] at hS₁; rw [mem_finsetOfMasks hlt₂] at hS₂
  rw [List.all_eq_true] at hdisj
  have h := hdisj (maskOf S) hS₁
  simp [hS₂] at h

private lemma not_isGridCoverable_of_iterN {n : ℕ} {rep S : Finset (ZMod 3 × ZMod 3)}
    (hrep : ¬ IsGridCoverable rep) (hS : maskOf S ∈ iterN n stepAll [maskOf rep]) :
    ¬ IsGridCoverable S := by
  have hreach := (reflTransGen_of_mem_iterN_stepAll rep n (maskOf S) hS).2
  rw [decodeMask_maskOf] at hreach; rwa [← isGridCoverable_iff_of_reflTransGen hreach]

public section

/-- Any two subsets in Class 1 share at least one grid point. -/
theorem class1Grid_inter_nonempty {S T : Finset (ZMod 3 × ZMod 3)}
    (hS : S ∈ class1Grid) (hT : T ∈ class1Grid) : (S ∩ T).Nonempty := by
  have hreach : Relation.ReflTransGen GridStep rep1Grid S := by
    rw [mem_class1Grid_iff, class1Masks, ← maskOf_rep1Grid] at hS
    simpa [decodeMask_maskOf] using
      (reflTransGen_of_mem_iterN_stepAll rep1Grid 3 (maskOf S) hS).2
  clear hS
  suffices h : ∀ T ∈ class1Grid, (S ∩ T).Nonempty from h T hT
  induction hreach with
  | refl => exact fun _ hT' ↦ class1Grid_rep1_inter_nonempty hT'
  | tail _ hstep ih =>
    rcases hstep with ⟨k, rfl⟩
    intro T' hT'
    obtain ⟨p, hp⟩ := ih _ (class1Grid_map_symm_mem k hT')
    rw [Finset.mem_inter, Finset.mem_map] at hp; rcases hp with ⟨hpS, q, hqT, hqp⟩
    refine ⟨q, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨p, hpS, ?_⟩, hqT⟩⟩
    change gridTransformEquiv k p = q
    dsimp only [Equiv.coe_toEmbedding] at hqp; rw [← hqp, Equiv.apply_symm_apply]

/-- Class 1 contains $27$ subsets of the $9$-point grid. -/
theorem class1Grid_card : class1Grid.card = 27 := by
  rw [class1Grid, card_finsetOfMasks class1Masks_lt (by rw [class1Masks_eq]; decide),
    class1Masks_eq]; rfl

/-- Class 2 contains $18$ subsets of the $9$-point grid. -/
theorem class2Grid_card : class2Grid.card = 18 := by
  rw [class2Grid, card_finsetOfMasks class2Masks_lt (by rw [class2Masks_eq]; decide),
    class2Masks_eq]; rfl

/-- Class 3 contains $54$ subsets of the $9$-point grid. -/
theorem class3Grid_card : class3Grid.card = 54 := by
  rw [class3Grid, card_finsetOfMasks class3Masks_lt (by rw [class3Masks_eq]; decide),
    class3Masks_eq]; rfl

/-- Class 4 contains $27$ subsets of the $9$-point grid. -/
theorem class4Grid_card : class4Grid.card = 27 := by
  rw [class4Grid, card_finsetOfMasks class4Masks_lt (by rw [class4Masks_eq]; decide),
    class4Masks_eq]; rfl

/-- Class 1 and Class 2 are disjoint. -/
theorem disjoint_class1Grid_class2Grid : Disjoint class1Grid class2Grid :=
  disjoint_finsetOfMasks class1Masks_lt class2Masks_lt
    (by rw [class1Masks_eq, class2Masks_eq]; decide)

/-- Class 1 and Class 3 are disjoint. -/
theorem disjoint_class1Grid_class3Grid : Disjoint class1Grid class3Grid :=
  disjoint_finsetOfMasks class1Masks_lt class3Masks_lt
    (by rw [class1Masks_eq, class3Masks_eq]; decide)

/-- Class 1 and Class 4 are disjoint. -/
theorem disjoint_class1Grid_class4Grid : Disjoint class1Grid class4Grid :=
  disjoint_finsetOfMasks class1Masks_lt class4Masks_lt
    (by rw [class1Masks_eq, class4Masks_eq]; decide)

/-- Class 2 and Class 3 are disjoint. -/
theorem disjoint_class2Grid_class3Grid : Disjoint class2Grid class3Grid :=
  disjoint_finsetOfMasks class2Masks_lt class3Masks_lt
    (by rw [class2Masks_eq, class3Masks_eq]; decide)

/-- Class 2 and Class 4 are disjoint. -/
theorem disjoint_class2Grid_class4Grid : Disjoint class2Grid class4Grid :=
  disjoint_finsetOfMasks class2Masks_lt class4Masks_lt
    (by rw [class2Masks_eq, class4Masks_eq]; decide)

/-- Class 3 and Class 4 are disjoint. -/
theorem disjoint_class3Grid_class4Grid : Disjoint class3Grid class4Grid :=
  disjoint_finsetOfMasks class3Masks_lt class4Masks_lt
    (by rw [class3Masks_eq, class4Masks_eq]; decide)

/-- The Class 1 representative $\{(0, 0), (0, 1), (1, 0), (1, 1)\}$ is coverable by a single
open toric body. -/
theorem isGridCoverable_rep1Grid : IsGridCoverable rep1Grid := by
  refine ⟨![1, -omega3 ^ 2, -omega3 ^ 2], fun j ↦ ?_, fun p hp ↦ ?_⟩
  · fin_cases j <;> simp
  · rw [mem_toricBody_iff_sq]
    have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [rep1Grid_def, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
    · simp only [cInner_fin3, toricPoint_gridPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, star_one, star_omega3,
        mul_one, norm_sq_eq_re_sq_add_im_sq, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
        omega3_sq_re, omega3_sq_im]
      ring_nf; nlinarith [hs3]

/-- Every subset in Class 1 is coverable by a single open toric body. -/
theorem isGridCoverable_of_mem_class1Grid {S : Finset (ZMod 3 × ZMod 3)}
    (hS : S ∈ class1Grid) : IsGridCoverable S := by
  rw [mem_class1Grid_iff, class1Masks, ← maskOf_rep1Grid] at hS
  have hreach := (reflTransGen_of_mem_iterN_stepAll rep1Grid 3 (maskOf S) hS).2
  rw [decodeMask_maskOf] at hreach
  exact (isGridCoverable_iff_of_reflTransGen hreach).mp isGridCoverable_rep1Grid

/-- Non-coverability of the Class 2 representative propagates to every subset in Class 2. -/
theorem not_isGridCoverable_of_mem_class2Grid (hrep : ¬ IsGridCoverable rep2Grid)
    {S : Finset (ZMod 3 × ZMod 3)} (hS : S ∈ class2Grid) : ¬ IsGridCoverable S := by
  rw [mem_class2Grid_iff, class2Masks, ← maskOf_rep2Grid] at hS
  exact not_isGridCoverable_of_iterN hrep hS

/-- Non-coverability of the Class 3 representative propagates to every subset in Class 3. -/
theorem not_isGridCoverable_of_mem_class3Grid (hrep : ¬ IsGridCoverable rep3Grid)
    {S : Finset (ZMod 3 × ZMod 3)} (hS : S ∈ class3Grid) : ¬ IsGridCoverable S := by
  rw [mem_class3Grid_iff, class3Masks, ← maskOf_rep3Grid] at hS
  exact not_isGridCoverable_of_iterN hrep hS

/-- Non-coverability of the Class 4 representative propagates to every subset in Class 4. -/
theorem not_isGridCoverable_of_mem_class4Grid (hrep : ¬ IsGridCoverable rep4Grid)
    {S : Finset (ZMod 3 × ZMod 3)} (hS : S ∈ class4Grid) : ¬ IsGridCoverable S := by
  rw [mem_class4Grid_iff, class4Masks, ← maskOf_rep4Grid] at hS
  exact not_isGridCoverable_of_iterN hrep hS

end

end Papers.arxiv_2602_12868
