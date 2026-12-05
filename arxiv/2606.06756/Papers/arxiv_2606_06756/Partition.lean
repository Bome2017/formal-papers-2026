module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, C. Yalçın Kaya,
   Xuemei Liu, "A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator",
   arXiv:2606.06756, https://arxiv.org/abs/2606.06756. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06756.Regions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Region-by-Region Penalty Intervals and Partition of $\mathbb{R}^2 \times \mathbb{R}_{++}$

Formalization of Lemma 3.2, Remark 3.2, and the interval structure of Table 3 in Section 3.1 of
Regina S. Burachik, C. Yalçın Kaya, and Xuemei Liu,
*A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator*,
`arXiv:2606.06756`.

## Main declarations

* `mem_V1_iff_of_mem_I`--`mem_V9_iff_of_mem_XIII`, `mem_VSet_iff_of_mem_I`--
  `mem_VSet_iff_of_mem_XIII`: exact region-by-region `c`-interval equivalences for $V^1, \dots,
  V^9$ across Regions `I`--`XIII` (Table 3).
* `VSet_pairwise_disjoint`: mutual disjointness of $V^1, \dots, V^9$ (Lemma 3.2).
* `exists_mem_VSet_of_pos`, `existsUnique_mem_VSet_of_pos`: full covering and unique case
  membership on $\mathbb{R}^2 \times \mathbb{R}_{++}$ (Remark 3.2).
* `exampleBC`, `exampleBC_mem_regionSet`: verification of all 13 example boundary conditions
  listed in the third column of Table 3.

## Source correspondence

* Lemma 3.2: `VSet_pairwise_disjoint`.
* Remark 3.2: `exists_mem_VSet_of_pos`, `existsUnique_mem_VSet_of_pos`.
* Table 3: `mem_VSet_iff_of_mem_I`--`mem_VSet_iff_of_mem_XIII`,
  active `mem_V*_iff_of_mem_*` characterizations, `exampleBC`, `exampleBC_mem_regionSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06756

private lemma notMem_regionSet_of_ne {i j : SRegion} (hij : i ≠ j) {r₁ r₂ : ℝ}
    (hi : (r₁, r₂) ∈ regionSet i) : (r₁, r₂) ∉ regionSet j :=
  Set.disjoint_left.mp (regionSet_pairwise_disjoint hij) hi

private lemma fin9_cases {P : Fin 9 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (i : Fin 9) : P i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
    rcases i with ⟨n, hn⟩
    rcases (by omega :
        n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fin.ext_iff] <;> decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ### 1. Table 3 (`table:r1r2Dual`): active intervals and `VSet` characterizations -/

private def isActiveInRegion (R : SRegion) (i : Fin 9) : Bool :=
  match R, i.1 with
  | .I, 0 | .I, 6 | .I, 8 => true
  | .II, 0 | .II, 4 | .II, 8 => true
  | .III, 0 | .III, 4 | .III, 2 | .III, 7 | .III, 8 => true
  | .IV, 2 | .IV, 7 | .IV, 8 => true
  | .V, 3 | .V, 7 | .V, 8 => true
  | .VI, 3 | .VI, 5 | .VI, 8 => true
  | .VII, 3 | .VII, 5 | .VII, 1 | .VII, 6 | .VII, 8 => true
  | .VIII, 1 | .VIII, 6 | .VIII, 8 => true
  | .IX, 0 | .IX, 8 => true | .X, 3 | .X, 8 => true
  | .XI, 6 | .XI, 8 => true | .XII, 7 | .XII, 8 => true | .XIII, 8 => true
  | _, _ => false

private lemma region_ne_of_inactive {R Q : SRegion} {i : Fin 9}
    (hact : isActiveInRegion R i = false) (hmem : isActiveInRegion Q i = true) : R ≠ Q := by
  intro rfl; exact absurd (hact.symm.trans hmem) (by decide)

private lemma notMem_VSet_of_inactive {R : SRegion} {i : Fin 9}
    (hact : isActiveInRegion R i = false) {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet R) (c : ℝ) :
    (r₁, r₂, c) ∉ VSet i := by
  induction i using fin9_cases <;> intro hv
  · rw [VSet_zero, mem_V1_iff] at hv
    rcases hv.1 with hr | hr | hr | hr <;>
      exact notMem_regionSet_of_ne (region_ne_of_inactive hact rfl) h hr
  · rw [VSet_one, mem_V2_iff] at hv
    rcases hv.2 with ⟨hr, _⟩ | ⟨hr, _⟩ <;>
      exact notMem_regionSet_of_ne (region_ne_of_inactive hact rfl) h hr
  · rw [VSet_two, mem_V3_iff] at hv
    rcases hv.2 with ⟨hr, _⟩ | ⟨hr, _⟩ <;>
      exact notMem_regionSet_of_ne (region_ne_of_inactive hact rfl) h hr
  · rw [VSet_three, mem_V4_iff] at hv
    rcases hv.1 with hr | hr | hr | hr <;>
      exact notMem_regionSet_of_ne (region_ne_of_inactive hact rfl) h hr
  · rw [VSet_four, mem_V5_iff] at hv
    rcases hv.2 with ⟨hr, _⟩ | ⟨hr, _⟩ <;>
      exact notMem_regionSet_of_ne (region_ne_of_inactive hact rfl) h hr
  · rw [VSet_five, mem_V6_iff] at hv
    rcases hv.2 with ⟨hr, _⟩ | ⟨hr, _⟩ <;>
      exact notMem_regionSet_of_ne (region_ne_of_inactive hact rfl) h hr
  · rw [VSet_six, mem_V7_iff] at hv
    rcases hv.2 with ⟨hr | hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ <;>
      exact notMem_regionSet_of_ne (region_ne_of_inactive hact rfl) h hr
  · rw [VSet_seven, mem_V8_iff] at hv
    rcases hv.2 with ⟨hr | hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ <;>
      exact notMem_regionSet_of_ne (region_ne_of_inactive hact rfl) h hr
  · cases R <;> exact absurd hact (by decide)

private lemma mem_V9_of_cBar_eq {r₁ r₂ c b : ℝ} (hcbar : cBar r₁ r₂ = b) (hb : 0 < b) :
    (r₁, r₂, c) ∈ V9 ↔ b ≤ c := by
  rw [mem_V9_iff_cBar, hcbar]
  exact ⟨fun ⟨_, hle⟩ ↦ hle, fun hle ↦ ⟨lt_of_lt_of_le hb hle, hle⟩⟩

private lemma mem_V1_of_region {r₁ r₂ c b : ℝ}
    (h : (r₁, r₂) ∈ regionSet .I ∨ (r₁, r₂) ∈ regionSet .II ∨
      (r₁, r₂) ∈ regionSet .III ∨ (r₁, r₂) ∈ regionSet .IX)
    (hb : min ((6 / 5 : ℝ) * r₁) ((2 / 3 : ℝ) * r₂) = b) :
    (r₁, r₂, c) ∈ V1 ↔ 0 < c ∧ c < b := by
  rw [mem_V1_iff, hb]; exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨h, hc⟩⟩

private lemma mem_V4_of_region {r₁ r₂ c b : ℝ}
    (h : (r₁, r₂) ∈ regionSet .V ∨ (r₁, r₂) ∈ regionSet .VI ∨
      (r₁, r₂) ∈ regionSet .VII ∨ (r₁, r₂) ∈ regionSet .X)
    (hb : min (-(6 / 5 : ℝ) * r₁) (-(2 / 3 : ℝ) * r₂) = b) :
    (r₁, r₂, c) ∈ V4 ↔ 0 < c ∧ c < b := by
  rw [mem_V4_iff, hb]; exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨h, hc⟩⟩

private lemma mem_branch2L {S : Set (ℝ × ℝ × ℝ)} {R₁ R₂ : SRegion} {r₁ r₂ c : ℝ} {P₁ P₂ : Prop}
    (hiff : (r₁, r₂, c) ∈ S ↔
      0 < c ∧ (((r₁, r₂) ∈ regionSet R₁ ∧ P₁) ∨ ((r₁, r₂) ∈ regionSet R₂ ∧ P₂)))
    (hne : R₁ ≠ R₂) (h : (r₁, r₂) ∈ regionSet R₁) (hc : P₁ → 0 < c) :
    (r₁, r₂, c) ∈ S ↔ P₁ := by
  rw [hiff]
  refine ⟨?_, fun hp ↦ ⟨hc hp, Or.inl ⟨h, hp⟩⟩⟩
  rintro ⟨_, ⟨_, hp⟩ | ⟨hr, _⟩⟩
  · exact hp
  · exact absurd hr (notMem_regionSet_of_ne hne h)

private lemma mem_branch2R {S : Set (ℝ × ℝ × ℝ)} {R₁ R₂ : SRegion} {r₁ r₂ c : ℝ} {P₁ P₂ : Prop}
    (hiff : (r₁, r₂, c) ∈ S ↔
      0 < c ∧ (((r₁, r₂) ∈ regionSet R₁ ∧ P₁) ∨ ((r₁, r₂) ∈ regionSet R₂ ∧ P₂)))
    (hne : R₂ ≠ R₁) (h : (r₁, r₂) ∈ regionSet R₂) (hc : P₂ → 0 < c) :
    (r₁, r₂, c) ∈ S ↔ P₂ := by
  rw [hiff]
  refine ⟨?_, fun hp ↦ ⟨hc hp, Or.inr ⟨h, hp⟩⟩⟩
  rintro ⟨_, ⟨hr, _⟩ | ⟨_, hp⟩⟩
  · exact absurd hr (notMem_regionSet_of_ne hne h)
  · exact hp

private lemma mem_branch3A {S : Set (ℝ × ℝ × ℝ)} {R A B C D : SRegion} {r₁ r₂ c : ℝ}
    {P₁ P₂ P₃ : Prop}
    (hiff : (r₁, r₂, c) ∈ S ↔ 0 < c ∧
      ((((r₁, r₂) ∈ regionSet A ∨ (r₁, r₂) ∈ regionSet B) ∧ P₁) ∨
        ((r₁, r₂) ∈ regionSet C ∧ P₂) ∨ ((r₁, r₂) ∈ regionSet D ∧ P₃)))
    (hR : (r₁, r₂) ∈ regionSet R) (hAB : (r₁, r₂) ∈ regionSet A ∨ (r₁, r₂) ∈ regionSet B)
    (hC : R ≠ C) (hD : R ≠ D) (hc : P₁ → 0 < c) : (r₁, r₂, c) ∈ S ↔ P₁ := by
  rw [hiff]
  refine ⟨?_, fun hp ↦ ⟨hc hp, Or.inl ⟨hAB, hp⟩⟩⟩
  rintro ⟨_, ⟨_, hp⟩ | ⟨hr, _⟩ | ⟨hr, _⟩⟩
  · exact hp
  · exact absurd hr (notMem_regionSet_of_ne hC hR)
  · exact absurd hr (notMem_regionSet_of_ne hD hR)

private lemma mem_branch3B {S : Set (ℝ × ℝ × ℝ)} {A B C D : SRegion} {r₁ r₂ c : ℝ}
    {P₁ P₂ P₃ : Prop}
    (hiff : (r₁, r₂, c) ∈ S ↔ 0 < c ∧
      ((((r₁, r₂) ∈ regionSet A ∨ (r₁, r₂) ∈ regionSet B) ∧ P₁) ∨
        ((r₁, r₂) ∈ regionSet C ∧ P₂) ∨ ((r₁, r₂) ∈ regionSet D ∧ P₃)))
    (hR : (r₁, r₂) ∈ regionSet C) (hA : C ≠ A) (hB : C ≠ B) (hD : C ≠ D)
    (hc : P₂ → 0 < c) : (r₁, r₂, c) ∈ S ↔ P₂ := by
  rw [hiff]
  refine ⟨?_, fun hp ↦ ⟨hc hp, Or.inr (Or.inl ⟨hR, hp⟩)⟩⟩
  rintro ⟨_, ⟨hr | hr, _⟩ | ⟨_, hp⟩ | ⟨hr, _⟩⟩
  · exact absurd hr (notMem_regionSet_of_ne hA hR)
  · exact absurd hr (notMem_regionSet_of_ne hB hR)
  · exact hp
  · exact absurd hr (notMem_regionSet_of_ne hD hR)

private lemma mem_branch3C {S : Set (ℝ × ℝ × ℝ)} {A B C D : SRegion} {r₁ r₂ c : ℝ}
    {P₁ P₂ P₃ : Prop}
    (hiff : (r₁, r₂, c) ∈ S ↔ 0 < c ∧
      ((((r₁, r₂) ∈ regionSet A ∨ (r₁, r₂) ∈ regionSet B) ∧ P₁) ∨
        ((r₁, r₂) ∈ regionSet C ∧ P₂) ∨ ((r₁, r₂) ∈ regionSet D ∧ P₃)))
    (hR : (r₁, r₂) ∈ regionSet D) (hA : D ≠ A) (hB : D ≠ B) (hC : D ≠ C)
    (hc : P₃ → 0 < c) : (r₁, r₂, c) ∈ S ↔ P₃ := by
  rw [hiff]
  refine ⟨?_, fun hp ↦ ⟨hc hp, Or.inr (Or.inr ⟨hR, hp⟩)⟩⟩
  rintro ⟨_, ⟨hr | hr, _⟩ | ⟨hr, _⟩ | ⟨_, hp⟩⟩
  · exact absurd hr (notMem_regionSet_of_ne hA hR)
  · exact absurd hr (notMem_regionSet_of_ne hB hR)
  · exact absurd hr (notMem_regionSet_of_ne hC hR)
  · exact hp

/-- Active `V1` interval in Region I. -/
theorem mem_V1_iff_of_mem_I {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .I) (c : ℝ) :
    (r₁, r₂, c) ∈ V1 ↔ 0 < c ∧ c < (2 / 3 : ℝ) * r₂ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V1_of_region (Or.inl h) (min_eq_right (by linarith))

/-- Active `V7` interval in Region I. -/
theorem mem_V7_iff_of_mem_I {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .I) (c : ℝ) :
    (r₁, r₂, c) ∈ V7 ↔ (2 / 3 : ℝ) * r₂ ≤ c ∧ c < 12 * r₁ - 6 * r₂ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_branch3B (mem_V7_iff ..) h (by decide) (by decide) (by decide)
    (fun ⟨hlo, _⟩ ↦ by linarith)

/-- Active `V9` interval in Region I. -/
theorem mem_V9_iff_of_mem_I {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .I) (c : ℝ) :
    (r₁, r₂, c) ∈ V9 ↔ 12 * r₁ - 6 * r₂ ≤ c := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V9_of_cBar_eq (cBar_eq_of_mem_I h) (by linarith)

/-- Active `V1` interval in Region II. -/
theorem mem_V1_iff_of_mem_II {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .II) (c : ℝ) :
    (r₁, r₂, c) ∈ V1 ↔ 0 < c ∧ c < (6 / 5 : ℝ) * r₁ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V1_of_region (Or.inr (Or.inl h)) (min_eq_left (by linarith))

/-- Active `V5` interval in Region II. -/
theorem mem_V5_iff_of_mem_II {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .II) (c : ℝ) :
    (r₁, r₂, c) ∈ V5 ↔ (6 / 5 : ℝ) * r₁ ≤ c ∧ c < -6 * r₁ + 4 * r₂ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_branch2L (mem_V5_iff ..) (by decide) h (fun ⟨hlo, _⟩ ↦ by linarith)

/-- Active `V9` interval in Region II. -/
theorem mem_V9_iff_of_mem_II {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .II) (c : ℝ) :
    (r₁, r₂, c) ∈ V9 ↔ -6 * r₁ + 4 * r₂ ≤ c := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V9_of_cBar_eq (cBar_eq_of_mem_II h) (by linarith)

/-- Active `V1` interval in Region III. -/
theorem mem_V1_iff_of_mem_III {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .III) (c : ℝ) :
    (r₁, r₂, c) ∈ V1 ↔ 0 < c ∧ c < (6 / 5 : ℝ) * r₁ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V1_of_region (Or.inr (Or.inr (Or.inl h))) (min_eq_left (by linarith))

/-- Active `V5` interval in Region III. -/
theorem mem_V5_iff_of_mem_III {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .III) (c : ℝ) :
    (r₁, r₂, c) ∈ V5 ↔ (6 / 5 : ℝ) * r₁ ≤ c ∧ c ≤ 6 * r₁ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_branch2R (mem_V5_iff ..) (by decide) h (fun ⟨hlo, _⟩ ↦ by linarith)

/-- Active `V3` interval in Region III. -/
theorem mem_V3_iff_of_mem_III {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .III) (c : ℝ) :
    (r₁, r₂, c) ∈ V3 ↔ 6 * r₁ < c ∧ c < 2 * r₂ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_branch2L (mem_V3_iff ..) (by decide) h (fun ⟨hlo, _⟩ ↦ by linarith)

/-- Active `V8` interval in Region III. -/
theorem mem_V8_iff_of_mem_III {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .III) (c : ℝ) :
    (r₁, r₂, c) ∈ V8 ↔ 2 * r₂ ≤ c ∧ c < -12 * r₁ + 6 * r₂ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_branch3A (mem_V8_iff ..) h (Or.inl h) (by decide) (by decide)
    (fun ⟨hlo, _⟩ ↦ by linarith)

/-- Active `V9` interval in Region III. -/
theorem mem_V9_iff_of_mem_III {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .III) (c : ℝ) :
    (r₁, r₂, c) ∈ V9 ↔ -12 * r₁ + 6 * r₂ ≤ c := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V9_of_cBar_eq (cBar_eq_of_mem_III h) (by linarith)

/-- Active `V3` interval in Region IV. -/
theorem mem_V3_iff_of_mem_IV {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .IV) (c : ℝ) :
    (r₁, r₂, c) ∈ V3 ↔ 0 < c ∧ c < 2 * r₂ :=
  mem_branch2R (mem_V3_iff ..) (by decide) h (fun ⟨hc, _⟩ ↦ hc)

/-- Active `V8` interval in Region IV. -/
theorem mem_V8_iff_of_mem_IV {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .IV) (c : ℝ) :
    (r₁, r₂, c) ∈ V8 ↔ 2 * r₂ ≤ c ∧ c < -12 * r₁ + 6 * r₂ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_branch3A (mem_V8_iff ..) h (Or.inr h) (by decide) (by decide)
    (fun ⟨hlo, _⟩ ↦ by linarith)

/-- Active `V9` interval in Region IV. -/
theorem mem_V9_iff_of_mem_IV {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .IV) (c : ℝ) :
    (r₁, r₂, c) ∈ V9 ↔ -12 * r₁ + 6 * r₂ ≤ c := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V9_of_cBar_eq (cBar_eq_of_mem_IV h) (by linarith)

/-- Active `V4` interval in Region V. -/
theorem mem_V4_iff_of_mem_V {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .V) (c : ℝ) :
    (r₁, r₂, c) ∈ V4 ↔ 0 < c ∧ c < -(2 / 3 : ℝ) * r₂ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V4_of_region (Or.inl h) (min_eq_right (by linarith))

/-- Active `V8` interval in Region V. -/
theorem mem_V8_iff_of_mem_V {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .V) (c : ℝ) :
    (r₁, r₂, c) ∈ V8 ↔ -(2 / 3 : ℝ) * r₂ ≤ c ∧ c < -12 * r₁ + 6 * r₂ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_branch3B (mem_V8_iff ..) h (by decide) (by decide) (by decide)
    (fun ⟨hlo, _⟩ ↦ by linarith)

/-- Active `V9` interval in Region V. -/
theorem mem_V9_iff_of_mem_V {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .V) (c : ℝ) :
    (r₁, r₂, c) ∈ V9 ↔ -12 * r₁ + 6 * r₂ ≤ c := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V9_of_cBar_eq (cBar_eq_of_mem_V h) (by linarith)

/-- Active `V4` interval in Region VI. -/
theorem mem_V4_iff_of_mem_VI {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VI) (c : ℝ) :
    (r₁, r₂, c) ∈ V4 ↔ 0 < c ∧ c < -(6 / 5 : ℝ) * r₁ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V4_of_region (Or.inr (Or.inl h)) (min_eq_left (by linarith))

/-- Active `V6` interval in Region VI. -/
theorem mem_V6_iff_of_mem_VI {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VI) (c : ℝ) :
    (r₁, r₂, c) ∈ V6 ↔ -(6 / 5 : ℝ) * r₁ ≤ c ∧ c < 6 * r₁ - 4 * r₂ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_branch2L (mem_V6_iff ..) (by decide) h (fun ⟨hlo, _⟩ ↦ by linarith)

/-- Active `V9` interval in Region VI. -/
theorem mem_V9_iff_of_mem_VI {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VI) (c : ℝ) :
    (r₁, r₂, c) ∈ V9 ↔ 6 * r₁ - 4 * r₂ ≤ c := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V9_of_cBar_eq (cBar_eq_of_mem_VI h) (by linarith)

/-- Active `V4` interval in Region VII. -/
theorem mem_V4_iff_of_mem_VII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VII) (c : ℝ) :
    (r₁, r₂, c) ∈ V4 ↔ 0 < c ∧ c < -(6 / 5 : ℝ) * r₁ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V4_of_region (Or.inr (Or.inr (Or.inl h))) (min_eq_left (by linarith))

/-- Active `V6` interval in Region VII. -/
theorem mem_V6_iff_of_mem_VII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VII) (c : ℝ) :
    (r₁, r₂, c) ∈ V6 ↔ -(6 / 5 : ℝ) * r₁ ≤ c ∧ c ≤ -6 * r₁ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_branch2R (mem_V6_iff ..) (by decide) h (fun ⟨hlo, _⟩ ↦ by linarith)

/-- Active `V2` interval in Region VII. -/
theorem mem_V2_iff_of_mem_VII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VII) (c : ℝ) :
    (r₁, r₂, c) ∈ V2 ↔ -6 * r₁ < c ∧ c < -2 * r₂ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_branch2L (mem_V2_iff ..) (by decide) h (fun ⟨hlo, _⟩ ↦ by linarith)

/-- Active `V7` interval in Region VII. -/
theorem mem_V7_iff_of_mem_VII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VII) (c : ℝ) :
    (r₁, r₂, c) ∈ V7 ↔ -2 * r₂ ≤ c ∧ c < 12 * r₁ - 6 * r₂ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_branch3A (mem_V7_iff ..) h (Or.inl h) (by decide) (by decide)
    (fun ⟨hlo, _⟩ ↦ by linarith)

/-- Active `V9` interval in Region VII. -/
theorem mem_V9_iff_of_mem_VII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VII) (c : ℝ) :
    (r₁, r₂, c) ∈ V9 ↔ 12 * r₁ - 6 * r₂ ≤ c := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V9_of_cBar_eq (cBar_eq_of_mem_VII h) (by linarith)

/-- Active `V2` interval in Region VIII. -/
theorem mem_V2_iff_of_mem_VIII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VIII) (c : ℝ) :
    (r₁, r₂, c) ∈ V2 ↔ 0 < c ∧ c < -2 * r₂ :=
  mem_branch2R (mem_V2_iff ..) (by decide) h (fun ⟨hc, _⟩ ↦ hc)

/-- Active `V7` interval in Region VIII. -/
theorem mem_V7_iff_of_mem_VIII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VIII) (c : ℝ) :
    (r₁, r₂, c) ∈ V7 ↔ -2 * r₂ ≤ c ∧ c < 12 * r₁ - 6 * r₂ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_branch3A (mem_V7_iff ..) h (Or.inr h) (by decide) (by decide)
    (fun ⟨hlo, _⟩ ↦ by linarith)

/-- Active `V9` interval in Region VIII. -/
theorem mem_V9_iff_of_mem_VIII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VIII) (c : ℝ) :
    (r₁, r₂, c) ∈ V9 ↔ 12 * r₁ - 6 * r₂ ≤ c := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V9_of_cBar_eq (cBar_eq_of_mem_VIII h) (by linarith)

/-- Active `V1` interval in Region IX. -/
theorem mem_V1_iff_of_mem_IX {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .IX) (c : ℝ) :
    (r₁, r₂, c) ∈ V1 ↔ 0 < c ∧ c < (6 / 5 : ℝ) * r₁ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V1_of_region (Or.inr (Or.inr (Or.inr h))) (min_eq_left (by rw [hreg.2]; linarith))

/-- Active `V9` interval in Region IX. -/
theorem mem_V9_iff_of_mem_IX {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .IX) (c : ℝ) :
    (r₁, r₂, c) ∈ V9 ↔ (6 / 5 : ℝ) * r₁ ≤ c := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V9_of_cBar_eq (cBar_eq_of_mem_IX h) (by linarith)

/-- Active `V4` interval in Region X. -/
theorem mem_V4_iff_of_mem_X {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .X) (c : ℝ) :
    (r₁, r₂, c) ∈ V4 ↔ 0 < c ∧ c < -(6 / 5 : ℝ) * r₁ := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V4_of_region (Or.inr (Or.inr (Or.inr h))) (min_eq_left (by rw [hreg.2]; linarith))

/-- Active `V9` interval in Region X. -/
theorem mem_V9_iff_of_mem_X {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .X) (c : ℝ) :
    (r₁, r₂, c) ∈ V9 ↔ -(6 / 5 : ℝ) * r₁ ≤ c := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V9_of_cBar_eq (cBar_eq_of_mem_X h) (by linarith)

/-- Active `V7` interval in Region XI. -/
theorem mem_V7_iff_of_mem_XI {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .XI) (c : ℝ) :
    (r₁, r₂, c) ∈ V7 ↔ 0 < c ∧ c < 12 * r₁ - 6 * r₂ :=
  mem_branch3C (mem_V7_iff ..) h (by decide) (by decide) (by decide) (fun ⟨hc, _⟩ ↦ hc)

/-- Active `V9` interval in Region XI. -/
theorem mem_V9_iff_of_mem_XI {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .XI) (c : ℝ) :
    (r₁, r₂, c) ∈ V9 ↔ 12 * r₁ - 6 * r₂ ≤ c := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V9_of_cBar_eq (cBar_eq_of_mem_XI h) (by linarith)

/-- Active `V8` interval in Region XII. -/
theorem mem_V8_iff_of_mem_XII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .XII) (c : ℝ) :
    (r₁, r₂, c) ∈ V8 ↔ 0 < c ∧ c < -12 * r₁ + 6 * r₂ :=
  mem_branch3C (mem_V8_iff ..) h (by decide) (by decide) (by decide) (fun ⟨hc, _⟩ ↦ hc)

/-- Active `V9` interval in Region XII. -/
theorem mem_V9_iff_of_mem_XII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .XII) (c : ℝ) :
    (r₁, r₂, c) ∈ V9 ↔ -12 * r₁ + 6 * r₂ ≤ c := by
  have hreg := h; simp only [mem_regionSet_iff] at hreg
  exact mem_V9_of_cBar_eq (cBar_eq_of_mem_XII h) (by linarith)

/-- Active `V9` interval in Region XIII. -/
theorem mem_V9_iff_of_mem_XIII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .XIII) (c : ℝ) :
    (r₁, r₂, c) ∈ V9 ↔ 0 < c := by
  rw [mem_V9_iff_cBar, cBar_eq_of_mem_XIII h]
  exact ⟨fun ⟨hc, _⟩ ↦ hc, fun hc ↦ ⟨hc, hc.le⟩⟩

/-- Table 3 characterization for Region I: `V1`, `V7`, `V9` partition $(0, +\infty)$. -/
theorem mem_VSet_iff_of_mem_I {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .I) (i : Fin 9) (c : ℝ) :
    (r₁, r₂, c) ∈ VSet i ↔ match i with
      | 0 => 0 < c ∧ c < (2 / 3 : ℝ) * r₂
      | 6 => (2 / 3 : ℝ) * r₂ ≤ c ∧ c < 12 * r₁ - 6 * r₂
      | 8 => 12 * r₁ - 6 * r₂ ≤ c | _ => False := by
  induction i using fin9_cases
  · rw [VSet_zero]; exact mem_V1_iff_of_mem_I h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_six]; exact mem_V7_iff_of_mem_I h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_eight]; exact mem_V9_iff_of_mem_I h c

/-- Table 3 characterization for Region II: `V1`, `V5`, `V9` partition $(0, +\infty)$. -/
theorem mem_VSet_iff_of_mem_II {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .II) (i : Fin 9) (c : ℝ) :
    (r₁, r₂, c) ∈ VSet i ↔ match i with
      | 0 => 0 < c ∧ c < (6 / 5 : ℝ) * r₁
      | 4 => (6 / 5 : ℝ) * r₁ ≤ c ∧ c < -6 * r₁ + 4 * r₂
      | 8 => -6 * r₁ + 4 * r₂ ≤ c | _ => False := by
  induction i using fin9_cases
  · rw [VSet_zero]; exact mem_V1_iff_of_mem_II h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_four]; exact mem_V5_iff_of_mem_II h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_eight]; exact mem_V9_iff_of_mem_II h c

/-- Table 3 characterization for Region III: `V1`, `V5`, `V3`, `V8`, `V9` partition
$(0, +\infty)$. -/
theorem mem_VSet_iff_of_mem_III {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .III) (i : Fin 9)
    (c : ℝ) :
    (r₁, r₂, c) ∈ VSet i ↔ match i with
      | 0 => 0 < c ∧ c < (6 / 5 : ℝ) * r₁
      | 4 => (6 / 5 : ℝ) * r₁ ≤ c ∧ c ≤ 6 * r₁
      | 2 => 6 * r₁ < c ∧ c < 2 * r₂
      | 7 => 2 * r₂ ≤ c ∧ c < -12 * r₁ + 6 * r₂
      | 8 => -12 * r₁ + 6 * r₂ ≤ c | _ => False := by
  induction i using fin9_cases
  · rw [VSet_zero]; exact mem_V1_iff_of_mem_III h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_two]; exact mem_V3_iff_of_mem_III h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_four]; exact mem_V5_iff_of_mem_III h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_seven]; exact mem_V8_iff_of_mem_III h c
  · rw [VSet_eight]; exact mem_V9_iff_of_mem_III h c

/-- Table 3 characterization for Region IV: `V3`, `V8`, `V9` partition $(0, +\infty)$. -/
theorem mem_VSet_iff_of_mem_IV {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .IV) (i : Fin 9) (c : ℝ) :
    (r₁, r₂, c) ∈ VSet i ↔ match i with
      | 2 => 0 < c ∧ c < 2 * r₂
      | 7 => 2 * r₂ ≤ c ∧ c < -12 * r₁ + 6 * r₂
      | 8 => -12 * r₁ + 6 * r₂ ≤ c | _ => False := by
  induction i using fin9_cases
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_two]; exact mem_V3_iff_of_mem_IV h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_seven]; exact mem_V8_iff_of_mem_IV h c
  · rw [VSet_eight]; exact mem_V9_iff_of_mem_IV h c

/-- Table 3 characterization for Region V: `V4`, `V8`, `V9` partition $(0, +\infty)$. -/
theorem mem_VSet_iff_of_mem_V {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .V) (i : Fin 9) (c : ℝ) :
    (r₁, r₂, c) ∈ VSet i ↔ match i with
      | 3 => 0 < c ∧ c < -(2 / 3 : ℝ) * r₂
      | 7 => -(2 / 3 : ℝ) * r₂ ≤ c ∧ c < -12 * r₁ + 6 * r₂
      | 8 => -12 * r₁ + 6 * r₂ ≤ c | _ => False := by
  induction i using fin9_cases
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_three]; exact mem_V4_iff_of_mem_V h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_seven]; exact mem_V8_iff_of_mem_V h c
  · rw [VSet_eight]; exact mem_V9_iff_of_mem_V h c

/-- Table 3 characterization for Region VI: `V4`, `V6`, `V9` partition $(0, +\infty)$. -/
theorem mem_VSet_iff_of_mem_VI {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VI) (i : Fin 9) (c : ℝ) :
    (r₁, r₂, c) ∈ VSet i ↔ match i with
      | 3 => 0 < c ∧ c < -(6 / 5 : ℝ) * r₁
      | 5 => -(6 / 5 : ℝ) * r₁ ≤ c ∧ c < 6 * r₁ - 4 * r₂
      | 8 => 6 * r₁ - 4 * r₂ ≤ c | _ => False := by
  induction i using fin9_cases
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_three]; exact mem_V4_iff_of_mem_VI h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_five]; exact mem_V6_iff_of_mem_VI h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_eight]; exact mem_V9_iff_of_mem_VI h c

/-- Table 3 characterization for Region VII: `V4`, `V6`, `V2`, `V7`, `V9` partition
$(0, +\infty)$. -/
theorem mem_VSet_iff_of_mem_VII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VII) (i : Fin 9)
    (c : ℝ) :
    (r₁, r₂, c) ∈ VSet i ↔ match i with
      | 3 => 0 < c ∧ c < -(6 / 5 : ℝ) * r₁
      | 5 => -(6 / 5 : ℝ) * r₁ ≤ c ∧ c ≤ -6 * r₁
      | 1 => -6 * r₁ < c ∧ c < -2 * r₂
      | 6 => -2 * r₂ ≤ c ∧ c < 12 * r₁ - 6 * r₂
      | 8 => 12 * r₁ - 6 * r₂ ≤ c | _ => False := by
  induction i using fin9_cases
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_one]; exact mem_V2_iff_of_mem_VII h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_three]; exact mem_V4_iff_of_mem_VII h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_five]; exact mem_V6_iff_of_mem_VII h c
  · rw [VSet_six]; exact mem_V7_iff_of_mem_VII h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_eight]; exact mem_V9_iff_of_mem_VII h c

/-- Table 3 characterization for Region VIII: `V2`, `V7`, `V9` partition $(0, +\infty)$. -/
theorem mem_VSet_iff_of_mem_VIII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VIII) (i : Fin 9)
    (c : ℝ) :
    (r₁, r₂, c) ∈ VSet i ↔ match i with
      | 1 => 0 < c ∧ c < -2 * r₂
      | 6 => -2 * r₂ ≤ c ∧ c < 12 * r₁ - 6 * r₂
      | 8 => 12 * r₁ - 6 * r₂ ≤ c | _ => False := by
  induction i using fin9_cases
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_one]; exact mem_V2_iff_of_mem_VIII h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_six]; exact mem_V7_iff_of_mem_VIII h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_eight]; exact mem_V9_iff_of_mem_VIII h c

/-- Table 3 characterization for Region IX: `V1`, `V9` partition $(0, +\infty)$. -/
theorem mem_VSet_iff_of_mem_IX {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .IX) (i : Fin 9) (c : ℝ) :
    (r₁, r₂, c) ∈ VSet i ↔ match i with
      | 0 => 0 < c ∧ c < (6 / 5 : ℝ) * r₁ | 8 => (6 / 5 : ℝ) * r₁ ≤ c | _ => False := by
  induction i using fin9_cases
  · rw [VSet_zero]; exact mem_V1_iff_of_mem_IX h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_eight]; exact mem_V9_iff_of_mem_IX h c

/-- Table 3 characterization for Region X: `V4`, `V9` partition $(0, +\infty)$. -/
theorem mem_VSet_iff_of_mem_X {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .X) (i : Fin 9) (c : ℝ) :
    (r₁, r₂, c) ∈ VSet i ↔ match i with
      | 3 => 0 < c ∧ c < -(6 / 5 : ℝ) * r₁ | 8 => -(6 / 5 : ℝ) * r₁ ≤ c | _ => False := by
  induction i using fin9_cases
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_three]; exact mem_V4_iff_of_mem_X h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_eight]; exact mem_V9_iff_of_mem_X h c

/-- Table 3 characterization for Region XI: `V7`, `V9` partition $(0, +\infty)$. -/
theorem mem_VSet_iff_of_mem_XI {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .XI) (i : Fin 9) (c : ℝ) :
    (r₁, r₂, c) ∈ VSet i ↔ match i with
      | 6 => 0 < c ∧ c < 12 * r₁ - 6 * r₂ | 8 => 12 * r₁ - 6 * r₂ ≤ c | _ => False := by
  induction i using fin9_cases
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_six]; exact mem_V7_iff_of_mem_XI h c
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_eight]; exact mem_V9_iff_of_mem_XI h c

/-- Table 3 characterization for Region XII: `V8`, `V9` partition $(0, +\infty)$. -/
theorem mem_VSet_iff_of_mem_XII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .XII) (i : Fin 9)
    (c : ℝ) :
    (r₁, r₂, c) ∈ VSet i ↔ match i with
      | 7 => 0 < c ∧ c < -12 * r₁ + 6 * r₂ | 8 => -12 * r₁ + 6 * r₂ ≤ c | _ => False := by
  induction i using fin9_cases
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_seven]; exact mem_V8_iff_of_mem_XII h c
  · rw [VSet_eight]; exact mem_V9_iff_of_mem_XII h c

/-- Table 3 characterization for Region XIII: all $c > 0$ belong to `V9`. -/
theorem mem_VSet_iff_of_mem_XIII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .XIII) (i : Fin 9)
    (c : ℝ) :
    (r₁, r₂, c) ∈ VSet i ↔ match i with | 8 => 0 < c | _ => False := by
  induction i using fin9_cases
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · exact iff_false_intro (notMem_VSet_of_inactive rfl h c)
  · rw [VSet_eight]; exact mem_V9_iff_of_mem_XIII h c

/-! ### 2. Disjointness (Lemma 3.2), covering, uniqueness (Remark 3.2), and example B.C. -/

/-- **Lemma 3.2**: the nine parameter-penalty sets $V^1, \dots, V^9$
are mutually disjoint. -/
theorem VSet_pairwise_disjoint {i j : Fin 9} (hij : i ≠ j) :
    Disjoint (VSet i) (VSet j) := by
  rw [Set.disjoint_left]
  rintro ⟨r₁, r₂, c⟩ hi hj
  obtain ⟨R, hR, _⟩ := existsUnique_regionSet r₁ r₂
  cases R <;>
    [rw [mem_VSet_iff_of_mem_I hR] at hi hj;
     rw [mem_VSet_iff_of_mem_II hR] at hi hj;
     rw [mem_VSet_iff_of_mem_III hR] at hi hj;
     rw [mem_VSet_iff_of_mem_IV hR] at hi hj;
     rw [mem_VSet_iff_of_mem_V hR] at hi hj;
     rw [mem_VSet_iff_of_mem_VI hR] at hi hj;
     rw [mem_VSet_iff_of_mem_VII hR] at hi hj;
     rw [mem_VSet_iff_of_mem_VIII hR] at hi hj;
     rw [mem_VSet_iff_of_mem_IX hR] at hi hj;
     rw [mem_VSet_iff_of_mem_X hR] at hi hj;
     rw [mem_VSet_iff_of_mem_XI hR] at hi hj;
     rw [mem_VSet_iff_of_mem_XII hR] at hi hj;
     rw [mem_VSet_iff_of_mem_XIII hR] at hi hj]
  all_goals
    simp only [mem_regionSet_iff] at hR
    induction i using fin9_cases <;> induction j using fin9_cases <;>
      first | exact hij rfl | exact False.elim hi | exact False.elim hj |
        (simp only [Fin.isValue] at hi hj; linarith)

/-- Full covering of $\mathbb{R}^2 \times \mathbb{R}_{++}$: for every $(r_1, r_2) \in \mathbb{R}^2$
and $c > 0$, there exists $i \in \{0, \dots, 8\}$ such that $(r_1, r_2, c) \in V^{i+1}$. -/
theorem exists_mem_VSet_of_pos {r₁ r₂ c : ℝ} (hc : 0 < c) : ∃ i : Fin 9, (r₁, r₂, c) ∈ VSet i := by
  obtain ⟨R, hR, _⟩ := existsUnique_regionSet r₁ r₂
  cases R
  · rcases lt_or_ge c ((2 / 3 : ℝ) * r₂) with h1 | h1
    · exact ⟨0, (mem_VSet_iff_of_mem_I hR 0 c).mpr ⟨hc, h1⟩⟩
    · rcases lt_or_ge c (12 * r₁ - 6 * r₂) with h2 | h2
      · exact ⟨6, (mem_VSet_iff_of_mem_I hR 6 c).mpr ⟨h1, h2⟩⟩
      · exact ⟨8, (mem_VSet_iff_of_mem_I hR 8 c).mpr h2⟩
  · rcases lt_or_ge c ((6 / 5 : ℝ) * r₁) with h1 | h1
    · exact ⟨0, (mem_VSet_iff_of_mem_II hR 0 c).mpr ⟨hc, h1⟩⟩
    · rcases lt_or_ge c (-6 * r₁ + 4 * r₂) with h2 | h2
      · exact ⟨4, (mem_VSet_iff_of_mem_II hR 4 c).mpr ⟨h1, h2⟩⟩
      · exact ⟨8, (mem_VSet_iff_of_mem_II hR 8 c).mpr h2⟩
  · rcases lt_or_ge c ((6 / 5 : ℝ) * r₁) with h1 | h1
    · exact ⟨0, (mem_VSet_iff_of_mem_III hR 0 c).mpr ⟨hc, h1⟩⟩
    · rcases le_or_gt c (6 * r₁) with h2 | h2
      · exact ⟨4, (mem_VSet_iff_of_mem_III hR 4 c).mpr ⟨h1, h2⟩⟩
      · rcases lt_or_ge c (2 * r₂) with h3 | h3
        · exact ⟨2, (mem_VSet_iff_of_mem_III hR 2 c).mpr ⟨h2, h3⟩⟩
        · rcases lt_or_ge c (-12 * r₁ + 6 * r₂) with h4 | h4
          · exact ⟨7, (mem_VSet_iff_of_mem_III hR 7 c).mpr ⟨h3, h4⟩⟩
          · exact ⟨8, (mem_VSet_iff_of_mem_III hR 8 c).mpr h4⟩
  · rcases lt_or_ge c (2 * r₂) with h1 | h1
    · exact ⟨2, (mem_VSet_iff_of_mem_IV hR 2 c).mpr ⟨hc, h1⟩⟩
    · rcases lt_or_ge c (-12 * r₁ + 6 * r₂) with h2 | h2
      · exact ⟨7, (mem_VSet_iff_of_mem_IV hR 7 c).mpr ⟨h1, h2⟩⟩
      · exact ⟨8, (mem_VSet_iff_of_mem_IV hR 8 c).mpr h2⟩
  · rcases lt_or_ge c (-(2 / 3 : ℝ) * r₂) with h1 | h1
    · exact ⟨3, (mem_VSet_iff_of_mem_V hR 3 c).mpr ⟨hc, h1⟩⟩
    · rcases lt_or_ge c (-12 * r₁ + 6 * r₂) with h2 | h2
      · exact ⟨7, (mem_VSet_iff_of_mem_V hR 7 c).mpr ⟨h1, h2⟩⟩
      · exact ⟨8, (mem_VSet_iff_of_mem_V hR 8 c).mpr h2⟩
  · rcases lt_or_ge c (-(6 / 5 : ℝ) * r₁) with h1 | h1
    · exact ⟨3, (mem_VSet_iff_of_mem_VI hR 3 c).mpr ⟨hc, h1⟩⟩
    · rcases lt_or_ge c (6 * r₁ - 4 * r₂) with h2 | h2
      · exact ⟨5, (mem_VSet_iff_of_mem_VI hR 5 c).mpr ⟨h1, h2⟩⟩
      · exact ⟨8, (mem_VSet_iff_of_mem_VI hR 8 c).mpr h2⟩
  · rcases lt_or_ge c (-(6 / 5 : ℝ) * r₁) with h1 | h1
    · exact ⟨3, (mem_VSet_iff_of_mem_VII hR 3 c).mpr ⟨hc, h1⟩⟩
    · rcases le_or_gt c (-6 * r₁) with h2 | h2
      · exact ⟨5, (mem_VSet_iff_of_mem_VII hR 5 c).mpr ⟨h1, h2⟩⟩
      · rcases lt_or_ge c (-2 * r₂) with h3 | h3
        · exact ⟨1, (mem_VSet_iff_of_mem_VII hR 1 c).mpr ⟨h2, h3⟩⟩
        · rcases lt_or_ge c (12 * r₁ - 6 * r₂) with h4 | h4
          · exact ⟨6, (mem_VSet_iff_of_mem_VII hR 6 c).mpr ⟨h3, h4⟩⟩
          · exact ⟨8, (mem_VSet_iff_of_mem_VII hR 8 c).mpr h4⟩
  · rcases lt_or_ge c (-2 * r₂) with h1 | h1
    · exact ⟨1, (mem_VSet_iff_of_mem_VIII hR 1 c).mpr ⟨hc, h1⟩⟩
    · rcases lt_or_ge c (12 * r₁ - 6 * r₂) with h2 | h2
      · exact ⟨6, (mem_VSet_iff_of_mem_VIII hR 6 c).mpr ⟨h1, h2⟩⟩
      · exact ⟨8, (mem_VSet_iff_of_mem_VIII hR 8 c).mpr h2⟩
  · rcases lt_or_ge c ((6 / 5 : ℝ) * r₁) with h1 | h1
    · exact ⟨0, (mem_VSet_iff_of_mem_IX hR 0 c).mpr ⟨hc, h1⟩⟩
    · exact ⟨8, (mem_VSet_iff_of_mem_IX hR 8 c).mpr h1⟩
  · rcases lt_or_ge c (-(6 / 5 : ℝ) * r₁) with h1 | h1
    · exact ⟨3, (mem_VSet_iff_of_mem_X hR 3 c).mpr ⟨hc, h1⟩⟩
    · exact ⟨8, (mem_VSet_iff_of_mem_X hR 8 c).mpr h1⟩
  · rcases lt_or_ge c (12 * r₁ - 6 * r₂) with h1 | h1
    · exact ⟨6, (mem_VSet_iff_of_mem_XI hR 6 c).mpr ⟨hc, h1⟩⟩
    · exact ⟨8, (mem_VSet_iff_of_mem_XI hR 8 c).mpr h1⟩
  · rcases lt_or_ge c (-12 * r₁ + 6 * r₂) with h1 | h1
    · exact ⟨7, (mem_VSet_iff_of_mem_XII hR 7 c).mpr ⟨hc, h1⟩⟩
    · exact ⟨8, (mem_VSet_iff_of_mem_XII hR 8 c).mpr h1⟩
  · exact ⟨8, (mem_VSet_iff_of_mem_XIII hR 8 c).mpr hc⟩

/-- **Remark 3.2**: for every $(r_1, r_2) \in \mathbb{R}^2$ and every $c > 0$, there exists a
unique $i \in \{0, \dots, 8\}$ such that $(r_1, r_2, c) \in V^{i+1}$. -/
theorem existsUnique_mem_VSet_of_pos {r₁ r₂ c : ℝ} (hc : 0 < c) :
    ∃! i : Fin 9, (r₁, r₂, c) ∈ VSet i := by
  obtain ⟨i, hi⟩ := exists_mem_VSet_of_pos hc
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (VSet_pairwise_disjoint hne) hj hi

/-- Example boundary conditions `(s₀, s_f, v₀, v_f)` listed in the third column of Table 3 for
each of Regions `I`--`XIII`. -/
noncomputable def exampleBC : SRegion → ℝ × ℝ × ℝ × ℝ
  | .I => (0, 0, 1, 0) | .II => (0, 1, 2, -(1 / 2 : ℝ)) | .III => (0, 3, 4, 0)
  | .IV => (0, 2, 1, 0) | .V => (0, 1, 0, 1) | .VI => (0, 5, 0, 12)
  | .VII => (0, 1, 0, 5) | .VIII => (1, 0, 0, 1) | .IX => (0, 0, 5, -4)
  | .X => (0, 1, 0, (9 / 5 : ℝ)) | .XI => (1, 0, 0, 0) | .XII => (0, 1, 0, 0)
  | .XIII => (0, 0, 0, 0)

/-- Definitional formula for `exampleBC`. -/
theorem exampleBC_def :
    exampleBC = fun j : SRegion ↦ match j with
      | .I => (0, 0, 1, 0) | .II => (0, 1, 2, -(1 / 2 : ℝ)) | .III => (0, 3, 4, 0)
      | .IV => (0, 2, 1, 0) | .V => (0, 1, 0, 1) | .VI => (0, 5, 0, 12)
      | .VII => (0, 1, 0, 5) | .VIII => (1, 0, 0, 1) | .IX => (0, 0, 5, -4)
      | .X => (0, 1, 0, (9 / 5 : ℝ)) | .XI => (1, 0, 0, 0) | .XII => (0, 1, 0, 0)
      | .XIII => (0, 0, 0, 0) := by
  funext j; cases j <;> rfl

/-- Every example boundary condition `(s₀, s_f, v₀, v_f) = exampleBC j` in Table 3 produces
`(r₁, r₂) = (v₀ + s₀ - s_f, v₀ - v_f)` in `regionSet j`. -/
theorem exampleBC_mem_regionSet (j : SRegion) :
    let (s₀, s_f, v₀, v_f) := exampleBC j
    (v₀ + s₀ - s_f, v₀ - v_f) ∈ regionSet j := by
  cases j <;> simp only [exampleBC, mem_regionSet_iff] <;> norm_num

end Papers.arxiv_2606_06756
