module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Hamidreza Amini Khorasgani,
Hemanta K. Maji, and Hai H. Nguyen, "Solving polynomial inequalities over spaces of convex sets and
applications", arXiv:2608.07794 (v1), https://arxiv.org/abs/2608.07794v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2608_07794.SetAlgebra
public import Papers.arxiv_2608_07794.WitnessTrees

import Papers.arxiv_2608_07794.GoodClosure

/-!
# Immediate Simplices, Immediate Gridded Witness Trees, and Projection Grids

Formalizes open convex hulls, one-dimensional immediate grid simplices, node immediacy, immediate
gridded witness trees, and canonical coordinate projection grids:

1. **Open convex hulls and one-dimensional immediate simplices**: `Lamination.openConvHull`,
   agreement with `intrinsicInterior ℝ (convexHull ℝ σ)` on finite-dimensional normed spaces,
   affinely independent grid simplices `Lamination.Decomp.IsGridSimplex`, existence and uniqueness
   of the minimal bracketing simplex `Lamination.Decomp.immediateSimplex` when
   $\dim_{\mathbb{R}} W_i = 1$, singleton vs. two-point cardinality dichotomy, and bracketing
   inclusion into surrounding grid simplices.
2. **$i$-immediate nodes and $(\Pi, \mathcal{G})$-gridded immediate witness trees**: node-level
   immediacy `Lamination.Decomp.IsNodeImmediate`, bijection equivalence
   `Lamination.Decomp.isNodeImmediate_iff_bijective`, recursive and depth-indexed immediate gridded
   predicates `Lamination.Decomp.IsImmediateGridded` and
   `Lamination.Decomp.IsImmediateGriddedWitnessTreeFor`, and the canonical coordinate projection
   grid `Lamination.Decomp.projGrid`.

## Main declarations

- `Lamination.openConvHull`, `Lamination.openConvHull_eq_intrinsicInterior_convexHull`
- `Lamination.Decomp.IsGridSimplex`, `Lamination.Decomp.existsUnique_immediateSimplex`,
  `Lamination.Decomp.immediateSimplex`, `Lamination.Decomp.immediateSimplex_spec`,
  `Lamination.Decomp.immediateSimplex_eq_of_minimal`,
  `Lamination.Decomp.immediateSimplex_eq_singleton_of_mem`,
  `Lamination.Decomp.card_immediateSimplex_eq_two_of_notMem`,
  `Lamination.Decomp.immediateSimplex_subset_convexHull`
- `Lamination.Decomp.IsNodeImmediate`, `Lamination.Decomp.isNodeImmediate_iff_bijective`,
  `Lamination.Decomp.IsImmediateGridded`, `Lamination.Decomp.isImmediateGridded_iff_nodesAtDepth`,
  `Lamination.Decomp.IsImmediateGriddedWitnessTreeFor`, `Lamination.Decomp.projGrid`

## Source correspondence

- `arxiv-laminar.tex` (`arXiv:2608.07794v1`, Subsection
  `\label{subsec:existence-of-grid}`, lines 1120–1189):
  - `\label{not:immediate}`: `Lamination.openConvHull`,
    `Lamination.openConvHull_eq_intrinsicInterior_convexHull`, `Lamination.Decomp.IsGridSimplex`,
    `Lamination.Decomp.existsUnique_immediateSimplex`, `Lamination.Decomp.immediateSimplex`,
    `Lamination.Decomp.immediateSimplex_spec`.
  - `\label{rem:immediate}`: `Lamination.Decomp.immediateSimplex_eq_singleton_of_mem`,
    `Lamination.Decomp.card_immediateSimplex_eq_two_of_notMem`,
    `Lamination.Decomp.immediateSimplex_subset_convexHull`.
  - Unlabelled definitions ($i$-immediate and $(\Pi, \mathcal{G})$-gridded immediate witness trees,
    lines 1154–1189): `Lamination.Decomp.IsNodeImmediate`,
    `Lamination.Decomp.isNodeImmediate_iff_bijective`, `Lamination.Decomp.IsImmediateGridded`,
    `Lamination.Decomp.isImmediateGridded_iff_nodesAtDepth`,
    `Lamination.Decomp.IsImmediateGriddedWitnessTreeFor`, `Lamination.Decomp.projGrid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07794
open Set Finset

namespace Lamination

/-! ### 1. Open Simplices and One-Dimensional Immediate Simplices -/

section OpenConvHull

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The open convex hull $\mathrm{conv}^\circ(\sigma)$ of a finite point set $\sigma \subseteq V$,
defined as the positive geometric join of the singletons $\{x\}$ for $x \in \sigma$. -/
def openConvHull (σ : Finset V) : Set V :=
  Convex.finsetPosGeomJoin σ (fun x ↦ ({x} : Set V))

theorem openConvHull_def (σ : Finset V) :
    openConvHull σ = Convex.finsetPosGeomJoin σ (fun x ↦ ({x} : Set V)) := by rfl

@[simp, grind =]
theorem mem_openConvHull_iff {σ : Finset V} {w : V} :
    w ∈ openConvHull σ ↔
      σ.Nonempty ∧ ∃ α : V → ℝ, (∀ x ∈ σ, 0 < α x) ∧ ∑ x ∈ σ, α x = 1 ∧ ∑ x ∈ σ, α x • x = w := by
  rw [openConvHull_def, Convex.mem_finsetPosGeomJoin_iff]
  refine and_congr_right fun _ ↦ exists_congr fun α ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨a, ha, hx⟩ ↦ hx ▸ Finset.sum_congr rfl fun x hxσ ↦ by
      rw [mem_singleton_iff.mp (ha x hxσ)], fun hx ↦ ⟨id, fun _ _ ↦ rfl, hx⟩⟩

@[simp]
theorem openConvHull_empty : openConvHull (∅ : Finset V) = ∅ := by
  rw [openConvHull_def, Convex.finsetPosGeomJoin_empty]

@[simp]
theorem openConvHull_singleton (x : V) : openConvHull ({x} : Finset V) = {x} := by
  rw [openConvHull_def, Convex.finsetPosGeomJoin_singleton]

/-- Every open convex hull $\mathrm{conv}^\circ(\sigma)$ is contained in $\mathrm{conv}(\sigma)$. -/
theorem openConvHull_subset_convexHull (σ : Finset V) :
    openConvHull σ ⊆ convexHull ℝ (σ : Set V) := by
  intro w hw
  obtain ⟨-, α, hpos, hsum1, rfl⟩ := mem_openConvHull_iff.mp hw
  exact Finset.mem_convexHull'.mpr ⟨α, fun x hx ↦ (hpos x hx).le, hsum1, rfl⟩

end OpenConvHull

section OpenConvHullNormed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- For any nonempty finite set $\sigma \subseteq V$ in a finite-dimensional real normed space,
`openConvHull σ` coincides with the relative interior `intrinsicInterior ℝ (convexHull ℝ σ)`. -/
theorem openConvHull_eq_intrinsicInterior_convexHull {σ : Finset V} (hσ : σ.Nonempty) :
    openConvHull σ = intrinsicInterior ℝ (convexHull ℝ (σ : Set V)) :=
  Convex.finsetPosGeomJoin_singleton_eq_intrinsicInterior_convexHull hσ

end OpenConvHullNormed

section RealImmediateHelpers

private lemma card_le_two_of_affineIndependent_real {s : Finset ℝ}
    (haff : AffineIndependent ℝ (fun x : s ↦ (x : ℝ))) : s.card ≤ 2 := by
  have h1 := haff.card_le_finrank_succ
  have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range fun x : s ↦ (x : ℝ)))
  rw [Fintype.card_coe] at h1; rw [Module.finrank_self] at h2; omega

private lemma affineIndependent_pair_real {a b : ℝ} (hab : a < b) :
    AffineIndependent ℝ (fun x : ({a, b} : Finset ℝ) ↦ (x : ℝ)) := by
  rw [affineIndependent_iff_of_fintype]; intro w hw_sum hw_vsub x
  rw [Finset.weightedVSub_eq_linear_combination _ hw_sum] at hw_vsub
  have ha : a ∈ ({a, b} : Finset ℝ) := Finset.mem_insert_self a {b}
  have hb : b ∈ ({a, b} : Finset ℝ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hs1 : w ⟨a, ha⟩ + w ⟨b, hb⟩ = 0 := by
    have h := (Finset.sum_coe_sort ({a, b} : Finset ℝ)
      (fun y ↦ if hy : y ∈ ({a, b} : Finset ℝ) then w ⟨y, hy⟩ else 0)).symm.trans
      (by simpa using hw_sum)
    rw [Finset.sum_pair hab.ne] at h; simpa [ha, hb] using h
  have hs2 : w ⟨a, ha⟩ * a + w ⟨b, hb⟩ * b = 0 := by
    have h := (Finset.sum_coe_sort ({a, b} : Finset ℝ)
      (fun y ↦ (if hy : y ∈ ({a, b} : Finset ℝ) then w ⟨y, hy⟩ else 0) * y)).symm.trans
      (by simpa [smul_eq_mul] using hw_vsub)
    rw [Finset.sum_pair hab.ne] at h; simpa [ha, hb] using h
  have hwa : w ⟨a, ha⟩ = 0 := (mul_eq_zero.mp
    (by linear_combination hs2 - b * hs1 : w ⟨a, ha⟩ * (a - b) = 0)).resolve_right
    (sub_ne_zero.mpr hab.ne)
  rcases Finset.mem_insert.mp x.2 with hxa | hxb
  · exact (show x = ⟨a, ha⟩ from Subtype.ext hxa) ▸ hwa
  · exact (show x = ⟨b, hb⟩ from Subtype.ext (Finset.mem_singleton.mp hxb)) ▸ (by linarith)

private lemma openConvHull_pair_real {a b : ℝ} (hab : a < b) :
    openConvHull ({a, b} : Finset ℝ) = Set.Ioo a b := by
  ext t; rw [mem_openConvHull_iff, Set.mem_Ioo]; constructor
  · rintro ⟨-, α, hpos, hsum1, rfl⟩
    rw [Finset.sum_pair hab.ne] at hsum1 ⊢
    have ha := hpos a (Finset.mem_insert_self a {b})
    have hb := hpos b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hba : 0 < b - a := sub_pos.mpr hab; simp only [smul_eq_mul]
    have hd1 : α a * a + α b * b - a = α b * (b - a) := by linear_combination a * hsum1
    have hd2 : b - (α a * a + α b * b) = α a * (b - a) := by linear_combination -b * hsum1
    exact ⟨by linarith [mul_pos hb hba], by linarith [mul_pos ha hba]⟩
  · rintro ⟨hat, htb⟩
    have hba : 0 < b - a := sub_pos.mpr hab
    refine ⟨⟨a, Finset.mem_insert_self a {b}⟩,
      fun y ↦ if y = a then (b - t) / (b - a) else (t - a) / (b - a), fun y hy ↦ ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.mp hy with rfl | hyb
      · simp [div_pos (sub_pos.mpr htb) hba]
      · simp [Finset.mem_singleton.mp hyb, hab.ne', div_pos (sub_pos.mpr hat) hba]
    · rw [Finset.sum_pair hab.ne]; simp only [↓reduceIte, hab.ne']; field_simp; ring
    · rw [Finset.sum_pair hab.ne]; simp only [↓reduceIte, hab.ne', smul_eq_mul]; field_simp; ring

private lemma real_affineIndependent_dichotomy {s : Finset ℝ} (hne : s.Nonempty)
    (haff : AffineIndependent ℝ (fun x : s ↦ (x : ℝ))) :
    (∃ a, s = {a} ∧ openConvHull s = {a}) ∨
      (∃ a b, a < b ∧ s = {a, b} ∧ openConvHull s = Set.Ioo a b) := by
  have hle := card_le_two_of_affineIndependent_real haff
  rcases Nat.eq_or_lt_of_le hne.card_pos with h1 | hgt
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1.symm
    exact Or.inl ⟨a, rfl, openConvHull_singleton a⟩
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (by omega : s.card = 2)
    rcases lt_or_gt_of_ne huv with hlt | hgt'
    · exact Or.inr ⟨u, v, hlt, rfl, openConvHull_pair_real hlt⟩
    · rw [Finset.pair_comm]; exact Or.inr ⟨v, u, hgt', rfl, openConvHull_pair_real hgt'⟩

private lemma exists_lt_and_gt_of_mem_convexHull_of_notMem {A : Set ℝ} {t : ℝ}
    (ht : t ∈ convexHull ℝ A) (hnot : t ∉ A) :
    (∃ a ∈ A, a < t) ∧ (∃ b ∈ A, t < b) := by
  obtain ⟨ι, _, w, p, hw0, hw1, hpA, hsum⟩ := mem_convexHull_iff_exists_fintype.mp ht
  have hp_ne : ∀ j, p j ≠ t := fun j hj ↦ hnot (hj ▸ hpA j)
  obtain ⟨j₀, hj₀⟩ : ∃ j : ι, 0 < w j := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ le_antisymm (hall j) (hw0 j)]
  simp only [smul_eq_mul] at hsum
  refine ⟨by
    by_contra hno; push Not at hno
    have hlt : t < ∑ j : ι, w j * p j := calc
      t = ∑ j : ι, w j * t := by rw [← Finset.sum_mul, hw1, one_mul]
      _ < ∑ j : ι, w j * p j := Finset.sum_lt_sum
          (fun j _ ↦ mul_le_mul_of_nonneg_left (hno _ (hpA j)) (hw0 j))
          ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left
            (lt_of_le_of_ne (hno _ (hpA j₀)) (hp_ne j₀).symm) hj₀⟩
    linarith, by
    by_contra hno; push Not at hno
    have hlt : ∑ j : ι, w j * p j < t := calc
      ∑ j : ι, w j * p j < ∑ j : ι, w j * t := Finset.sum_lt_sum
          (fun j _ ↦ mul_le_mul_of_nonneg_left (hno _ (hpA j)) (hw0 j))
          ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left
            (lt_of_le_of_ne (hno _ (hpA j₀)) (hp_ne j₀)) hj₀⟩
      _ = t := by rw [← Finset.sum_mul, hw1, one_mul]
    linarith⟩

private lemma Ioo_subset_Ioo_imp_le {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁)
    (hsub : Set.Ioo a₁ b₁ ⊆ Set.Ioo a₂ b₂) : a₂ ≤ a₁ ∧ b₁ ≤ b₂ := by
  refine ⟨by
    by_contra h; push Not at h
    let m := min ((a₁ + a₂) / 2) ((a₁ + b₁) / 2)
    have hm := hsub (⟨lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith)⟩ : m ∈ Set.Ioo a₁ b₁)
    have hle : m ≤ (a₁ + a₂) / 2 := min_le_left _ _
    linarith [hm.1], by
    by_contra h; push Not at h
    let m := max ((b₂ + b₁) / 2) ((a₁ + b₁) / 2)
    have hm := hsub (⟨(by linarith : a₁ < (a₁ + b₁) / 2).trans_le (le_max_right _ _),
      max_lt (by linarith) (by linarith)⟩ : m ∈ Set.Ioo a₁ b₁)
    have hge : (b₂ + b₁) / 2 ≤ m := le_max_left _ _
    linarith [hm.2]⟩

private lemma eq_of_openConvHull_eq_real {s₁ s₂ : Finset ℝ}
    (h1ne : s₁.Nonempty) (h1aff : AffineIndependent ℝ (fun x : s₁ ↦ (x : ℝ)))
    (h2ne : s₂.Nonempty) (h2aff : AffineIndependent ℝ (fun x : s₂ ↦ (x : ℝ)))
    (heq : openConvHull s₁ = openConvHull s₂) : s₁ = s₂ := by
  rcases real_affineIndependent_dichotomy h1ne h1aff with
      ⟨a₁, rfl, ho₁⟩ | ⟨a₁, b₁, hlt₁, rfl, ho₁⟩ <;>
    rcases real_affineIndependent_dichotomy h2ne h2aff with
      ⟨a₂, rfl, ho₂⟩ | ⟨a₂, b₂, hlt₂, rfl, ho₂⟩
  · rw [ho₁, ho₂] at heq; rw [Set.singleton_eq_singleton_iff.mp heq]
  · rw [ho₁, ho₂] at heq; have ha₁ : a₁ ∈ Set.Ioo a₂ b₂ := heq ▸ Set.mem_singleton a₁
    have hm : (a₂ + a₁) / 2 = a₁ := Set.mem_singleton_iff.mp
      (heq.symm ▸ (⟨by linarith [ha₁.1], by linarith [ha₁.2]⟩ : (a₂ + a₁) / 2 ∈ Set.Ioo a₂ b₂))
    linarith [ha₁.1]
  · rw [ho₁, ho₂] at heq; have ha₂ : a₂ ∈ Set.Ioo a₁ b₁ := heq.symm ▸ Set.mem_singleton a₂
    have hm : (a₁ + a₂) / 2 = a₂ := Set.mem_singleton_iff.mp
      (heq ▸ (⟨by linarith [ha₂.1], by linarith [ha₂.2]⟩ : (a₁ + a₂) / 2 ∈ Set.Ioo a₁ b₁))
    linarith [ha₂.1]
  · rw [ho₁, ho₂] at heq
    rw [le_antisymm (Ioo_subset_Ioo_imp_le hlt₂ heq.symm.subset).1
      (Ioo_subset_Ioo_imp_le hlt₁ heq.subset).1,
      le_antisymm (Ioo_subset_Ioo_imp_le hlt₁ heq.subset).2
      (Ioo_subset_Ioo_imp_le hlt₂ heq.symm.subset).2]

private lemma existsUnique_real_immediateSimplex {A : Set ℝ} (hAfin : A.Finite) {t : ℝ}
    (ht : t ∈ convexHull ℝ A) :
    ∃! τ : Finset ℝ,
      (τ.Nonempty ∧ (τ : Set ℝ) ⊆ A ∧ AffineIndependent ℝ (fun x : τ ↦ (x : ℝ))) ∧
      t ∈ openConvHull τ ∧
      ∀ σ : Finset ℝ,
        (σ.Nonempty ∧ (σ : Set ℝ) ⊆ A ∧ AffineIndependent ℝ (fun x : σ ↦ (x : ℝ))) →
        t ∈ openConvHull σ → openConvHull τ ⊆ openConvHull σ := by
  by_cases htA : t ∈ A
  · have htsub : (({t} : Finset ℝ) : Set ℝ) ⊆ A := by simp [htA]
    refine ⟨{t}, ⟨⟨Finset.singleton_nonempty t, htsub, affineIndependent_of_subsingleton ℝ _⟩,
      by simp, fun σ _ htσ ↦ by
        rw [openConvHull_singleton]; exact Set.singleton_subset_iff.mpr htσ⟩,
      fun τ' ⟨hτ'1, hτ't, hτ'min⟩ ↦ eq_of_openConvHull_eq_real hτ'1.1 hτ'1.2.2
        (Finset.singleton_nonempty t) (affineIndependent_of_subsingleton ℝ _)
        (Subset.antisymm (hτ'min {t} ⟨Finset.singleton_nonempty t, htsub,
          affineIndependent_of_subsingleton ℝ _⟩ (by simp))
          (by rw [openConvHull_singleton]; exact Set.singleton_subset_iff.mpr hτ't))⟩
  · obtain ⟨⟨a₀, ha₀A, ha₀lt⟩, ⟨b₀, hb₀A, hb₀gt⟩⟩ :=
      exists_lt_and_gt_of_mem_convexHull_of_notMem ht htA
    let L := hAfin.toFinset.filter (· < t); let R := hAfin.toFinset.filter (t < ·)
    have hLne : L.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨hAfin.mem_toFinset.mpr ha₀A, ha₀lt⟩⟩
    have hRne : R.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨hAfin.mem_toFinset.mpr hb₀A, hb₀gt⟩⟩
    let a := L.max' hLne; let b := R.min' hRne
    have ha_mem := Finset.mem_filter.mp (L.max'_mem hLne)
    have hb_mem := Finset.mem_filter.mp (R.min'_mem hRne)
    have hab : a < b := ha_mem.2.trans hb_mem.2
    have hτ_simp : ({a, b} : Finset ℝ).Nonempty ∧ (({a, b} : Finset ℝ) : Set ℝ) ⊆ A ∧
        AffineIndependent ℝ (fun x : ({a, b} : Finset ℝ) ↦ (x : ℝ)) :=
      ⟨⟨a, Finset.mem_insert_self a {b}⟩, fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxb
        · exact hAfin.mem_toFinset.mp ha_mem.1
        · exact (Finset.mem_singleton.mp hxb) ▸ (hAfin.mem_toFinset.mp hb_mem.1),
        affineIndependent_pair_real hab⟩
    have ht_open : t ∈ openConvHull ({a, b} : Finset ℝ) :=
      (openConvHull_pair_real hab).symm ▸ ⟨ha_mem.2, hb_mem.2⟩
    have hmin : ∀ σ : Finset ℝ,
        (σ.Nonempty ∧ (σ : Set ℝ) ⊆ A ∧ AffineIndependent ℝ (fun x : σ ↦ (x : ℝ))) →
        t ∈ openConvHull σ → openConvHull ({a, b} : Finset ℝ) ⊆ openConvHull σ := by
      rintro σ ⟨hσne, hσA, hσaff⟩ htσ
      rcases real_affineIndependent_dichotomy hσne hσaff with ⟨c, rfl, ho⟩ | ⟨u, v, _, rfl, ho⟩
      · rw [ho] at htσ
        exact (htA ((Set.mem_singleton_iff.mp htσ) ▸ hσA (Finset.mem_singleton_self c))).elim
      · rw [ho] at htσ ⊢; rw [openConvHull_pair_real hab]
        exact Set.Ioo_subset_Ioo
          (L.le_max' u (Finset.mem_filter.mpr
            ⟨hAfin.mem_toFinset.mpr (hσA (Finset.mem_insert_self u {v})), htσ.1⟩))
          (R.min'_le v (Finset.mem_filter.mpr
            ⟨hAfin.mem_toFinset.mpr (hσA (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))),
              htσ.2⟩))
    exact ⟨{a, b}, ⟨hτ_simp, ht_open, hmin⟩, fun τ' ⟨hτ'1, hτ't, hτ'min⟩ ↦
      eq_of_openConvHull_eq_real hτ'1.1 hτ'1.2.2 hτ_simp.1 hτ_simp.2.2
        (Subset.antisymm (hτ'min {a, b} hτ_simp ht_open) (hmin τ' hτ'1 hτ't))⟩

end RealImmediateHelpers

section ImmediateSimplices

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

/-- A finite subset $\sigma \subseteq V$ belongs to the grid simplex family $\Delta^{(i)}$ if it is
nonempty, contained in $G_i$, and affinely independent over $\mathbb{R}$. -/
def Decomp.IsGridSimplex (D : Decomp V k) (G : Fin k → Set V) (i : Fin k) (σ : Finset V) : Prop :=
  let _ := D
  σ.Nonempty ∧ (σ : Set V) ⊆ G i ∧ AffineIndependent ℝ (fun x : σ ↦ (x : V))

theorem Decomp.isGridSimplex_def (D : Decomp V k) (G : Fin k → Set V) (i : Fin k) (σ : Finset V) :
    D.IsGridSimplex G i σ =
      (σ.Nonempty ∧ (σ : Set V) ⊆ G i ∧ AffineIndependent ℝ (fun x : σ ↦ (x : V))) := by rfl

@[simp, grind =]
theorem Decomp.isGridSimplex_iff (D : Decomp V k) (G : Fin k → Set V) (i : Fin k) (σ : Finset V) :
    D.IsGridSimplex G i σ ↔
      σ.Nonempty ∧ (σ : Set V) ⊆ G i ∧ AffineIndependent ℝ (fun x : σ ↦ (x : V)) := Iff.rfl

private lemma Decomp.exists_retraction_of_finrank_eq_one (D : Decomp V k) {i : Fin k}
    (hdim : Module.finrank ℝ (D.W i) = 1) :
    ∃ (f : V →ₗ[ℝ] ℝ) (g : ℝ →ₗ[ℝ] V),
      (∀ r : ℝ, g r ∈ D.W i ∧ f (g r) = r) ∧ (∀ x ∈ D.W i, g (f x) = x) := by
  have hfinW : Module.Finite ℝ (D.W i) := Module.finite_of_finrank_eq_succ hdim
  have huniq : Unique (Fin (Module.finrank ℝ (D.W i))) :=
    (Fin.castOrderIso hdim).toEquiv.unique
  let φ : D.W i ≃ₗ[ℝ] ℝ :=
    (Module.finBasis ℝ (D.W i)).equivFun.trans
      (LinearEquiv.funUnique (Fin (Module.finrank ℝ (D.W i))) ℝ ℝ)
  let projSub : V →ₗ[ℝ] D.W i :=
    { toFun := fun x ↦ ⟨D.projW i x, D.projW_mem_W i x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (D.projW i) x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (D.projW i) c x) }
  refine ⟨φ.toLinearMap.comp projSub, (D.W i).subtype.comp φ.symm.toLinearMap,
    fun r ↦ ⟨(φ.symm r).2, ?_⟩, fun x hx ↦ ?_⟩
  · have hproj : projSub (φ.symm r).1 = φ.symm r := Subtype.ext (D.projW_of_mem_W (φ.symm r).2)
    change φ (projSub (φ.symm r).1) = r; rw [hproj, φ.apply_symm_apply]
  · have hproj : projSub x = ⟨x, hx⟩ := Subtype.ext (D.projW_of_mem_W hx)
    change (φ.symm (φ (projSub x))).1 = x; rw [hproj, φ.symm_apply_apply]

private lemma retraction_map_image {W : Submodule ℝ V} {f : V →ₗ[ℝ] ℝ} {g : ℝ →ₗ[ℝ] V}
    (hfg : ∀ r : ℝ, g r ∈ W ∧ f (g r) = r) (hgf : ∀ x ∈ W, g (f x) = x) :
    let gEmb : ℝ ↪ V := ⟨g, fun a b h ↦ by simpa [(hfg a).2, (hfg b).2] using congrArg f h⟩
    (∀ σ : Finset V, (σ : Set V) ⊆ W → (σ.image f).map gEmb = σ) ∧
    (∀ s : Finset ℝ,
      AffineIndependent ℝ (fun x : s.map gEmb ↦ (x : V)) ↔
        AffineIndependent ℝ (fun r : s ↦ (r : ℝ))) ∧
    (∀ s : Finset ℝ, ∀ w : V,
      w ∈ openConvHull (s.map gEmb) ↔ w ∈ W ∧ f w ∈ openConvHull s) := by
  intro gEmb
  have hginj : Function.Injective g := gEmb.injective
  have hgEmb_apply : ∀ r : ℝ, gEmb r = g r := fun _ ↦ rfl
  refine ⟨fun σ hσW ↦ ?_, fun s ↦ ?_, fun s w ↦ ?_⟩
  · ext x; simp only [Finset.mem_map, Finset.mem_image, hgEmb_apply]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hgx⟩ ↦ by rwa [← hgx, hgf y (hσW hy)],
      fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, hgf x (hσW hx)⟩⟩
  · let eSub : ↥s ≃ ↥(s.map gEmb) :=
      { toFun := fun r ↦ ⟨g r.1, Finset.mem_map.mpr ⟨r.1, r.2, rfl⟩⟩
        invFun := fun x ↦ ⟨f x.1, by
          obtain ⟨r, hr, hgr⟩ := Finset.mem_map.mp x.2
          rw [hgEmb_apply] at hgr; rw [← hgr, (hfg r).2]; exact hr⟩
        left_inv := fun r ↦ Subtype.ext (hfg r.1).2
        right_inv := fun x ↦ Subtype.ext (by
          obtain ⟨r, -, hgr⟩ := Finset.mem_map.mp x.2
          rw [hgEmb_apply] at hgr; dsimp only; rw [← hgr, (hfg r).2]) }
    refine ⟨fun haff ↦ (haff.comp_embedding eSub.toEmbedding).of_comp g.toAffineMap, fun haff ↦ ?_⟩
    have hmap : AffineIndependent ℝ (fun r : ↥s ↦ g r.1) := haff.map' g.toAffineMap hginj
    have hcomp := hmap.comp_embedding eSub.symm.toEmbedding
    have hfun : ((fun r : ↥s ↦ g r.1) ∘ ⇑eSub.symm.toEmbedding) =
        (fun x : ↥(s.map gEmb) ↦ (x.1 : V)) :=
      funext fun x ↦ congrArg Subtype.val (eSub.apply_symm_apply x)
    rwa [hfun] at hcomp
  · rw [mem_openConvHull_iff, mem_openConvHull_iff, Finset.map_nonempty]; constructor
    · rintro ⟨hne, α, hpos, hsum1, rfl⟩
      have hwW : ∑ x ∈ s.map gEmb, α x • x ∈ W := W.sum_mem fun x hx ↦ W.smul_mem _ (by
        obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hx; exact (hfg r).1)
      refine ⟨hwW, hne, fun r ↦ α (g r), fun r hr ↦ hpos (g r) (Finset.mem_map.mpr ⟨r, hr, rfl⟩),
        by rw [Finset.sum_map] at hsum1; simpa only [hgEmb_apply] using hsum1, ?_⟩
      rw [map_sum, Finset.sum_map]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hgEmb_apply, map_smul, (hfg r).2]
    · rintro ⟨hwW, hne, β, hpos, hsum1, hcomb⟩
      refine ⟨hne, fun x ↦ β (f x), fun x hx ↦ ?_, ?_, ?_⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hx
        dsimp only; rw [hgEmb_apply, (hfg r).2]; exact hpos r hr
      · rw [Finset.sum_map]
        exact (Finset.sum_congr rfl fun r _ ↦ by rw [hgEmb_apply, (hfg r).2]).trans hsum1
      · rw [Finset.sum_map]
        calc ∑ r ∈ s, β (f (gEmb r)) • gEmb r
            = ∑ r ∈ s, β r • g r := Finset.sum_congr rfl fun r _ ↦ by rw [hgEmb_apply, (hfg r).2]
          _ = g (∑ r ∈ s, β r • r) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ (map_smul g (β r) r).symm
          _ = w := by rw [hcomb, hgf w hwW]

/-- Existence and uniqueness of the immediate grid simplex $\mathrm{imm}_i(w) \in \Delta^{(i)}$
when $\dim_{\mathbb{R}} W_i = 1$, $G_i \subseteq W_i$ is finite, and $w \in \mathrm{conv}(G_i)$. -/
theorem Decomp.existsUnique_immediateSimplex (D : Decomp V k) {G : Fin k → Set V} {i : Fin k}
    (hdim : Module.finrank ℝ (D.W i) = 1) (hGfin : (G i).Finite) (hGW : G i ⊆ D.W i)
    {w : V} (hw : w ∈ convexHull ℝ (G i)) :
    ∃! τ : Finset V,
      D.IsGridSimplex G i τ ∧ w ∈ openConvHull τ ∧
      ∀ σ, D.IsGridSimplex G i σ → w ∈ openConvHull σ → openConvHull τ ⊆ openConvHull σ := by
  obtain ⟨f, g, hfg, hgf⟩ := D.exists_retraction_of_finrank_eq_one hdim
  obtain ⟨hmap_img, haff_iff, hopen_iff⟩ := retraction_map_image hfg hgf
  let gEmb : ℝ ↪ V := ⟨g, fun a b h ↦ by simpa [(hfg a).2, (hfg b).2] using congrArg f h⟩
  have hgEmb_apply : ∀ r : ℝ, gEmb r = g r := fun _ ↦ rfl
  have hwW : w ∈ D.W i := convexHull_min hGW (D.W i).convex hw
  let A : Set ℝ := f '' G i
  have hfw : f w ∈ convexHull ℝ A := by
    rw [← LinearMap.image_convexHull]; exact Set.mem_image_of_mem f hw
  have hsub_iff : ∀ s : Finset ℝ, ((s.map gEmb : Finset V) : Set V) ⊆ G i ↔ (s : Set ℝ) ⊆ A :=
    fun s ↦ ⟨fun hs r hr ↦ ⟨g r, hs (Finset.mem_map.mpr ⟨r, hr, rfl⟩), (hfg r).2⟩,
      fun hs z hz ↦ by
        obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨x, hxG, hfx⟩ := hs hr
        rw [hgEmb_apply, ← hfx, hgf x (hGW hxG)]; exact hxG⟩
  obtain ⟨τR, ⟨hτR_simp, hτR_open, hτR_min⟩, hτR_uniq⟩ :=
    existsUnique_real_immediateSimplex (hGfin.image f) hfw
  let τ : Finset V := τR.map gEmb
  have hτ_grid : D.IsGridSimplex G i τ :=
    ⟨Finset.map_nonempty.mpr hτR_simp.1, (hsub_iff τR).mpr hτR_simp.2.1,
      (haff_iff τR).mpr hτR_simp.2.2⟩
  have hτ_open : w ∈ openConvHull τ := (hopen_iff τR w).mpr ⟨hwW, hτR_open⟩
  have hτ_min : ∀ σ, D.IsGridSimplex G i σ → w ∈ openConvHull σ →
      openConvHull τ ⊆ openConvHull σ := by
    intro σ hσ hwσ
    have hσ_eq : (σ.image f).map gEmb = σ := hmap_img σ (hσ.2.1.trans hGW)
    rw [← hσ_eq] at hσ hwσ ⊢
    have hsubR := hτR_min (σ.image f)
      ⟨Finset.map_nonempty.mp hσ.1, (hsub_iff _).mp hσ.2.1, (haff_iff _).mp hσ.2.2⟩
      ((hopen_iff _ w).mp hwσ).2
    exact fun z hz ↦ let ⟨hzW, hfz⟩ := (hopen_iff τR z).mp hz
      (hopen_iff (σ.image f) z).mpr ⟨hzW, hsubR hfz⟩
  refine ⟨τ, ⟨hτ_grid, hτ_open, hτ_min⟩, fun τ' ⟨hτ'_grid, hτ'_open, hτ'_min⟩ ↦ ?_⟩
  have hτ'_eq : (τ'.image f).map gEmb = τ' := hmap_img τ' (hτ'_grid.2.1.trans hGW)
  have hτ'R_eq : τ'.image f = τR := by
    refine hτR_uniq (τ'.image f) ⟨?_, ?_, fun s hs hts ↦ ?_⟩
    · rw [← hτ'_eq] at hτ'_grid
      exact ⟨Finset.map_nonempty.mp hτ'_grid.1, (hsub_iff _).mp hτ'_grid.2.1,
        (haff_iff _).mp hτ'_grid.2.2⟩
    · rw [← hτ'_eq] at hτ'_open; exact ((hopen_iff _ w).mp hτ'_open).2
    · have hsubV := hτ'_min (s.map gEmb)
        ⟨Finset.map_nonempty.mpr hs.1, (hsub_iff s).mpr hs.2.1, (haff_iff s).mpr hs.2.2⟩
        ((hopen_iff s w).mpr ⟨hwW, hts⟩)
      intro r hr
      have hgr : g r ∈ openConvHull τ' := by
        rw [← hτ'_eq]
        exact (hopen_iff (τ'.image f) (g r)).mpr ⟨(hfg r).1, (hfg r).2.symm ▸ hr⟩
      have hgr_s := ((hopen_iff s (g r)).mp (hsubV hgr)).2
      rwa [(hfg r).2] at hgr_s
  rw [← hτ'_eq, hτ'R_eq]

/-- The immediate grid simplex $\mathrm{imm}_i(w) \in \Delta^{(i)}$ surrounding $w$ inside $G_i$,
defaulting to $\emptyset$ outside its domain. -/
noncomputable def Decomp.immediateSimplex (D : Decomp V k) (G : Fin k → Set V) (i : Fin k)
    (w : V) : Finset V := by
  classical
  exact if h : Module.finrank ℝ (D.W i) = 1 ∧ (G i).Finite ∧ G i ⊆ D.W i ∧
      w ∈ convexHull ℝ (G i) then
    (D.existsUnique_immediateSimplex h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else ∅

/-- Defining specification of `Lamination.Decomp.immediateSimplex`. -/
theorem Decomp.immediateSimplex_spec (D : Decomp V k) {G : Fin k → Set V} {i : Fin k}
    (hdim : Module.finrank ℝ (D.W i) = 1) (hGfin : (G i).Finite) (hGW : G i ⊆ D.W i)
    {w : V} (hw : w ∈ convexHull ℝ (G i)) :
    D.IsGridSimplex G i (D.immediateSimplex G i w) ∧
      w ∈ openConvHull (D.immediateSimplex G i w) ∧
      ∀ σ, D.IsGridSimplex G i σ → w ∈ openConvHull σ →
        openConvHull (D.immediateSimplex G i w) ⊆ openConvHull σ := by
  classical
  have h : Module.finrank ℝ (D.W i) = 1 ∧ (G i).Finite ∧ G i ⊆ D.W i ∧
      w ∈ convexHull ℝ (G i) := ⟨hdim, hGfin, hGW, hw⟩
  have heq : D.immediateSimplex G i w =
      (D.existsUnique_immediateSimplex h.1 h.2.1 h.2.2.1 h.2.2.2).choose := by
    simp [Decomp.immediateSimplex, h]
  rw [heq]; exact (D.existsUnique_immediateSimplex hdim hGfin hGW hw).choose_spec.1

/-- Uniqueness characterization of `Lamination.Decomp.immediateSimplex`. -/
theorem Decomp.immediateSimplex_eq_of_minimal (D : Decomp V k) {G : Fin k → Set V} {i : Fin k}
    (hdim : Module.finrank ℝ (D.W i) = 1) (hGfin : (G i).Finite) (hGW : G i ⊆ D.W i)
    {w : V} (hw : w ∈ convexHull ℝ (G i)) {τ : Finset V}
    (hτ : D.IsGridSimplex G i τ) (hwτ : w ∈ openConvHull τ)
    (hmin : ∀ σ, D.IsGridSimplex G i σ → w ∈ openConvHull σ →
      openConvHull τ ⊆ openConvHull σ) :
    D.immediateSimplex G i w = τ := by
  obtain ⟨_, _, huniq⟩ := D.existsUnique_immediateSimplex hdim hGfin hGW hw
  exact (huniq (D.immediateSimplex G i w) (D.immediateSimplex_spec hdim hGfin hGW hw)).trans
    (huniq τ ⟨hτ, hwτ, hmin⟩).symm

/-- When $w \in G_i$, the immediate simplex $\mathrm{imm}_i(w)$ is the singleton $\{w\}$ of
cardinality $1$. -/
theorem Decomp.immediateSimplex_eq_singleton_of_mem (D : Decomp V k) {G : Fin k → Set V}
    {i : Fin k} (hdim : Module.finrank ℝ (D.W i) = 1) (hGfin : (G i).Finite) (hGW : G i ⊆ D.W i)
    {w : V} (hw : w ∈ G i) :
    D.immediateSimplex G i w = {w} ∧ (D.immediateSimplex G i w).card = 1 := by
  have heq : D.immediateSimplex G i w = {w} :=
    D.immediateSimplex_eq_of_minimal hdim hGfin hGW (subset_convexHull ℝ (G i) hw)
      ⟨Finset.singleton_nonempty w, by simp [hw], affineIndependent_of_subsingleton ℝ _⟩
      (by simp) fun _ _ hwσ ↦ by rw [openConvHull_singleton]; exact Set.singleton_subset_iff.mpr hwσ
  exact ⟨heq, by rw [heq, Finset.card_singleton]⟩

/-- When $w \in \mathrm{conv}(G_i) \setminus G_i$ and $\dim_{\mathbb{R}} W_i = 1$, the immediate
simplex $\mathrm{imm}_i(w)$ has cardinality $2$. -/
theorem Decomp.card_immediateSimplex_eq_two_of_notMem (D : Decomp V k) {G : Fin k → Set V}
    {i : Fin k} (hdim : Module.finrank ℝ (D.W i) = 1) (hGfin : (G i).Finite) (hGW : G i ⊆ D.W i)
    {w : V} (hw : w ∈ convexHull ℝ (G i)) (hnot : w ∉ G i) :
    (D.immediateSimplex G i w).card = 2 := by
  obtain ⟨hgrid, hw_open, -⟩ := D.immediateSimplex_spec hdim hGfin hGW hw
  set τ := D.immediateSimplex G i w
  obtain ⟨f, g, hfg, hgf⟩ := D.exists_retraction_of_finrank_eq_one hdim
  obtain ⟨hmap_img, haff_iff, _⟩ := retraction_map_image hfg hgf
  let gEmb : ℝ ↪ V := ⟨g, fun a b h ↦ by simpa [(hfg a).2, (hfg b).2] using congrArg f h⟩
  have hτ_eq : (τ.image f).map gEmb = τ := hmap_img τ (hgrid.2.1.trans hGW)
  have hcard_le : τ.card ≤ 2 := by
    rw [← hτ_eq] at hgrid ⊢; rw [Finset.card_map]
    exact card_le_two_of_affineIndependent_real ((haff_iff _).mp hgrid.2.2)
  have hcard_ne1 : τ.card ≠ 1 := fun h1 ↦ by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    rw [hu, openConvHull_singleton, Set.mem_singleton_iff] at hw_open
    exact hnot (hw_open ▸ hgrid.2.1 (hu ▸ Finset.mem_singleton_self u))
  have hcard_pos : 1 ≤ τ.card := hgrid.1.card_pos
  omega

/-- Bracketing inclusion: for every $\sigma \in \Delta^{(i)}$ with
$w \in \mathrm{conv}^\circ(\sigma)$, the immediate simplex $\mathrm{imm}_i(w)$ is contained in
$\mathrm{conv}(\sigma)$. -/
theorem Decomp.immediateSimplex_subset_convexHull (D : Decomp V k) {G : Fin k → Set V} {i : Fin k}
    (hdim : Module.finrank ℝ (D.W i) = 1) (hGfin : (G i).Finite) (hGW : G i ⊆ D.W i)
    {w : V} {σ : Finset V} (hσ : D.IsGridSimplex G i σ) (hwσ : w ∈ openConvHull σ) :
    (D.immediateSimplex G i w : Set V) ⊆ convexHull ℝ (σ : Set V) := by
  have hw_conv : w ∈ convexHull ℝ (G i) :=
    convexHull_mono hσ.2.1 (openConvHull_subset_convexHull σ hwσ)
  obtain ⟨hτ_grid, _, hτ_min⟩ := D.immediateSimplex_spec hdim hGfin hGW hw_conv
  have hsub_open : openConvHull (D.immediateSimplex G i w) ⊆ openConvHull σ := hτ_min σ hσ hwσ
  set τ := D.immediateSimplex G i w
  obtain ⟨f, g, hfg, hgf⟩ := D.exists_retraction_of_finrank_eq_one hdim
  obtain ⟨hmap_img, haff_iff, hopen_iff⟩ := retraction_map_image hfg hgf
  let gEmb : ℝ ↪ V := ⟨g, fun a b h ↦ by simpa [(hfg a).2, (hfg b).2] using congrArg f h⟩
  have hτW : (τ : Set V) ⊆ D.W i := hτ_grid.2.1.trans hGW
  have hσW : (σ : Set V) ⊆ D.W i := hσ.2.1.trans hGW
  have hτ_eq : (τ.image f).map gEmb = τ := hmap_img τ hτW
  have hσ_eq : (σ.image f).map gEmb = σ := hmap_img σ hσW
  have hsubR : openConvHull (τ.image f) ⊆ openConvHull (σ.image f) := fun r hr ↦ by
    have hgr_σ := hsub_open
      (hτ_eq ▸ (hopen_iff (τ.image f) (g r)).mpr ⟨(hfg r).1, (hfg r).2.symm ▸ hr⟩)
    rw [← hσ_eq] at hgr_σ; simpa [(hfg r).2] using ((hopen_iff (σ.image f) (g r)).mp hgr_σ).2
  have hτR_ne : (τ.image f).Nonempty := Finset.map_nonempty.mp (hτ_eq.symm ▸ hτ_grid.1)
  have hτR_aff : AffineIndependent ℝ (fun r : τ.image f ↦ (r : ℝ)) :=
    (haff_iff _).mp (by rw [hτ_eq]; exact hτ_grid.2.2)
  have hτR_sub_conv :
      ((τ.image f : Finset ℝ) : Set ℝ) ⊆ convexHull ℝ ((σ.image f : Finset ℝ) : Set ℝ) := by
    rcases real_affineIndependent_dichotomy hτR_ne hτR_aff with ⟨a, ha, _⟩ | ⟨a, b, hab, hab_eq, ho⟩
    · rw [ha, Finset.coe_singleton, Set.singleton_subset_iff]
      exact openConvHull_subset_convexHull _ (hsubR (by rw [ha, openConvHull_singleton]; rfl))
    · have hσR_ne : (σ.image f).Nonempty := Finset.map_nonempty.mp (hσ_eq.symm ▸ hσ.1)
      have hσR_aff : AffineIndependent ℝ (fun r : σ.image f ↦ (r : ℝ)) :=
        (haff_iff _).mp (by rw [hσ_eq]; exact hσ.2.2)
      rcases real_affineIndependent_dichotomy hσR_ne hσR_aff with
        ⟨c, _, hoσ⟩ | ⟨u, v, huv, huv_eq, hoσ⟩
      · rw [ho, hoσ] at hsubR
        have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
        have hq : (a + (a + b) / 2) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
        linarith [Set.mem_singleton_iff.mp (hsubR hmid), Set.mem_singleton_iff.mp (hsubR hq)]
      · rw [ho, hoσ] at hsubR
        obtain ⟨hua, hbv⟩ := Ioo_subset_Ioo_imp_le hab hsubR
        intro r hr; rw [Finset.mem_coe, hab_eq] at hr
        have hu_mem : u ∈ ((σ.image f : Finset ℝ) : Set ℝ) := by
          rw [Finset.mem_coe, huv_eq]; exact Finset.mem_insert_self u {v}
        have hv_mem : v ∈ ((σ.image f : Finset ℝ) : Set ℝ) := by
          rw [Finset.mem_coe, huv_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        refine segment_subset_convexHull hu_mem hv_mem ?_
        rw [segment_eq_Icc huv.le]
        rcases Finset.mem_insert.mp hr with rfl | hrb
        · exact ⟨hua, hab.le.trans hbv⟩
        · rw [Finset.mem_singleton.mp hrb]; exact ⟨hua.trans hab.le, hbv⟩
  intro x hx
  have hgx_conv : g (f x) ∈ g '' convexHull ℝ ((σ.image f : Finset ℝ) : Set ℝ) :=
    Set.mem_image_of_mem g (hτR_sub_conv (Finset.mem_image_of_mem f hx))
  rw [hgf x (hτW hx), LinearMap.image_convexHull g] at hgx_conv
  refine convexHull_mono ?_ hgx_conv
  rintro _ ⟨r, hr, rfl⟩; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
  rw [hgf y (hσW hy)]; exact hy

end ImmediateSimplices

/-! ### 2. $i$-Immediate Nodes, Immediate Gridded Witness Trees, and Projection Grids -/

section ImmediateGriddedTrees

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}

/-- An internal witness-tree node with value $v$, splitting direction $i$, and `children` is
$i$-immediate relative to $G$ if the $i$-projections of its child values are pairwise distinct and
form the immediate simplex $\mathrm{imm}_i(\pi_i(v))$. -/
noncomputable def Decomp.IsNodeImmediate (D : Decomp V k) (G : Fin k → Set V) (i : Fin k)
    (v : V) (children : List (ℝ × WitnessTree V k)) : Prop := by
  classical
  exact (children.map (fun p ↦ D.projW i p.2.val)).Nodup ∧
    (children.map (fun p ↦ D.projW i p.2.val)).toFinset = D.immediateSimplex G i (D.projW i v)

@[simp, grind =]
theorem Decomp.isNodeImmediate_iff [DecidableEq V] (D : Decomp V k) (G : Fin k → Set V)
    (i : Fin k) (v : V) (children : List (ℝ × WitnessTree V k)) :
    D.IsNodeImmediate G i v children ↔
      (children.map (fun p ↦ D.projW i p.2.val)).Nodup ∧
        (children.map (fun p ↦ D.projW i p.2.val)).toFinset =
          D.immediateSimplex G i (D.projW i v) := by
  classical
  simp only [Decomp.IsNodeImmediate]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by ext x; simpa using congrArg (x ∈ ·) h,
    fun h ↦ by ext x; simpa using congrArg (x ∈ ·) h⟩

theorem Decomp.isNodeImmediate_def [DecidableEq V] (D : Decomp V k) (G : Fin k → Set V)
    (i : Fin k) (v : V) (children : List (ℝ × WitnessTree V k)) :
    D.IsNodeImmediate G i v children =
      ((children.map (fun p ↦ D.projW i p.2.val)).Nodup ∧
        (children.map (fun p ↦ D.projW i p.2.val)).toFinset =
          D.immediateSimplex G i (D.projW i v)) :=
  propext (D.isNodeImmediate_iff G i v children)

/-- Decidability-free characterization of `Lamination.Decomp.IsNodeImmediate`. -/
theorem Decomp.isNodeImmediate_iff_mem (D : Decomp V k) (G : Fin k → Set V) (i : Fin k) (v : V)
    (children : List (ℝ × WitnessTree V k)) :
    D.IsNodeImmediate G i v children ↔
      (children.map (fun p ↦ D.projW i p.2.val)).Nodup ∧
        ∀ x, x ∈ children.map (fun p ↦ D.projW i p.2.val) ↔
          x ∈ D.immediateSimplex G i (D.projW i v) := by
  classical
  rw [D.isNodeImmediate_iff]; exact and_congr_right fun _ ↦ by simp [Finset.ext_iff]

/-- Bijection characterization of $i$-immediacy: `D.IsNodeImmediate G i v children` holds iff
mapping each child index to $\pi_i$ of its subtree root value defines a bijection onto
`D.immediateSimplex G i (D.projW i v)`. -/
theorem Decomp.isNodeImmediate_iff_bijective (D : Decomp V k) (G : Fin k → Set V) (i : Fin k)
    (v : V) (children : List (ℝ × WitnessTree V k)) :
    D.IsNodeImmediate G i v children ↔
      ∃ hmem : ∀ r : Fin children.length,
          D.projW i (children.get r).2.val ∈ D.immediateSimplex G i (D.projW i v),
        Function.Bijective (fun r : Fin children.length ↦
          (⟨D.projW i (children.get r).2.val, hmem r⟩ :
            ↥(D.immediateSimplex G i (D.projW i v)))) := by
  rw [D.isNodeImmediate_iff_mem]
  set L := children.map (fun p ↦ D.projW i p.2.val); set E := D.immediateSimplex G i (D.projW i v)
  have hLlen : L.length = children.length := List.length_map _
  have hLget : ∀ r : Fin children.length,
      L.get (r.cast hLlen.symm) = D.projW i (children.get r).2.val := fun r ↦ by simp [L]
  constructor
  · rintro ⟨hnd, hmem_iff⟩
    have hmem : ∀ r : Fin children.length, D.projW i (children.get r).2.val ∈ E := fun r ↦
      (hmem_iff _).mp (hLget r ▸ List.get_mem L (r.cast hLlen.symm))
    refine ⟨hmem, ⟨fun r₁ r₂ heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩⟩
    · have hval := congrArg Subtype.val heq; dsimp only at hval; rw [← hLget r₁, ← hLget r₂] at hval
      exact Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) hval))
    · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ((hmem_iff e).mpr he)
      refine ⟨idx.cast hLlen, Subtype.ext ?_⟩
      dsimp only; rw [← hLget (idx.cast hLlen)]; simpa using hidx
  · rintro ⟨hmem, hbij⟩
    refine ⟨List.nodup_iff_injective_get.mpr fun idx₁ idx₂ heq ↦ ?_, fun x ↦ ⟨?_, ?_⟩⟩
    · let r₁ : Fin children.length := idx₁.cast hLlen
      let r₂ : Fin children.length := idx₂.cast hLlen
      have hsub : (⟨D.projW i (children.get r₁).2.val, hmem r₁⟩ : ↥E) =
          ⟨D.projW i (children.get r₂).2.val, hmem r₂⟩ := Subtype.ext (by
        dsimp only; rw [← hLget r₁, ← hLget r₂]; simpa [r₁, r₂] using heq)
      exact Fin.ext (by simpa [r₁, r₂] using congrArg Fin.val (hbij.1 hsub))
    · intro hx; obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hx
      have heq : L.get idx = D.projW i (children.get (idx.cast hLlen)).2.val := by
        simpa using hLget (idx.cast hLlen)
      rw [heq]; exact hmem (idx.cast hLlen)
    · intro hx; obtain ⟨r, hr⟩ := hbij.2 ⟨x, hx⟩
      have hrx : D.projW i (children.get r).2.val = x := congrArg Subtype.val hr
      rw [← hrx, ← hLget r]; exact List.get_mem L _

/-- Recursive formulation of a $(\Pi, \mathcal{G})$-gridded immediate witness tree along a remaining
prescribed coordinate list: at `[]` it reduces to `D.IsGridded G [] T`, and at `i :: rest` the root
is an $i$-immediate internal node whose children recursively satisfy `IsImmediateGridded G rest`. -/
noncomputable def Decomp.IsImmediateGridded (D : Decomp V k) (G : Fin k → Set V) :
    List (Fin k) → WitnessTree V k → Prop
  | [], T => D.IsGridded G [] T
  | _ :: _, .leaf _ => False
  | i :: rest, .node v dir children =>
    D.AllInGrid G (i :: rest) v ∧ dir = i ∧ D.IsNodeImmediate G i v children ∧
      ∀ p ∈ children, Decomp.IsImmediateGridded D G rest p.2
termination_by _ T => sizeOf T
decreasing_by exact WitnessTree.sizeOf_snd_lt_node (by assumption)

@[simp, grind =]
theorem Decomp.isImmediateGridded_nil_iff (D : Decomp V k) (G : Fin k → Set V)
    (T : WitnessTree V k) :
    D.IsImmediateGridded G [] T ↔ D.IsGridded G [] T := by rw [Decomp.IsImmediateGridded]

@[simp, grind =]
theorem Decomp.isImmediateGridded_cons_leaf_iff (D : Decomp V k) (G : Fin k → Set V) (i : Fin k)
    (rest : List (Fin k)) (v : V) :
    D.IsImmediateGridded G (i :: rest) (.leaf v) ↔ False := by rw [Decomp.IsImmediateGridded]

@[simp, grind =]
theorem Decomp.isImmediateGridded_cons_node_iff (D : Decomp V k) (G : Fin k → Set V) (i : Fin k)
    (rest : List (Fin k)) (v : V) (dir : Fin k) (children : List (ℝ × WitnessTree V k)) :
    D.IsImmediateGridded G (i :: rest) (.node v dir children) ↔
      D.AllInGrid G (i :: rest) v ∧ dir = i ∧ D.IsNodeImmediate G i v children ∧
        ∀ p ∈ children, D.IsImmediateGridded G rest p.2 := by rw [Decomp.IsImmediateGridded]

/-- Every immediate gridded witness tree is gridded along the same coordinate list. -/
theorem Decomp.IsImmediateGridded.isGridded {D : Decomp V k} {G : Fin k → Set V}
    {order : List (Fin k)} {T : WitnessTree V k} (h : D.IsImmediateGridded G order T) :
    D.IsGridded G order T := by
  induction order generalizing T with
  | nil => exact (D.isImmediateGridded_nil_iff G T).mp h
  | cons i rest ih =>
    cases T with
    | leaf v => exact False.elim ((D.isImmediateGridded_cons_leaf_iff G i rest v).mp h)
    | node v dir children =>
      obtain ⟨hall, rfl, -, hch⟩ :=
        (D.isImmediateGridded_cons_node_iff G i rest v dir children).mp h
      exact (D.isGridded_cons_node_iff G dir rest v dir children).mpr
        ⟨hall, rfl, fun p hp ↦ ih (hch p hp)⟩

/-- Equivalence between `Lamination.Decomp.IsImmediateGridded` and `Lamination.Decomp.IsGridded`
together with node immediacy at all prescribed depths $d < |\Pi|$. -/
theorem Decomp.isImmediateGridded_iff_nodesAtDepth (D : Decomp V k) (G : Fin k → Set V)
    (order : List (Fin k)) (T : WitnessTree V k) :
    D.IsImmediateGridded G order T ↔
      D.IsGridded G order T ∧
        ∀ (d : ℕ) (hd : d < order.length), ∀ N ∈ T.nodesAtDepth d,
          ∃ v children, N = .node v (order[d]'hd) children ∧
            D.IsNodeImmediate G (order[d]'hd) v children := by
  induction order generalizing T with
  | nil => simp
  | cons i rest ih =>
    cases T with
    | leaf v => simp
    | node v dir children =>
      constructor
      · intro h
        obtain ⟨-, rfl, himm0, hch⟩ :=
          (D.isImmediateGridded_cons_node_iff G i rest v dir children).mp h
        refine ⟨h.isGridded, fun d hd N hN ↦ ?_⟩
        cases d with
        | zero =>
          simp only [WitnessTree.nodesAtDepth_zero, List.mem_singleton] at hN
          subst hN; exact ⟨v, children, rfl, himm0⟩
        | succ d =>
          obtain ⟨p, hp, hNp⟩ := List.mem_flatMap.mp hN
          exact ((ih p.2).mp (hch p hp)).2 d (by simpa using hd) N hNp
      · rintro ⟨hgr, hdepth⟩
        obtain ⟨hall, rfl, hch_gr⟩ := (D.isGridded_cons_node_iff G i rest v dir children).mp hgr
        obtain ⟨w, ch, hw, himm0⟩ := hdepth 0 (by simp) (.node v dir children) (by simp)
        cases hw
        refine (D.isImmediateGridded_cons_node_iff G dir rest v dir children).mpr
          ⟨hall, rfl, himm0, fun p hp ↦ (ih p.2).mpr ⟨hch_gr p hp, fun d hd N hN ↦
            hdepth (d + 1) (Nat.succ_lt_succ hd) N (List.mem_flatMap.mpr ⟨p, hp, hN⟩)⟩⟩

/-- $T$ is a $(\Pi, \mathcal{G})$-gridded immediate witness tree for $v$ relative to $S$. -/
noncomputable def Decomp.IsImmediateGriddedWitnessTreeFor (D : Decomp V k) (G : Fin k → Set V)
    (order : List (Fin k)) (S : Set V) (T : WitnessTree V k) (v : V) : Prop :=
  D.IsGriddedWitnessTreeFor G order S T v ∧ D.IsImmediateGridded G order T

theorem Decomp.isImmediateGriddedWitnessTreeFor_def (D : Decomp V k) (G : Fin k → Set V)
    (order : List (Fin k)) (S : Set V) (T : WitnessTree V k) (v : V) :
    D.IsImmediateGriddedWitnessTreeFor G order S T v =
      (D.IsGriddedWitnessTreeFor G order S T v ∧ D.IsImmediateGridded G order T) := by rfl

@[simp, grind =]
theorem Decomp.isImmediateGriddedWitnessTreeFor_iff (D : Decomp V k) (G : Fin k → Set V)
    (order : List (Fin k)) (S : Set V) (T : WitnessTree V k) (v : V) :
    D.IsImmediateGriddedWitnessTreeFor G order S T v ↔
      D.IsGriddedWitnessTreeFor G order S T v ∧ D.IsImmediateGridded G order T := Iff.rfl

/-- The canonical coordinate projection grid $i \mapsto \pi_i(S)$ associated to a seed set $S$. -/
noncomputable def Decomp.projGrid (D : Decomp V k) (S : Set V) : Fin k → Set V :=
  fun i ↦ D.projW i '' S

theorem Decomp.projGrid_def (D : Decomp V k) (S : Set V) :
    D.projGrid S = fun i ↦ D.projW i '' S := by rfl

@[simp, grind =]
theorem Decomp.projGrid_apply (D : Decomp V k) (S : Set V) (i : Fin k) :
    D.projGrid S i = D.projW i '' S := by rfl

/-- Each slice $\pi_i(S)$ of `D.projGrid S` is finite when $S$ is finite. -/
theorem Decomp.finite_projGrid (D : Decomp V k) {S : Set V} (hS : S.Finite) (i : Fin k) :
    (D.projGrid S i).Finite := hS.image (D.projW i)

/-- Each slice $\pi_i(S)$ of `D.projGrid S` lies inside the coordinate summand $W_i$. -/
theorem Decomp.projGrid_subset_W (D : Decomp V k) (S : Set V) (i : Fin k) :
    D.projGrid S i ⊆ D.W i := by rintro _ ⟨x, -, rfl⟩; exact D.projW_mem_W i x

/-- The total $W$-projection $\pi(S)$ is contained in `D.gridSet (D.projGrid S)`. -/
theorem Decomp.image_projTotal_subset_gridSet_projGrid (D : Decomp V k) (S : Set V) :
    D.projTotal '' S ⊆ D.gridSet (D.projGrid S) := by
  rintro _ ⟨x, hx, rfl⟩
  exact D.mem_gridSet_iff.mpr ⟨D.projTotal_mem_W x, fun i ↦ by
    rw [D.projW_projTotal, D.projGrid_apply]; exact Set.mem_image_of_mem _ hx⟩

end ImmediateGriddedTrees

end Lamination
end Papers.arxiv_2608_07794
