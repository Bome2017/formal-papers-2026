module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Ulanovskii, Ilya Zlotnikov,
   "Periodic Non-uniqueness Sets for Shift-invariant Spaces and Parity-Based Obstructions to the
   Frame Property for Gabor Systems", arXiv:2606.31450, https://arxiv.org/abs/2606.31450v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2606_31450.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay

/-!
# Multi-Generator Periodic Non-Uniqueness Sets and Gabor Frame Obstructions

Formalizes Sections 3.2 and 5 of Alexander Ulanovskii and Ilya Zlotnikov, *"Periodic
Non-uniqueness Sets for Shift-invariant Spaces and Parity-Based Obstructions to the Frame Property
for Gabor Systems"* (`arXiv:2606.31450v1`), under standard Lean axioms.

## Main declarations

- Periodic sets, symmetries, `[0, 1)` cardinalities, and lattices (`Papers.arxiv_2606_31450`):
  `multiSetA`, `multiSetB`, `neg_image_multiSetA`, `neg_image_multiSetB`,
  `add_int_mem_multiSetA_iff`, `add_int_mem_multiSetB_iff`, `ncard_multiSetA_inter_Ico`,
  `ncard_multiSetB_inter_Ico`, `latticeNodesA`, `latticeNodesA_strictMono_bounds`,
  `multiSetA_latticeNodesA`, `latticeNodesB`, `latticeNodesB_strictMono_bounds`,
  `multiSetB_latticeNodesB`.
- Auxiliary periodizations, main theorems, corollaries, and `N = 2` Gaussian witnesses:
  `multiAuxF`, `multiAuxPhi`, `linearIndependent_multiAuxF`, `linearIndependent_multiAuxPhi`,
  `thm_multi_non_uniqueness_odd`, `thm_multi_non_uniqueness_even`, `thm_multi_non_uniqueness`,
  `cor_multiSetA_span_window`, `cor_multiSetB_span_window`, `cor_AN_g`,
  `witness_areMutuallyIndependent_even`, `witness_areMutuallyIndependent_odd`,
  `witness_thm_multi_non_uniqueness_even`, `witness_thm_multi_non_uniqueness_odd`,
  `witness_cor_multiSetB_span_window`, `witness_cor_multiSetA_span_window`.

## Source correspondence

From `arxiv.tex` (`arXiv:2606.31450v1`, Sections 3.2 & 5):
- Periodic sets & lattices (`arxiv.tex:280-286`): `multiSetA`, `multiSetB`,
  `ncard_multiSetA_inter_Ico`, `ncard_multiSetB_inter_Ico`, `latticeNodesA`,
  `multiSetA_latticeNodesA`, `latticeNodesB`, `multiSetB_latticeNodesB`.
- Multi-generator non-uniqueness (`arxiv.tex:291-295, 524-554`): `thm_multi_non_uniqueness_odd`,
  `thm_multi_non_uniqueness_even`, `thm_multi_non_uniqueness`.
- Span-window corollary and Gabor non-frame (`arxiv.tex:300-309, 545-547`):
  `cor_multiSetA_span_window`, `cor_multiSetB_span_window`, `cor_AN_g`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace

namespace Papers.arxiv_2606_31450

/-! ### 1. Periodic sets `A_N`, `B_N`, symmetries, `[0, 1)` cardinalities, and lattices -/

/-- `1`-periodic multi-generator odd-case set `A_N = ({±x_1, ..., ±x_{N-1}} ∪ {0, 1/2}) + ℤ`. -/
def multiSetA (N : ℕ) (x : Fin (N - 1) → ℝ) : Set ℝ :=
  {t : ℝ | ∃ s ∈ (Set.range x ∪ Set.range (fun i : Fin (N - 1) ↦ -x i)) ∪ {(0 : ℝ), (1 / 2 : ℝ)},
    ∃ m : ℤ, t = s + (m : ℝ)}

/-- Definitional equation for `multiSetA`. -/
theorem multiSetA_def (N : ℕ) (x : Fin (N - 1) → ℝ) :
    multiSetA N x = {t : ℝ | ∃ s ∈ (Set.range x ∪ Set.range (fun i : Fin (N - 1) ↦ -x i)) ∪
      {(0 : ℝ), (1 / 2 : ℝ)}, ∃ m : ℤ, t = s + (m : ℝ)} := by rfl

/-- Membership characterization for `multiSetA`. -/
@[simp, grind =]
theorem mem_multiSetA_iff {N : ℕ} {x : Fin (N - 1) → ℝ} {t : ℝ} :
    t ∈ multiSetA N x ↔ ∃ s ∈ (Set.range x ∪ Set.range (fun i : Fin (N - 1) ↦ -x i)) ∪
      {(0 : ℝ), (1 / 2 : ℝ)}, ∃ m : ℤ, t = s + (m : ℝ) := by rfl

/-- `1`-periodic multi-generator even-case set `B_N = ({±x_1, ..., ±x_{N-1}} ∪ {1/2}) + ℤ`. -/
def multiSetB (N : ℕ) (x : Fin (N - 1) → ℝ) : Set ℝ :=
  {t : ℝ | ∃ s ∈ (Set.range x ∪ Set.range (fun i : Fin (N - 1) ↦ -x i)) ∪ {(1 / 2 : ℝ)},
    ∃ m : ℤ, t = s + (m : ℝ)}

/-- Definitional equation for `multiSetB`. -/
theorem multiSetB_def (N : ℕ) (x : Fin (N - 1) → ℝ) :
    multiSetB N x = {t : ℝ | ∃ s ∈ (Set.range x ∪ Set.range (fun i : Fin (N - 1) ↦ -x i)) ∪
      {(1 / 2 : ℝ)}, ∃ m : ℤ, t = s + (m : ℝ)} := by rfl

/-- Membership characterization for `multiSetB`. -/
@[simp, grind =]
theorem mem_multiSetB_iff {N : ℕ} {x : Fin (N - 1) → ℝ} {t : ℝ} :
    t ∈ multiSetB N x ↔ ∃ s ∈ (Set.range x ∪ Set.range (fun i : Fin (N - 1) ↦ -x i)) ∪
      {(1 / 2 : ℝ)}, ∃ m : ℤ, t = s + (m : ℝ) := by rfl

private lemma neg_mem_multiSetA_of_mem {N : ℕ} {x : Fin (N - 1) → ℝ} {t : ℝ}
    (ht : t ∈ multiSetA N x) : -t ∈ multiSetA N x := by
  rw [mem_multiSetA_iff] at ht ⊢; obtain ⟨s, hs, m, rfl⟩ := ht
  rcases hs with (⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl)
  · exact ⟨-x i, Or.inl (Or.inr ⟨i, rfl⟩), -m, by push_cast; ring⟩
  · exact ⟨x i, Or.inl (Or.inl ⟨i, rfl⟩), -m, by push_cast; ring⟩
  · exact ⟨0, Or.inr (Or.inl rfl), -m, by push_cast; ring⟩
  · exact ⟨1 / 2, Or.inr (Or.inr rfl), -m - 1, by push_cast; ring⟩

/-- Negation invariance of `multiSetA N x`. -/
theorem neg_mem_multiSetA_iff {N : ℕ} {x : Fin (N - 1) → ℝ} {t : ℝ} :
    -t ∈ multiSetA N x ↔ t ∈ multiSetA N x :=
  ⟨fun h ↦ by simpa only [neg_neg] using neg_mem_multiSetA_of_mem h, neg_mem_multiSetA_of_mem⟩

/-- Reflection symmetry `Neg.neg '' multiSetA N x = multiSetA N x`. -/
theorem neg_image_multiSetA (N : ℕ) (x : Fin (N - 1) → ℝ) :
    Neg.neg '' multiSetA N x = multiSetA N x := by
  ext t; exact ⟨fun ⟨_, hu, hut⟩ ↦ hut ▸ neg_mem_multiSetA_of_mem hu,
    fun ht ↦ ⟨-t, neg_mem_multiSetA_of_mem ht, neg_neg t⟩⟩

/-- `1`-periodicity of `multiSetA N x`. -/
theorem add_int_mem_multiSetA_iff {N : ℕ} {x : Fin (N - 1) → ℝ} {t : ℝ} {m : ℤ} :
    t + (m : ℝ) ∈ multiSetA N x ↔ t ∈ multiSetA N x :=
  ⟨fun ⟨s, hs, k, hk⟩ ↦ ⟨s, hs, k - m, by push_cast; linarith⟩,
    fun ⟨s, hs, k, hk⟩ ↦ ⟨s, hs, k + m, by rw [hk]; push_cast; ring⟩⟩

private lemma neg_mem_multiSetB_of_mem {N : ℕ} {x : Fin (N - 1) → ℝ} {t : ℝ}
    (ht : t ∈ multiSetB N x) : -t ∈ multiSetB N x := by
  rw [mem_multiSetB_iff] at ht ⊢; obtain ⟨s, hs, m, rfl⟩ := ht
  rcases hs with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
  · exact ⟨-x i, Or.inl (Or.inr ⟨i, rfl⟩), -m, by push_cast; ring⟩
  · exact ⟨x i, Or.inl (Or.inl ⟨i, rfl⟩), -m, by push_cast; ring⟩
  · exact ⟨1 / 2, Or.inr rfl, -m - 1, by push_cast; ring⟩

/-- Negation invariance of `multiSetB N x`. -/
theorem neg_mem_multiSetB_iff {N : ℕ} {x : Fin (N - 1) → ℝ} {t : ℝ} :
    -t ∈ multiSetB N x ↔ t ∈ multiSetB N x :=
  ⟨fun h ↦ by simpa only [neg_neg] using neg_mem_multiSetB_of_mem h, neg_mem_multiSetB_of_mem⟩

/-- Reflection symmetry `Neg.neg '' multiSetB N x = multiSetB N x`. -/
theorem neg_image_multiSetB (N : ℕ) (x : Fin (N - 1) → ℝ) :
    Neg.neg '' multiSetB N x = multiSetB N x := by
  ext t; exact ⟨fun ⟨_, hu, hut⟩ ↦ hut ▸ neg_mem_multiSetB_of_mem hu,
    fun ht ↦ ⟨-t, neg_mem_multiSetB_of_mem ht, neg_neg t⟩⟩

/-- `1`-periodicity of `multiSetB N x`. -/
theorem add_int_mem_multiSetB_iff {N : ℕ} {x : Fin (N - 1) → ℝ} {t : ℝ} {m : ℤ} :
    t + (m : ℝ) ∈ multiSetB N x ↔ t ∈ multiSetB N x :=
  ⟨fun ⟨s, hs, k, hk⟩ ↦ ⟨s, hs, k - m, by push_cast; linarith⟩,
    fun ⟨s, hs, k, hk⟩ ↦ ⟨s, hs, k + m, by rw [hk]; push_cast; ring⟩⟩

private lemma int_eq_zero_of_add_mem_Ico {s : ℝ} {m : ℤ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hm : s + (m : ℝ) ∈ Set.Ico (0 : ℝ) 1) : m = 0 := by
  have h1 : (-1 : ℤ) < m := by exact_mod_cast (by push_cast; linarith [hm.1] : ((-1 : ℤ) : ℝ) < m)
  have h2 : m < (1 : ℤ) := by exact_mod_cast (by push_cast; linarith [hm.2] : (m : ℝ) < (1 : ℤ))
  omega

private lemma int_eq_one_of_neg_add_mem_Ico {s : ℝ} {m : ℤ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    (hm : -s + (m : ℝ) ∈ Set.Ico (0 : ℝ) 1) : m = 1 := by
  have h1 : (0 : ℤ) < m := by exact_mod_cast (by push_cast; linarith [hm.1] : ((0 : ℤ) : ℝ) < m)
  have h2 : m < (2 : ℤ) := by exact_mod_cast (by push_cast; linarith [hm.2] : (m : ℝ) < (2 : ℤ))
  omega

private lemma ncard_mirror_periodization_inter_Ico {N : ℕ} {x : Fin (N - 1) → ℝ}
    (hmono : StrictMono x) (hpos : ∀ i, 0 < x i) (hlt : ∀ i, x i < 1 / 2)
    (S₀ : Finset ℝ) (hS₀ : ∀ s ∈ S₀, s = 0 ∨ s = 1 / 2) :
    ({t : ℝ | ∃ s ∈ (Set.range x ∪ Set.range (fun i : Fin (N - 1) ↦ -x i)) ∪
      (S₀ : Set ℝ), ∃ m : ℤ, t = s + (m : ℝ)} ∩ Set.Ico 0 1).ncard = 2 * (N - 1) + S₀.card := by
  classical
  let S₁ : Finset ℝ := Finset.univ.image x
  let S₂ : Finset ℝ := Finset.univ.image (fun i : Fin (N - 1) ↦ 1 - x i)
  have hbds : ∀ s ∈ S₀, 0 ≤ s ∧ s < 1 := fun s hs ↦ by
    rcases hS₀ s hs with rfl | rfl <;> constructor <;> norm_num
  have heq : {t : ℝ | ∃ s ∈ (Set.range x ∪ Set.range (fun i : Fin (N - 1) ↦ -x i)) ∪
      (S₀ : Set ℝ), ∃ m : ℤ, t = s + (m : ℝ)} ∩ Set.Ico 0 1 = ↑(S₁ ∪ S₂ ∪ S₀) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Finset.coe_union,
      Set.mem_union, Set.mem_range, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
      true_and, S₁, S₂]
    refine ⟨fun ⟨⟨s, hs, m, ht⟩, ht0, ht1⟩ ↦ ?_, ?_⟩
    · subst ht; rcases hs with (⟨i, rfl⟩ | ⟨i, rfl⟩) | hs₀
      · rw [int_eq_zero_of_add_mem_Ico (hpos i).le ((hlt i).trans (by norm_num)) ⟨ht0, ht1⟩]
        exact Or.inl (Or.inl ⟨i, by simp⟩)
      · rw [int_eq_one_of_neg_add_mem_Ico (hpos i) (hlt i) ⟨ht0, ht1⟩]
        exact Or.inl (Or.inr ⟨i, by push_cast; ring⟩)
      · rw [int_eq_zero_of_add_mem_Ico (hbds s hs₀).1 (hbds s hs₀).2 ⟨ht0, ht1⟩]
        simpa using Or.inr hs₀
    · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ht₀)
      · exact ⟨⟨x i, Or.inl (Or.inl ⟨i, rfl⟩), 0, by simp⟩,
          (hpos i).le, (hlt i).trans (by norm_num)⟩
      · exact ⟨⟨-x i, Or.inl (Or.inr ⟨i, rfl⟩), 1, by push_cast; ring⟩,
          by linarith [hlt i], by linarith [hpos i]⟩
      · exact ⟨⟨t, Or.inr ht₀, 0, by simp⟩, (hbds t ht₀).1, (hbds t ht₀).2⟩
  have h12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ ht1 ht2 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ht2; linarith [hlt i, hlt j]
  have h120 : Disjoint (S₁ ∪ S₂) S₀ := Finset.disjoint_left.mpr fun _ ht12 ht0 ↦ by
    rcases Finset.mem_union.mp ht12 with ht | ht <;> obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      <;> rcases hS₀ _ ht0 with h | h <;> linarith [hpos i, hlt i]
  have hinj2 : Function.Injective (fun i : Fin (N - 1) ↦ 1 - x i) :=
    fun _ _ hij ↦ hmono.injective (by linarith)
  rw [heq, Set.ncard_coe_finset, Finset.card_union_of_disjoint h120,
    Finset.card_union_of_disjoint h12, Finset.card_image_of_injective _ hmono.injective,
    Finset.card_image_of_injective _ hinj2, Finset.card_univ, Fintype.card_fin]; ring

/-- `[0, 1)` cardinality of `multiSetA N x` under ordered nodes `0 < x₀ < ... < x_{N-2} < 1/2`. -/
theorem ncard_multiSetA_inter_Ico {N : ℕ} (hN : 1 ≤ N) {x : Fin (N - 1) → ℝ}
    (hmono : StrictMono x) (hpos : ∀ i, 0 < x i) (hlt : ∀ i, x i < 1 / 2) :
    (multiSetA N x ∩ Set.Ico 0 1).ncard = 2 * N := by
  classical
  have h := ncard_mirror_periodization_inter_Ico hmono hpos hlt {(0 : ℝ), (1 / 2 : ℝ)}
    (fun s hs ↦ by simpa using hs)
  rw [Finset.coe_insert, Finset.coe_singleton, Finset.card_pair (by norm_num)] at h
  rw [multiSetA_def, h]; omega

/-- `[0, 1)` cardinality of `multiSetB N x` under ordered nodes `0 < x₀ < ... < x_{N-2} < 1/2`. -/
theorem ncard_multiSetB_inter_Ico {N : ℕ} (hN : 1 ≤ N) {x : Fin (N - 1) → ℝ}
    (hmono : StrictMono x) (hpos : ∀ i, 0 < x i) (hlt : ∀ i, x i < 1 / 2) :
    (multiSetB N x ∩ Set.Ico 0 1).ncard = 2 * N - 1 := by
  classical
  have h := ncard_mirror_periodization_inter_Ico hmono hpos hlt {(1 / 2 : ℝ)}
    (fun s hs ↦ Or.inr (Finset.mem_singleton.mp hs))
  rw [Finset.coe_singleton, Finset.card_singleton] at h
  rw [multiSetB_def, h]; omega

/-- Lattice nodes `x_j = (j + 1) / (2N)` (`j : Fin (N - 1)`) generating `ℤ / (2N)`. -/
def latticeNodesA (N : ℕ) (j : Fin (N - 1)) : ℝ := ((j : ℝ) + 1) / (2 * (N : ℝ))

/-- Definitional equation for `latticeNodesA`. -/
theorem latticeNodesA_def (N : ℕ) (j : Fin (N - 1)) :
    latticeNodesA N j = ((j : ℝ) + 1) / (2 * (N : ℝ)) := by rfl

/-- Evaluation formula for `latticeNodesA`. -/
@[simp, grind =]
theorem latticeNodesA_apply (N : ℕ) (j : Fin (N - 1)) :
    latticeNodesA N j = ((j : ℝ) + 1) / (2 * (N : ℝ)) := by rfl

/-- Ordering and `(0, 1/2)` bounds for `latticeNodesA N` when `1 ≤ N`. -/
theorem latticeNodesA_strictMono_bounds {N : ℕ} (hN : 1 ≤ N) :
    StrictMono (latticeNodesA N) ∧ (∀ j, 0 < latticeNodesA N j) ∧
      (∀ j, latticeNodesA N j < 1 / 2) := by
  have hden : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  refine ⟨fun i j hij ↦ div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hij) hden,
    fun j ↦ div_pos (by positivity) hden, fun j ↦ ?_⟩
  simp only [latticeNodesA_apply, div_lt_div_iff₀ hden zero_lt_two]
  have hjr : ((j : ℕ) : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (by omega : (j : ℕ) + 1 < N)
  linarith

/-- Odd-case uniform lattice specialization `multiSetA N (latticeNodesA N) = ℤ / (2N)` (`1 ≤ N`). -/
theorem multiSetA_latticeNodesA {N : ℕ} (hN : 1 ≤ N) :
    multiSetA N (latticeNodesA N) = Set.range (fun m : ℤ ↦ (m : ℝ) / (2 * (N : ℝ))) := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  ext t; simp only [mem_multiSetA_iff, Set.mem_range]; constructor
  · rintro ⟨s, hs, k, rfl⟩; rcases hs with (⟨j, rfl⟩ | ⟨j, rfl⟩) | (rfl | rfl)
    · exact ⟨(j : ℤ) + 1 + 2 * (N : ℤ) * k, by
        simp only [latticeNodesA_apply]; push_cast; field_simp [hN_ne]⟩
    · exact ⟨-((j : ℤ) + 1) + 2 * (N : ℤ) * k, by
        simp only [latticeNodesA_apply]; push_cast; field_simp [hN_ne]⟩
    · exact ⟨2 * (N : ℤ) * k, by push_cast; field_simp [hN_ne]; ring⟩
    · exact ⟨(N : ℤ) + 2 * (N : ℤ) * k, by push_cast; field_simp [hN_ne]⟩
  · rintro ⟨m, rfl⟩
    let d : ℤ := 2 * (N : ℤ); have hd : 0 < d := by omega
    let r : ℤ := m % d; let k : ℤ := m / d
    have hm_eq : m = r + d * k := (Int.emod_add_mul_ediv m d).symm
    have hr0 : 0 ≤ r := Int.emod_nonneg m hd.ne'; have hrd : r < d := Int.emod_lt_of_pos m hd
    rcases lt_trichotomy r (N : ℤ) with hr_lt | hr_eq | hr_gt
    · rcases eq_or_lt_of_le hr0 with hr_z | hr_pos
      · exact ⟨0, Or.inr (Or.inl rfl), k, by
          rw [hm_eq, ← hr_z]; push_cast [d]; field_simp [hN_ne]; ring⟩
      · let j : Fin (N - 1) := ⟨(r - 1).toNat, by omega⟩
        have hj : (j : ℝ) + 1 = (r : ℝ) := by exact_mod_cast (by dsimp [j]; omega : (j : ℤ) + 1 = r)
        exact ⟨latticeNodesA N j, Or.inl (Or.inl ⟨j, rfl⟩), k, by
          simp only [latticeNodesA_apply, hj]; rw [hm_eq]; push_cast [d]; field_simp [hN_ne]⟩
    · exact ⟨1 / 2, Or.inr (Or.inr rfl), k, by rw [hm_eq, hr_eq]; push_cast [d]; field_simp [hN_ne]⟩
    · let j : Fin (N - 1) := ⟨(d - r - 1).toNat, by omega⟩
      have hj : (j : ℝ) + 1 = (d : ℝ) - (r : ℝ) := by
        exact_mod_cast (by dsimp [j]; omega : (j : ℤ) + 1 = d - r)
      exact ⟨-latticeNodesA N j, Or.inl (Or.inr ⟨j, rfl⟩), k + 1, by
        simp only [latticeNodesA_apply, hj]; rw [hm_eq]; push_cast [d]; field_simp [hN_ne]; ring⟩

/-- Lattice nodes `x_j = 1/(4N - 2) + j/(2N - 1)` (`j : Fin (N - 1)`) for `B_N`. -/
def latticeNodesB (N : ℕ) (j : Fin (N - 1)) : ℝ :=
  1 / (4 * (N : ℝ) - 2) + (j : ℝ) / (2 * (N : ℝ) - 1)

/-- Definitional equation for `latticeNodesB`. -/
theorem latticeNodesB_def (N : ℕ) (j : Fin (N - 1)) :
    latticeNodesB N j = 1 / (4 * (N : ℝ) - 2) + (j : ℝ) / (2 * (N : ℝ) - 1) := by rfl

/-- Evaluation formula for `latticeNodesB`. -/
@[simp, grind =]
theorem latticeNodesB_apply (N : ℕ) (j : Fin (N - 1)) :
    latticeNodesB N j = 1 / (4 * (N : ℝ) - 2) + (j : ℝ) / (2 * (N : ℝ) - 1) := by rfl

/-- Ordering and `(0, 1/2)` bounds for `latticeNodesB N` when `1 ≤ N`. -/
theorem latticeNodesB_strictMono_bounds {N : ℕ} (hN : 1 ≤ N) :
    StrictMono (latticeNodesB N) ∧ (∀ j, 0 < latticeNodesB N j) ∧
      (∀ j, latticeNodesB N j < 1 / 2) := by
  have h1 : (0 : ℝ) < 2 * (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  refine ⟨fun i j hij ↦ add_lt_add_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) h1) _,
    fun j ↦ add_pos_of_pos_of_nonneg (div_pos one_pos (by linarith))
      (div_nonneg (Nat.cast_nonneg _) h1.le), fun j ↦ ?_⟩
  simp only [latticeNodesB_apply]
  have hjr : 2 * ((j : ℕ) : ℝ) + 2 < 2 * (N : ℝ) := by
    exact_mod_cast (by omega : 2 * (j : ℕ) + 2 < 2 * N)
  rw [show 4 * (N : ℝ) - 2 = 2 * (2 * (N : ℝ) - 1) by ring,
    show 1 / (2 * (2 * (N : ℝ) - 1)) + (j : ℝ) / (2 * (N : ℝ) - 1) =
      (1 + 2 * (j : ℝ)) / (2 * (2 * (N : ℝ) - 1)) by field_simp [h1.ne'],
    div_lt_div_iff₀ (mul_pos zero_lt_two h1) zero_lt_two]
  linarith

/-- Even-case shifted lattice `multiSetB N (latticeNodesB N) = (ℤ + 1/2) / (2N - 1)` (`1 ≤ N`). -/
theorem multiSetB_latticeNodesB {N : ℕ} (hN : 1 ≤ N) :
    multiSetB N (latticeNodesB N) =
      Set.range (fun m : ℤ ↦ ((m : ℝ) + 1 / 2) / (2 * (N : ℝ) - 1)) := by
  have h1 : 2 * (N : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hden : 4 * (N : ℝ) - 2 = 2 * (2 * (N : ℝ) - 1) := by ring
  ext t; simp only [mem_multiSetB_iff, Set.mem_range]; constructor
  · rintro ⟨s, hs, k, rfl⟩; rcases hs with (⟨j, rfl⟩ | ⟨j, rfl⟩) | rfl
    · exact ⟨(j : ℤ) + (2 * (N : ℤ) - 1) * k, by
        simp only [latticeNodesB_apply, hden]; push_cast; rw [div_eq_iff h1]; field_simp [h1]; ring⟩
    · exact ⟨-(j : ℤ) - 1 + (2 * (N : ℤ) - 1) * k, by
        simp only [latticeNodesB_apply, hden]; push_cast; rw [div_eq_iff h1]; field_simp [h1]; ring⟩
    · exact ⟨(N : ℤ) - 1 + (2 * (N : ℤ) - 1) * k, by push_cast; rw [div_eq_iff h1]; ring⟩
  · rintro ⟨m, rfl⟩
    let d : ℤ := 2 * (N : ℤ) - 1; have hd : 0 < d := by omega
    let r : ℤ := m % d; let k : ℤ := m / d
    have hm_eq : m = r + d * k := (Int.emod_add_mul_ediv m d).symm
    have hr0 : 0 ≤ r := Int.emod_nonneg m hd.ne'; have hrd : r < d := Int.emod_lt_of_pos m hd
    rcases lt_trichotomy r ((N : ℤ) - 1) with hr_lt | hr_eq | hr_gt
    · let j : Fin (N - 1) := ⟨r.toNat, by omega⟩
      have hj : (j : ℝ) = (r : ℝ) := by exact_mod_cast (by dsimp [j]; omega : (j : ℤ) = r)
      exact ⟨latticeNodesB N j, Or.inl (Or.inl ⟨j, rfl⟩), k, by
        simp only [latticeNodesB_apply, hj, hden]; rw [hm_eq]; push_cast [d]
        rw [div_eq_iff h1]; field_simp [h1]; ring⟩
    · exact ⟨1 / 2, Or.inr rfl, k, by rw [hm_eq, hr_eq]; push_cast [d]; rw [div_eq_iff h1]; ring⟩
    · let j : Fin (N - 1) := ⟨(2 * (N : ℤ) - 2 - r).toNat, by omega⟩
      have hj : (j : ℝ) = 2 * (N : ℝ) - 2 - (r : ℝ) := by
        exact_mod_cast (by dsimp [j]; omega : (j : ℤ) = 2 * (N : ℤ) - 2 - r)
      exact ⟨-latticeNodesB N j, Or.inl (Or.inr ⟨j, rfl⟩), k + 1, by
        simp only [latticeNodesB_apply, hj, hden]; rw [hm_eq]; push_cast [d]
        rw [div_eq_iff h1]; field_simp [h1]; ring⟩

/-! ### 2. Auxiliary periodizations `F_j`, `Φ_j` and linear independence -/

/-- Odd-case auxiliary periodization `F(g)(x) = ∑_{n ∈ ℤ} g(x - n)`. -/
def multiAuxF (g : ℝ → ℂ) (x : ℝ) : ℂ := Gabor.shiftSeries g (fun _ : ℤ ↦ 1) x
/-- Definitional equation for `multiAuxF`. -/
theorem multiAuxF_def (g : ℝ → ℂ) (x : ℝ) :
    multiAuxF g x = Gabor.shiftSeries g (fun _ : ℤ ↦ 1) x := by rfl
/-- Evaluation formula for `multiAuxF`. -/
@[simp, grind =]
theorem multiAuxF_apply (g : ℝ → ℂ) (x : ℝ) :
    multiAuxF g x = Gabor.shiftSeries g (fun _ : ℤ ↦ 1) x := by rfl

/-- Integer-shift periodicity `multiAuxF g (x + m) = multiAuxF g x`. -/
theorem multiAuxF_add_int (g : ℝ → ℂ) (x : ℝ) (m : ℤ) :
    multiAuxF g (x + (m : ℝ)) = multiAuxF g x := by rw [multiAuxF_apply, shiftSeries_add_int]; rfl

/-- `1`-periodicity `multiAuxF g (x + 1) = multiAuxF g x`. -/
theorem multiAuxF_add_one (g : ℝ → ℂ) (x : ℝ) : multiAuxF g (x + 1) = multiAuxF g x := by
  simpa only [Int.cast_one] using multiAuxF_add_int g x 1

/-- Oddness `multiAuxF g (-x) = -multiAuxF g x` when `g` is odd. -/
theorem multiAuxF_neg_of_odd {g : ℝ → ℂ} (hodd : Function.Odd g) (x : ℝ) :
    multiAuxF g (-x) = -multiAuxF g x := by
  simp only [multiAuxF_apply, Gabor.shiftSeries_apply, one_mul,
    ← (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ g (-x - (n : ℝ)))]
  exact (tsum_congr fun n ↦ by
    simp only [Equiv.neg_apply, Int.cast_neg]
    rw [show -x - -(n : ℝ) = -(x - (n : ℝ)) by ring, hodd (x - (n : ℝ))]).trans tsum_neg

/-- Vanishing at `0`: `multiAuxF g 0 = 0` when `g` is odd. -/
theorem multiAuxF_zero_of_odd {g : ℝ → ℂ} (hodd : Function.Odd g) : multiAuxF g 0 = 0 := by
  have h := multiAuxF_neg_of_odd hodd 0; rw [neg_zero] at h; linear_combination h / 2

/-- Vanishing at `1/2`: `multiAuxF g (1 / 2) = 0` when `g` is odd. -/
theorem multiAuxF_half_of_odd {g : ℝ → ℂ} (hodd : Function.Odd g) : multiAuxF g (1 / 2) = 0 := by
  have ha := multiAuxF_add_one g (-1 / 2); rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at ha
  have hb : multiAuxF g (-1 / 2) = -multiAuxF g (1 / 2) := by
    simpa only [show -(1 / 2 : ℝ) = -1 / 2 by ring] using multiAuxF_neg_of_odd hodd (1 / 2)
  linear_combination (ha.trans hb) / 2

/-- Even-case auxiliary alternating series `Φ(g)(x) = ∑_{n ∈ ℤ} (-1)^n g(x - n)`. -/
def multiAuxPhi (g : ℝ → ℂ) (x : ℝ) : ℂ := Gabor.shiftSeries g (fun n : ℤ ↦ (-1 : ℂ) ^ n) x
/-- Definitional equation for `multiAuxPhi`. -/
theorem multiAuxPhi_def (g : ℝ → ℂ) (x : ℝ) :
    multiAuxPhi g x = Gabor.shiftSeries g (fun n : ℤ ↦ (-1 : ℂ) ^ n) x := by rfl
/-- Evaluation formula for `multiAuxPhi`. -/
@[simp, grind =]
theorem multiAuxPhi_apply (g : ℝ → ℂ) (x : ℝ) :
    multiAuxPhi g x = Gabor.shiftSeries g (fun n : ℤ ↦ (-1 : ℂ) ^ n) x := by rfl

/-- Integer-shift quasi-periodicity `multiAuxPhi g (x + m) = (-1)^m * multiAuxPhi g x`. -/
theorem multiAuxPhi_add_int (g : ℝ → ℂ) (x : ℝ) (m : ℤ) :
    multiAuxPhi g (x + (m : ℝ)) = (-1 : ℂ) ^ m * multiAuxPhi g x := by
  rw [multiAuxPhi_apply, shiftSeries_add_int, multiAuxPhi_apply, Gabor.shiftSeries_apply,
    Gabor.shiftSeries_apply, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring

/-- `1`-antiperiodicity `multiAuxPhi g (x + 1) = -multiAuxPhi g x`. -/
theorem multiAuxPhi_add_one (g : ℝ → ℂ) (x : ℝ) : multiAuxPhi g (x + 1) = -multiAuxPhi g x := by
  simpa only [Int.cast_one, zpow_one, neg_one_mul] using multiAuxPhi_add_int g x 1

/-- `2`-periodicity `multiAuxPhi g (x + 2) = multiAuxPhi g x`. -/
theorem multiAuxPhi_add_two (g : ℝ → ℂ) (x : ℝ) : multiAuxPhi g (x + 2) = multiAuxPhi g x := by
  rw [show x + 2 = (x + 1) + 1 by ring, multiAuxPhi_add_one, multiAuxPhi_add_one, neg_neg]

/-- Evenness `multiAuxPhi g (-x) = multiAuxPhi g x` when `g` is even. -/
theorem multiAuxPhi_neg_of_even {g : ℝ → ℂ} (heven : Function.Even g) (x : ℝ) :
    multiAuxPhi g (-x) = multiAuxPhi g x := by
  simp only [multiAuxPhi_apply, Gabor.shiftSeries_apply,
    ← (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ (-1 : ℂ) ^ n * g (-x - (n : ℝ)))]
  refine tsum_congr fun n ↦ ?_
  have hpow : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  simp only [Equiv.neg_apply, Int.cast_neg, hpow]
  rw [show -x - -(n : ℝ) = -(x - (n : ℝ)) by ring, heven (x - (n : ℝ))]

/-- Vanishing at `1/2`: `multiAuxPhi g (1 / 2) = 0` when `g` is even. -/
theorem multiAuxPhi_half_of_even {g : ℝ → ℂ} (heven : Function.Even g) :
    multiAuxPhi g (1 / 2) = 0 := by
  have ha := multiAuxPhi_add_one g (-1 / 2); rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at ha
  have h2 : multiAuxPhi g (-1 / 2) = multiAuxPhi g (1 / 2) := by
    simpa only [show -(1 / 2 : ℝ) = -1 / 2 by ring] using multiAuxPhi_neg_of_even heven (1 / 2)
  rw [h2] at ha; linear_combination ha / 2

private lemma linearIndependent_shiftSeries_of_unit_seq {N : ℕ} {g : Fin N → ℝ → ℂ}
    (hg : ∀ j : Fin N, Gabor.IsContWiener (g j)) (hmi : Gabor.AreMutuallyIndependent g)
    {u : ℤ → ℂ} (hu : ∀ n : ℤ, ‖u n‖ = 1) :
    LinearIndependent ℂ (fun j : Fin N ↦ Gabor.shiftSeries (g j) u) := by
  rw [Fintype.linearIndependent_iff]; intro α hsum j₀
  obtain ⟨hstab, huniq⟩ := Gabor.areMutuallyIndependent_iff.mp hmi
  have hf₁ : ∀ j, Gabor.memShiftInvariantInfty (g j) (α j • Gabor.shiftSeries (g j) u) := fun j ↦
    Gabor.memShiftInvariantInfty_iff.mpr ⟨fun n ↦ α j * u n,
      ⟨‖α j‖, by rintro _ ⟨n, rfl⟩; dsimp only; rw [norm_mul, hu n, mul_one]⟩,
      fun x ↦ (Gabor.shiftSeries_const_mul_right (g j) (α j) u x).symm⟩
  have hf₂ : ∀ j, Gabor.memShiftInvariantInfty (g j) (0 : ℝ → ℂ) := fun j ↦
    Gabor.memShiftInvariantInfty_iff.mpr
      ⟨0, ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩, fun x ↦ (Gabor.shiftSeries_zero_right (g j) x).symm⟩
  have hj₀ := huniq _ _ hf₁ hf₂ (by simpa using hsum) j₀
  have hzero : ∀ x : ℝ, Gabor.shiftSeries (g j₀) (fun n ↦ α j₀ * u n) x = 0 := fun x ↦
    (Gabor.shiftSeries_const_mul_right (g j₀) (α j₀) u x).trans (congrFun hj₀ x)
  obtain ⟨A, _, hA, _, hbd⟩ := Gabor.HasStableShiftsLp.iSup_bounds_of_top
    (hg j₀).continuous (hg j₀).memWienerShiftSpace ((hstab j₀).hasStableShiftsLp le_top)
  let c : lp (fun _ : ℤ ↦ ℂ) ⊤ := ⟨fun n ↦ α j₀ * u n,
    memℓp_infty_iff.mpr ⟨‖α j₀‖, by rintro _ ⟨n, rfl⟩; dsimp only; rw [norm_mul, hu n, mul_one]⟩⟩
  have hsup0 : (⨆ x : ℝ, ‖Gabor.shiftSeries (g j₀) c x‖) = 0 := by
    change (⨆ x : ℝ, ‖Gabor.shiftSeries (g j₀) (fun n ↦ α j₀ * u n) x‖) = 0
    simp_rw [hzero, norm_zero, ciSup_const]
  have hc0 : ‖α j₀‖ = ‖(c : ℤ → ℂ) 0‖ := by
    change ‖α j₀‖ = ‖α j₀ * u 0‖; rw [norm_mul, hu 0, mul_one]
  have hle : A * ‖α j₀‖ ≤ 0 := by
    calc A * ‖α j₀‖ = A * ‖(c : ℤ → ℂ) 0‖ := by rw [hc0]
      _ ≤ A * ‖c‖ := mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero c 0) hA.le
      _ ≤ ⨆ x : ℝ, ‖Gabor.shiftSeries (g j₀) c x‖ := (hbd c).1
      _ = 0 := hsup0
  exact norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg _))

/-- Linear independence of `(multiAuxF (g j))_{j : Fin N}` from mutual independence. -/
theorem linearIndependent_multiAuxF {N : ℕ} {g : Fin N → ℝ → ℂ}
    (hg : ∀ j : Fin N, Gabor.IsContWiener (g j)) (hmi : Gabor.AreMutuallyIndependent g) :
    LinearIndependent ℂ (fun j : Fin N ↦ multiAuxF (g j)) :=
  linearIndependent_shiftSeries_of_unit_seq hg hmi fun _ ↦ norm_one

/-- Linear independence of `(multiAuxPhi (g j))_{j : Fin N}` from mutual independence. -/
theorem linearIndependent_multiAuxPhi {N : ℕ} {g : Fin N → ℝ → ℂ}
    (hg : ∀ j : Fin N, Gabor.IsContWiener (g j)) (hmi : Gabor.AreMutuallyIndependent g) :
    LinearIndependent ℂ (fun j : Fin N ↦ multiAuxPhi (g j)) :=
  linearIndependent_shiftSeries_of_unit_seq hg hmi fun n ↦ by
    rw [norm_zpow, norm_neg, norm_one, one_zpow]

/-! ### 3. Multi-generator non-uniqueness and Gabor non-frame corollaries -/

private lemma isContWiener_linearComb {N : ℕ} (α : Fin N → ℂ) {g : Fin N → ℝ → ℂ}
    (hg : ∀ j : Fin N, Gabor.IsContWiener (g j)) :
    Gabor.IsContWiener (fun t ↦ ∑ j : Fin N, α j * g j t) := by
  have hcont : Continuous (fun t : ℝ ↦ ∑ j : Fin N, α j * g j t) := by
    have hgj : ∀ j : Fin N, Continuous (g j) := fun j ↦ (hg j).continuous
    fun_prop
  refine Gabor.isContWiener_iff.mpr ⟨hcont, ?_⟩
  have hzero : Gabor.MemWienerShiftSpace (fun _ : ℝ ↦ (0 : ℂ)) :=
    Gabor.memWienerShiftSpace_iff.mpr ⟨aestronglyMeasurable_zero, 0, fun _ ↦ le_rfl,
      summable_zero, fun _ _ _ ↦ by simp⟩
  have hsum : ∀ s : Finset (Fin N),
      Gabor.MemWienerShiftSpace (fun t ↦ ∑ j ∈ s, α j * g j t) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hzero
    | @insert a s has ih =>
        simpa only [Finset.sum_insert has] using
          ((hg a).memWienerShiftSpace.const_mul (α a)).add ih
  exact hsum Finset.univ

private lemma exists_unit_shift_witness {N : ℕ} (hN : 1 ≤ N) {g : Fin N → ℝ → ℂ}
    (hg : ∀ j, Gabor.IsContWiener (g j)) (hmi : Gabor.AreMutuallyIndependent g)
    {u : ℤ → ℂ} (hu : ∀ n : ℤ, ‖u n‖ = 1) (x : Fin (N - 1) → ℝ) :
    ∃ α : Fin N → ℂ, α ≠ 0 ∧
      let w : ℝ → ℂ := fun t ↦ ∑ j : Fin N, α j * g j t
      let F : ℝ → ℂ := fun t ↦ ∑ j : Fin N, α j * Gabor.shiftSeries (g j) u t
      F ≠ 0 ∧ (∀ i : Fin (N - 1), F (x i) = 0) ∧
        Gabor.memMultiShiftInvariantInfty g F ∧ Gabor.memShiftInvariantInfty w F ∧
        w ∈ Submodule.span ℂ (Set.range g) ∧ Gabor.IsContWiener w ∧ w ≠ 0 := by
  let T : (Fin N → ℂ) →ₗ[ℂ] (Fin (N - 1) → ℂ) :=
    { toFun := fun α i ↦ ∑ j : Fin N, α j * Gabor.shiftSeries (g j) u (x i)
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hdim : Module.finrank ℂ (Fin (N - 1) → ℂ) < Module.finrank ℂ (Fin N → ℂ) := by
    simp only [Module.finrank_fin_fun]; exact Nat.sub_lt hN zero_lt_one
  obtain ⟨α, hα_ker, hα_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := T) hdim)
  have hα_van : ∀ i : Fin (N - 1), ∑ j : Fin N, α j * Gabor.shiftSeries (g j) u (x i) = 0 :=
    fun i ↦ congrFun (LinearMap.mem_ker.mp hα_ker) i
  let w : ℝ → ℂ := fun t ↦ ∑ j : Fin N, α j * g j t
  let F : ℝ → ℂ := fun t ↦ ∑ j : Fin N, α j * Gabor.shiftSeries (g j) u t
  have hF_ne : F ≠ 0 := fun hF0 ↦ hα_ne (funext fun j ↦
    (Fintype.linearIndependent_iff.mp (linearIndependent_shiftSeries_of_unit_seq hg hmi hu)) α
      (funext fun t ↦ by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
          congrFun hF0 t) j)
  have hF_multi : Gabor.memMultiShiftInvariantInfty g F :=
    Gabor.memMultiShiftInvariantInfty_iff.mpr
      ⟨fun j n ↦ α j * u n,
        fun j ↦ ⟨‖α j‖, by rintro _ ⟨n, rfl⟩; dsimp only; rw [norm_mul, hu n, mul_one]⟩,
        fun t ↦ ((Gabor.multiShiftSeries_apply g _ t).trans
          (Finset.sum_congr rfl fun j _ ↦
            Gabor.shiftSeries_const_mul_right (g j) (α j) u t)).symm⟩
  have hF_single : Gabor.memShiftInvariantInfty w F := by
    refine Gabor.memShiftInvariantInfty_iff.mpr
      ⟨u, ⟨1, by rintro _ ⟨n, rfl⟩; exact (hu n).le⟩, fun t ↦ ?_⟩
    have hsum_j : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        Summable (fun n : ℤ ↦ α j * (u n * g j (t - (n : ℝ)))) := fun j _ ↦ by
      refine Summable.of_norm ?_
      rw [show (fun n : ℤ ↦ ‖α j * (u n * g j (t - (n : ℝ)))‖) =
          fun n : ℤ ↦ ‖α j‖ * ‖g j (t - (n : ℝ))‖ from funext fun n ↦ by
        rw [norm_mul, norm_mul, hu n, one_mul]]
      exact ((hg j).memWienerShiftSpace.summable_norm_shift t).mul_left ‖α j‖
    rw [Gabor.shiftSeries_apply]; dsimp only [F, w]
    simp_rw [Gabor.shiftSeries_apply, ← tsum_mul_left, ← Summable.tsum_finsetSum hsum_j]
    exact tsum_congr fun n ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hw_span : w ∈ Submodule.span ℂ (Set.range g) := by
    rw [show w = ∑ j : Fin N, α j • g j from funext fun _ ↦ by simp [w, Finset.sum_apply]]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (α j) (Submodule.subset_span (Set.mem_range_self j))
  have hw_ne : w ≠ 0 := fun hw0 ↦ hF_ne <| by
    obtain ⟨c, _, hc⟩ := Gabor.memShiftInvariantInfty_iff.mp hF_single
    exact funext fun t ↦ by rw [hc t, hw0, Gabor.shiftSeries_zero_left, Pi.zero_apply]
  exact ⟨α, hα_ne, hF_ne, hα_van, hF_multi, hF_single, hw_span, isContWiener_linearComb α hg, hw_ne⟩

private lemma multiAuxF_comb_vanish_multiSetA {N : ℕ} {g : Fin N → ℝ → ℂ} (α : Fin N → ℂ)
    (hodd : ∀ j, Function.Odd (g j)) {x : Fin (N - 1) → ℝ}
    (hvan : ∀ i : Fin (N - 1), ∑ j : Fin N, α j * multiAuxF (g j) (x i) = 0) :
    ∀ t ∈ multiSetA N x, ∑ j : Fin N, α j * multiAuxF (g j) t = 0 := by
  intro t ht; rw [mem_multiSetA_iff] at ht; obtain ⟨s, hs, m, rfl⟩ := ht
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [multiAuxF_add_int]]
  rcases hs with (⟨i, rfl⟩ | ⟨i, rfl⟩) | (rfl | rfl)
  · exact hvan i
  · rw [show (∑ j : Fin N, α j * multiAuxF (g j) (-x i)) =
        -∑ j : Fin N, α j * multiAuxF (g j) (x i) by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [multiAuxF_neg_of_odd (hodd j), mul_neg]]
    rw [hvan i, neg_zero]
  · simp_rw [multiAuxF_zero_of_odd (hodd _), mul_zero, Finset.sum_const_zero]
  · simp_rw [multiAuxF_half_of_odd (hodd _), mul_zero, Finset.sum_const_zero]

private lemma multiAuxPhi_comb_vanish_multiSetB {N : ℕ} {g : Fin N → ℝ → ℂ} (α : Fin N → ℂ)
    (heven : ∀ j, Function.Even (g j)) {x : Fin (N - 1) → ℝ}
    (hvan : ∀ i : Fin (N - 1), ∑ j : Fin N, α j * multiAuxPhi (g j) (x i) = 0) :
    ∀ t ∈ multiSetB N x, ∑ j : Fin N, α j * multiAuxPhi (g j) t = 0 := by
  intro t ht; rw [mem_multiSetB_iff] at ht; obtain ⟨s, hs, m, rfl⟩ := ht
  rw [show (∑ j : Fin N, α j * multiAuxPhi (g j) (s + (m : ℝ))) =
      (-1 : ℂ) ^ m * ∑ j : Fin N, α j * multiAuxPhi (g j) s by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [multiAuxPhi_add_int]; ring]
  suffices hs0 : ∑ j : Fin N, α j * multiAuxPhi (g j) s = 0 by rw [hs0, mul_zero]
  rcases hs with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
  · exact hvan i
  · rw [Finset.sum_congr rfl fun j _ ↦ by rw [multiAuxPhi_neg_of_even (heven j)]]; exact hvan i
  · simp_rw [multiAuxPhi_half_of_even (heven _), mul_zero, Finset.sum_const_zero]

/-- Multi-generator non-uniqueness (odd case): for mutually independent odd windows
`g₀, ..., g_{N-1}` in `W₀` (`1 ≤ N`), no set `multiSetA N x` is a uniqueness set for `V^∞(g)`. -/
theorem thm_multi_non_uniqueness_odd {N : ℕ} (hN : 1 ≤ N) {g : Fin N → ℝ → ℂ}
    (hg : ∀ j, Gabor.IsContWiener (g j)) (hmi : Gabor.AreMutuallyIndependent g)
    (hodd : ∀ j, Function.Odd (g j)) (x : Fin (N - 1) → ℝ) :
    ¬ Gabor.IsMultiUniquenessSetInfty g (multiSetA N x) := by
  obtain ⟨α, _, hF_ne, hvan, hF_multi, _⟩ :=
    exists_unit_shift_witness hN hg hmi (u := fun _ ↦ 1) (fun _ ↦ norm_one) x
  exact fun hUS ↦ hF_ne (Gabor.isMultiUniquenessSetInfty_iff.mp hUS _ hF_multi
    (multiAuxF_comb_vanish_multiSetA α hodd hvan))

/-- Multi-generator non-uniqueness (even case): for mutually independent even windows
`g₀, ..., g_{N-1}` in `W₀` (`1 ≤ N`), no set `multiSetB N x` is a uniqueness set for `V^∞(g)`. -/
theorem thm_multi_non_uniqueness_even {N : ℕ} (hN : 1 ≤ N) {g : Fin N → ℝ → ℂ}
    (hg : ∀ j, Gabor.IsContWiener (g j)) (hmi : Gabor.AreMutuallyIndependent g)
    (heven : ∀ j, Function.Even (g j)) (x : Fin (N - 1) → ℝ) :
    ¬ Gabor.IsMultiUniquenessSetInfty g (multiSetB N x) := by
  obtain ⟨α, _, hF_ne, hvan, hF_multi, _⟩ := exists_unit_shift_witness hN hg hmi
    (u := fun n ↦ (-1 : ℂ) ^ n) (fun n ↦ by rw [norm_zpow, norm_neg, norm_one, one_zpow]) x
  exact fun hUS ↦ hF_ne (Gabor.isMultiUniquenessSetInfty_iff.mp hUS _ hF_multi
    (multiAuxPhi_comb_vanish_multiSetB α heven hvan))

/-- Bundled multi-generator non-uniqueness of `multiSetA N x` (odd windows) and `multiSetB N x`
(even windows) for `V^∞(g)`. -/
theorem thm_multi_non_uniqueness {N : ℕ} (hN : 1 ≤ N) {g : Fin N → ℝ → ℂ}
    (hg : ∀ j, Gabor.IsContWiener (g j)) (hmi : Gabor.AreMutuallyIndependent g)
    (x : Fin (N - 1) → ℝ) :
    ((∀ j, Function.Odd (g j)) → ¬ Gabor.IsMultiUniquenessSetInfty g (multiSetA N x)) ∧
      ((∀ j, Function.Even (g j)) → ¬ Gabor.IsMultiUniquenessSetInfty g (multiSetB N x)) :=
  ⟨fun hodd ↦ thm_multi_non_uniqueness_odd hN hg hmi hodd x,
    fun heven ↦ thm_multi_non_uniqueness_even hN hg hmi heven x⟩

/-- Odd-case span-window non-uniqueness and Gabor non-frame corollary with explicit coefficients
`α ≠ 0` such that `w = ∑ j, α j * g j` fails uniqueness on `multiSetA N x` and fails the Gabor
frame property on `multiSetA N x × ℤ`. -/
theorem cor_multiSetA_span_window {N : ℕ} (hN : 1 ≤ N) {g : Fin N → ℝ → ℂ}
    (hg : ∀ j, Gabor.IsContWiener (g j)) (hmi : Gabor.AreMutuallyIndependent g)
    (hodd : ∀ j, Function.Odd (g j)) (x : Fin (N - 1) → ℝ) :
    ∃ α : Fin N → ℂ, α ≠ 0 ∧
      let w : ℝ → ℂ := fun t ↦ ∑ j : Fin N, α j * g j t
      w ∈ Submodule.span ℂ (Set.range g) ∧ w ≠ 0 ∧ Gabor.IsContWiener w ∧ Function.Odd w ∧
        ¬ Gabor.IsUniquenessSetInfty w (multiSetA N x) ∧
        ¬ Gabor.IsGeneralGaborFrame w (multiSetA N x) (Set.range ((↑) : ℤ → ℝ)) := by
  obtain ⟨α, hα_ne, hF_ne, hvan, _, hF_single, hw_span, hw_cw, hw_ne⟩ :=
    exists_unit_shift_witness hN hg hmi (u := fun _ ↦ 1) (fun _ ↦ norm_one) x
  have hw_odd : Function.Odd (fun t ↦ ∑ j : Fin N, α j * g j t) := fun t ↦ by
    change (∑ j : Fin N, α j * g j (-t)) = -∑ j : Fin N, α j * g j t
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hodd j t, mul_neg]
  have hnot_us : ¬ Gabor.IsUniquenessSetInfty (fun t ↦ ∑ j : Fin N, α j * g j t) (multiSetA N x) :=
    fun hUS ↦ hF_ne (Gabor.isUniquenessSetInfty_iff.mp hUS _ hF_single
      (multiAuxF_comb_vanish_multiSetA α hodd hvan))
  exact ⟨α, hα_ne, hw_span, hw_ne, hw_cw, hw_odd, hnot_us,
    lem_gabor_frames_uniqueness_sets_of_parity hw_cw (.inr hw_odd) (x := 0)
      (by simpa only [add_zero, Set.image_id'] using hnot_us)⟩

/-- Even-case span-window non-uniqueness and Gabor non-frame corollary with explicit coefficients
`α ≠ 0` such that `w = ∑ j, α j * g j` fails uniqueness on `multiSetB N x` and fails the Gabor
frame property on `multiSetB N x × ℤ`. -/
theorem cor_multiSetB_span_window {N : ℕ} (hN : 1 ≤ N) {g : Fin N → ℝ → ℂ}
    (hg : ∀ j, Gabor.IsContWiener (g j)) (hmi : Gabor.AreMutuallyIndependent g)
    (heven : ∀ j, Function.Even (g j)) (x : Fin (N - 1) → ℝ) :
    ∃ α : Fin N → ℂ, α ≠ 0 ∧
      let w : ℝ → ℂ := fun t ↦ ∑ j : Fin N, α j * g j t
      w ∈ Submodule.span ℂ (Set.range g) ∧ w ≠ 0 ∧ Gabor.IsContWiener w ∧ Function.Even w ∧
        ¬ Gabor.IsUniquenessSetInfty w (multiSetB N x) ∧
        ¬ Gabor.IsGeneralGaborFrame w (multiSetB N x) (Set.range ((↑) : ℤ → ℝ)) := by
  obtain ⟨α, hα_ne, hF_ne, hvan, _, hF_single, hw_span, hw_cw, hw_ne⟩ :=
    exists_unit_shift_witness hN hg hmi
      (u := fun n ↦ (-1 : ℂ) ^ n) (fun n ↦ by rw [norm_zpow, norm_neg, norm_one, one_zpow]) x
  have hw_even : Function.Even (fun t ↦ ∑ j : Fin N, α j * g j t) := fun t ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [heven j]
  have hnot_us : ¬ Gabor.IsUniquenessSetInfty (fun t ↦ ∑ j : Fin N, α j * g j t) (multiSetB N x) :=
    fun hUS ↦ hF_ne (Gabor.isUniquenessSetInfty_iff.mp hUS _ hF_single
      (multiAuxPhi_comb_vanish_multiSetB α heven hvan))
  exact ⟨α, hα_ne, hw_span, hw_ne, hw_cw, hw_even, hnot_us,
    lem_gabor_frames_uniqueness_sets_of_parity hw_cw (.inl hw_even) (x := 0)
      (by simpa only [add_zero, Set.image_id'] using hnot_us)⟩

/-- Bundled existential form of the span-window non-uniqueness and Gabor non-frame corollary on
`multiSetA N x` (odd generators) and `multiSetB N x` (even generators). -/
theorem cor_AN_g {N : ℕ} (hN : 1 ≤ N) {g : Fin N → ℝ → ℂ}
    (hg : ∀ j, Gabor.IsContWiener (g j)) (hmi : Gabor.AreMutuallyIndependent g)
    (x : Fin (N - 1) → ℝ) :
    ((∀ j, Function.Odd (g j)) →
      ∃ w ∈ Submodule.span ℂ (Set.range g),
        w ≠ 0 ∧ Gabor.IsContWiener w ∧ Function.Odd w ∧
          ¬ Gabor.IsUniquenessSetInfty w (multiSetA N x) ∧
          ¬ Gabor.IsGeneralGaborFrame w (multiSetA N x) (Set.range ((↑) : ℤ → ℝ))) ∧
    ((∀ j, Function.Even (g j)) →
      ∃ w ∈ Submodule.span ℂ (Set.range g),
        w ≠ 0 ∧ Gabor.IsContWiener w ∧ Function.Even w ∧
          ¬ Gabor.IsUniquenessSetInfty w (multiSetB N x) ∧
          ¬ Gabor.IsGeneralGaborFrame w (multiSetB N x) (Set.range ((↑) : ℤ → ℝ))) :=
  ⟨fun hodd ↦ let ⟨_, _, hw⟩ := cor_multiSetA_span_window hN hg hmi hodd x; ⟨_, hw⟩,
    fun heven ↦ let ⟨_, _, hw⟩ := cor_multiSetB_span_window hN hg hmi heven x; ⟨_, hw⟩⟩

/-! ### 4. Non-vacuity witnesses (`N = 2` even and odd Gaussian families) -/

private lemma fourier_comp_two (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ f (2 * t)) ξ = (1 / 2 : ℂ) * 𝓕 f (ξ / 2) := by
  have h := TauCeti.fourier_comp_smul f (2 : ℝ) ξ
  simp only [smul_eq_mul, Module.finrank_self, pow_one, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, inv_mul_eq_div] at h
  exact h.trans (by ring)

private lemma eq_zero_of_two_by_two_det {a₁₁ a₁₂ a₂₁ a₂₂ : ℂ} (hdet : a₁₁ * a₂₂ - a₂₁ * a₁₂ ≠ 0)
    (ha₁₁ : a₁₁ ≠ 0) {c₀ c₁ : ℂ} (h0 : c₀ * a₁₁ + c₁ * a₁₂ = 0)
    (h1 : c₀ * a₂₁ + c₁ * a₂₂ = 0) : c₀ = 0 ∧ c₁ = 0 := by
  have hc₁ : c₁ = 0 := (mul_eq_zero.mp
    (show (a₁₁ * a₂₂ - a₂₁ * a₁₂) * c₁ = 0 by linear_combination a₁₁ * h1 - a₂₁ * h0)).resolve_left
    hdet
  rw [hc₁, zero_mul, add_zero] at h0
  exact ⟨(mul_eq_zero.mp h0).resolve_right ha₁₁, hc₁⟩

private lemma gaussian_det_ne_zero {u v : ℝ} (huv : 0 < u + v) (huv_lt : u < v) :
    Gabor.gaussianWindow u * Gabor.gaussianWindow (v / 2) -
      Gabor.gaussianWindow v * Gabor.gaussianWindow (u / 2) ≠ 0 := by
  let a : ℂ := ((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hexp_lt : -(Real.pi * v ^ 2) + -(Real.pi * (u / 2) ^ 2) <
      -(Real.pi * u ^ 2) + -(Real.pi * (v / 2) ^ 2) := by
    have := mul_lt_mul_of_pos_left (by nlinarith : u ^ 2 < v ^ 2) Real.pi_pos; linarith
  have hsub : (Real.exp (-(Real.pi * u ^ 2) + -(Real.pi * (v / 2) ^ 2)) -
      Real.exp (-(Real.pi * v ^ 2) + -(Real.pi * (u / 2) ^ 2)) : ℝ) ≠ 0 :=
    (sub_pos.mpr (Real.exp_strictMono hexp_lt)).ne'
  simp only [Gabor.gaussianWindow_apply]
  rw [show a * Complex.exp (-(Real.pi * u ^ 2 : ℝ)) *
        (a * Complex.exp (-(Real.pi * (v / 2) ^ 2 : ℝ))) -
      a * Complex.exp (-(Real.pi * v ^ 2 : ℝ)) *
        (a * Complex.exp (-(Real.pi * (u / 2) ^ 2 : ℝ))) =
      a ^ 2 * ((Real.exp (-(Real.pi * u ^ 2) + -(Real.pi * (v / 2) ^ 2)) -
        Real.exp (-(Real.pi * v ^ 2) + -(Real.pi * (u / 2) ^ 2)) : ℝ) : ℂ) from by
    simp only [Complex.ofReal_sub, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast; ring]
  exact mul_ne_zero (pow_ne_zero 2 ha) (Complex.ofReal_ne_zero.mpr hsub)

private lemma isContWiener_evenWitness :
    ∀ j : Fin 2,
      Gabor.IsContWiener (![Gabor.gaussianWindow, fun t : ℝ ↦ Gabor.gaussianWindow (2 * t)] j) :=
  fun j ↦ by
    fin_cases j
    · exact Gabor.isContWiener_gaussianWindow
    · exact Gabor.isContWiener_iff.mpr
        ⟨Gabor.continuous_gaussianWindow.comp (continuous_const.mul continuous_id),
          Gabor.memWienerShiftSpace_gaussianWindow.comp_mul_left (by norm_num)⟩

private lemma evenWitness_even :
    ∀ j : Fin 2,
      Function.Even (![Gabor.gaussianWindow, fun t : ℝ ↦ Gabor.gaussianWindow (2 * t)] j) :=
  fun j t ↦ by
    fin_cases j
    · exact Gabor.gaussianWindow_neg t
    · change Gabor.gaussianWindow (2 * -t) = Gabor.gaussianWindow (2 * t)
      rw [mul_neg, Gabor.gaussianWindow_neg]

/-- Non-vacuity (`N = 2` even): `(gaussianWindow, t ↦ gaussianWindow (2 * t))` is mutually
independent in `W₀`. -/
theorem witness_areMutuallyIndependent_even :
    Gabor.AreMutuallyIndependent
      ![Gabor.gaussianWindow, fun t : ℝ ↦ Gabor.gaussianWindow (2 * t)] := by
  refine lem_mutual_stable isContWiener_evenWitness fun ξ hξ ↦ ?_
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h0 := congrFun hc 0; have h1 := congrFun hc 1
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_zero, add_zero, Int.cast_one,
    Pi.zero_apply] at h0 h1
  change c 0 * 𝓕 Gabor.gaussianWindow ξ +
      c 1 * 𝓕 (fun t : ℝ ↦ Gabor.gaussianWindow (2 * t)) ξ = 0 at h0
  change c 0 * 𝓕 Gabor.gaussianWindow (ξ + 1) +
      c 1 * 𝓕 (fun t : ℝ ↦ Gabor.gaussianWindow (2 * t)) (ξ + 1) = 0 at h1
  rw [fourier_comp_two] at h0; rw [fourier_comp_two] at h1
  simp only [Gabor.fourier_gaussianWindow] at h0 h1
  have hdet : Gabor.gaussianWindow ξ * ((1 / 2 : ℂ) * Gabor.gaussianWindow ((ξ + 1) / 2)) -
      Gabor.gaussianWindow (ξ + 1) * ((1 / 2 : ℂ) * Gabor.gaussianWindow (ξ / 2)) ≠ 0 := by
    rw [show Gabor.gaussianWindow ξ * ((1 / 2 : ℂ) * Gabor.gaussianWindow ((ξ + 1) / 2)) -
        Gabor.gaussianWindow (ξ + 1) * ((1 / 2 : ℂ) * Gabor.gaussianWindow (ξ / 2)) =
      (1 / 2 : ℂ) * (Gabor.gaussianWindow ξ * Gabor.gaussianWindow ((ξ + 1) / 2) -
        Gabor.gaussianWindow (ξ + 1) * Gabor.gaussianWindow (ξ / 2)) by ring]
    exact mul_ne_zero (by norm_num) (gaussian_det_ne_zero (by linarith [hξ.1]) (by linarith))
  obtain ⟨hc0, hc1⟩ := eq_zero_of_two_by_two_det hdet (Gabor.gaussianWindow_ne_zero ξ) h0 h1
  intro j; fin_cases j <;> assumption

/-- Non-vacuity witness for `thm_multi_non_uniqueness_even` at `N = 2`. -/
theorem witness_thm_multi_non_uniqueness_even :
    ¬ Gabor.IsMultiUniquenessSetInfty
        ![Gabor.gaussianWindow, fun t : ℝ ↦ Gabor.gaussianWindow (2 * t)]
        (multiSetB 2 (latticeNodesB 2)) :=
  thm_multi_non_uniqueness_even (by norm_num) isContWiener_evenWitness
    witness_areMutuallyIndependent_even evenWitness_even (latticeNodesB 2)

/-- Non-vacuity witness for `cor_multiSetB_span_window` at `N = 2`. -/
theorem witness_cor_multiSetB_span_window :
    ∃ α : Fin 2 → ℂ, α ≠ 0 ∧
      let w : ℝ → ℂ := fun t ↦
        ∑ j : Fin 2, α j * ![Gabor.gaussianWindow, fun s : ℝ ↦ Gabor.gaussianWindow (2 * s)] j t
      w ∈ Submodule.span ℂ
        (Set.range ![Gabor.gaussianWindow, fun s : ℝ ↦ Gabor.gaussianWindow (2 * s)]) ∧
      w ≠ 0 ∧ Gabor.IsContWiener w ∧ Function.Even w ∧
      ¬ Gabor.IsUniquenessSetInfty w (multiSetB 2 (latticeNodesB 2)) ∧
      ¬ Gabor.IsGeneralGaborFrame w (multiSetB 2 (latticeNodesB 2)) (Set.range ((↑) : ℤ → ℝ)) :=
  cor_multiSetB_span_window (by norm_num) isContWiener_evenWitness
    witness_areMutuallyIndependent_even evenWitness_even (latticeNodesB 2)

private lemma isContWiener_x_mul_gaussianWindow :
    Gabor.IsContWiener (fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow t) := by
  have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow t) :=
    Complex.continuous_ofReal.mul Gabor.continuous_gaussianWindow
  refine Gabor.isContWiener_iff.mpr ⟨hcont,
    Gabor.memWienerShiftSpace_of_exp_decay hcont.aestronglyMeasurable one_pos
      (C := (2 : ℝ) ^ (1 / 4 : ℝ)) (by positivity) fun x ↦ ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Gabor.gaussianWindow_apply, norm_mul,
    Complex.norm_real, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _), Real.norm_of_nonneg (Real.exp_nonneg _),
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
  rw [show |x| * Real.exp (-(Real.pi * x ^ 2)) =
      (|x| * Real.exp (-(Real.pi * x ^ 2 - |x|))) * Real.exp (-|x|) from by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring, neg_one_mul]
  have hle1 : |x| * Real.exp (-(Real.pi * x ^ 2 - |x|)) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have htri : |x| - 1 ≤ Real.pi * x ^ 2 - |x| := by
      nlinarith [sq_nonneg (|x| - 1), sq_abs x, Real.two_le_pi]
    exact ((Real.add_one_le_exp (|x| - 1)).trans' (by linarith)).trans (Real.exp_le_exp.mpr htri)
  exact (mul_le_mul_of_nonneg_right hle1 (Real.exp_nonneg _)).trans_eq (one_mul _)

private lemma fourier_x_mul_gaussianWindow (η : ℝ) :
    𝓕 (fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow t) η =
      -Complex.I * (η : ℂ) * Gabor.gaussianWindow η := by
  let g₀ : ℝ → ℂ := fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow t
  have hfd_val : ∀ x : ℝ, fderiv ℝ Gabor.gaussianWindow x 1 = (-2 * (Real.pi : ℂ)) * g₀ x :=
    fun x ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(Real.pi : ℂ) * (t : ℂ) ^ 2)
          (-2 * (Real.pi : ℂ) * (x : ℂ)) x :=
        (((Complex.ofRealCLM.hasDerivAt (x := x)).pow 2).const_mul (-(Real.pi : ℂ))).congr_deriv
          (by simp only [Complex.ofRealCLM_apply]; push_cast; ring)
      have hhas : HasDerivAt Gabor.gaussianWindow
          ((-2 * (Real.pi : ℂ) * (x : ℂ)) * Gabor.gaussianWindow x) x := by
        have h2 := (h1.cexp).const_mul (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
        rw [show (fun t : ℝ ↦ (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)) = Gabor.gaussianWindow from
          funext fun t ↦ by rw [Gabor.gaussianWindow_apply]; push_cast; congr 2; ring] at h2
        exact h2.congr_deriv (by rw [Gabor.gaussianWindow_apply]; push_cast; ring_nf)
      rw [hhas.hasFDerivAt.fderiv]; simp [g₀]; ring
  have hft := TauCeti.fourier_fderiv_apply Gabor.integrable_gaussianWindow
    (by rw [← Gabor.coe_gaussianWindowSchwartz]; exact Gabor.gaussianWindowSchwartz.differentiable)
    (by rw [← Gabor.coe_gaussianWindowSchwartz]
        exact (SchwartzMap.fderivCLM ℝ ℝ ℂ Gabor.gaussianWindowSchwartz).integrable) 1 η
  simp only [hfd_val, RCLike.inner_apply, conj_trivial, one_mul] at hft
  have hconst_ft : 𝓕 (fun x : ℝ ↦ (-2 * (Real.pi : ℂ)) * g₀ x) η =
      (-2 * (Real.pi : ℂ)) * 𝓕 g₀ η := by
    simp only [Real.fourier_eq]; rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by
      change (Real.fourierChar (-⟪x, η⟫_ℝ) : ℂ) * ((-2 * (Real.pi : ℂ)) * g₀ x) =
        (-2 * (Real.pi : ℂ)) * ((Real.fourierChar (-⟪x, η⟫_ℝ) : ℂ) * g₀ x); ring)
  rw [hconst_ft, Gabor.fourier_gaussianWindow] at hft
  exact mul_left_cancel₀ (by simp [Real.pi_ne_zero] : (-2 * (Real.pi : ℂ)) ≠ 0)
    ((by simpa only [smul_eq_mul] using hft :
      (-2 * (Real.pi : ℂ)) * 𝓕 g₀ η = _).trans (by ring))

private lemma isContWiener_oddWitness :
    ∀ j : Fin 2, Gabor.IsContWiener
      (![fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow t,
        fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow (2 * t)] j) := fun j ↦ by
  fin_cases j
  · exact isContWiener_x_mul_gaussianWindow
  · refine Gabor.isContWiener_iff.mpr ⟨Complex.continuous_ofReal.mul
      (Gabor.continuous_gaussianWindow.comp (continuous_const.mul continuous_id)), ?_⟩
    rw [show (fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow (2 * t)) =
      fun t : ℝ ↦ (1 / 2 : ℂ) * ((2 * t : ℝ) * Gabor.gaussianWindow (2 * t)) from
        funext fun t ↦ by push_cast; ring]
    exact (isContWiener_x_mul_gaussianWindow.memWienerShiftSpace.comp_mul_left
      (by norm_num : (2 : ℝ) ≠ 0)).const_mul (1 / 2 : ℂ)

private lemma oddWitness_odd :
    ∀ j : Fin 2, Function.Odd
      (![fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow t,
        fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow (2 * t)] j) := fun j t ↦ by
  fin_cases j
  · change ((-t : ℝ) : ℂ) * Gabor.gaussianWindow (-t) = -((t : ℂ) * Gabor.gaussianWindow t)
    rw [Complex.ofReal_neg, Gabor.gaussianWindow_neg, neg_mul]
  · change ((-t : ℝ) : ℂ) * Gabor.gaussianWindow (2 * -t) =
      -((t : ℂ) * Gabor.gaussianWindow (2 * t))
    rw [Complex.ofReal_neg, mul_neg, Gabor.gaussianWindow_neg, neg_mul]

/-- Non-vacuity (`N = 2` odd): `(t * gaussianWindow t, t * gaussianWindow (2 * t))` is mutually
independent in `W₀`. -/
theorem witness_areMutuallyIndependent_odd :
    Gabor.AreMutuallyIndependent
      ![fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow t,
        fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow (2 * t)] := by
  refine lem_mutual_stable isContWiener_oddWitness fun ξ hξ ↦ ?_
  rw [Fintype.linearIndependent_iff]; intro c hc
  have h1 := congrFun hc 1; have h2 := congrFun hc 2
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_one, Int.cast_ofNat, Pi.zero_apply] at h1 h2
  have hft2 : ∀ η : ℝ, 𝓕 (fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow (2 * t)) η =
      (-Complex.I / 8) * (η : ℂ) * Gabor.gaussianWindow (η / 2) := fun η ↦ by
    let g₁ : ℝ → ℂ := fun s ↦ (s : ℂ) * Gabor.gaussianWindow s
    have hsmul : 𝓕 (fun t : ℝ ↦ (1 / 2 : ℂ) * g₁ (2 * t)) η =
        (1 / 2 : ℂ) * 𝓕 (fun t : ℝ ↦ g₁ (2 * t)) η := by
      simp only [Real.fourier_eq]; rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x ↦ by
        change (Real.fourierChar (-⟪x, η⟫_ℝ) : ℂ) * ((1 / 2 : ℂ) * g₁ (2 * x)) =
          (1 / 2 : ℂ) * ((Real.fourierChar (-⟪x, η⟫_ℝ) : ℂ) * g₁ (2 * x)); ring)
    rw [show (fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow (2 * t)) = fun t ↦ (1 / 2 : ℂ) * g₁ (2 * t)
      from funext fun t ↦ by dsimp only [g₁]; push_cast; ring,
      hsmul, fourier_comp_two g₁ η, fourier_x_mul_gaussianWindow (η / 2)]
    push_cast; ring
  change c 0 * 𝓕 (fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow t) (ξ + 1) +
      c 1 * 𝓕 (fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow (2 * t)) (ξ + 1) = 0 at h1
  change c 0 * 𝓕 (fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow t) (ξ + 2) +
      c 1 * 𝓕 (fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow (2 * t)) (ξ + 2) = 0 at h2
  rw [fourier_x_mul_gaussianWindow, hft2] at h1; rw [fourier_x_mul_gaussianWindow, hft2] at h2
  have hξ1_ne : ((ξ + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hξ.1])
  have hξ2_ne : ((ξ + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hξ.1])
  have hdet : (-Complex.I * ((ξ + 1 : ℝ) : ℂ) * Gabor.gaussianWindow (ξ + 1)) *
      ((-Complex.I / 8) * ((ξ + 2 : ℝ) : ℂ) * Gabor.gaussianWindow ((ξ + 2) / 2)) -
      (-Complex.I * ((ξ + 2 : ℝ) : ℂ) * Gabor.gaussianWindow (ξ + 2)) *
      ((-Complex.I / 8) * ((ξ + 1 : ℝ) : ℂ) * Gabor.gaussianWindow ((ξ + 1) / 2)) ≠ 0 := by
    rw [show (-Complex.I * ((ξ + 1 : ℝ) : ℂ) * Gabor.gaussianWindow (ξ + 1)) *
        ((-Complex.I / 8) * ((ξ + 2 : ℝ) : ℂ) * Gabor.gaussianWindow ((ξ + 2) / 2)) -
        (-Complex.I * ((ξ + 2 : ℝ) : ℂ) * Gabor.gaussianWindow (ξ + 2)) *
        ((-Complex.I / 8) * ((ξ + 1 : ℝ) : ℂ) * Gabor.gaussianWindow ((ξ + 1) / 2)) =
      ((-Complex.I) * (-Complex.I / 8) * ((ξ + 1 : ℝ) : ℂ) * ((ξ + 2 : ℝ) : ℂ)) *
        (Gabor.gaussianWindow (ξ + 1) * Gabor.gaussianWindow ((ξ + 2) / 2) -
          Gabor.gaussianWindow (ξ + 2) * Gabor.gaussianWindow ((ξ + 1) / 2)) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num))) hξ1_ne) hξ2_ne)
      (gaussian_det_ne_zero (by linarith [hξ.1]) (by linarith))
  have ha11 : -Complex.I * ((ξ + 1 : ℝ) : ℂ) * Gabor.gaussianWindow (ξ + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hξ1_ne)
      (Gabor.gaussianWindow_ne_zero (ξ + 1))
  obtain ⟨hc0, hc1⟩ := eq_zero_of_two_by_two_det hdet ha11 h1 h2
  intro j; fin_cases j <;> assumption

/-- Non-vacuity witness for `thm_multi_non_uniqueness_odd` at `N = 2`. -/
theorem witness_thm_multi_non_uniqueness_odd :
    ¬ Gabor.IsMultiUniquenessSetInfty
        ![fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow t,
          fun t : ℝ ↦ (t : ℂ) * Gabor.gaussianWindow (2 * t)]
        (multiSetA 2 (latticeNodesA 2)) :=
  thm_multi_non_uniqueness_odd (by norm_num) isContWiener_oddWitness
    witness_areMutuallyIndependent_odd oddWitness_odd (latticeNodesA 2)

/-- Non-vacuity witness for `cor_multiSetA_span_window` at `N = 2`. -/
theorem witness_cor_multiSetA_span_window :
    ∃ α : Fin 2 → ℂ, α ≠ 0 ∧
      let w : ℝ → ℂ := fun t ↦
        ∑ j : Fin 2, α j *
          ![fun s : ℝ ↦ (s : ℂ) * Gabor.gaussianWindow s,
            fun s : ℝ ↦ (s : ℂ) * Gabor.gaussianWindow (2 * s)] j t
      w ∈ Submodule.span ℂ
        (Set.range ![fun s : ℝ ↦ (s : ℂ) * Gabor.gaussianWindow s,
          fun s : ℝ ↦ (s : ℂ) * Gabor.gaussianWindow (2 * s)]) ∧
      w ≠ 0 ∧ Gabor.IsContWiener w ∧ Function.Odd w ∧
      ¬ Gabor.IsUniquenessSetInfty w (multiSetA 2 (latticeNodesA 2)) ∧
      ¬ Gabor.IsGeneralGaborFrame w (multiSetA 2 (latticeNodesA 2)) (Set.range ((↑) : ℤ → ℝ)) :=
  cor_multiSetA_span_window (by norm_num) isContWiener_oddWitness
    witness_areMutuallyIndependent_odd oddWitness_odd (latticeNodesA 2)

end Papers.arxiv_2606_31450
