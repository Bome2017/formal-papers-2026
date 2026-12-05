module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weining Zhu, "Code uniqueness of 4-cell
   connected disjoint clusters in spatial chromatic model", arXiv:2610.37395 (v1),
   https://arxiv.org/abs/2610.37395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2610_37395.ClusterEmbedding
public import Papers.arxiv_2610_37395.ClusterFamily
public import Papers.arxiv_2610_37395.Defs

/-!
# Code Uniqueness for Cells, 2-ccd, and 3-ccd Clusters (Property 3)

Formalizes Property 3 of the Spatial Chromatic Model: distinct single cells have distinct
chromatic codes, no two 2-cell connected disjoint (2-ccd) clusters have equal chromatic codes, and
no two 3-cell connected disjoint (3-ccd) clusters have equal chromatic codes, following
Weining Zhu, *"Code uniqueness of 4-cell connected disjoint clusters in spatial chromatic model"*
(`arXiv:2610.37395v1`).

## Main declarations

- `property3_cell_code_unique`: distinct cells in `Equiv.Perm (Fin n)` have distinct codes.
- `property3_2ccd_code_unique`: any 2-ccd clusters `z₁, z₂` have distinct chromatic codes.
- `property3_3ccd_code_unique`: any 3-ccd clusters `z₁, z₂` have distinct chromatic codes.

## Source correspondence

- `arXiv:2610.37395v1` (`SCM4CellCode.tex`):
  - Section 2.2, Property 3 (lines 166--170): `property3_cell_code_unique`,
    `property3_2ccd_code_unique`, `property3_3ccd_code_unique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37395

section Property3SmallClusters

/-- **Property 3 (cells)**: distinct cells in `Equiv.Perm (Fin n)` have distinct chromatic
codes. -/
theorem property3_cell_code_unique {n : ℕ} {c₁ c₂ : Equiv.Perm (Fin n)} (hne : c₁ ≠ c₂) :
    (fun i : Fin n ↦ (c₁ i : ℕ)) ≠ (fun i : Fin n ↦ (c₂ i : ℕ)) := by
  intro h
  apply hne
  ext i
  exact congrFun h i

private lemma clusterCode_pair_valueTransition {n : ℕ} (c : Equiv.Perm (Fin n))
    {a : ℕ} (ha : a + 1 < n) (i : Fin n) :
    clusterCode ({c, valueTransition c ⟨a, Nat.lt_of_succ_lt ha⟩ ⟨a + 1, ha⟩} :
      Finset (Equiv.Perm (Fin n))) i =
      if c i = ⟨a, Nat.lt_of_succ_lt ha⟩ ∨ c i = ⟨a + 1, ha⟩ then 2 * a + 1
      else 2 * (c i : ℕ) := by
  let u : Fin n := ⟨a, Nat.lt_of_succ_lt ha⟩
  let w : Fin n := ⟨a + 1, ha⟩
  let d : Equiv.Perm (Fin n) := valueTransition c u w
  have huw : u ≠ w := by
    intro h; have := congrArg Fin.val h; dsimp [u, w] at this; omega
  have hcd : c ≠ d := by
    intro h
    have := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ (c.symm u)) h
    simp only [d, valueTransition_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left] at this
    exact huw this
  rw [clusterCode_def, Finset.sum_pair hcd]
  simp only [d, valueTransition_apply]
  split_ifs with hor
  · rcases hor with h1 | h2
    · rw [h1, Equiv.swap_apply_left]; dsimp [u, w]; omega
    · rw [h2, Equiv.swap_apply_right]; dsimp [u, w]; omega
  · push Not at hor
    rw [Equiv.swap_apply_of_ne_of_ne hor.1 hor.2]
    omega

/-- **Property 3 (2-ccd clusters)**: any two 2-cell connected disjoint clusters have distinct
chromatic codes. -/
theorem property3_2ccd_code_unique {n : ℕ} {z₁ z₂ : Finset (Equiv.Perm (Fin n))}
    (hccd : IsMCCDClusters 2 z₁ z₂) :
    clusterCode z₁ ≠ clusterCode z₂ := by
  intro hcode
  rcases Finset.card_eq_two.mp hccd.1.1 with ⟨c₁, d₁, hcd₁, hz₁_eq⟩
  rcases Finset.card_eq_two.mp hccd.2.1.1 with ⟨c₂, d₂, hcd₂, hz₂_eq⟩
  have hadj₁ : scmAdj c₁ d₁ := scmAdj_of_isMCCCluster_pair (hz₁_eq ▸ hccd.1)
  have hadj₂ : scmAdj c₂ d₂ := scmAdj_of_isMCCCluster_pair (hz₂_eq ▸ hccd.2.1)
  rcases hadj₁ with ⟨a₁, ha₁, hd₁_eq⟩
  rcases hadj₂ with ⟨a₂, ha₂, hd₂_eq⟩
  let u₁ : Fin n := ⟨a₁, Nat.lt_of_succ_lt ha₁⟩
  let w₁ : Fin n := ⟨a₁ + 1, ha₁⟩
  let u₂ : Fin n := ⟨a₂, Nat.lt_of_succ_lt ha₂⟩
  let w₂ : Fin n := ⟨a₂ + 1, ha₂⟩
  have hcode_i : ∀ i : Fin n,
      (if c₁ i = u₁ ∨ c₁ i = w₁ then 2 * a₁ + 1 else 2 * (c₁ i : ℕ)) =
      (if c₂ i = u₂ ∨ c₂ i = w₂ then 2 * a₂ + 1 else 2 * (c₂ i : ℕ)) := by
    intro i
    have h1 := clusterCode_pair_valueTransition c₁ ha₁ i
    have h2 := clusterCode_pair_valueTransition c₂ ha₂ i
    rw [← hd₁_eq, ← hz₁_eq] at h1
    rw [← hd₂_eq, ← hz₂_eq] at h2
    rw [← h1, ← h2, hcode]
  have ha_eq : a₁ = a₂ := by
    have h0 := hcode_i (c₁.symm u₁)
    simp only [Equiv.apply_symm_apply, true_or, ↓reduceIte] at h0
    split_ifs at h0 with hor2 <;> omega
  subst ha_eq
  have hrest : ∀ i : Fin n, c₁ i ≠ u₁ → c₁ i ≠ w₁ → c₁ i = c₂ i := by
    intro i hne1 hne2
    have hi := hcode_i i
    simp only [hne1, hne2, or_self, ↓reduceIte] at hi
    split_ifs at hi with hor2
    · omega
    · exact Fin.ext (by omega)
  have hi₀ := hcode_i (c₁.symm u₁)
  simp only [Equiv.apply_symm_apply, true_or, ↓reduceIte] at hi₀
  split_ifs at hi₀ with hor2_0
  swap
  · omega
  have hi₁ := hcode_i (c₁.symm w₁)
  simp only [Equiv.apply_symm_apply, or_true, ↓reduceIte] at hi₁
  split_ifs at hi₁ with hor2_1
  swap
  · omega
  have huw₁ : u₁ ≠ w₁ := by
    intro h; have := congrArg Fin.val h; dsimp [u₁, w₁] at this; omega
  have hsymm_ne : c₁.symm u₁ ≠ c₁.symm w₁ := fun h ↦ huw₁ (c₁.symm.injective h)
  rcases hor2_0 with hc2_0 | hc2_0
  · have hc2_1 : c₂ (c₁.symm w₁) = w₁ := by
      rcases hor2_1 with h | h
      · exact absurd (c₂.injective (h.trans hc2_0.symm)) hsymm_ne.symm
      · exact h
    have hc12 : c₁ = c₂ := by
      ext i
      by_cases h1 : c₁ i = u₁
      · have hi_eq : i = c₁.symm u₁ := c₁.eq_symm_apply.mpr h1
        rw [hi_eq, Equiv.apply_symm_apply, hc2_0]
      · by_cases h2 : c₁ i = w₁
        · have hi_eq : i = c₁.symm w₁ := c₁.eq_symm_apply.mpr h2
          rw [hi_eq, Equiv.apply_symm_apply, hc2_1]
        · exact congrArg Fin.val (hrest i h1 h2)
    exact Finset.disjoint_left.mp hccd.2.2
      (by rw [hz₁_eq]; simp : c₁ ∈ z₁) (by rw [hz₂_eq, ← hc12]; simp : c₁ ∈ z₂)
  · have hc2_1 : c₂ (c₁.symm w₁) = u₁ := by
      rcases hor2_1 with h | h
      · exact h
      · exact absurd (c₂.injective (h.trans hc2_0.symm)) hsymm_ne.symm
    have hc1d2 : c₁ = d₂ := by
      ext i
      rw [hd₂_eq, valueTransition_apply]
      by_cases h1 : c₁ i = u₁
      · have hi_eq : i = c₁.symm u₁ := c₁.eq_symm_apply.mpr h1
        rw [hi_eq, Equiv.apply_symm_apply, hc2_0, Equiv.swap_apply_right]
      · by_cases h2 : c₁ i = w₁
        · have hi_eq : i = c₁.symm w₁ := c₁.eq_symm_apply.mpr h2
          rw [hi_eq, Equiv.apply_symm_apply, hc2_1, Equiv.swap_apply_left]
        · rw [← hrest i h1 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact Finset.disjoint_left.mp hccd.2.2
      (by rw [hz₁_eq]; simp : c₁ ∈ z₁) (by rw [hz₂_eq, ← hc1d2]; simp : c₁ ∈ z₂)

private def canon3Cell (t : Fin 4) : Equiv.Perm (Fin 4) :=
  match t with
  | ⟨0, _⟩ => Equiv.swap 1 2 * Equiv.swap 0 1
  | ⟨1, _⟩ => Equiv.swap 2 3 * Equiv.swap 0 1
  | ⟨2, _⟩ => Equiv.swap 1 2
  | ⟨3, _⟩ => Equiv.swap 2 3

private lemma canon3Cell_zero : canon3Cell 0 = Equiv.swap 1 2 * Equiv.swap 0 1 := rfl
private lemma canon3Cell_one : canon3Cell 1 = Equiv.swap 2 3 * Equiv.swap 0 1 := rfl
private lemma canon3Cell_two : canon3Cell 2 = Equiv.swap 1 2 := rfl
private lemma canon3Cell_three : canon3Cell 3 = Equiv.swap 2 3 := rfl

private def canon3Cluster (t : Fin 4) : Finset (Equiv.Perm (Fin 4)) :=
  {1, Equiv.swap 0 1, canon3Cell t}

private def moved3 (t : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter fun q : Fin 4 ↦ ∃ π ∈ canon3Cluster t, π q ≠ q

private def movedVal3 {m : ℕ} (v : Fin 4 ↪o Fin m) (t : Fin 4) : Finset (Fin m) :=
  (moved3 t).image v

private lemma zero_mem_moved3 (t : Fin 4) : (0 : Fin 4) ∈ moved3 t := by
  fin_cases t <;> decide

private lemma canon3_notMem_moved3_fixes {t : Fin 4} {q : Fin 4} (hq : q ∉ moved3 t)
    {π : Equiv.Perm (Fin 4)} (hπ : π ∈ canon3Cluster t) : π q = q := by
  by_contra hne
  exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, π, hπ, hne⟩)

private lemma clusterCode_liftCluster {k m : ℕ} (v : Fin k ↪o Fin m)
    (c₀ : Equiv.Perm (Fin m)) (Z : Finset (Equiv.Perm (Fin k))) (i : Fin m) :
    clusterCode (liftCluster v c₀ Z) i =
      ∑ π ∈ Z, ((liftValuePerm v π * c₀) i : ℕ) := by
  rw [liftCluster_def, clusterCode_def, Finset.sum_map]
  rfl

private lemma liftCluster3_code_of_notMem {m : ℕ} (v : Fin 4 ↪o Fin m)
    (c₀ : Equiv.Perm (Fin m)) (t : Fin 4) {i : Fin m}
    (hnot : c₀ i ∉ movedVal3 v t) :
    clusterCode (liftCluster v c₀ (canon3Cluster t)) i = 3 * (c₀ i : ℕ) := by
  rw [clusterCode_liftCluster]
  have h12 : (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 0 1 := by decide
  have h13 : (1 : Equiv.Perm (Fin 4)) ≠ canon3Cell t := by fin_cases t <;> decide
  have h23 : Equiv.swap (0 : Fin 4) 1 ≠ canon3Cell t := by fin_cases t <;> decide
  rw [canon3Cluster, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
  have hfix : ∀ π ∈ canon3Cluster t, liftValuePerm v π (c₀ i) = c₀ i := by
    intro π hπ
    by_cases hrange : c₀ i ∈ Set.range v
    · rcases hrange with ⟨q, hq⟩
      have hq_not : q ∉ moved3 t := fun hm ↦ hnot (Finset.mem_image.mpr ⟨q, hm, hq⟩)
      rw [← hq, liftValuePerm_apply, canon3_notMem_moved3_fixes hq_not hπ]
    · exact liftValuePerm_apply_of_notMem v π hrange
  have h1 := hfix 1 (by simp [canon3Cluster])
  have h2 := hfix (Equiv.swap 0 1) (by simp [canon3Cluster])
  have h3 := hfix (canon3Cell t) (by simp [canon3Cluster])
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2, h3]
  omega

private lemma fin4_cases_eq (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> decide

private lemma canon3Cluster_sum_val {m : ℕ} (v : Fin 4 ↪o Fin m) (t q : Fin 4) :
    ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) =
      (v ((1 : Equiv.Perm (Fin 4)) q) : ℕ) + (v (Equiv.swap 0 1 q) : ℕ) +
        (v (canon3Cell t q) : ℕ) := by
  have h12 : (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 0 1 := by decide
  have h13 : (1 : Equiv.Perm (Fin 4)) ≠ canon3Cell t := by fin_cases t <;> decide
  have h23 : Equiv.swap (0 : Fin 4) 1 ≠ canon3Cell t := by fin_cases t <;> decide
  rw [canon3Cluster, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
  omega

private lemma canon3_ground :
    (Equiv.swap (0 : Fin 4) 1 0 = 1 ∧ Equiv.swap (0 : Fin 4) 1 1 = 0 ∧
     Equiv.swap (0 : Fin 4) 1 2 = 2 ∧ Equiv.swap (0 : Fin 4) 1 3 = 3) ∧
    (canon3Cell 0 0 = 2 ∧ canon3Cell 0 1 = 0 ∧ canon3Cell 0 2 = 1 ∧ canon3Cell 0 3 = 3) ∧
    (canon3Cell 1 0 = 1 ∧ canon3Cell 1 1 = 0 ∧ canon3Cell 1 2 = 3 ∧ canon3Cell 1 3 = 2) ∧
    (canon3Cell 2 0 = 0 ∧ canon3Cell 2 1 = 2 ∧ canon3Cell 2 2 = 1 ∧ canon3Cell 2 3 = 3) ∧
    (canon3Cell 3 0 = 0 ∧ canon3Cell 3 1 = 1 ∧ canon3Cell 3 2 = 3 ∧ canon3Cell 3 3 = 2) := by
  decide

private lemma canon3Cluster_sum_explicit {m : ℕ} (v : Fin 4 ↪o Fin m) (t q : Fin 4) :
    (t = 0 ∧ q = 0 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 0 : ℕ) + (v 1 : ℕ) + (v 2 : ℕ)) ∨
    (t = 0 ∧ q = 1 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 1 : ℕ) + (v 0 : ℕ) + (v 0 : ℕ)) ∨
    (t = 0 ∧ q = 2 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 2 : ℕ) + (v 2 : ℕ) + (v 1 : ℕ)) ∨
    (t = 0 ∧ q = 3 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 3 : ℕ) + (v 3 : ℕ) + (v 3 : ℕ)) ∨
    (t = 1 ∧ q = 0 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 0 : ℕ) + (v 1 : ℕ) + (v 1 : ℕ)) ∨
    (t = 1 ∧ q = 1 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 1 : ℕ) + (v 0 : ℕ) + (v 0 : ℕ)) ∨
    (t = 1 ∧ q = 2 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 2 : ℕ) + (v 2 : ℕ) + (v 3 : ℕ)) ∨
    (t = 1 ∧ q = 3 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 3 : ℕ) + (v 3 : ℕ) + (v 2 : ℕ)) ∨
    (t = 2 ∧ q = 0 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 0 : ℕ) + (v 1 : ℕ) + (v 0 : ℕ)) ∨
    (t = 2 ∧ q = 1 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 1 : ℕ) + (v 0 : ℕ) + (v 2 : ℕ)) ∨
    (t = 2 ∧ q = 2 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 2 : ℕ) + (v 2 : ℕ) + (v 1 : ℕ)) ∨
    (t = 2 ∧ q = 3 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 3 : ℕ) + (v 3 : ℕ) + (v 3 : ℕ)) ∨
    (t = 3 ∧ q = 0 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 0 : ℕ) + (v 1 : ℕ) + (v 0 : ℕ)) ∨
    (t = 3 ∧ q = 1 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 1 : ℕ) + (v 0 : ℕ) + (v 1 : ℕ)) ∨
    (t = 3 ∧ q = 2 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 2 : ℕ) + (v 2 : ℕ) + (v 3 : ℕ)) ∨
    (t = 3 ∧ q = 3 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 3 : ℕ) + (v 3 : ℕ) + (v 2 : ℕ)) := by
  rw [canon3Cluster_sum_val]
  fin_cases t <;> fin_cases q <;>
    repeat (first | exact Or.inl ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, rfl, rfl⟩ | right)

private lemma clusterCode_liftCluster_canon3_eq {m : ℕ} (v : Fin 4 ↪o Fin m)
    (c : Equiv.Perm (Fin m)) (t : Fin 4) {i : Fin m} {q : Fin 4} (hq : c i = v q) :
    clusterCode (liftCluster v c (canon3Cluster t)) i =
      ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) := by
  rw [clusterCode_liftCluster]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [hq]

private lemma canon3Cluster_sum_lt {m : ℕ} (v : Fin 4 ↪o Fin m) (t q : Fin 4) :
    (v 0 : ℕ) < (v 1 : ℕ) ∧ (v 1 : ℕ) < (v 2 : ℕ) ∧ (v 2 : ℕ) < (v 3 : ℕ) ∧
    ((t = 0 ∧ q = 0 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 0 : ℕ) + (v 1 : ℕ) + (v 2 : ℕ)) ∨
    (t = 0 ∧ q = 1 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 1 : ℕ) + (v 0 : ℕ) + (v 0 : ℕ)) ∨
    (t = 0 ∧ q = 2 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 2 : ℕ) + (v 2 : ℕ) + (v 1 : ℕ)) ∨
    (t = 0 ∧ q = 3 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 3 : ℕ) + (v 3 : ℕ) + (v 3 : ℕ)) ∨
    (t = 1 ∧ q = 0 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 0 : ℕ) + (v 1 : ℕ) + (v 1 : ℕ)) ∨
    (t = 1 ∧ q = 1 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 1 : ℕ) + (v 0 : ℕ) + (v 0 : ℕ)) ∨
    (t = 1 ∧ q = 2 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 2 : ℕ) + (v 2 : ℕ) + (v 3 : ℕ)) ∨
    (t = 1 ∧ q = 3 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 3 : ℕ) + (v 3 : ℕ) + (v 2 : ℕ)) ∨
    (t = 2 ∧ q = 0 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 0 : ℕ) + (v 1 : ℕ) + (v 0 : ℕ)) ∨
    (t = 2 ∧ q = 1 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 1 : ℕ) + (v 0 : ℕ) + (v 2 : ℕ)) ∨
    (t = 2 ∧ q = 2 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 2 : ℕ) + (v 2 : ℕ) + (v 1 : ℕ)) ∨
    (t = 2 ∧ q = 3 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 3 : ℕ) + (v 3 : ℕ) + (v 3 : ℕ)) ∨
    (t = 3 ∧ q = 0 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 0 : ℕ) + (v 1 : ℕ) + (v 0 : ℕ)) ∨
    (t = 3 ∧ q = 1 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 1 : ℕ) + (v 0 : ℕ) + (v 1 : ℕ)) ∨
    (t = 3 ∧ q = 2 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 2 : ℕ) + (v 2 : ℕ) + (v 3 : ℕ)) ∨
    (t = 3 ∧ q = 3 ∧ ∑ a ∈ canon3Cluster t, (v (a q) : ℕ) = (v 3 : ℕ) + (v 3 : ℕ) + (v 2 : ℕ))) :=
  ⟨Fin.lt_def.mp (v.lt_iff_lt.mpr (by decide)),
   Fin.lt_def.mp (v.lt_iff_lt.mpr (by decide)),
   Fin.lt_def.mp (v.lt_iff_lt.mpr (by decide)),
   canon3Cluster_sum_explicit v t q⟩

private lemma liftCluster3_code_of_mem {m : ℕ} (v : Fin 4 ↪o Fin m)
    (c₀ : Equiv.Perm (Fin m)) (t : Fin 4)
    (h01 : (v 1 : ℕ) = (v 0 : ℕ) + 1)
    (h12 : t = 0 ∨ t = 2 → (v 2 : ℕ) = (v 1 : ℕ) + 1)
    (h23 : t = 1 ∨ t = 3 → (v 3 : ℕ) = (v 2 : ℕ) + 1)
    {i : Fin m} {q : Fin 4} (hq : c₀ i = v q) (hqm : q ∈ moved3 t) :
    3 * (v 0 : ℕ) ≤ clusterCode (liftCluster v c₀ (canon3Cluster t)) i ∧
    (q = 0 →
      3 * (v 0 : ℕ) + 1 ≤ clusterCode (liftCluster v c₀ (canon3Cluster t)) i ∧
      clusterCode (liftCluster v c₀ (canon3Cluster t)) i ≤ 3 * (v 0 : ℕ) + 3) ∧
    (q ≠ 0 →
      clusterCode (liftCluster v c₀ (canon3Cluster t)) i ≤ 3 * (v q : ℕ) + 1) := by
  rw [clusterCode_liftCluster_canon3_eq v c₀ t hq]
  rcases canon3Cluster_sum_lt v t q with
    ⟨hv01, hv12, hv23,
     ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
     ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
     ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
     ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩⟩ <;>
    (try exact absurd hqm (by decide)) <;>
    (try have := h12 (Or.inl rfl)) <;>
    (try have := h12 (Or.inr rfl)) <;>
    (try have := h23 (Or.inl rfl)) <;>
    (try have := h23 (Or.inr rfl)) <;>
    refine ⟨by omega, fun _ ↦ ⟨by omega, by omega⟩, fun _ ↦ by omega⟩

private lemma exists_canon3Cluster_representation {n : ℕ} {z : Finset (Equiv.Perm (Fin n))}
    (hz : IsMCCCluster 3 z) :
    ∃ (t : Fin 4) (v : Fin 4 ↪o Fin (n + 6)) (c₀ : Equiv.Perm (Fin (n + 6))),
      c₀ ∈ embedClusterPlus6 z ∧
      embedClusterPlus6 z = liftCluster v c₀ (canon3Cluster t) ∧
      (v 0 : ℕ) = ((movedSubcodes z).min' (by
        have hlt : 1 < z.card := by rw [hz.1]; omega
        rcases Finset.one_lt_card.mp hlt with ⟨a, ha, b, hb, hab⟩
        have hne : (a.symm : Fin n → Fin n) ≠ b.symm :=
          fun h ↦ hab (Equiv.symm_bijective.injective (DFunLike.coe_injective h))
        rcases Function.ne_iff.mp hne with ⟨u, hu⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, a, ha, b, hb, hu⟩⟩) : ℕ) ∧
      (v 1 : ℕ) = (v 0 : ℕ) + 1 ∧
      (t = 0 ∨ t = 2 → (v 2 : ℕ) = (v 1 : ℕ) + 1) ∧
      (t = 1 ∨ t = 3 → (v 3 : ℕ) = (v 2 : ℕ) + 1) := by
  have hne : (movedSubcodes z).Nonempty := by
    have hlt : 1 < z.card := by rw [hz.1]; omega
    rcases Finset.one_lt_card.mp hlt with ⟨a, ha, b, hb, hab⟩
    have hne : (a.symm : Fin n → Fin n) ≠ b.symm :=
      fun h ↦ hab (Equiv.symm_bijective.injective (DFunLike.coe_injective h))
    rcases Function.ne_iff.mp hne with ⟨u, hu⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, a, ha, b, hb, hu⟩⟩
  let amin := (movedSubcodes z).min' hne
  have hamin_mem := Finset.min'_mem (movedSubcodes z) hne
  rcases (Finset.mem_filter.mp hamin_mem).2 with ⟨p₁, hp₁, p₂, hp₂, hp_ne⟩
  have hadj_min : ∃ d₀ ∈ z, ∃ d₁ ∈ z, ∃ (a₀ : ℕ) (ha₀ : a₀ + 1 < n),
      (amin : ℕ) = a₀ ∧
      d₁ = valueTransition d₀ ⟨a₀, Nat.lt_of_succ_lt ha₀⟩ ⟨a₀ + 1, ha₀⟩ := by
    rcases hz.2.preconnected ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ with ⟨w⟩
    have hex : ∀ {u v : (z : Set (Equiv.Perm (Fin n)))},
        ((scmGraph n).induce (z : Set (Equiv.Perm (Fin n)))).Walk u v →
        u.1.symm amin ≠ v.1.symm amin →
        ∃ d₀ ∈ z, ∃ d₁ ∈ z, scmAdj d₀ d₁ ∧ d₀.symm amin ≠ d₁.symm amin := by
      intro u v w' hne'
      induction w' with
      | nil => exact absurd rfl hne'
      | @cons x y q hadj w'' ih =>
        by_cases hxy : x.1.symm amin = y.1.symm amin
        · exact ih (hxy ▸ hne')
        · exact ⟨x.1, x.2, y.1, y.2, hadj, hxy⟩
    rcases hex w hp_ne with ⟨d₀, hd₀, d₁, hd₁, ⟨b, hb, heq⟩, hd_ne⟩
    let u : Fin n := ⟨b, Nat.lt_of_succ_lt hb⟩
    let w' : Fin n := ⟨b + 1, hb⟩
    have huw : u ≠ w' := fun h ↦ by have := congrArg Fin.val h; dsimp [u, w'] at this; omega
    have hsymm : d₁.symm = d₀.symm * Equiv.swap u w' := by
      rw [heq, valueTransition_def, ← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def, mul_inv_rev]
      simp; rfl
    have hmem_u : u ∈ movedSubcodes z := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, d₀, hd₀, d₁, hd₁, ?_⟩
      rw [hsymm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
      exact fun h ↦ huw (d₀.symm.injective h)
    have hle : amin ≤ u := Finset.min'_le (movedSubcodes z) u hmem_u
    have hor : amin = u ∨ amin = w' := by
      by_contra hnot; push Not at hnot; apply hd_ne
      rw [hsymm, Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
    have hab : (amin : ℕ) = b := by
      rcases hor with h1 | h2
      · exact congrArg Fin.val h1
      · have h2v : (amin : ℕ) = b + 1 := congrArg Fin.val h2
        have hlev : (amin : ℕ) ≤ b := hle
        omega
    exact ⟨d₀, hd₀, d₁, hd₁, b, hb, hab, heq⟩
  rcases hadj_min with ⟨d₀, hd₀, d₁, hd₁, a₀, ha₀, hamin_eq, hd1_eq⟩
  have hd01 : d₀ ≠ d₁ := fun h ↦ scmAdj_irrefl d₀ ⟨a₀, ha₀, h.trans hd1_eq⟩
  have hsub01 : ({d₀, d₁} : Finset (Equiv.Perm (Fin n))) ⊆ z := by
    intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  have hcard_sdiff : (z \ {d₀, d₁}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub01, hz.1, Finset.card_pair hd01]
  rcases Finset.card_eq_one.mp hcard_sdiff with ⟨d₂, hd₂_sdiff⟩
  have hd₂_mem : d₂ ∈ z ∧ d₂ ≠ d₀ ∧ d₂ ≠ d₁ := by
    have h : d₂ ∈ z \ {d₀, d₁} := by rw [hd₂_sdiff]; simp
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hz_eq : z = {d₀, d₁, d₂} := by
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      by_cases h0 : w = d₀
      · exact Or.inl h0
      · by_cases h1 : w = d₁
        · exact Or.inr (Or.inl h1)
        · have hwr : w ∈ z \ {d₀, d₁} := Finset.mem_sdiff.mpr ⟨hw, by simp [h0, h1]⟩
          rw [hd₂_sdiff, Finset.mem_singleton] at hwr
          exact Or.inr (Or.inr hwr)
    · rintro (rfl | rfl | rfl)
      · exact hd₀
      · exact hd₁
      · exact hd₂_mem.1
  let S : Set (z : Set (Equiv.Perm (Fin n))) := {v | v.1 = d₀ ∨ v.1 = d₁}
  rcases hz.2.preconnected ⟨d₀, hd₀⟩ ⟨d₂, hd₂_mem.1⟩ with ⟨pw⟩
  have hout : ∀ {u w : (z : Set (Equiv.Perm (Fin n)))},
      ((scmGraph n).induce (z : Set (Equiv.Perm (Fin n)))).Walk u w →
      u ∈ S → w ∉ S → ∃ x ∈ S, ∃ y ∉ S, scmAdj x.1 y.1 := by
    intro u w pw' hu hw
    induction pw' with
    | nil => exact absurd hu hw
    | @cons x y q hadj pw'' ih =>
      by_cases hy : y ∈ S
      · exact ih hy hw
      · exact ⟨x, hu, y, hy, hadj⟩
  rcases hout pw (Or.inl rfl)
    (fun h ↦ by cases h with | inl h => exact hd₂_mem.2.1 h | inr h => exact hd₂_mem.2.2 h) with
    ⟨u₁, hu₁, v₁, hv₁, hadj₂⟩
  have hv₁_eq : v₁.1 = d₂ := by
    have hv₁_mem : v₁.1 ∈ ({d₀, d₁, d₂} : Finset (Equiv.Perm (Fin n))) := hz_eq ▸ v₁.2
    have hnot0 : v₁.1 ≠ d₀ := fun h ↦ hv₁ (Or.inl h)
    have hnot1 : v₁.1 ≠ d₁ := fun h ↦ hv₁ (Or.inr h)
    simp only [Finset.mem_insert, Finset.mem_singleton, hnot0, hnot1, false_or] at hv₁_mem
    exact hv₁_mem
  rcases hadj₂ with ⟨b, hb, hd2_eq⟩
  rw [hv₁_eq] at hd2_eq
  let ub : Fin n := ⟨b, Nat.lt_of_succ_lt hb⟩
  let wb : Fin n := ⟨b + 1, hb⟩
  have hub_ne : ub ≠ wb := fun h ↦ by have := congrArg Fin.val h; dsimp [ub, wb] at this; omega
  have hmem_ub : ub ∈ movedSubcodes z := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ub, u₁.1, u₁.2, d₂, hd₂_mem.1, ?_⟩
    have hsymm : d₂.symm = u₁.1.symm * Equiv.swap ub wb := by
      rw [hd2_eq, valueTransition_def, ← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def, mul_inv_rev]
      simp; rfl
    rw [hsymm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
    exact fun h ↦ hub_ne (u₁.1.symm.injective h)
  have hb_ge : a₀ ≤ b := by
    have hle : amin ≤ ub := Finset.min'_le (movedSubcodes z) ub hmem_ub
    have hlev : (amin : ℕ) ≤ b := hle
    omega
  have hba_ne : b ≠ a₀ := by
    rintro rfl
    rcases hu₁ with hu0 | hu1
    · rw [hu0] at hd2_eq
      exact hd₂_mem.2.2 (hd2_eq.trans hd1_eq.symm)
    · rw [hu1, hd1_eq] at hd2_eq
      apply hd₂_mem.2.1
      rw [hd2_eq]; simp [valueTransition_def]
  let S₀ : Finset (Fin (n + 6)) :=
    {⟨a₀, by omega⟩, ⟨a₀ + 1, by omega⟩, ⟨b, by omega⟩, ⟨b + 1, by omega⟩}
  have hS₀_ne : S₀.Nonempty := ⟨⟨a₀, by omega⟩, by simp [S₀]⟩
  have hS₀_bounds : ∀ w ∈ S₀, a₀ ≤ (w : ℕ) ∧ (w : ℕ) < n := by
    intro w hw; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> dsimp <;> omega
  let M : ℕ := (S₀.max' hS₀_ne : ℕ)
  have hM_lt : M < n := (hS₀_bounds (S₀.max' hS₀_ne) (Finset.max'_mem S₀ hS₀_ne)).2
  let pad : Finset (Fin (n + 6)) :=
    Finset.univ.image fun k : Fin 4 ↦ ⟨M + 1 + k.val, by omega⟩
  have hpad_card : pad.card = 4 := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
  let T : Finset (Fin (n + 6)) := S₀ ∪ pad
  have hT_card : 4 ≤ T.card := by
    calc
      4 = pad.card := hpad_card.symm
      _ ≤ T.card := Finset.card_le_card Finset.subset_union_right
  let emb4 : Fin 4 ↪o Fin T.card := OrderEmbedding.ofStrictMono (Fin.castLE hT_card) (fun _ _ h ↦ h)
  let v : Fin 4 ↪o Fin (n + 6) := emb4.trans (T.orderEmbOfFin rfl)
  have hv0_eq : v 0 = T.min' (Finset.card_pos.mp (by omega)) :=
    Finset.orderEmbOfFin_zero rfl (by omega)
  have hv0 : (v 0 : ℕ) = a₀ := by
    have hle : (T.min' (Finset.card_pos.mp (by omega)) : ℕ) ≤ a₀ :=
      Finset.min'_le T ⟨a₀, by omega⟩ (Finset.mem_union_left _ (by simp [S₀]))
    have hge : a₀ ≤ (T.min' (Finset.card_pos.mp (by omega)) : ℕ) := by
      rcases Finset.mem_union.mp (Finset.min'_mem T _) with h0 | hp
      · exact (hS₀_bounds _ h0).1
      · rcases Finset.mem_image.mp hp with ⟨k, _, hk⟩
        have haM : a₀ ≤ M := (hS₀_bounds (S₀.max' hS₀_ne) (Finset.max'_mem S₀ hS₀_ne)).1
        rw [← hk]; dsimp; omega
    rw [hv0_eq]; omega
  have hconsec : ∀ {x y : Fin (n + 6)}, x ∈ S₀ → y ∈ S₀ → (y : ℕ) = (x : ℕ) + 1 →
      ∃ u : Fin 3, v u.castSucc = x ∧ v u.succ = y := by
    intro x y hx hy hxy
    have hx_range : x ∈ Set.range (T.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_union_left _ hx
    have hy_range : y ∈ Set.range (T.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_union_left _ hy
    rcases hx_range with ⟨ix, hix⟩
    rcases hy_range with ⟨iy, hiy⟩
    have hix_lt_iy : ix < iy := by
      rw [← (T.orderEmbOfFin rfl).lt_iff_lt, hix, hiy]; exact Fin.lt_def.mpr (by omega)
    have hsucc_eq : (⟨ix.val + 1, by omega⟩ : Fin T.card) = iy := by
      have h1 : (x : ℕ) < (T.orderEmbOfFin rfl ⟨ix.val + 1, by omega⟩ : ℕ) := by
        rw [← hix]; exact Fin.lt_def.mp ((T.orderEmbOfFin rfl).lt_iff_lt.mpr
          (Fin.lt_def.mpr (by dsimp; omega)))
      have h2 : (T.orderEmbOfFin rfl ⟨ix.val + 1, by omega⟩ : ℕ) ≤ (y : ℕ) := by
        rw [← hiy]; exact Fin.le_def.mp ((T.orderEmbOfFin rfl).le_iff_le.mpr
          (Fin.le_def.mpr (by dsimp; omega)))
      exact (T.orderEmbOfFin rfl).injective (Fin.ext (by omega))
    have hix_lt3 : ix.val < 3 := by
      have hiy_lt : iy.val < T.card := iy.isLt
      have hix_succ_lt : ix.val + 1 < T.card := by omega
      have hi_lt : ∀ i : Fin (ix.val + 2), i.val < T.card := fun i ↦ by have := i.isLt; omega
      let pre : Finset (Fin (ix.val + 2)) := Finset.univ
      let emb : Fin (ix.val + 2) ↪ Fin (n + 6) :=
        ⟨fun i ↦ T.orderEmbOfFin rfl ⟨i.val, hi_lt i⟩, fun i j hij ↦ Fin.ext (by
          have := Fin.ext_iff.mp ((T.orderEmbOfFin rfl).injective hij); dsimp at this; omega)⟩
      have hsub : pre.map emb ⊆ S₀ := by
        intro w hw; rcases Finset.mem_map.mp hw with ⟨i, _, rfl⟩
        rcases Finset.mem_union.mp (Finset.orderEmbOfFin_mem T rfl _) with hw₀ | hwp
        · exact hw₀
        · exfalso; rcases Finset.mem_image.mp hwp with ⟨k, _, hkw⟩
          have hle_y : (T.orderEmbOfFin rfl ⟨i.val, hi_lt i⟩ : ℕ) ≤ (y : ℕ) := by
            rw [← hiy]; exact Fin.le_def.mp ((T.orderEmbOfFin rfl).le_iff_le.mpr
              (Fin.le_def.mpr (by dsimp; omega)))
          have hyM : (y : ℕ) ≤ M := Finset.le_max' S₀ y hy
          rw [← hkw] at hle_y; dsimp at hle_y; omega
      have hcard_le := Finset.card_le_card hsub
      simp only [pre, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard_le
      have hS₀_card : S₀.card ≤ 4 := by
        let s₂ : Finset (Fin (n + 6)) := {⟨b, by omega⟩, ⟨b + 1, by omega⟩}
        calc S₀.card ≤ ({⟨a₀ + 1, by omega⟩} ∪ s₂).card + 1 := Finset.card_insert_le _ _
          _ ≤ s₂.card + 2 := by
              have := Finset.card_insert_le (⟨a₀ + 1, by omega⟩ : Fin (n + 6)) s₂
              simp only [Finset.singleton_union] at *; omega
          _ ≤ 4 := by
              have hs₂ : s₂.card ≤ 2 := by simp [s₂]
              omega
      omega
    refine ⟨⟨ix.val, hix_lt3⟩, ?_, ?_⟩
    · have hcast : emb4 (⟨ix.val, hix_lt3⟩ : Fin 3).castSucc = ix := Fin.ext rfl
      change (T.orderEmbOfFin rfl) (emb4 _) = x; rw [hcast, hix]
    · have hsucc : emb4 (⟨ix.val, hix_lt3⟩ : Fin 3).succ = iy := by
        rw [← hsucc_eq]; exact Fin.ext rfl
      change (T.orderEmbOfFin rfl) (emb4 _) = y; rw [hsucc, hiy]
  rcases hconsec (x := ⟨a₀, by omega⟩) (y := ⟨a₀ + 1, by omega⟩)
    (by simp [S₀]) (by simp [S₀]) rfl with ⟨u₀, hu0a, hu0b⟩
  have hu0_zero : u₀ = 0 := by
    have : (v u₀.castSucc : ℕ) = (v 0 : ℕ) := by rw [hu0a, hv0]
    exact Fin.ext (by have := Fin.ext_iff.mp (v.injective (Fin.ext this)); dsimp at this; omega)
  have hv1 : (v 1 : ℕ) = a₀ + 1 := by
    have hu0s : u₀.succ = 1 := by rw [hu0_zero]; rfl
    rw [← hu0s, hu0b]
  rcases hconsec (x := ⟨b, by omega⟩) (y := ⟨b + 1, by omega⟩)
    (by simp [S₀]) (by simp [S₀]) rfl with ⟨ub_idx, hub_a, hub_b⟩
  have hub_ne0 : ub_idx ≠ 0 := by
    rintro rfl
    have : (v (0 : Fin 3).castSucc : ℕ) = b := congrArg Fin.val hub_a
    simp only [Fin.castSucc_zero] at this; omega
  let c₀ := embedPermPlus6 d₀
  let c₁ := embedPermPlus6 d₁
  let c₂ := embedPermPlus6 d₂
  have hc0 : c₀ ∈ embedClusterPlus6 z := Finset.mem_map.mpr ⟨d₀, hd₀, rfl⟩
  have hc1_eq : c₁ = liftValuePerm v (Equiv.swap 0 1) * c₀ := by
    have h1 : c₁ = valueTransition c₀ (v 0) (v 1) := by
      have hv0_fin : v 0 = ⟨a₀, by omega⟩ := Fin.ext hv0
      have hv1_fin : v 1 = ⟨a₀ + 1, by omega⟩ := Fin.ext hv1
      rw [hv0_fin, hv1_fin]; dsimp [c₀, c₁]; rw [hd1_eq, embedPermPlus6_valueTransition]; rfl
    rw [h1, valueTransition_def, liftValuePerm_swap]
  have hc2_step : ∀ {q : Fin 3}, ub_idx = q →
      c₂ = liftValuePerm v (Equiv.swap q.castSucc q.succ) * embedPermPlus6 u₁.1 := by
    intro q hq
    have hq_a : v q.castSucc = ⟨b, by omega⟩ := hq ▸ hub_a
    have hq_b : v q.succ = ⟨b + 1, by omega⟩ := hq ▸ hub_b
    have h2 : c₂ = valueTransition (embedPermPlus6 u₁.1) (v q.castSucc) (v q.succ) := by
      rw [hq_a, hq_b]; dsimp [c₂]; rw [hd2_eq, embedPermPlus6_valueTransition]; rfl
    rw [h2, valueTransition_def, liftValuePerm_swap]
  have hz'_eq : embedClusterPlus6 z = {c₀, c₁, c₂} := by
    rw [hz_eq, embedClusterPlus6_def]; ext w; simp [c₀, c₁, c₂]
  fin_cases ub_idx
  · exact absurd rfl hub_ne0
  · have hv2 : (v 2 : ℕ) = (v 1 : ℕ) + 1 := by
      have h1 := congrArg Fin.val hub_a; have h2 := congrArg Fin.val hub_b
      change (v 1 : ℕ) = b at h1; change (v 2 : ℕ) = b + 1 at h2; omega
    rcases hu₁ with hu0 | hu1
    · refine ⟨2, v, c₀, hc0, ?_, by omega, by omega, fun _ ↦ hv2, fun h ↦ by omega⟩
      rw [hz'_eq, canon3Cluster, canon3Cell_two, liftCluster_three_cells, liftValuePerm_one,
        one_mul, ← hc1_eq, hc2_step rfl, hu0]; rfl
    · refine ⟨0, v, c₀, hc0, ?_, by omega, by omega, fun _ ↦ hv2, fun h ↦ by omega⟩
      rw [hz'_eq, canon3Cluster, canon3Cell_zero, liftCluster_three_cells, liftValuePerm_one,
        one_mul, ← hc1_eq, hc2_step rfl, hu1, liftValuePerm_mul, mul_assoc, ← hc1_eq]; rfl
  · have hv3 : (v 3 : ℕ) = (v 2 : ℕ) + 1 := by
      have h1 := congrArg Fin.val hub_a; have h2 := congrArg Fin.val hub_b
      change (v 2 : ℕ) = b at h1; change (v 3 : ℕ) = b + 1 at h2; omega
    rcases hu₁ with hu0 | hu1
    · refine ⟨3, v, c₀, hc0, ?_, by omega, by omega, fun h ↦ by omega, fun _ ↦ hv3⟩
      rw [hz'_eq, canon3Cluster, canon3Cell_three, liftCluster_three_cells, liftValuePerm_one,
        one_mul, ← hc1_eq, hc2_step rfl, hu0]; rfl
    · refine ⟨1, v, c₀, hc0, ?_, by omega, by omega, fun h ↦ by omega, fun _ ↦ hv3⟩
      rw [hz'_eq, canon3Cluster, canon3Cell_one, liftCluster_three_cells, liftValuePerm_one,
        one_mul, ← hc1_eq, hc2_step rfl, hu1, liftValuePerm_mul, mul_assoc, ← hc1_eq]; rfl

private lemma liftCluster3_code_ge {m : ℕ} (v : Fin 4 ↪o Fin m)
    (c : Equiv.Perm (Fin m)) (t : Fin 4)
    (h01 : (v 1 : ℕ) = (v 0 : ℕ) + 1)
    (h12 : t = 0 ∨ t = 2 → (v 2 : ℕ) = (v 1 : ℕ) + 1)
    (h23 : t = 1 ∨ t = 3 → (v 3 : ℕ) = (v 2 : ℕ) + 1)
    {i : Fin m} {q : Fin 4} (hq : c i = v q) :
    (v q : ℕ) + 2 * (v 0 : ℕ) ≤ clusterCode (liftCluster v c (canon3Cluster t)) i ∧
    (2 ≤ q.val → 3 * (v q : ℕ) - 1 ≤ clusterCode (liftCluster v c (canon3Cluster t)) i) := by
  rw [clusterCode_liftCluster_canon3_eq v c t hq]
  rcases canon3Cluster_sum_lt v t q with
    ⟨h01, h12, h23,
     ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
     ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
     ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
     ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩⟩ <;>
    (rw [h];
      (try have := h12 (Or.inl rfl));
      (try have := h12 (Or.inr rfl));
      (try have := h23 (Or.inl rfl));
      (try have := h23 (Or.inr rfl));
      refine ⟨by omega, fun hq2 ↦ by simp at hq2; first | done | omega⟩)

private lemma liftCluster3_code_cases {m : ℕ} (t : Fin 4) (v : Fin 4 ↪o Fin m)
    (c : Equiv.Perm (Fin m)) (h01 : (v 1 : ℕ) = (v 0 : ℕ) + 1)
    (h12 : t = 0 ∨ t = 2 → (v 2 : ℕ) = (v 1 : ℕ) + 1)
    (h23 : t = 1 ∨ t = 3 → (v 3 : ℕ) = (v 2 : ℕ) + 1)
    {i : Fin m} {q : Fin 4} (hq : c i = v q) (hqm : q ∈ moved3 t) :
    (t = 0 ∧ q = 0 ∧ clusterCode (liftCluster v c (canon3Cluster t)) i = 3 * (v 1 : ℕ)) ∨
    (t = 2 ∧ q = 1 ∧
      clusterCode (liftCluster v c (canon3Cluster t)) i = 3 * (v 1 : ℕ)) ∨
    (clusterCode (liftCluster v c (canon3Cluster t)) i % 3 ≠ 0 ∧
      (q = 0 → clusterCode (liftCluster v c (canon3Cluster t)) i = 3 * (v 0 : ℕ) + 1 ∨
        clusterCode (liftCluster v c (canon3Cluster t)) i = 3 * (v 0 : ℕ) + 2) ∧
      (q = 1 → clusterCode (liftCluster v c (canon3Cluster t)) i = 3 * (v 1 : ℕ) - 1 ∨
        clusterCode (liftCluster v c (canon3Cluster t)) i = 3 * (v 1 : ℕ) - 2) ∧
      (q = 2 → (t = 0 ∨ t = 2 →
          clusterCode (liftCluster v c (canon3Cluster t)) i = 3 * (v 2 : ℕ) - 1) ∧
        (t = 1 ∨ t = 3 →
          clusterCode (liftCluster v c (canon3Cluster t)) i = 3 * (v 2 : ℕ) + 1)) ∧
      (q = 3 → clusterCode (liftCluster v c (canon3Cluster t)) i = 3 * (v 3 : ℕ) - 1)) := by
  rw [clusterCode_liftCluster_canon3_eq v c t hq]
  rcases canon3Cluster_sum_lt v t q with
    ⟨hv01, hv12, hv23,
     ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
     ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
     ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ |
     ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩⟩ <;>
    (try exact absurd hqm (by decide)) <;>
    rw [h] <;>
    (try have := h12 (Or.inl rfl)) <;>
    (try have := h12 (Or.inr rfl)) <;>
    (try have := h23 (Or.inl rfl)) <;>
    (try have := h23 (Or.inr rfl))
  · left; exact ⟨rfl, rfl, by omega⟩
  · right; right; refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ ⟨fun _ ↦ by omega, fun h ↦ by omega⟩, fun _ ↦ by omega⟩
  · right; right; refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ ⟨fun _ ↦ by omega, fun h ↦ by omega⟩, fun _ ↦ by omega⟩
  · right; right; refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ ⟨fun h ↦ by omega, fun _ ↦ by omega⟩, fun _ ↦ by omega⟩
  · right; right; refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ ⟨fun h ↦ by omega, fun _ ↦ by omega⟩, fun _ ↦ by omega⟩
  · right; right; refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ ⟨fun h ↦ by omega, fun _ ↦ by omega⟩, fun _ ↦ by omega⟩
  · right; right; refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ ⟨fun h ↦ by omega, fun _ ↦ by omega⟩, fun _ ↦ by omega⟩
  · right; right; refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ ⟨fun _ ↦ by omega, fun h ↦ by omega⟩, fun _ ↦ by omega⟩
  · right; left; exact ⟨rfl, rfl, by omega⟩
  · right; right; refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ ⟨fun _ ↦ by omega, fun h ↦ by omega⟩, fun _ ↦ by omega⟩
  · right; right; refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ ⟨fun h ↦ by omega, fun _ ↦ by omega⟩, fun _ ↦ by omega⟩
  · right; right; refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ ⟨fun h ↦ by omega, fun _ ↦ by omega⟩, fun _ ↦ by omega⟩
  · right; right; refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ ⟨fun h ↦ by omega, fun _ ↦ by omega⟩, fun _ ↦ by omega⟩
  · right; right; refine ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      fun _ ↦ ⟨fun h ↦ by omega, fun _ ↦ by omega⟩, fun _ ↦ by omega⟩

private lemma canon3_lt_of_notMem {m : ℕ} (v : Fin 4 ↪o Fin m) (t : Fin 4) {x₀ : Fin m}
    (h01 : (v 1 : ℕ) = (v 0 : ℕ) + 1)
    (h12 : t = 0 ∨ t = 2 → (v 2 : ℕ) = (v 1 : ℕ) + 1)
    (h23 : t = 1 ∨ t = 3 → (v 3 : ℕ) = (v 2 : ℕ) + 1)
    (hnot : ∀ r ∈ moved3 t, v r ≠ x₀) {b : Equiv.Perm (Fin 4)} (hb : b ∈ canon3Cluster t)
    (q : Fin 4) (hq : (v q : ℕ) < x₀.val) : (v (b q) : ℕ) < x₀.val := by
  have hne0 : (v 0 : ℕ) ≠ x₀.val := fun h ↦ hnot 0 (zero_mem_moved3 t) (Fin.ext h)
  have hne1 : (v 1 : ℕ) ≠ x₀.val := fun h ↦ hnot 1 (by fin_cases t <;> decide) (Fin.ext h)
  have hne2 : t = 0 ∨ t = 2 → (v 2 : ℕ) ≠ x₀.val := fun ht h ↦
    hnot 2 (by rcases ht with rfl | rfl <;> decide) (Fin.ext h)
  have hne3 : t = 1 ∨ t = 3 → (v 3 : ℕ) ≠ x₀.val := fun ht h ↦
    hnot 3 (by rcases ht with rfl | rfl <;> decide) (Fin.ext h)
  rcases canon3_ground with
    ⟨⟨hs0, hs1, hs2, hs3⟩, ⟨c00, c01, c02, c03⟩, ⟨c10, c11, c12, c13⟩,
     ⟨c20, c21, c22, c23⟩, ⟨c30, c31, c32, c33⟩⟩
  rcases fin4_cases_eq t with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases_eq q with rfl | rfl | rfl | rfl <;>
    simp only [canon3Cluster, Finset.mem_insert, Finset.mem_singleton] at hb <;>
    rcases hb with rfl | rfl | rfl <;>
    (try have := h12 (Or.inl rfl)) <;>
    (try have := h12 (Or.inr rfl)) <;>
    (try have := h23 (Or.inl rfl)) <;>
    (try have := h23 (Or.inr rfl)) <;>
    (try have := hne2 (Or.inl rfl)) <;>
    (try have := hne2 (Or.inr rfl)) <;>
    (try have := hne3 (Or.inl rfl)) <;>
    (try have := hne3 (Or.inr rfl)) <;>
    ((try rw [Equiv.Perm.coe_one, id_eq]);
      (try rw [hs0]); (try rw [hs1]); (try rw [hs2]); (try rw [hs3]);
      (try rw [c00]); (try rw [c01]); (try rw [c02]); (try rw [c03]);
      (try rw [c10]); (try rw [c11]); (try rw [c12]); (try rw [c13]);
      (try rw [c20]); (try rw [c21]); (try rw [c22]); (try rw [c23]);
      (try rw [c30]); (try rw [c31]); (try rw [c32]); (try rw [c33])) <;>
    omega

private lemma liftCluster3_q_cases {m : ℕ} (t₁ t₂ : Fin 4) (v₁ v₂ : Fin 4 ↪o Fin m)
    (c₁ c₂ : Equiv.Perm (Fin m)) (hm3 : moved3 t₁ = moved3 t₂)
    (hv_eq : ∀ q ∈ moved3 t₁, v₁ q = v₂ q)
    (hv1_01 : (v₁ 1 : ℕ) = (v₁ 0 : ℕ) + 1)
    (hv1_12 : t₁ = 0 ∨ t₁ = 2 → (v₁ 2 : ℕ) = (v₁ 1 : ℕ) + 1)
    (hv1_23 : t₁ = 1 ∨ t₁ = 3 → (v₁ 3 : ℕ) = (v₁ 2 : ℕ) + 1)
    (hv2_01 : (v₂ 1 : ℕ) = (v₂ 0 : ℕ) + 1)
    (hv2_12 : t₂ = 0 ∨ t₂ = 2 → (v₂ 2 : ℕ) = (v₂ 1 : ℕ) + 1)
    (hv2_23 : t₂ = 1 ∨ t₂ = 3 → (v₂ 3 : ℕ) = (v₂ 2 : ℕ) + 1)
    {i : Fin m} {q₁ q₂ : Fin 4} (hq₁_m : q₁ ∈ moved3 t₁) (hq₂_m : q₂ ∈ moved3 t₂)
    (hc₁ : c₁ i = v₁ q₁) (hc₂ : c₂ i = v₂ q₂)
    (hcode : clusterCode (liftCluster v₁ c₁ (canon3Cluster t₁)) i =
      clusterCode (liftCluster v₂ c₂ (canon3Cluster t₂)) i) :
    q₁ = q₂ ∨ (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 1 ∧ q₂ = 0) := by
  have hcv1 := liftCluster3_code_cases t₁ v₁ c₁ hv1_01 hv1_12 hv1_23 hc₁ hq₁_m
  have hcv2 := liftCluster3_code_cases t₂ v₂ c₂ hv2_01 hv2_12 hv2_23 hc₂ hq₂_m
  have h0_mem : (0 : Fin 4) ∈ moved3 t₁ := zero_mem_moved3 t₁
  have h1_mem : (1 : Fin 4) ∈ moved3 t₁ := by fin_cases t₁ <;> decide
  have h2_mem : (2 : Fin 4) ∈ moved3 t₁ := by fin_cases t₁ <;> decide
  have hv0 : (v₂ 0 : ℕ) = (v₁ 0 : ℕ) := congrArg Fin.val (hv_eq 0 h0_mem).symm
  have hv1 : (v₂ 1 : ℕ) = (v₁ 1 : ℕ) := congrArg Fin.val (hv_eq 1 h1_mem).symm
  have hv2 : (v₂ 2 : ℕ) = (v₁ 2 : ℕ) := congrArg Fin.val (hv_eq 2 h2_mem).symm
  have hv12_lt1 : (v₁ 1 : ℕ) < (v₁ 2 : ℕ) := Fin.lt_def.mp (v₁.lt_iff_lt.mpr (by decide))
  have hv12_lt2 : (v₂ 1 : ℕ) < (v₂ 2 : ℕ) := Fin.lt_def.mp (v₂.lt_iff_lt.mpr (by decide))
  have hv23_lt1 : (v₁ 2 : ℕ) < (v₁ 3 : ℕ) := Fin.lt_def.mp (v₁.lt_iff_lt.mpr (by decide))
  have hv23_lt2 : (v₂ 2 : ℕ) < (v₂ 3 : ℕ) := Fin.lt_def.mp (v₂.lt_iff_lt.mpr (by decide))
  have hbounds1 :
      (q₁ = 0 ∨ q₁ = 1 →
        clusterCode (liftCluster v₁ c₁ (canon3Cluster t₁)) i ≤ 3 * (v₁ 1 : ℕ)) ∧
      (q₁ = 2 →
        3 * (v₁ 2 : ℕ) - 1 ≤ clusterCode (liftCluster v₁ c₁ (canon3Cluster t₁)) i ∧
        clusterCode (liftCluster v₁ c₁ (canon3Cluster t₁)) i ≤ 3 * (v₁ 2 : ℕ) + 1) ∧
      (q₁ = 3 →
        clusterCode (liftCluster v₁ c₁ (canon3Cluster t₁)) i = 3 * (v₁ 2 : ℕ) + 2) := by
    have h3_t1 : q₁ = 3 → (t₁ = 1 ∨ t₁ = 3) := by
      intro h3; subst h3
      fin_cases t₁ <;> simp only [moved3] at hq₁_m <;>
        (try exact absurd hq₁_m (by decide)) <;> simp
    rcases hcv1 with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, h0, h1, h2, h3⟩
    · refine ⟨fun _ ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
    · refine ⟨fun _ ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
    · refine ⟨?_, ?_, ?_⟩
      · rintro (rfl | rfl)
        · have := h0 rfl; omega
        · have := h1 rfl; omega
      · intro hq2
        rcases h2 hq2 with ⟨ha, hb⟩
        fin_cases t₁
        · have := ha (Or.inl rfl); omega
        · have := hb (Or.inl rfl); omega
        · have := ha (Or.inr rfl); omega
        · have := hb (Or.inr rfl); omega
      · intro hq3
        have ht13 := h3_t1 hq3
        have hv3 := hv1_23 ht13
        have := h3 hq3
        omega
  have hbounds2 :
      (q₂ = 0 ∨ q₂ = 1 →
        clusterCode (liftCluster v₂ c₂ (canon3Cluster t₂)) i ≤ 3 * (v₂ 1 : ℕ)) ∧
      (q₂ = 2 →
        3 * (v₂ 2 : ℕ) - 1 ≤ clusterCode (liftCluster v₂ c₂ (canon3Cluster t₂)) i ∧
        clusterCode (liftCluster v₂ c₂ (canon3Cluster t₂)) i ≤ 3 * (v₂ 2 : ℕ) + 1) ∧
      (q₂ = 3 →
        clusterCode (liftCluster v₂ c₂ (canon3Cluster t₂)) i = 3 * (v₂ 2 : ℕ) + 2) := by
    have h3_t2 : q₂ = 3 → (t₂ = 1 ∨ t₂ = 3) := by
      intro h3; subst h3
      fin_cases t₂ <;> simp only [moved3] at hq₂_m <;>
        (try exact absurd hq₂_m (by decide)) <;> simp
    rcases hcv2 with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, h0, h1, h2, h3⟩
    · refine ⟨fun _ ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
    · refine ⟨fun _ ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
    · refine ⟨?_, ?_, ?_⟩
      · rintro (rfl | rfl)
        · have := h0 rfl; omega
        · have := h1 rfl; omega
      · intro hq2
        rcases h2 hq2 with ⟨ha, hb⟩
        fin_cases t₂
        · have := ha (Or.inl rfl); omega
        · have := hb (Or.inl rfl); omega
        · have := ha (Or.inr rfl); omega
        · have := hb (Or.inr rfl); omega
      · intro hq3
        have ht23 := h3_t2 hq3
        have hv3 := hv2_23 ht23
        have := h3 hq3
        omega
  rcases fin4_cases_eq q₁ with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases_eq q₂ with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exfalso; have := hbounds1.1 (Or.inl rfl); have := hbounds2.2.1 rfl; omega
  · exfalso; have := hbounds1.1 (Or.inl rfl); have := hbounds2.2.2 rfl; omega
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inl rfl
  · exfalso; have := hbounds1.1 (Or.inr rfl); have := hbounds2.2.1 rfl; omega
  · exfalso; have := hbounds1.1 (Or.inr rfl); have := hbounds2.2.2 rfl; omega
  · exfalso; have := hbounds1.2.1 rfl; have := hbounds2.1 (Or.inl rfl); omega
  · exfalso; have := hbounds1.2.1 rfl; have := hbounds2.1 (Or.inr rfl); omega
  · exact Or.inl rfl
  · exfalso; have := hbounds1.2.1 rfl; have := hbounds2.2.2 rfl; omega
  · exfalso; have := hbounds1.2.2 rfl; have := hbounds2.1 (Or.inl rfl); omega
  · exfalso; have := hbounds1.2.2 rfl; have := hbounds2.1 (Or.inr rfl); omega
  · exfalso; have := hbounds1.2.2 rfl; have := hbounds2.2.1 rfl; omega
  · exact Or.inl rfl

/-- **Property 3 (3-ccd clusters)**: any two 3-cell connected disjoint clusters have distinct
chromatic codes. -/
theorem property3_3ccd_code_unique {n : ℕ} {z₁ z₂ : Finset (Equiv.Perm (Fin n))}
    (hccd : IsMCCDClusters 3 z₁ z₂) :
    clusterCode z₁ ≠ clusterCode z₂ := by
  intro hcode
  let z₁' := embedClusterPlus6 z₁
  let z₂' := embedClusterPlus6 z₂
  have hcode' : clusterCode z₁' = clusterCode z₂' :=
    (embedClusterPlus6_code_eq_iff z₁ z₂).mpr ⟨hcode, hccd.1.1.trans hccd.2.1.1.symm⟩
  have hdisj' : Disjoint z₁' z₂' := (embedClusterPlus6_disjoint_iff z₁ z₂).mpr hccd.2.2
  rcases exists_canon3Cluster_representation hccd.1 with
    ⟨t₁, v₁, c₀₁, _, hz₁_eq, _, hv1_01, hv1_12, hv1_23⟩
  rcases exists_canon3Cluster_representation hccd.2.1 with
    ⟨t₂, v₂, c₀₂, _, hz₂_eq, _, hv2_01, hv2_12, hv2_23⟩
  have hv0_eq : (v₁ 0 : ℕ) = (v₂ 0 : ℕ) := by
    suffices hle : ∀ (ta tb : Fin 4) (va vb : Fin 4 ↪o Fin (n + 6))
        (ca cb : Equiv.Perm (Fin (n + 6))),
        clusterCode (liftCluster va ca (canon3Cluster ta)) =
          clusterCode (liftCluster vb cb (canon3Cluster tb)) →
        (va 1 : ℕ) = (va 0 : ℕ) + 1 →
        (ta = 0 ∨ ta = 2 → (va 2 : ℕ) = (va 1 : ℕ) + 1) →
        (ta = 1 ∨ ta = 3 → (va 3 : ℕ) = (va 2 : ℕ) + 1) →
        (vb 1 : ℕ) = (vb 0 : ℕ) + 1 →
        (tb = 0 ∨ tb = 2 → (vb 2 : ℕ) = (vb 1 : ℕ) + 1) →
        (tb = 1 ∨ tb = 3 → (vb 3 : ℕ) = (vb 2 : ℕ) + 1) →
        (va 0 : ℕ) ≤ (vb 0 : ℕ) by
      exact le_antisymm
        (hle t₁ t₂ v₁ v₂ c₀₁ c₀₂ (hz₁_eq ▸ hz₂_eq ▸ hcode')
          hv1_01 hv1_12 hv1_23 hv2_01 hv2_12 hv2_23)
        (hle t₂ t₁ v₂ v₁ c₀₂ c₀₁ (hz₁_eq ▸ hz₂_eq ▸ hcode'.symm)
          hv2_01 hv2_12 hv2_23 hv1_01 hv1_12 hv1_23)
    intro ta tb va vb ca cb hcab hva1 hva12 hva23 hvb1 hvb12 hvb23
    by_contra hgt
    push Not at hgt
    let K := (vb 0 : ℕ)
    let L : Finset (Fin (n + 6)) := Finset.univ.filter fun i ↦ (cb i : ℕ) < K
    have hL_card : L.card = K := by
      have himg : L.image (fun i ↦ (cb i : ℕ)) = Finset.range K := by
        ext x; simp only [L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        refine ⟨?_, fun hx ↦ ⟨cb.symm ⟨x, by have := (vb 0).isLt; omega⟩, ?_, ?_⟩⟩
        · rintro ⟨i, hi, rfl⟩; exact hi
        · simp [hx]
        · simp
      rw [← Finset.card_range K, ← himg,
        Finset.card_image_of_injective L (fun _ _ h ↦ cb.injective (Fin.ext h))]
    have hsum_b : ∑ i ∈ L, clusterCode (liftCluster vb cb (canon3Cluster tb)) i =
        3 * ∑ k ∈ Finset.range K, k := by
      have hcb_code : ∀ i ∈ L,
          clusterCode (liftCluster vb cb (canon3Cluster tb)) i = 3 * (cb i : ℕ) := by
        intro i hi
        apply liftCluster3_code_of_notMem
        intro hm; rcases Finset.mem_image.mp hm with ⟨q, _, hq⟩
        have hv0_le : K ≤ (vb q : ℕ) := Fin.le_def.mp (vb.le_iff_le.mpr (Fin.zero_le q))
        have hlt := (Finset.mem_filter.mp hi).2
        rw [← hq] at hlt; omega
      rw [Finset.sum_congr rfl hcb_code, ← Finset.mul_sum,
        sum_perm_eq_of_forall_lt (fun i hi ↦ by rw [hL_card]; exact (Finset.mem_filter.mp hi).2)]
      rw [hL_card]
    have hsum_eq : ∑ i ∈ L, clusterCode (liftCluster va ca (canon3Cluster ta)) i =
        3 * ∑ k ∈ Finset.range K, k := by
      rw [hcab, hsum_b]
    have hca_lt : ∀ i ∈ L, (ca i : ℕ) < K := by
      have hca_mem : ca ∈ liftCluster va ca (canon3Cluster ta) := by
        rw [liftCluster_def]; exact Finset.mem_map.mpr
          ⟨1, by simp [canon3Cluster],
            by change liftValuePerm va 1 * ca = ca; rw [liftValuePerm_one, one_mul]⟩
      have hcard_a : (liftCluster va ca (canon3Cluster ta)).card = 3 := by
        rw [liftCluster_def, Finset.card_map, canon3Cluster]
        have h12 : (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 0 1 := by decide
        have h13 : (1 : Equiv.Perm (Fin 4)) ≠ canon3Cell ta := by fin_cases ta <;> decide
        have h23 : Equiv.swap (0 : Fin 4) 1 ≠ canon3Cell ta := by fin_cases ta <;> decide
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      have hca_sum : ∑ i ∈ L, (ca i : ℕ) = ∑ k ∈ Finset.range L.card, k := by
        have hge1 := sum_perm_ge_sum_range L ca
        have hrest : ∑ π ∈ (liftCluster va ca (canon3Cluster ta)).erase ca,
            ∑ k ∈ Finset.range L.card, k ≤
            ∑ π ∈ (liftCluster va ca (canon3Cluster ta)).erase ca, ∑ i ∈ L, (π i : ℕ) :=
          Finset.sum_le_sum fun π _ ↦ sum_perm_ge_sum_range L π
        have hsplit : ∑ π ∈ liftCluster va ca (canon3Cluster ta), ∑ i ∈ L, (π i : ℕ) =
            (∑ i ∈ L, (ca i : ℕ)) +
              ∑ π ∈ (liftCluster va ca (canon3Cluster ta)).erase ca, ∑ i ∈ L, (π i : ℕ) :=
          (Finset.add_sum_erase _ _ hca_mem).symm
        have hsplit_r : ∑ _π ∈ liftCluster va ca (canon3Cluster ta), ∑ k ∈ Finset.range L.card, k =
            (∑ k ∈ Finset.range L.card, k) +
              ∑ _π ∈ (liftCluster va ca (canon3Cluster ta)).erase ca,
                ∑ k ∈ Finset.range L.card, k :=
          (Finset.add_sum_erase _ _ hca_mem).symm
        have htot : ∑ π ∈ liftCluster va ca (canon3Cluster ta), ∑ i ∈ L, (π i : ℕ) =
            ∑ _π ∈ liftCluster va ca (canon3Cluster ta), ∑ k ∈ Finset.range L.card, k := by
          rw [Finset.sum_comm]
          change (∑ i ∈ L, clusterCode (liftCluster va ca (canon3Cluster ta)) i) = _
          rw [hsum_eq, Finset.sum_const, hcard_a, hL_card, smul_eq_mul]
        omega
      intro i hi
      rw [← hL_card]
      exact forall_lt_of_sum_perm_eq hca_sum i hi
    have hca_img : L.image ca = Finset.univ.filter fun y : Fin (n + 6) ↦ y.val < K := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
      · rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca_lt i hi⟩
      · let B : Finset (Fin (n + 6)) := Finset.univ.filter fun y : Fin (n + 6) ↦ y.val < K
        have hfilt_card : B.card = K := by
          have himg : B.image Fin.val = Finset.range K := by
            ext x; simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            refine ⟨?_, fun hx ↦ ⟨⟨x, by have := (vb 0).isLt; omega⟩, hx, rfl⟩⟩
            · rintro ⟨y, hy, rfl⟩; exact hy
          rw [← Finset.card_range K, ← himg,
            Finset.card_image_of_injective B Fin.val_injective]
        change B.card ≤ (L.image ca).card
        rw [Finset.card_image_of_injective L ca.injective, hL_card, hfilt_card]
    have hca_ge_of_not_L : ∀ i, i ∉ L → (vb 0 : ℕ) ≤ (ca i : ℕ) := by
      intro i hi
      by_contra hlt
      have hmem_img : ca i ∈ L.image ca := by
        rw [hca_img]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rcases Finset.mem_image.mp hmem_img with ⟨j, hj_L, hj_eq⟩
      exact hi (ca.injective hj_eq ▸ hj_L)
    have hcode_a_ge : ∀ i, (ca i : ℕ) + 2 * min (ca i : ℕ) (va 0 : ℕ) ≤
        clusterCode (liftCluster va ca (canon3Cluster ta)) i := by
      intro i
      by_cases hm : ca i ∈ movedVal3 va ta
      · rcases Finset.mem_image.mp hm with ⟨q, _, hq⟩
        have := (liftCluster3_code_ge va ca ta hva1 hva12 hva23 hq.symm).1
        rw [hq] at this; omega
      · rw [liftCluster3_code_of_notMem va ca ta hm]; omega
    have hcode_a_eq_of_lt : ∀ i, (ca i : ℕ) < (va 0 : ℕ) →
        clusterCode (liftCluster va ca (canon3Cluster ta)) i = 3 * (ca i : ℕ) := by
      intro i hlt_v0
      apply liftCluster3_code_of_notMem
      intro hm; rcases Finset.mem_image.mp hm with ⟨q, _, hq⟩
      have hv0_le : (va 0 : ℕ) ≤ (va q : ℕ) := Fin.le_def.mp (va.le_iff_le.mpr (Fin.zero_le q))
      rw [← hq] at hlt_v0; omega
    let i₀ := cb.symm (vb 0)
    have hi₀_not_L : i₀ ∉ L := by simp [L, i₀, K]
    have hcai₀_ge : (vb 0 : ℕ) ≤ (ca i₀ : ℕ) := hca_ge_of_not_L i₀ hi₀_not_L
    have hcode_b_i₀ := (liftCluster3_code_of_mem vb cb tb hvb1 hvb12 hvb23
      (Equiv.apply_symm_apply cb (vb 0)) (zero_mem_moved3 tb)).2.1 rfl
    change 3 * (vb 0 : ℕ) + 1 ≤ clusterCode (liftCluster vb cb (canon3Cluster tb)) i₀ ∧
      clusterCode (liftCluster vb cb (canon3Cluster tb)) i₀ ≤ 3 * (vb 0 : ℕ) + 3 at hcode_b_i₀
    rw [← hcab] at hcode_b_i₀
    have hcai₀_ge_plus2 := hcode_a_ge i₀
    have hcai₀_cases : (ca i₀ : ℕ) = (vb 0 : ℕ) ∨ (ca i₀ : ℕ) = (vb 0 : ℕ) + 1 ∨
        (vb 0 : ℕ) + 2 ≤ (ca i₀ : ℕ) := by omega
    rcases hcai₀_cases with h_eq0 | h_eq1 | h_ge2
    · have := hcode_a_eq_of_lt i₀ (by omega); omega
    · by_cases hva0_eq : (va 0 : ℕ) = (vb 0 : ℕ) + 1
      · have hcai₀_va0 : ca i₀ = va 0 := Fin.ext (by omega)
        have hmem_a := (liftCluster3_code_of_mem va ca ta hva1 hva12 hva23
          hcai₀_va0 (zero_mem_moved3 ta)).2.1 rfl
        change 3 * (va 0 : ℕ) + 1 ≤ clusterCode (liftCluster va ca (canon3Cluster ta)) i₀ ∧ _
          at hmem_a
        omega
      · let i₁ := cb.symm (vb 1)
        have hi₁_not_L : i₁ ∉ L := by simp [L, i₁, K]
        have hcai₁_ge : (vb 0 : ℕ) ≤ (ca i₁ : ℕ) := hca_ge_of_not_L i₁ hi₁_not_L
        have hi₁_ne_i₀ : i₁ ≠ i₀ := by
          intro heq
          have := congrArg (fun x ↦ (cb x : ℕ)) heq
          simp only [i₁, i₀, Equiv.apply_symm_apply] at this; omega
        have hcai₁_ne : (ca i₁ : ℕ) ≠ (vb 0 : ℕ) + 1 := by
          intro heq
          exact hi₁_ne_i₀ (ca.injective (Fin.ext (by omega)))
        have hcode_b_i₁ :
            3 * (vb 0 : ℕ) + 1 ≤ clusterCode (liftCluster vb cb (canon3Cluster tb)) i₁ ∧
            clusterCode (liftCluster vb cb (canon3Cluster tb)) i₁ ≤ 3 * (vb 0 : ℕ) + 3 := by
          have hsum1 : (∑ a ∈ canon3Cluster tb, ((liftValuePerm vb a * cb) i₁ : ℕ)) =
              ∑ a ∈ canon3Cluster tb, (vb (a 1) : ℕ) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp [i₁]
          rw [clusterCode_liftCluster, hsum1]
          rcases canon3Cluster_sum_explicit vb tb 1 with
            ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ |
            ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ |
            ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ |
            ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ | ⟨rfl, _, h⟩ <;>
            (try have := hvb12 (Or.inl rfl)) <;>
            (try have := hvb12 (Or.inr rfl)) <;>
            omega
        rw [← hcab] at hcode_b_i₁
        have hcai₁_ge_a := hcode_a_ge i₁
        have hcai₁_cases : (ca i₁ : ℕ) = (vb 0 : ℕ) ∨ (vb 0 : ℕ) + 2 ≤ (ca i₁ : ℕ) := by omega
        rcases hcai₁_cases with h1_0 | h1_2
        · have := hcode_a_eq_of_lt i₁ (by omega); omega
        · omega
    · omega
  have hmval_eq : movedVal3 v₁ t₁ = movedVal3 v₂ t₂ := by
    by_contra hne_mv
    let D := symmDiff (movedVal3 v₁ t₁) (movedVal3 v₂ t₂)
    have hD_ne : D.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hne_mv (Finset.symmDiff_eq_empty.mp hemp)
    let x₀ := D.min' hD_ne
    have hx₀_mem : x₀ ∈ D := Finset.min'_mem D hD_ne
    suffices hside : ∀ (ta tb : Fin 4) (va vb : Fin 4 ↪o Fin (n + 6))
        (ca cb : Equiv.Perm (Fin (n + 6))),
        clusterCode (liftCluster va ca (canon3Cluster ta)) =
          clusterCode (liftCluster vb cb (canon3Cluster tb)) →
        (va 0 : ℕ) = (vb 0 : ℕ) →
        (va 1 : ℕ) = (va 0 : ℕ) + 1 →
        (ta = 0 ∨ ta = 2 → (va 2 : ℕ) = (va 1 : ℕ) + 1) →
        (ta = 1 ∨ ta = 3 → (va 3 : ℕ) = (va 2 : ℕ) + 1) →
        (vb 1 : ℕ) = (vb 0 : ℕ) + 1 →
        (tb = 0 ∨ tb = 2 → (vb 2 : ℕ) = (vb 1 : ℕ) + 1) →
        (tb = 1 ∨ tb = 3 → (vb 3 : ℕ) = (vb 2 : ℕ) + 1) →
        x₀ ∈ movedVal3 va ta → x₀ ∉ movedVal3 vb tb → False by
      rcases Finset.mem_symmDiff.mp hx₀_mem with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact hside t₁ t₂ v₁ v₂ c₀₁ c₀₂ (hz₁_eq ▸ hz₂_eq ▸ hcode') hv0_eq hv1_01 hv1_12 hv1_23
          hv2_01 hv2_12 hv2_23 h1 h2
      · exact hside t₂ t₁ v₂ v₁ c₀₂ c₀₁ (hz₁_eq ▸ hz₂_eq ▸ hcode'.symm) hv0_eq.symm
          hv2_01 hv2_12 hv2_23 hv1_01 hv1_12 hv1_23 h2 h1
    intro ta tb va vb ca cb hcab hv0_ab hva1 hva12 hva23 hvb1 hvb12 hvb23 hx_in hx_not
    rcases Finset.mem_image.mp hx_in with ⟨q₀, hq₀_m, hq₀_eq⟩
    have hq₀_ne0 : q₀ ≠ 0 := by
      rintro rfl
      apply hx_not
      refine Finset.mem_image.mpr ⟨0, zero_mem_moved3 tb, ?_⟩
      exact Fin.ext (hv0_ab.symm.trans (congrArg Fin.val hq₀_eq))
    have hq₀_ne1 : q₀ ≠ 1 := by
      rintro rfl
      apply hx_not
      have h1_mem : (1 : Fin 4) ∈ moved3 tb := by fin_cases tb <;> decide
      have hv1_eq : vb 1 = va 1 := Fin.ext (by omega)
      exact Finset.mem_image.mpr ⟨1, h1_mem, hv1_eq.trans hq₀_eq⟩
    let L : Finset (Fin (n + 6)) := Finset.univ.filter fun i ↦ (cb i : ℕ) < x₀.val
    have hL_card : L.card = x₀.val := by
      have himg : L.image (fun i ↦ (cb i : ℕ)) = Finset.range x₀.val := by
        ext x; simp only [L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        refine ⟨?_, fun hx ↦ ⟨cb.symm ⟨x, by have := x₀.isLt; omega⟩, ?_, ?_⟩⟩
        · rintro ⟨i, hi, rfl⟩; exact hi
        · simp [hx]
        · simp
      rw [← Finset.card_range x₀.val, ← himg,
        Finset.card_image_of_injective L (fun _ _ h ↦ cb.injective (Fin.ext h))]
    have hb_lt_L : ∀ i ∈ L, ∀ π ∈ liftCluster vb cb (canon3Cluster tb), (π i : ℕ) < x₀.val := by
      intro i hi π hπ
      rw [liftCluster_def] at hπ
      rcases Finset.mem_map.mp hπ with ⟨b, hb, rfl⟩
      change (liftValuePerm vb b (cb i) : ℕ) < x₀.val
      by_cases hr : cb i ∈ Set.range vb
      · rcases hr with ⟨q, hq⟩
        rw [← hq, liftValuePerm_apply]
        have hlt_q : (vb q : ℕ) < x₀.val := by rw [hq]; exact (Finset.mem_filter.mp hi).2
        have hnot_q : ∀ r ∈ moved3 tb, vb r ≠ x₀ :=
          fun r hr_m hrx ↦ hx_not (hrx ▸ Finset.mem_image_of_mem vb hr_m)
        exact canon3_lt_of_notMem vb tb hvb1 hvb12 hvb23 hnot_q hb q hlt_q
      · rw [liftValuePerm_apply_of_notMem vb b hr]
        exact (Finset.mem_filter.mp hi).2
    have hcard_b : (liftCluster vb cb (canon3Cluster tb)).card = 3 := by
      rw [liftCluster_def, Finset.card_map, canon3Cluster]
      have h12 : (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 0 1 := by decide
      have h13 : (1 : Equiv.Perm (Fin 4)) ≠ canon3Cell tb := by fin_cases tb <;> decide
      have h23 : Equiv.swap (0 : Fin 4) 1 ≠ canon3Cell tb := by fin_cases tb <;> decide
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    have hsum_b : ∑ i ∈ L, clusterCode (liftCluster vb cb (canon3Cluster tb)) i =
        3 * ∑ k ∈ Finset.range L.card, k := by
      rw [← smul_eq_mul, ← hcard_b, ← Finset.sum_const]
      simp only [clusterCode_def]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun π hπ ↦ sum_perm_eq_of_forall_lt (fun i hi ↦ by
        rw [hL_card]; exact hb_lt_L i hi π hπ)
    have hcard_a : (liftCluster va ca (canon3Cluster ta)).card = 3 := by
      rw [liftCluster_def, Finset.card_map, canon3Cluster]
      have h12 : (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 0 1 := by decide
      have h13 : (1 : Equiv.Perm (Fin 4)) ≠ canon3Cell ta := by fin_cases ta <;> decide
      have h23 : Equiv.swap (0 : Fin 4) 1 ≠ canon3Cell ta := by fin_cases ta <;> decide
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    have ha_lt_L : ∀ π ∈ liftCluster va ca (canon3Cluster ta), ∀ i ∈ L, (π i : ℕ) < x₀.val := by
      intro π hπ
      have hπ_sum : ∑ i ∈ L, (π i : ℕ) = ∑ k ∈ Finset.range L.card, k := by
        have hge1 := sum_perm_ge_sum_range L π
        have hrest : ∑ ρ ∈ (liftCluster va ca (canon3Cluster ta)).erase π,
            ∑ k ∈ Finset.range L.card, k ≤
            ∑ ρ ∈ (liftCluster va ca (canon3Cluster ta)).erase π, ∑ i ∈ L, (ρ i : ℕ) :=
          Finset.sum_le_sum fun ρ _ ↦ sum_perm_ge_sum_range L ρ
        have hsplit : ∑ ρ ∈ liftCluster va ca (canon3Cluster ta), ∑ i ∈ L, (ρ i : ℕ) =
            (∑ i ∈ L, (π i : ℕ)) +
              ∑ ρ ∈ (liftCluster va ca (canon3Cluster ta)).erase π, ∑ i ∈ L, (ρ i : ℕ) :=
          (Finset.add_sum_erase _ _ hπ).symm
        have hsplit_r : ∑ _ρ ∈ liftCluster va ca (canon3Cluster ta), ∑ k ∈ Finset.range L.card, k =
            (∑ k ∈ Finset.range L.card, k) +
              ∑ _ρ ∈ (liftCluster va ca (canon3Cluster ta)).erase π,
                ∑ k ∈ Finset.range L.card, k :=
          (Finset.add_sum_erase _ _ hπ).symm
        have htot : ∑ ρ ∈ liftCluster va ca (canon3Cluster ta), ∑ i ∈ L, (ρ i : ℕ) =
            ∑ _ρ ∈ liftCluster va ca (canon3Cluster ta), ∑ k ∈ Finset.range L.card, k := by
          rw [Finset.sum_comm]
          change (∑ i ∈ L, clusterCode (liftCluster va ca (canon3Cluster ta)) i) = _
          rw [hcab, hsum_b, Finset.sum_const, hcard_a, smul_eq_mul]
        omega
      intro i hi
      rw [← hL_card]
      exact forall_lt_of_sum_perm_eq hπ_sum i hi
    have hca_mem : ca ∈ liftCluster va ca (canon3Cluster ta) := by
      rw [liftCluster_def]; exact Finset.mem_map.mpr
        ⟨1, by simp [canon3Cluster],
          by change liftValuePerm va 1 * ca = ca; rw [liftValuePerm_one, one_mul]⟩
    have hca_img : L.image ca = Finset.univ.filter fun y : Fin (n + 6) ↦ y.val < x₀.val := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
      · rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_lt_L ca hca_mem i hi⟩
      · let B : Finset (Fin (n + 6)) := Finset.univ.filter fun y : Fin (n + 6) ↦ y.val < x₀.val
        have hfilt_card : B.card = x₀.val := by
          have himg : B.image Fin.val = Finset.range x₀.val := by
            ext x; simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            refine ⟨?_, fun hx ↦ ⟨⟨x, by have := x₀.isLt; omega⟩, hx, rfl⟩⟩
            · rintro ⟨y, hy, rfl⟩; exact hy
          rw [← Finset.card_range x₀.val, ← himg,
            Finset.card_image_of_injective B Fin.val_injective]
        change B.card ≤ (L.image ca).card
        rw [Finset.card_image_of_injective L ca.injective, hL_card, hfilt_card]
    have hta_no_cross : (q₀ = 2 ∧ (ta = 1 ∨ ta = 3)) := by
      have hq₀_cases : q₀ = 2 ∨ q₀ = 3 := by
        fin_cases q₀ <;> first | exact absurd rfl hq₀_ne0 | exact absurd rfl hq₀_ne1 | simp
      rcases hq₀_cases with rfl | rfl
      · refine ⟨rfl, ?_⟩
        by_contra hnot13
        have hta02 : ta = 0 ∨ ta = 2 := by fin_cases ta <;> simp_all
        have hπ_mem : liftValuePerm va (canon3Cell ta) * ca ∈
            liftCluster va ca (canon3Cluster ta) := by
          rw [liftCluster_def]; exact Finset.mem_map.mpr
            ⟨canon3Cell ta, by simp [canon3Cluster], rfl⟩
        rcases hta02 with rfl | rfl
        · have hv0_lt : (va 0).val < x₀.val := by
            rw [← hq₀_eq]; exact Fin.lt_def.mp (va.lt_iff_lt.mpr (by decide))
          have hv0_mem_img : va 0 ∈ L.image ca := by
            rw [hca_img]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_lt⟩
          rcases Finset.mem_image.mp hv0_mem_img with ⟨j₁, hj₁_L, hj₁_ca⟩
          have hπ_j₁ : (liftValuePerm va (canon3Cell 0) * ca) j₁ = x₀ := by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, hj₁_ca, liftValuePerm_apply,
              ← hq₀_eq]
            exact congrArg va (by decide)
          have hlt := ha_lt_L _ hπ_mem j₁ hj₁_L
          rw [hπ_j₁] at hlt
          exact lt_irrefl _ hlt
        · have hv1_lt : (va 1).val < x₀.val := by
            rw [← hq₀_eq]; exact Fin.lt_def.mp (va.lt_iff_lt.mpr (by decide))
          have hv1_mem_img : va 1 ∈ L.image ca := by
            rw [hca_img]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1_lt⟩
          rcases Finset.mem_image.mp hv1_mem_img with ⟨j₁, hj₁_L, hj₁_ca⟩
          have hπ_j₁ : (liftValuePerm va (canon3Cell 2) * ca) j₁ = x₀ := by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, hj₁_ca, liftValuePerm_apply,
              ← hq₀_eq]
            exact congrArg va (by decide)
          have hlt := ha_lt_L _ hπ_mem j₁ hj₁_L
          rw [hπ_j₁] at hlt
          exact lt_irrefl _ hlt
      · exfalso
        have hta13 : ta = 1 ∨ ta = 3 := by
          fin_cases ta <;> simp only [moved3] at hq₀_m <;>
            (try exact absurd hq₀_m (by decide)) <;> simp
        have hv2_lt : (va 2).val < x₀.val := by
          rw [← hq₀_eq]; exact Fin.lt_def.mp (va.lt_iff_lt.mpr (by decide))
        have hv2_mem_img : va 2 ∈ L.image ca := by
          rw [hca_img]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2_lt⟩
        rcases Finset.mem_image.mp hv2_mem_img with ⟨j₁, hj₁_L, hj₁_ca⟩
        have hπ_mem : liftValuePerm va (canon3Cell ta) * ca ∈
            liftCluster va ca (canon3Cluster ta) := by
          rw [liftCluster_def]; exact Finset.mem_map.mpr
            ⟨canon3Cell ta, by simp [canon3Cluster], rfl⟩
        have hπ_j₁ : (liftValuePerm va (canon3Cell ta) * ca) j₁ = x₀ := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, hj₁_ca, liftValuePerm_apply,
            ← hq₀_eq]
          rcases hta13 with rfl | rfl
          · exact congrArg va (by decide)
          · exact congrArg va (by decide)
        have hlt := ha_lt_L _ hπ_mem j₁ hj₁_L
        rw [hπ_j₁] at hlt
        exact lt_irrefl _ hlt
    rcases hta_no_cross with ⟨rfl, hta13⟩
    let i₀ := ca.symm x₀
    have hi₀_ca : ca i₀ = va 2 := by dsimp [i₀]; rw [Equiv.apply_symm_apply, hq₀_eq]
    have ha_eq_i₀ : clusterCode (liftCluster va ca (canon3Cluster ta)) i₀ = 3 * x₀.val + 1 := by
      have hcv := liftCluster3_code_cases ta va ca hva1 hva12 hva23 hi₀_ca hq₀_m
      rcases hcv with ⟨_, hq0, _⟩ | ⟨_, hq1, _⟩ | ⟨_, _, _, hq2, _⟩
      · exact absurd hq0 hq₀_ne0
      · exact absurd hq1 hq₀_ne1
      · rw [← hq₀_eq]; exact (hq2 rfl).2 hta13
    have hi₀_not_L : i₀ ∉ L := by
      intro hmem
      have : x₀ ∈ L.image ca := Finset.mem_image.mpr ⟨i₀, hmem, by dsimp [i₀]; simp⟩
      rw [hca_img, Finset.mem_filter] at this
      exact lt_irrefl _ this.2
    have hcbi₀_ge : x₀.val ≤ (cb i₀ : ℕ) := by
      have : ¬ (cb i₀ : ℕ) < x₀.val := fun hlt ↦
        hi₀_not_L (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hlt⟩)
      omega
    by_cases hcb_in : cb i₀ ∈ movedVal3 vb tb
    · rcases Finset.mem_image.mp hcb_in with ⟨qb, hqb_m, hqb_eq⟩
      have hvb_ge : x₀.val + 1 ≤ (vb qb : ℕ) := by
        have hne_x : vb qb ≠ x₀ := fun h ↦ hx_not (h ▸ Finset.mem_image_of_mem vb hqb_m)
        have hval_ne : (vb qb : ℕ) ≠ x₀.val := fun h ↦ hne_x (Fin.ext h)
        rw [← hqb_eq] at hcbi₀_ge
        omega
      have hqb_ge2 : 2 ≤ qb.val := by
        have hv0_lt : (vb 0 : ℕ) < x₀.val := by
          rw [← hv0_ab, ← hq₀_eq]; exact Fin.lt_def.mp (va.lt_iff_lt.mpr (by decide))
        have hv1_lt : (vb 1 : ℕ) < x₀.val := by
          rw [hvb1, ← hv0_ab, ← hva1, ← hq₀_eq]; exact Fin.lt_def.mp (va.lt_iff_lt.mpr (by decide))
        have hqb_ne0 : qb ≠ 0 := by rintro rfl; omega
        have hqb_ne1 : qb ≠ 1 := by rintro rfl; omega
        fin_cases qb <;> simp_all
      have hb_ge := (liftCluster3_code_ge vb cb tb hvb1 hvb12 hvb23 hqb_eq.symm).2 hqb_ge2
      have hcode_i₀ := congrFun hcab i₀
      omega
    · have hb_eq := liftCluster3_code_of_notMem vb cb tb hcb_in
      have hcode_i₀ := congrFun hcab i₀
      omega
  have hm3_eq : moved3 t₁ = moved3 t₂ := by
    have hcard_eq : (moved3 t₁).card = (moved3 t₂).card := by
      rw [← Finset.card_image_of_injective (moved3 t₁) v₁.injective,
        ← Finset.card_image_of_injective (moved3 t₂) v₂.injective]
      exact congrArg Finset.card hmval_eq
    fin_cases t₁ <;> fin_cases t₂ <;>
      first | rfl | exact absurd hcard_eq (by decide)
  have hv_on_moved : ∀ q ∈ moved3 t₁, v₁ q = v₂ q := by
    intro q hq
    have hv1_mem : v₁ q ∈ movedVal3 v₂ t₂ := by
      rw [← hmval_eq]; exact Finset.mem_image_of_mem v₁ hq
    rcases Finset.mem_image.mp hv1_mem with ⟨q', hq'_m, hq'_eq⟩
    have hq'_m1 : q' ∈ moved3 t₁ := by rw [hm3_eq]; exact hq'_m
    have hq_eq_q' : q = q' := by
      have hcard_sub :
          ((moved3 t₁).filter fun r ↦ r < q).card =
          ((moved3 t₂).filter fun r ↦ r < q').card := by
        have himg1 : ((moved3 t₁).filter fun r ↦ r < q).image v₁ =
            (movedVal3 v₁ t₁).filter fun y ↦ y < v₁ q := by
          ext y; simp only [movedVal3, Finset.mem_image, Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rintro ⟨r, ⟨hr, hrq⟩, rfl⟩
            exact ⟨⟨r, hr, rfl⟩, v₁.lt_iff_lt.mpr hrq⟩
          · rintro ⟨⟨r, hr, rfl⟩, hrq⟩
            exact ⟨r, ⟨hr, v₁.lt_iff_lt.mp hrq⟩, rfl⟩
        have himg2 : ((moved3 t₂).filter fun r ↦ r < q').image v₂ =
            (movedVal3 v₂ t₂).filter fun y ↦ y < v₂ q' := by
          ext y; simp only [movedVal3, Finset.mem_image, Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rintro ⟨r, ⟨hr, hrq⟩, rfl⟩
            exact ⟨⟨r, hr, rfl⟩, v₂.lt_iff_lt.mpr hrq⟩
          · rintro ⟨⟨r, hr, rfl⟩, hrq⟩
            exact ⟨r, ⟨hr, v₂.lt_iff_lt.mp hrq⟩, rfl⟩
        rw [← Finset.card_image_of_injective _ v₁.injective,
          ← Finset.card_image_of_injective _ v₂.injective, himg1, himg2, hmval_eq, hq'_eq]
      rw [hm3_eq] at hcard_sub
      fin_cases t₂ <;> fin_cases q <;> fin_cases q' <;>
        simp only [moved3] at hcard_sub ⊢ <;>
        exact absurd hcard_sub (by decide)
    subst hq_eq_q'
    exact hq'_eq.symm
  have hcode_lift' :
      clusterCode (liftCluster v₁ c₀₁ (canon3Cluster t₁)) =
        clusterCode (liftCluster v₂ c₀₂ (canon3Cluster t₂)) := by
    have h1 : z₁' = liftCluster v₁ c₀₁ (canon3Cluster t₁) := hz₁_eq
    have h2 : z₂' = liftCluster v₂ c₀₂ (canon3Cluster t₂) := hz₂_eq
    rw [← h1, ← h2]
    exact hcode'
  have hmem_iff : ∀ i : Fin (n + 6), c₀₁ i ∈ movedVal3 v₁ t₁ ↔ c₀₂ i ∈ movedVal3 v₂ t₂ := by
    have imp : ∀ (ta tb : Fin 4) (va vb : Fin 4 ↪o Fin (n + 6))
        (ca cb : Equiv.Perm (Fin (n + 6))),
        clusterCode (liftCluster va ca (canon3Cluster ta)) =
          clusterCode (liftCluster vb cb (canon3Cluster tb)) →
        movedVal3 va ta = movedVal3 vb tb →
        (va 1 : ℕ) = (va 0 : ℕ) + 1 →
        (ta = 0 ∨ ta = 2 → (va 2 : ℕ) = (va 1 : ℕ) + 1) →
        (ta = 1 ∨ ta = 3 → (va 3 : ℕ) = (va 2 : ℕ) + 1) →
        ∀ i, ca i ∈ movedVal3 va ta → cb i ∈ movedVal3 vb tb := by
      intro ta tb va vb ca cb hcab hmv ha01 ha12 ha23 i hca_m
      by_contra hcb_not
      have hb := liftCluster3_code_of_notMem vb cb tb hcb_not
      rcases Finset.mem_image.mp hca_m with ⟨qa, hqa_m, hqa_eq⟩
      have hcv := liftCluster3_code_cases ta va ca ha01 ha12 ha23 hqa_eq.symm hqa_m
      have hcode_i := congrFun hcab i
      have h1_mem : va 1 ∈ movedVal3 va ta := by
        refine Finset.mem_image.mpr ⟨1, ?_, rfl⟩
        fin_cases ta <;> decide
      rcases hcv with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨hmod, _⟩
      · have : cb i = va 1 := Fin.ext (by omega)
        exact hcb_not (hmv ▸ this ▸ h1_mem)
      · have : cb i = va 1 := Fin.ext (by omega)
        exact hcb_not (hmv ▸ this ▸ h1_mem)
      · omega
    intro i
    exact ⟨imp t₁ t₂ v₁ v₂ c₀₁ c₀₂ hcode_lift' hmval_eq hv1_01 hv1_12 hv1_23 i,
      imp t₂ t₁ v₂ v₁ c₀₂ c₀₁ hcode_lift'.symm hmval_eq.symm hv2_01 hv2_12 hv2_23 i⟩
  have hpointwise : ∀ i : Fin (n + 6),
      c₀₂ i = c₀₁ i ∨
        ((c₀₁ i = v₁ 0 ∧ c₀₂ i = v₁ 1) ∨ (c₀₁ i = v₁ 1 ∧ c₀₂ i = v₁ 0)) := by
    intro i
    have hci_code := congrFun hcode_lift' i
    by_cases hm1 : c₀₁ i ∈ movedVal3 v₁ t₁
    · have hm2 : c₀₂ i ∈ movedVal3 v₂ t₂ := (hmem_iff i).mp hm1
      rcases Finset.mem_image.mp hm1 with ⟨q₁, hq₁_m, hq₁_eq⟩
      rcases Finset.mem_image.mp hm2 with ⟨q₂, hq₂_m, hq₂_eq⟩
      have hq₂_m1 : q₂ ∈ moved3 t₁ := by rw [hm3_eq]; exact hq₂_m
      have hv_q₂ : v₂ q₂ = v₁ q₂ := (hv_on_moved q₂ hq₂_m1).symm
      rcases liftCluster3_q_cases t₁ t₂ v₁ v₂ c₀₁ c₀₂ hm3_eq hv_on_moved
        hv1_01 hv1_12 hv1_23 hv2_01 hv2_12 hv2_23 hq₁_m hq₂_m
        hq₁_eq.symm hq₂_eq.symm hci_code with hq_eq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rw [← hq₁_eq, ← hq₂_eq, hv_q₂, hq_eq]
      · right; left; exact ⟨hq₁_eq.symm, hq₂_eq.symm.trans hv_q₂⟩
      · right; right; exact ⟨hq₁_eq.symm, hq₂_eq.symm.trans hv_q₂⟩
    · have hm2 : c₀₂ i ∉ movedVal3 v₂ t₂ := fun h ↦ hm1 ((hmem_iff i).mpr h)
      have ha := liftCluster3_code_of_notMem v₁ c₀₁ t₁ hm1
      have hb := liftCluster3_code_of_notMem v₂ c₀₂ t₂ hm2
      left; exact Fin.ext (by omega)
  have hc02_mem_z1' : c₀₂ ∈ z₁' := by
    by_cases heq : c₀₂ = c₀₁
    · subst heq
      change c₀₂ ∈ embedClusterPlus6 z₁
      rw [hz₁_eq, liftCluster_def]
      exact Finset.mem_map.mpr ⟨1, by simp [canon3Cluster],
        by change liftValuePerm v₁ 1 * c₀₂ = c₀₂; rw [liftValuePerm_one, one_mul]⟩
    · have hex : ∃ i₀, c₀₂ i₀ ≠ c₀₁ i₀ := by
        by_contra hall; push Not at hall; exact heq (Equiv.ext hall)
      rcases hex with ⟨i₀, hi₀_ne⟩
      have hswap_eq : c₀₂ = liftValuePerm v₁ (Equiv.swap 0 1) * c₀₁ := by
        ext j
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        rcases hpointwise i₀ with h0 | ⟨hi₀_0, hi₀_1⟩ | ⟨hi₀_1, hi₀_0⟩
        · exact absurd h0 hi₀_ne
        · rcases hpointwise j with hj | ⟨hj_0, hj_1⟩ | ⟨hj_1, hj_0⟩
          · by_cases hjv0 : c₀₁ j = v₁ 0
            · exact absurd (c₀₁.injective (hjv0.trans hi₀_0.symm))
                (fun h ↦ hi₀_ne (h ▸ hj))
            · by_cases hjv1 : c₀₁ j = v₁ 1
              · have hji : j ≠ i₀ := fun h ↦
                  absurd (v₁.injective (hjv1.symm.trans ((congrArg c₀₁ h).trans hi₀_0))) (by decide)
                have h2eq : c₀₂ j = c₀₂ i₀ := hj.trans (hjv1.trans hi₀_1.symm)
                exact absurd (c₀₂.injective h2eq) hji
              · rw [hj]
                by_cases hrange : c₀₁ j ∈ Set.range v₁
                · rcases hrange with ⟨q, hq⟩
                  have hq0 : q ≠ 0 := fun h ↦ hjv0 (hq.symm.trans (congrArg v₁ h))
                  have hq1 : q ≠ 1 := fun h ↦ hjv1 (hq.symm.trans (congrArg v₁ h))
                  rw [← hq, liftValuePerm_apply, Equiv.swap_apply_of_ne_of_ne hq0 hq1]
                · exact congrArg Fin.val
                    (liftValuePerm_apply_of_notMem v₁ (Equiv.swap 0 1) hrange).symm
          · rw [hj_0, hj_1, liftValuePerm_apply, Equiv.swap_apply_left]
          · rw [hj_1, hj_0, liftValuePerm_apply, Equiv.swap_apply_right]
        · rcases hpointwise j with hj | ⟨hj_0, hj_1⟩ | ⟨hj_1, hj_0⟩
          · by_cases hjv1 : c₀₁ j = v₁ 1
            · exact absurd (c₀₁.injective (hjv1.trans hi₀_1.symm))
                (fun h ↦ hi₀_ne (h ▸ hj))
            · by_cases hjv0 : c₀₁ j = v₁ 0
              · have hji : j ≠ i₀ := fun h ↦
                  absurd (v₁.injective (hjv0.symm.trans ((congrArg c₀₁ h).trans hi₀_1))) (by decide)
                have h2eq : c₀₂ j = c₀₂ i₀ := hj.trans (hjv0.trans hi₀_0.symm)
                exact absurd (c₀₂.injective h2eq) hji
              · rw [hj]
                by_cases hrange : c₀₁ j ∈ Set.range v₁
                · rcases hrange with ⟨q, hq⟩
                  have hq0 : q ≠ 0 := fun h ↦ hjv0 (hq.symm.trans (congrArg v₁ h))
                  have hq1 : q ≠ 1 := fun h ↦ hjv1 (hq.symm.trans (congrArg v₁ h))
                  rw [← hq, liftValuePerm_apply, Equiv.swap_apply_of_ne_of_ne hq0 hq1]
                · exact congrArg Fin.val
                    (liftValuePerm_apply_of_notMem v₁ (Equiv.swap 0 1) hrange).symm
          · rw [hj_0, hj_1, liftValuePerm_apply, Equiv.swap_apply_left]
          · rw [hj_1, hj_0, liftValuePerm_apply, Equiv.swap_apply_right]
      rw [hswap_eq]
      change liftValuePerm v₁ (Equiv.swap 0 1) * c₀₁ ∈ embedClusterPlus6 z₁
      rw [hz₁_eq, liftCluster_def]
      exact Finset.mem_map.mpr ⟨Equiv.swap 0 1, by simp [canon3Cluster], rfl⟩
  have hc02_mem_z2' : c₀₂ ∈ z₂' := by
    change c₀₂ ∈ embedClusterPlus6 z₂
    rw [hz₂_eq, liftCluster_def]
    exact Finset.mem_map.mpr ⟨1, by simp [canon3Cluster],
      by change liftValuePerm v₂ 1 * c₀₂ = c₀₂; rw [liftValuePerm_one, one_mul]⟩
  exact Finset.disjoint_left.mp hdisj' hc02_mem_z1' hc02_mem_z2'

end Property3SmallClusters

end Papers.arxiv_2610_37395
