module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Mingyu Liu, "Refinements of
   Alon-Babai-Suzuki-type intersection theorems via non-shadows and binomial support",
   arXiv:2603.10309, https://arxiv.org/abs/2603.10309. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10309.MultilevelNonShadow
public import Papers.arxiv_2603_10309.BinomialSupport

/-!
# Concrete Non-Degenerate Witnesses

Explicit finite witnesses verifying joint-hypothesis non-vacuity and strict non-shadow deficits
for the modular multilevel non-shadow ABS theorem (`card_add_sum_nonShadow_le_absBound_mod`) and
the almost-initial residue collapse (`card_add_sum_nonShadow_le_sum_choose_of_almostInitial`) from
Jiangdong Ai and Mingyu Liu, *Refinements of Alon–Babai–Suzuki-type intersection theorems via
non-shadows and binomial support* (`arXiv:2603.10309`).

## Main declarations

* `Papers.«arxiv-2603.10309».exists_modular_nonShadow_witness_fin_five`: non-degenerate witness on
  `Fin 5` ($p = 5$, $L = \{0, 1, 2\}$, $K = \{3, 4\}$) with $|\mathcal{F}| = 4$,
  $|\mathcal{N}_2(\mathcal{F})| = 4$, $|\mathcal{N}_3(\mathcal{F})| = 6$, and $14 \le 20 = N(5, 3,
  2)$.
* `Papers.«arxiv-2603.10309».exists_almostInitial_modular_witness_fin_seven`: non-degenerate witness
  on `Fin 7` ($p = 7$, $s = 3$, $m = 1$, $R = \{4\}$, $L = \{0, 1, 4\}$, $K = \{5\}$) with
  $|\mathcal{F}| = 2 \le \binom{7}{3} + \binom{7}{2} = 56$.
-/

public section

namespace Papers.arxiv_2603_10309

open Finset

/-- Non-degenerate concrete witness on `Fin 5` for the modular multilevel non-shadow ABS theorem
($p = 5$, $L = \{0, 1, 2\}$, $K = \{3, 4\}$, $\mathcal{F} = \binom{\{0, 1, 2, 3\}}{3}$):
$|\mathcal{F}| = 4$, $|\mathcal{N}_2(\mathcal{F})| = 4$, $|\mathcal{N}_3(\mathcal{F})| = 6$, and
$|\mathcal{F}| + |\mathcal{N}_2(\mathcal{F})| + |\mathcal{N}_3(\mathcal{F})| = 14 \le 20 =
N(5, 3, 2)$. -/
theorem exists_modular_nonShadow_witness_fin_five :
    let K : Finset ℕ := {3, 4};
    let L : Finset ℕ := {0, 1, 2};
    let 𝓕 : Finset (Finset (Fin 5)) := ((univ : Finset (Fin 5)).erase 4).powersetCard 3;
    (∀ k ∈ K, k < 5) ∧ (∀ l ∈ L, l < 5) ∧ Disjoint K L ∧ #K ≤ #L ∧
      (∀ k ∈ K, #L - #K < k) ∧
      (∀ F ∈ 𝓕, (#F : ZMod 5) ∈ (K.image (Nat.cast : ℕ → ZMod 5) : Finset (ZMod 5))) ∧
      Set.IsModIntersectingOf 5
        ((L.image (Nat.cast : ℕ → ZMod 5) : Finset (ZMod 5)) : Set (ZMod 5))
        (𝓕 : Set (Finset (Fin 5))) ∧
      #𝓕 = 4 ∧ #(nonShadow 2 𝓕) = 4 ∧ #(nonShadow 3 𝓕) = 6 ∧
      #𝓕 + ∑ j ∈ Icc (#L - #K + 1) #L, #(nonShadow j 𝓕) = 14 ∧
      absBound (Fintype.card (Fin 5)) #L #K = 20 := by
  dsimp only
  let K : Finset ℕ := {3, 4}
  let L : Finset ℕ := {0, 1, 2}
  let 𝓕 : Finset (Finset (Fin 5)) := ((univ : Finset (Fin 5)).erase 4).powersetCard 3
  have hKp : ∀ k ∈ K, k < 5 := by decide
  have hLp : ∀ l ∈ L, l < 5 := by decide
  have hKL : Disjoint K L := by decide
  have hrs : #K ≤ #L := by decide
  have hK : ∀ k ∈ K, #L - #K < k := by decide
  have h𝓕K :
      ∀ F ∈ 𝓕, (#F : ZMod 5) ∈ (K.image (Nat.cast : ℕ → ZMod 5) : Finset (ZMod 5)) := by
    decide
  have h𝓕L : Set.IsModIntersectingOf 5
      ((L.image (Nat.cast : ℕ → ZMod 5) : Finset (ZMod 5)) : Set (ZMod 5))
      (𝓕 : Set (Finset (Fin 5))) := by
    rw [Set.isModIntersectingOf_iff]
    decide
  have hcard4 : #𝓕 = 4 := by decide
  have hns2 : #(nonShadow 2 𝓕) = 4 := by
    rw [nonShadow_def, levelShadow_def]
    decide
  have hns3 : #(nonShadow 3 𝓕) = 6 := by
    rw [nonShadow_def, levelShadow_def]
    decide
  have hIcc : Icc (#L - #K + 1) #L = {2, 3} := by decide
  have hsum : #𝓕 + ∑ j ∈ Icc (#L - #K + 1) #L, #(nonShadow j 𝓕) = 14 := by
    rw [hIcc, sum_pair (by decide), hcard4, hns2, hns3]
    decide
  have habs : absBound (Fintype.card (Fin 5)) #L #K = 20 := by
    rw [absBound_def, Fintype.card_fin]
    decide
  exact ⟨hKp, hLp, hKL, hrs, hK, h𝓕K, h𝓕L, hcard4, hns2, hns3, hsum, habs⟩

/-- Non-degenerate concrete witness on `Fin 7` for the almost-initial modular bound
(`cor:almost-initial`, $p = 7$, $s = 3$, $m = 1$, $R = \{4\}$, $L = \{0, 1, 4\}$, $K = \{5\}$):
$\mathcal{F} = \{\{0, 1, 2, 3, 4\}, \{0, 1, 2, 3, 5\}\}$ satisfies all hypotheses with
$\mathrm{bsupp}(L) \subseteq \{2, 3\}$ and
$|\mathcal{F}| = 2 \le \binom{7}{3} + \binom{7}{2} = 56$. -/
theorem exists_almostInitial_modular_witness_fin_seven :
    let R : Finset ℕ := {4};
    let L : Finset (ZMod 7) := (range (3 - 1) ∪ R).image (Nat.cast : ℕ → ZMod 7);
    let K : Finset (ZMod 7) := {5};
    let 𝓕 : Finset (Finset (Fin 7)) := {{0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}};
    3 ≤ 7 - 1 ∧ 1 ≤ 3 ∧ R ⊆ range 7 ∧ #R = 1 ∧ Disjoint (range (3 - 1)) R ∧
      K ⊆ univ \ L ∧ (∀ F ∈ 𝓕, (#F : ZMod 7) ∈ K) ∧
      Set.IsModIntersectingOf 7 (L : Set (ZMod 7)) (𝓕 : Set (Finset (Fin 7))) ∧
      modBinomSupport L ⊆ Icc 2 3 ∧
      #𝓕 = 2 ∧ ∑ i ∈ range (1 + 1), (Fintype.card (Fin 7)).choose (3 - i) = 56 := by
  dsimp only
  let R : Finset ℕ := {4}
  let Rz : Finset (ZMod 7) := R.image (Nat.cast : ℕ → ZMod 7)
  let L : Finset (ZMod 7) := (range (3 - 1) ∪ R).image (Nat.cast : ℕ → ZMod 7)
  let K : Finset (ZMod 7) := {5}
  let 𝓕 : Finset (Finset (Fin 7)) := {{0, 1, 2, 3, 4}, {0, 1, 2, 3, 5}}
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hRz_card : #Rz = 1 := by decide
  have hRz_disj : Disjoint ((range (3 - 1)).image (Nat.cast : ℕ → ZMod 7)) Rz := by
    decide +revert
  have hsupp_eq : L = (range (3 - 1)).image (Nat.cast : ℕ → ZMod 7) ∪ Rz := by
    simp [L, Rz, image_union]
  have hsupp : modBinomSupport L ⊆ Icc 2 3 := by
    rw [hsupp_eq]
    simpa using (modBinomSupport_almostInitial_subset (p := 7) (s := 3) (m := 1)
      (by decide) (by decide) hRz_card hRz_disj).2
  have hKL : K ⊆ univ \ L := by decide
  have h𝓕K : ∀ F ∈ 𝓕, (#F : ZMod 7) ∈ K := by
    intro F hF
    simp only [𝓕, mem_insert, mem_singleton] at hF
    rcases hF with rfl | rfl <;> simp [K]
  have h𝓕L : Set.IsModIntersectingOf 7 (L : Set (ZMod 7)) (𝓕 : Set (Finset (Fin 7))) := by
    rw [Set.isModIntersectingOf_iff]
    intro E hE F hF hne
    simp only [𝓕, mem_coe, mem_insert, mem_singleton] at hE hF
    rcases hE with rfl | rfl <;> rcases hF with rfl | rfl
    · exact absurd rfl hne
    · simp only [L, mem_coe]
      decide
    · simp only [L, mem_coe]
      decide
    · exact absurd rfl hne
  have hcard2 : #𝓕 = 2 := by decide
  have hbound56 : ∑ i ∈ range (1 + 1), (Fintype.card (Fin 7)).choose (3 - i) = 56 := by
    rw [Fintype.card_fin]
    decide
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    hKL, h𝓕K, h𝓕L, hsupp, hcard2, hbound56⟩

end Papers.arxiv_2603_10309
