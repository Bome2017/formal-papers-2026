module

/-
Source paper attribution (adapted work):
- Title: A non-trivial bound for 3AP-intersecting families
- Author: Peter Keevash
- Source: arXiv:2609.18870v1, https://arxiv.org/abs/2609.18870
- Copyright: Copyright © 2026 Peter Keevash (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as is", without warranties or conditions of any kind
  (see Section 5 of CC BY 4.0).
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
  from the source preprint above.
- Non-endorsement: Nothing in this formalization constitutes or implies endorsement by the
  licensor or original author.
-/

public import Papers.arxiv_2609_18870.Preliminaries

import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Plünnecke–Cayley Additive Reduction for $H$-Intersecting Families

Additive-combinatorial reduction from uniform-measure two-step sumset expansion by
$\mathcal{I}(H) + \mathcal{I}(H)$ in $\mathbb{F}_2^V$ to upper bounds on the density and
cardinality of $H$-intersecting set families, supporting the formalization of Peter Keevash,
*A non-trivial bound for 3AP-intersecting families* (`arXiv:2609.18870v1`):

1. **Two-fold Plünnecke–Petridis subset selection**:
   `Papers.arxiv_2609_18870.exists_nonempty_subset_card_add_add_le` extracts from any nonempty
   finite subset `F` of an additive commutative group a nonempty subset `X ⊆ F` satisfying
   `#(X + B + B) * (#F) ^ 2 ≤ (#(F + B)) ^ 2 * #X`.
2. **Cayley vertex-isoperimetric uniform expansion**:
   `Papers.arxiv_2609_18870.card_add_ge_one_add_two_mul_of_closure_eq_top` upgrades measure
   expansion across density `1 / 2` for a generating subset `S` containing `0` in a finite
   additive commutative group `G` (`#A ≥ (1 / 2 - η) * |G| → #(A + S) ≥ (1 / 2 + η) * |G|`,
   `0 < η < 1 / 4`) to the uniform small-set expansion bound `(1 + 2 * η) * #X ≤ #(X + S)`
   whenever `X` is nonempty and `2 * #X ≤ |G|`.
3. **Additive reduction for $H$-intersecting families**:
   `Papers.arxiv_2609_18870.IsIntersectingFamily.density_le_half_sub_div_nine_of_two_le`,
   `Papers.arxiv_2609_18870.IsIntersectingFamily.card_le_half_sub_div_nine_of_two_le`, and the
   $3$-uniform specializations
   `Papers.arxiv_2609_18870.IsIntersectingFamily.density_le_half_sub_div_nine` and
   `Papers.arxiv_2609_18870.IsIntersectingFamily.card_le_half_sub_div_nine`, together with a
   concrete non-vacuity witness on `complete 3 (Fin 3)`
   (`Papers.arxiv_2609_18870.exists_complete_fin_three_additive_reduction_witness`).

## Main declarations

- `Papers.arxiv_2609_18870.exists_nonempty_subset_card_add_add_le`
- `Papers.arxiv_2609_18870.card_add_ge_one_add_two_mul_of_closure_eq_top`
- `Papers.arxiv_2609_18870.IsIntersectingFamily.density_le_half_sub_div_nine_of_two_le`,
  `Papers.arxiv_2609_18870.IsIntersectingFamily.card_le_half_sub_div_nine_of_two_le`,
  `Papers.arxiv_2609_18870.IsIntersectingFamily.density_le_half_sub_div_nine`,
  `Papers.arxiv_2609_18870.IsIntersectingFamily.card_le_half_sub_div_nine`
- `Papers.arxiv_2609_18870.exists_complete_fin_three_additive_reduction_witness`

## Source correspondence

All source citations refer to `3APint.tex` (`arXiv:2609.18870v1`):

- Two-fold Plünnecke–Petridis inequality and Cayley vertex-isoperimetric expansion step inside the
  proof of Lemma 2.2 (adapting Han–Wang 2026):
  `Papers.arxiv_2609_18870.exists_nonempty_subset_card_add_add_le`,
  `Papers.arxiv_2609_18870.card_add_ge_one_add_two_mul_of_closure_eq_top`.
- Lemma 2.2 (deducing density at most `1 / 2 - η / 9` for every `H`-intersecting family from
  uniform-measure expansion of `A + \mathcal{I}(H) + \mathcal{I}(H)`):
  `Papers.arxiv_2609_18870.IsIntersectingFamily.density_le_half_sub_div_nine_of_two_le`,
  `Papers.arxiv_2609_18870.IsIntersectingFamily.card_le_half_sub_div_nine_of_two_le`,
  `Papers.arxiv_2609_18870.IsIntersectingFamily.density_le_half_sub_div_nine`,
  `Papers.arxiv_2609_18870.IsIntersectingFamily.card_le_half_sub_div_nine`,
  `Papers.arxiv_2609_18870.exists_complete_fin_three_additive_reduction_witness`.
-/

public section

namespace Papers.arxiv_2609_18870

open Finset ProbabilityTheory TauCeti TauCeti.UniformHypergraph
open scoped Pointwise symmDiff

/-! ### Two-fold Plünnecke–Petridis subset selection and Cayley vertex expansion -/

/-- **Two-fold Plünnecke–Petridis subset lemma**: every nonempty finite subset `F` of an additive
commutative group `G` contains a nonempty subset `X ⊆ F` such that
`(#(X + B + B) : ℝ) * (#F : ℝ) ^ 2 ≤ (#(F + B) : ℝ) ^ 2 * (#X : ℝ)`. -/
theorem exists_nonempty_subset_card_add_add_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {F : Finset G} (hF : F.Nonempty) (B : Finset G) :
    ∃ X ⊆ F, X.Nonempty ∧
      (#(X + B + B) : ℝ) * (#F : ℝ) ^ 2 ≤ (#(F + B) : ℝ) ^ 2 * (#X : ℝ) := by
  let P : Finset (Finset G) := F.powerset.erase ∅
  have hFP : F ∈ P := mem_erase_of_ne_of_mem hF.ne_empty (mem_powerset_self F)
  obtain ⟨X, hXP, hXmin⟩ :=
    exists_min_image P (fun X : Finset G ↦ (#(X + B) : ℝ) / (#X : ℝ)) ⟨F, hFP⟩
  have hX : X.Nonempty := nonempty_iff_ne_empty.mpr (mem_erase.mp hXP).1
  have hXF : X ⊆ F := mem_powerset.mp (mem_erase.mp hXP).2
  have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hF_pos : (0 : ℝ) < (#F : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hpet : ∀ X' ⊆ X, #(X + B) * #X' ≤ #(X' + B) * #X := by
    intro X' hX'X
    obtain rfl | hX' := X'.eq_empty_or_nonempty
    · simp
    · have hX'P : X' ∈ P :=
        mem_erase_of_ne_of_mem hX'.ne_empty (mem_powerset.mpr (hX'X.trans hXF))
      have hX'_pos : (0 : ℝ) < (#X' : ℝ) := Nat.cast_pos.mpr hX'.card_pos
      exact_mod_cast (div_le_div_iff₀ hX_pos hX'_pos).mp (hXmin X' hX'P)
  have hpp_nat : #(X + B + B) * #X ≤ #(X + B) ^ 2 := by
    have h1 := pluennecke_petridis_inequality_add B hpet
    rw [add_comm B X, ← sq] at h1
    exact h1
  have hpp : (#(X + B + B) : ℝ) * (#X : ℝ) ≤ (#(X + B) : ℝ) ^ 2 := by
    exact_mod_cast hpp_nat
  have hFX : (#(X + B) : ℝ) * (#F : ℝ) ≤ (#(F + B) : ℝ) * (#X : ℝ) :=
    (div_le_div_iff₀ hX_pos hF_pos).mp (hXmin F hFP)
  refine ⟨X, hXF, hX, le_of_mul_le_mul_right ?_ hX_pos⟩
  calc (#(X + B + B) : ℝ) * (#F : ℝ) ^ 2 * (#X : ℝ)
      = ((#(X + B + B) : ℝ) * (#X : ℝ)) * (#F : ℝ) ^ 2 := by ring
    _ ≤ (#(X + B) : ℝ) ^ 2 * (#F : ℝ) ^ 2 := by gcongr
    _ = ((#(X + B) : ℝ) * (#F : ℝ)) ^ 2 := by ring
    _ ≤ ((#(F + B) : ℝ) * (#X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hFX 2
    _ = (#(F + B) : ℝ) ^ 2 * (#X : ℝ) * (#X : ℝ) := by ring

/-- If a generating subset `S` of a finite additive commutative group `G` leaves a proper subset
`Y` invariant under left translation by every `s ∈ S` would force `Y = univ`, so whenever `Y` is
nonempty with `#Y < Fintype.card G` there exists `s ∈ S` with `{s} + Y ≠ Y`. -/
private lemma exists_mem_singleton_add_ne_of_closure_eq_top
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} (hgen : AddSubgroup.closure (S : Set G) = ⊤)
    {Y : Finset G} (hY : Y.Nonempty) (hY_lt : #Y < Fintype.card G) :
    ∃ s ∈ S, ({s} : Finset G) + Y ≠ Y := by
  by_contra! hstab
  let H₀ : AddSubgroup G :=
    { carrier := {g : G | ({g} : Finset G) + Y = Y}
      zero_mem' := by
        dsimp
        rw [singleton_zero, zero_add]
      add_mem' := by
        intro a b ha hb
        dsimp at ha hb ⊢
        rw [← singleton_add_singleton, add_assoc, hb, ha]
      neg_mem' := by
        intro a ha
        dsimp at ha ⊢
        calc ({-a} : Finset G) + Y
            = ({-a} : Finset G) + (({a} : Finset G) + Y) := by rw [ha]
          _ = (({-a} : Finset G) + {a}) + Y := (add_assoc _ _ _).symm
          _ = {(0 : G)} + Y := by rw [singleton_add_singleton, neg_add_cancel]
          _ = Y := by rw [singleton_zero, zero_add] }
  have hS_le : AddSubgroup.closure (S : Set G) ≤ H₀ := by
    rw [AddSubgroup.closure_le]
    intro s hs
    exact hstab s (mem_coe.mp hs)
  rw [hgen, top_le_iff] at hS_le
  obtain ⟨y₀, hy₀⟩ := hY
  have hY_univ : Y = Finset.univ := by
    ext g
    simp only [mem_univ, iff_true]
    have hg : g - y₀ ∈ H₀ := by rw [hS_le]; trivial
    have hEq : ({g - y₀} : Finset G) + Y = Y := hg
    have hmem : (g - y₀) + y₀ ∈ ({g - y₀} : Finset G) + Y :=
      add_mem_add (mem_singleton_self (g - y₀)) hy₀
    rwa [sub_add_cancel, hEq] at hmem
  rw [hY_univ, card_univ] at hY_lt
  exact lt_irrefl _ hY_lt

/-- **Cayley vertex-isoperimetric uniform expansion**: let `S` be a finite subset of a finite
additive commutative group `G` containing `0` and generating `G`. If `0 < η < 1 / 4` and every
`A ⊆ G` of size at least `(1 / 2 - η) * |G|` expands to `#(A + S) ≥ (1 / 2 + η) * |G|`, then every
nonempty `X ⊆ G` with `2 * #X ≤ |G|` satisfies `(1 + 2 * η) * #X ≤ #(X + S)`. -/
theorem card_add_ge_one_add_two_mul_of_closure_eq_top
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} (h0 : (0 : G) ∈ S) (hgen : AddSubgroup.closure (S : Set G) = ⊤)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1 / 4)
    (hexp : ∀ A : Finset G,
      (1 / 2 - η) * (Fintype.card G : ℝ) ≤ (#A : ℝ) →
        (1 / 2 + η) * (Fintype.card G : ℝ) ≤ (#(A + S) : ℝ))
    {X : Finset G} (hX : X.Nonempty) (hX_half : 2 * #X ≤ Fintype.card G) :
    (1 + 2 * η) * (#X : ℝ) ≤ (#(X + S) : ℝ) := by
  let C : Finset (Finset G) :=
    Finset.univ.filter (fun Y : Finset G ↦ Y.Nonempty ∧ 2 * #Y ≤ Fintype.card G)
  have hXC : X ∈ C := mem_filter.mpr ⟨mem_univ X, hX, hX_half⟩
  let ratio : Finset G → ℚ := fun Y ↦ (#(Y + S) : ℚ) / (#Y : ℚ)
  obtain ⟨Y₀, hY₀C, hY₀_min⟩ := exists_min_image C ratio ⟨X, hXC⟩
  let M : Finset (Finset G) := C.filter (fun Y ↦ ∀ Z ∈ C, ratio Y ≤ ratio Z)
  have hY₀M : Y₀ ∈ M := mem_filter.mpr ⟨hY₀C, hY₀_min⟩
  obtain ⟨Y, hYM, hY_max⟩ := exists_max_image M Finset.card ⟨Y₀, hY₀M⟩
  have hYC : Y ∈ C := (mem_filter.mp hYM).1
  have hY_min : ∀ Z ∈ C, ratio Y ≤ ratio Z := (mem_filter.mp hYM).2
  have hY_ne : Y.Nonempty := (mem_filter.mp hYC).2.1
  have hY_half : 2 * #Y ≤ Fintype.card G := (mem_filter.mp hYC).2.2
  have hY_pos : (0 : ℝ) < (#Y : ℝ) := Nat.cast_pos.mpr hY_ne.card_pos
  let r : ℝ := (#(Y + S) : ℝ) / (#Y : ℝ)
  have hr_cast : (ratio Y : ℝ) = r := by
    dsimp [ratio, r]
    push_cast
    rfl
  have hr_mul_le : ∀ Z ∈ C, r * (#Z : ℝ) ≤ (#(Z + S) : ℝ) := by
    intro Z hZC
    have hZ_pos : (0 : ℝ) < (#Z : ℝ) := Nat.cast_pos.mpr (mem_filter.mp hZC).2.1.card_pos
    have hle : (ratio Y : ℝ) ≤ (ratio Z : ℝ) := Rat.cast_le.mpr (hY_min Z hZC)
    rw [hr_cast] at hle
    have hZ_cast : (ratio Z : ℝ) = (#(Z + S) : ℝ) / (#Z : ℝ) := by
      dsimp [ratio]
      push_cast
      rfl
    rw [hZ_cast, le_div_iff₀ hZ_pos] at hle
    exact hle
  suffices hr_ge : 1 + 2 * η ≤ r by
    have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
    exact (mul_le_mul_of_nonneg_right hr_ge hX_pos.le).trans (hr_mul_le X hXC)
  by_contra! hr_lt
  have hYS_eq : (#(Y + S) : ℝ) = r * (#Y : ℝ) := (div_mul_cancel₀ _ hY_pos.ne').symm
  have hG_pos_nat : 0 < Fintype.card G := by
    have := hY_ne.card_pos
    omega
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr hG_pos_nat
  have hY_small : (#Y : ℝ) < (1 / 2 - η) * (Fintype.card G : ℝ) := by
    by_contra! hY_ge
    have hexpY := hexp Y hY_ge
    have hY_half_real : 2 * (#Y : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hY_half
    have h1 : (1 + 2 * η) * (#Y : ℝ) ≤ (1 / 2 + η) * (Fintype.card G : ℝ) := by
      nlinarith
    have h2 : r * (#Y : ℝ) < (1 + 2 * η) * (#Y : ℝ) := mul_lt_mul_of_pos_right hr_lt hY_pos
    linarith
  have hY_lt_G : #Y < Fintype.card G := by
    apply Nat.cast_lt (α := ℝ).mp
    nlinarith
  obtain ⟨s, hsS, hYs_ne⟩ := exists_mem_singleton_add_ne_of_closure_eq_top hgen hY_ne hY_lt_G
  let Ys : Finset G := ({s} : Finset G) + Y
  have hYs_card : #Ys = #Y := card_singleton_add s Y
  have hYsS_card : #(Ys + S) = #(Y + S) := by
    dsimp [Ys]
    rw [add_assoc, card_singleton_add]
  have hY_sub : Y ⊆ Y + S := fun y hy ↦ by
    simpa using add_mem_add hy h0
  have hYs_sub : Ys ⊆ Y + S := by
    dsimp [Ys]
    rw [add_comm]
    exact add_subset_add_left (singleton_subset_iff.mpr hsS)
  let U : Finset G := Y ∪ Ys
  let I : Finset G := Y ∩ Ys
  have hU_sub : U ⊆ Y + S := union_subset hY_sub hYs_sub
  have hUI_card : #U + #I = 2 * #Y := by
    have hci := card_union_add_card_inter Y Ys
    dsimp [U, I]
    omega
  have hI_ne : I.Nonempty := by
    by_contra hI_empty
    rw [not_nonempty_iff_eq_empty] at hI_empty
    have hI_zero : #I = 0 := by rw [hI_empty, card_empty]
    have hU_two : 2 * #Y ≤ #(Y + S) := by
      have hU_le := card_le_card hU_sub
      omega
    have hU_two_real : 2 * (#Y : ℝ) ≤ (#(Y + S) : ℝ) := by exact_mod_cast hU_two
    nlinarith
  have hIC : I ∈ C := by
    refine mem_filter.mpr ⟨mem_univ I, hI_ne, ?_⟩
    have hIY : #I ≤ #Y := card_le_card inter_subset_left
    omega
  have hIS_ge : r * (#I : ℝ) ≤ (#(I + S) : ℝ) := hr_mul_le I hIC
  have hYU_lt : #Y < #U := by
    have hYU_le : #Y ≤ #U := card_le_card subset_union_left
    refine lt_of_le_of_ne hYU_le fun hEq ↦ hYs_ne ?_
    have hYU : Y = U := eq_of_subset_of_card_le subset_union_left hEq.symm.le
    have hYsY : Ys ⊆ Y := hYU ▸ subset_union_right
    exact eq_of_subset_of_card_le hYsY hYs_card.symm.le
  have hU_half : 2 * #U ≤ Fintype.card G := by
    have hU_le_YS : (#U : ℝ) ≤ (#(Y + S) : ℝ) := Nat.cast_le.mpr (card_le_card hU_sub)
    have hr_nonneg : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hU_lt_half : 2 * (#U : ℝ) < (Fintype.card G : ℝ) := by
      have hprod1 : r * (#Y : ℝ) < (1 + 2 * η) * (#Y : ℝ) :=
        mul_lt_mul_of_pos_right hr_lt hY_pos
      have hprod2 :
          (1 + 2 * η) * (#Y : ℝ) < (1 + 2 * η) * ((1 / 2 - η) * (Fintype.card G : ℝ)) :=
        mul_lt_mul_of_pos_left hY_small (by linarith)
      have hring :
          (1 + 2 * η) * ((1 / 2 - η) * (Fintype.card G : ℝ)) =
            (1 / 2 - 2 * η ^ 2) * (Fintype.card G : ℝ) := by ring
      have hsq : 0 < η ^ 2 * (Fintype.card G : ℝ) := by positivity
      linarith
    have hU_lt_nat : 2 * #U < Fintype.card G := by exact_mod_cast hU_lt_half
    omega
  have hUC : U ∈ C := mem_filter.mpr ⟨mem_univ U, hY_ne.mono subset_union_left, hU_half⟩
  have hsubmod_nat : #(U + S) + #(I + S) ≤ 2 * #(Y + S) := by
    have hUS_eq : U + S = (Y + S) ∪ (Ys + S) := union_add
    have hIS_sub : I + S ⊆ (Y + S) ∩ (Ys + S) :=
      subset_inter (add_subset_add_right inter_subset_left)
        (add_subset_add_right inter_subset_right)
    have hci := card_union_add_card_inter (Y + S) (Ys + S)
    have hIS_le := card_le_card hIS_sub
    rw [← hUS_eq] at hci
    omega
  have hsubmod_real : (#(U + S) : ℝ) + (#(I + S) : ℝ) ≤ 2 * (#(Y + S) : ℝ) := by
    exact_mod_cast hsubmod_nat
  have hUI_real : (#U : ℝ) + (#I : ℝ) = 2 * (#Y : ℝ) := by exact_mod_cast hUI_card
  have hUS_le : (#(U + S) : ℝ) ≤ r * (#U : ℝ) := by
    nlinarith
  have hU_pos : (0 : ℝ) < (#U : ℝ) := Nat.cast_pos.mpr (hY_ne.mono subset_union_left).card_pos
  have hratio_U : ratio U ≤ ratio Y := by
    apply Rat.cast_le (K := ℝ).mp
    rw [hr_cast]
    have hU_cast : (ratio U : ℝ) = (#(U + S) : ℝ) / (#U : ℝ) := by
      dsimp [ratio]
      push_cast
      rfl
    rw [hU_cast, div_le_iff₀ hU_pos]
    exact hUS_le
  have hUM : U ∈ M :=
    mem_filter.mpr ⟨hUC, fun Z hZC ↦ hratio_U.trans (hY_min Z hZC)⟩
  have hU_le_Y : #U ≤ #Y := hY_max U hUM
  omega

/-! ### Additive reduction for `H`-intersecting families -/

/-- **Plünnecke–Cayley additive reduction (`2 ≤ r`)**: if `H` is an `r`-uniform hypergraph on a
finite vertex set `V` with `2 ≤ r`, `0 < η < 1 / 4`, and every `A ⊆ V → ZMod 2` of uniform
measure at least `1 / 2 - η` expands under `+ indepVecFinset H + indepVecFinset H` to uniform
measure at least `1 / 2 + η`, then every `H`-intersecting family `F` has density
`#F / 2 ^ |V| ≤ 1 / 2 - η / 9`. -/
theorem IsIntersectingFamily.density_le_half_sub_div_nine_of_two_le
    {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1 / 4)
    (hexp : ∀ A : Finset (V → ZMod 2),
      1 / 2 - η ≤ (cubeUniformMeasure V).real (A : Set (V → ZMod 2)) →
        1 / 2 + η ≤
          (cubeUniformMeasure V).real
            ((A + indepVecFinset H + indepVecFinset H : Finset (V → ZMod 2)) :
              Set (V → ZMod 2)))
    {F : Finset (Finset V)} (hF : IsIntersectingFamily H F) :
    (#F : ℝ) / (2 : ℝ) ^ Fintype.card V ≤ 1 / 2 - η / 9 := by
  obtain rfl | hF_ne := F.eq_empty_or_nonempty
  · simp only [card_empty, Nat.cast_zero, zero_div]
    linarith
  let F' : Finset (V → ZMod 2) := F.map (indicatorZModTwoEquiv V).toEmbedding
  have hF'_card : #F' = #F := card_map _
  have hF'_ne : F'.Nonempty := hF_ne.map
  let I : Finset (V → ZMod 2) := indepVecFinset H
  let ones : V → ZMod 2 := fun _ ↦ 1
  have h0I : (0 : V → ZMod 2) ∈ I := zero_mem_indepVecFinset H (by omega)
  have hF'_sub : F' ⊆ F' + I := fun x hx ↦ by
    simpa using add_mem_add hx h0I
  have hF'_le_FI : #F' ≤ #(F' + I) := card_le_card hF'_sub
  have hF'_ones_card : #(F' + ({ones} : Finset (V → ZMod 2))) = #F' := by
    rw [add_comm, card_singleton_add]
  have hdisj : Disjoint (F' + I) (F' + ({ones} : Finset (V → ZMod 2))) :=
    hF.disjoint_add_indepVecFinset_add_ones
  have hcard_cube : Fintype.card (V → ZMod 2) = 2 ^ Fintype.card V := by
    rw [Fintype.card_fun, ZMod.card]
  have hsum_le : #(F' + I) + #F' ≤ Fintype.card (V → ZMod 2) := by
    have hunion_le : #((F' + I) ∪ (F' + ({ones} : Finset (V → ZMod 2)))) ≤
        Fintype.card (V → ZMod 2) := card_le_univ _
    rw [card_union_of_disjoint hdisj, hF'_ones_card] at hunion_le
    exact hunion_le
  obtain ⟨X, hXF', hX_ne, hX_pl⟩ := exists_nonempty_subset_card_add_add_le hF'_ne I
  have hX_half : 2 * #X ≤ Fintype.card (V → ZMod 2) := by
    have hXF'_card : #X ≤ #F' := card_le_card hXF'
    omega
  have h0S : (0 : V → ZMod 2) ∈ I + I := by
    simpa using add_mem_add h0I h0I
  have hgenS :
      AddSubgroup.closure (((I + I : Finset (V → ZMod 2)) : Set (V → ZMod 2))) = ⊤ :=
    addSubgroup_closure_indepVecFinset_add_self_eq_top H hr
  let N : ℝ := (2 : ℝ) ^ Fintype.card V
  have hN_pos : 0 < N := by positivity
  have hcard_cube_real : (Fintype.card (V → ZMod 2) : ℝ) = N := by
    rw [hcard_cube]
    push_cast
    rfl
  have hexpS : ∀ A : Finset (V → ZMod 2),
      (1 / 2 - η) * (Fintype.card (V → ZMod 2) : ℝ) ≤ (#A : ℝ) →
        (1 / 2 + η) * (Fintype.card (V → ZMod 2) : ℝ) ≤ (#(A + (I + I)) : ℝ) := by
    intro A hA
    rw [hcard_cube_real] at hA ⊢
    have hA_meas : 1 / 2 - η ≤ (cubeUniformMeasure V).real (A : Set (V → ZMod 2)) := by
      rw [cubeUniformMeasure_real_coe, le_div_iff₀ hN_pos]
      exact hA
    have hAS := hexp A hA_meas
    rw [cubeUniformMeasure_real_coe, add_assoc, le_div_iff₀ hN_pos] at hAS
    exact hAS
  have hX_exp : (1 + 2 * η) * (#X : ℝ) ≤ (#(X + I + I) : ℝ) := by
    rw [add_assoc]
    exact card_add_ge_one_add_two_mul_of_closure_eq_top
      h0S hgenS hη₀ hη₁ hexpS hX_ne hX_half
  have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX_ne.card_pos
  let f : ℝ := (#F' : ℝ)
  have hpoly1 : (1 + 2 * η) * f ^ 2 ≤ (#(F' + I) : ℝ) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hX_pos
    calc (1 + 2 * η) * f ^ 2 * (#X : ℝ)
        = ((1 + 2 * η) * (#X : ℝ)) * f ^ 2 := by ring
      _ ≤ (#(X + I + I) : ℝ) * f ^ 2 :=
          mul_le_mul_of_nonneg_right hX_exp (sq_nonneg f)
      _ ≤ (#(F' + I) : ℝ) ^ 2 * (#X : ℝ) := hX_pl
  have hFI_le : (#(F' + I) : ℝ) ≤ N - f := by
    have hsum_real : (#(F' + I) : ℝ) + f ≤ N := by
      dsimp [f]
      rw [← hcard_cube_real]
      exact_mod_cast hsum_le
    linarith
  have hpoly : (1 + 2 * η) * f ^ 2 ≤ (N - f) ^ 2 :=
    hpoly1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hFI_le 2)
  have hf_eq : (#F : ℝ) = f := by
    dsimp [f]
    rw [hF'_card]
  rw [hf_eq, show (2 : ℝ) ^ Fintype.card V = N from rfl, div_le_iff₀ hN_pos]
  by_contra! hf_gt
  have ha_pos : 0 < (1 / 2 - η / 9) * N := mul_pos (by linarith) hN_pos
  have hsq_lhs : (1 + 2 * η) * ((1 / 2 - η / 9) * N) ^ 2 < (1 + 2 * η) * f ^ 2 := by
    have hsq : ((1 / 2 - η / 9) * N) ^ 2 < f ^ 2 :=
      pow_lt_pow_left₀ hf_gt ha_pos.le (by decide)
    exact mul_lt_mul_of_pos_left hsq (by linarith)
  have hNf_nonneg : 0 ≤ N - f := le_trans (Nat.cast_nonneg _) hFI_le
  have hNf_lt : N - f < (1 / 2 + η / 9) * N := by linarith
  have hsq_rhs : (N - f) ^ 2 < ((1 / 2 + η / 9) * N) ^ 2 :=
    pow_lt_pow_left₀ hNf_lt hNf_nonneg (by decide)
  have hcontra_N :
      (1 + 2 * η) * ((1 / 2 - η / 9) * N) ^ 2 < ((1 / 2 + η / 9) * N) ^ 2 :=
    hsq_lhs.trans (hpoly.trans_lt hsq_rhs)
  have hN2_pos : 0 < N ^ 2 := sq_pos_of_pos hN_pos
  have hcontra : (1 + 2 * η) * (1 / 2 - η / 9) ^ 2 < (1 / 2 + η / 9) ^ 2 := by
    refine lt_of_mul_lt_mul_right ?_ hN2_pos.le
    calc (1 + 2 * η) * (1 / 2 - η / 9) ^ 2 * N ^ 2
        = (1 + 2 * η) * ((1 / 2 - η / 9) * N) ^ 2 := by ring
      _ < ((1 / 2 + η / 9) * N) ^ 2 := hcontra_N
      _ = (1 / 2 + η / 9) ^ 2 * N ^ 2 := by ring
  have hdiff :
      324 * ((1 + 2 * η) * (1 / 2 - η / 9) ^ 2 - (1 / 2 + η / 9) ^ 2) =
        η * (90 - 72 * η + 8 * η ^ 2) := by ring
  have hpos_rhs : 0 < η * (90 - 72 * η + 8 * η ^ 2) :=
    mul_pos hη₀ (by nlinarith [sq_nonneg η])
  linarith

/-- Cardinality form of `IsIntersectingFamily.density_le_half_sub_div_nine_of_two_le` (`2 ≤ r`):
under uniform-measure two-step expansion by `indepVecFinset H`, every `H`-intersecting family `F`
satisfies `#F ≤ (1 / 2 - η / 9) * 2 ^ |V|`. -/
theorem IsIntersectingFamily.card_le_half_sub_div_nine_of_two_le
    {r : ℕ} (hr : 2 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1 / 4)
    (hexp : ∀ A : Finset (V → ZMod 2),
      1 / 2 - η ≤ (cubeUniformMeasure V).real (A : Set (V → ZMod 2)) →
        1 / 2 + η ≤
          (cubeUniformMeasure V).real
            ((A + indepVecFinset H + indepVecFinset H : Finset (V → ZMod 2)) :
              Set (V → ZMod 2)))
    {F : Finset (Finset V)} (hF : IsIntersectingFamily H F) :
    (#F : ℝ) ≤ (1 / 2 - η / 9) * (2 : ℝ) ^ Fintype.card V :=
  (div_le_iff₀ (by positivity)).mp
    (hF.density_le_half_sub_div_nine_of_two_le hr hη₀ hη₁ hexp)

/-- **Plünnecke–Cayley additive reduction for `3`-uniform hypergraphs**: if `0 < η < 1 / 4` and
every `A ⊆ V → ZMod 2` of uniform measure at least `1 / 2 - η` expands under
`+ indepVecFinset H + indepVecFinset H` to uniform measure at least `1 / 2 + η`, then every
`H`-intersecting family `F` has density `#F / 2 ^ |V| ≤ 1 / 2 - η / 9`. -/
theorem IsIntersectingFamily.density_le_half_sub_div_nine
    {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1 / 4)
    (hexp : ∀ A : Finset (V → ZMod 2),
      1 / 2 - η ≤ (cubeUniformMeasure V).real (A : Set (V → ZMod 2)) →
        1 / 2 + η ≤
          (cubeUniformMeasure V).real
            ((A + indepVecFinset H + indepVecFinset H : Finset (V → ZMod 2)) :
              Set (V → ZMod 2)))
    {F : Finset (Finset V)} (hF : IsIntersectingFamily H F) :
    (#F : ℝ) / (2 : ℝ) ^ Fintype.card V ≤ 1 / 2 - η / 9 :=
  hF.density_le_half_sub_div_nine_of_two_le (by decide) hη₀ hη₁ hexp

/-- Cardinality form of `IsIntersectingFamily.density_le_half_sub_div_nine` for `3`-uniform
hypergraphs: under uniform-measure two-step expansion by `indepVecFinset H`, every `H`-intersecting
family `F` satisfies `#F ≤ (1 / 2 - η / 9) * 2 ^ |V|`. -/
theorem IsIntersectingFamily.card_le_half_sub_div_nine
    {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 3 V} {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1 / 4)
    (hexp : ∀ A : Finset (V → ZMod 2),
      1 / 2 - η ≤ (cubeUniformMeasure V).real (A : Set (V → ZMod 2)) →
        1 / 2 + η ≤
          (cubeUniformMeasure V).real
            ((A + indepVecFinset H + indepVecFinset H : Finset (V → ZMod 2)) :
              Set (V → ZMod 2)))
    {F : Finset (Finset V)} (hF : IsIntersectingFamily H F) :
    (#F : ℝ) ≤ (1 / 2 - η / 9) * (2 : ℝ) ^ Fintype.card V :=
  hF.card_le_half_sub_div_nine_of_two_le (by decide) hη₀ hη₁ hexp

/-- Non-vacuity benchmark on `complete 3 (Fin 3)`: for every `0 < η < 1 / 4`, the uniform-measure
expansion hypothesis for `indepVecFinset (complete 3 (Fin 3))` holds unconditionally, and the
singleton family `{{0, 1, 2}}` is `(complete 3 (Fin 3))`-intersecting of density
`1 / 8 ≤ 1 / 2 - η / 9`. -/
theorem exists_complete_fin_three_additive_reduction_witness {η : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1 / 4) :
    (∀ A : Finset (Fin 3 → ZMod 2),
      1 / 2 - η ≤ (cubeUniformMeasure (Fin 3)).real (A : Set (Fin 3 → ZMod 2)) →
        1 / 2 + η ≤
          (cubeUniformMeasure (Fin 3)).real
            ((A + indepVecFinset (complete 3 (Fin 3)) + indepVecFinset (complete 3 (Fin 3)) :
                Finset (Fin 3 → ZMod 2)) :
              Set (Fin 3 → ZMod 2))) ∧
    IsIntersectingFamily (complete 3 (Fin 3)) ({({0, 1, 2} : Finset (Fin 3))} :
      Finset (Finset (Fin 3))) ∧
    (#({({0, 1, 2} : Finset (Fin 3))} : Finset (Finset (Fin 3))) : ℝ) /
        (2 : ℝ) ^ Fintype.card (Fin 3) = 1 / 8 ∧
    (#({({0, 1, 2} : Finset (Fin 3))} : Finset (Finset (Fin 3))) : ℝ) /
        (2 : ℝ) ^ Fintype.card (Fin 3) ≤ 1 / 2 - η / 9 := by
  let H : UniformHypergraph 3 (Fin 3) := complete 3 (Fin 3)
  let F : Finset (Finset (Fin 3)) := {({0, 1, 2} : Finset (Fin 3))}
  have hindep_univ : indepVecFinset H + indepVecFinset H = Finset.univ := by
    ext x
    simp only [mem_univ, iff_true]
    by_cases hx_univ : (indicatorZModTwoEquiv (Fin 3)).symm x = Finset.univ
    · have hx_ones : x = indicatorZModTwoEquiv (Fin 3) ({0} : Finset (Fin 3)) +
          indicatorZModTwoEquiv (Fin 3) ({1, 2} : Finset (Fin 3)) := by
        have h1 : x = indicatorZModTwoEquiv (Fin 3) Finset.univ := by
          rw [← hx_univ, Equiv.apply_symm_apply]
        rw [h1, ← indicatorZModTwoEquiv_symmDiff]
        congr 1
      rw [hx_ones]
      refine add_mem_add ?_ ?_
      · rw [mem_indepVecFinset_iff, Equiv.symm_apply_apply, isStrongIndep_iff]
        intro e he hsub
        have hcard := (card_le_card hsub).trans (by decide : #({0} : Finset (Fin 3)) ≤ 1)
        rw [mem_edges_complete.mp he] at hcard
        omega
      · rw [mem_indepVecFinset_iff, Equiv.symm_apply_apply, isStrongIndep_iff]
        intro e he hsub
        have hcard := (card_le_card hsub).trans (by decide : #({1, 2} : Finset (Fin 3)) ≤ 2)
        rw [mem_edges_complete.mp he] at hcard
        omega
    · have hx_mem : x ∈ indepVecFinset H := by
        rw [mem_indepVecFinset_iff, isStrongIndep_iff]
        intro e he hsub
        apply hx_univ
        refine eq_of_subset_of_card_le (subset_univ _) ?_
        have he3 : #e = 3 := mem_edges_complete.mp he
        have hle := card_le_card hsub
        rw [card_univ, Fintype.card_fin]
        omega
      simpa using add_mem_add hx_mem (zero_mem_indepVecFinset H (by decide))
  have hexp : ∀ A : Finset (Fin 3 → ZMod 2),
      1 / 2 - η ≤ (cubeUniformMeasure (Fin 3)).real (A : Set (Fin 3 → ZMod 2)) →
        1 / 2 + η ≤
          (cubeUniformMeasure (Fin 3)).real
            ((A + indepVecFinset H + indepVecFinset H : Finset (Fin 3 → ZMod 2)) :
              Set (Fin 3 → ZMod 2)) := by
    intro A hA
    have hA_ne : A.Nonempty := by
      by_contra hA_empty
      rw [not_nonempty_iff_eq_empty] at hA_empty
      rw [hA_empty, cubeUniformMeasure_real_coe, card_empty, Nat.cast_zero, zero_div] at hA
      linarith
    obtain ⟨a, ha⟩ := hA_ne
    have hAS_univ : A + indepVecFinset H + indepVecFinset H = Finset.univ := by
      rw [add_assoc, hindep_univ]
      ext z
      simp only [mem_univ, iff_true]
      rw [← add_sub_cancel a z]
      exact add_mem_add ha (mem_univ (z - a))
    rw [hAS_univ, cubeUniformMeasure_real_coe, card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    norm_num
    linarith
  have hF : IsIntersectingFamily H F := by
    rw [isIntersectingFamily_iff]
    intro A hA B hB
    rw [mem_singleton] at hA hB
    subst hA hB
    refine ⟨({0, 1, 2} : Finset (Fin 3)), ?_, ?_⟩
    · rw [mem_edges_complete]
      decide
    · simp
  have hdens : (#F : ℝ) / (2 : ℝ) ^ Fintype.card (Fin 3) = 1 / 8 := by
    dsimp [F]
    rw [card_singleton, Fintype.card_fin]
    norm_num
  exact ⟨hexp, hF, hdens, hF.density_le_half_sub_div_nine hη₀ hη₁ hexp⟩

end Papers.arxiv_2609_18870
