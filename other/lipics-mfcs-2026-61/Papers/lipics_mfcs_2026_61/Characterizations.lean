module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty and Anna Gal, "Nearly
   Tight Bounds on the Block Number of Boolean Functions in Terms of Sensitivity",
   lipics-mfcs-2026-61, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2026.61. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2026_61.Defs
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Computability.QueryComplexity.Threshold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Alternative characterizations, monotone equivalence, parity separation, and tightness

This file formalizes Sections 3, 4, and 5 of `lipics-mfcs-2026-61`.

## Main definitions

- `tribesCNF`: the monotone `s`-clause `w`-CNF on `s * w` disjoint variables (Section 5).

## Main results

- `disjointBrickNumberAt_eq_blockSensitivityAt`, `disjointBrickNumberLeAt_eq_blockSensitivityLeAt`:
  Observation 15 (`dbr(f, x) = bs(f, x)` and `dbr_ℓ(f, x) = bs_ℓ(f, x)`).
- `nonConstSubfunctionDisjointAt_eq_blockSensitivityAt`,
  `nonConstSubfunctionDisjointLeAt_eq_blockSensitivityLeAt`: Observation 16.
- `blockNumberAt_parity`, `brickNumberAt_parity`, `brickNumberLeAt_parity`: exponential gap
  between `Nbs(PARITY_n) = n` and `Nbr(PARITY_n) = 2 ^ n - 1` (Section 4).
- `monotone_eq_of_le_of_le_of_eq`: Observation 18.
- `isBrick_subset_zero_or_one_of_monotone`: Claim 19.
- `isBrick_iff_isMinimalSensitiveBlock_of_monotone`, `brickNumberAt_eq_blockNumberAt_of_monotone`,
  `brickNumberLeAt_eq_blockNumberLeAt_of_monotone`, `brickNumber_eq_blockNumber_of_monotone`,
  `brickNumberLe_eq_blockNumberLe_of_monotone`: Lemma 17 (`Nbr = Nbs` for monotone functions).
- `brickNumberLeAt_threshold_ge_of_lt`, `brickNumberLeAt_threshold_ge_of_ge`,
  `brickNumberLe_threshold_ge`: Section 5 lower bounds for threshold functions.
- `sensitivity_tribesCNF`, `blockNumberLe_tribesCNF_ge`, `blockNumber_tribesCNF_ge`: Section 5
  tightness witnesses (`s(f) = s`, `Nbs_ℓ(f) ≥ s ^ ℓ`, `Nbs(f) ≥ s ^ s`).
-/

public section

namespace Papers.lipics_mfcs_2026_61

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

variable {n : ℕ}

/-! ## Section 3: Alternative characterizations of block sensitivity (Observations 15–16) -/

/-- Every sensitive block contains a minimal sensitive block. -/
theorem exists_minimalSensitiveBlock_subset {f : BooleanFunction n} {x : BitString n}
    {B : Block n} (hB : IsSensitiveBlock f x B) :
    ∃ B' ⊆ B, IsMinimalSensitiveBlock f x B' := by
  classical
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | _ m ih =>
    by_cases hmin : ∀ C ⊂ B, ¬ IsSensitiveBlock f x C
    · exact ⟨B, Finset.Subset.rfl, hB, hmin⟩
    · push Not at hmin
      obtain ⟨C, hCB, hCsens⟩ := hmin
      have hlt : C.card < m := hcard ▸ Finset.card_lt_card hCB
      obtain ⟨B', hB'C, hB'min⟩ := ih C.card hlt hCsens rfl
      exact ⟨B', hB'C.trans hCB.subset, hB'min⟩

/-- Every sensitive block is nonempty. -/
theorem IsSensitiveBlock.nonempty {f : BooleanFunction n} {x : BitString n} {B : Block n}
    (hB : IsSensitiveBlock f x B) : B.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h => hB (by rw [h, flipBlock_empty])

/-- Every brick contains a sensitive block (either itself or `B.erase i` for any `i ∈ B`). -/
theorem IsBrick.exists_sensitive_subset {f : BooleanFunction n} {x : BitString n} {B : Block n}
    (hB : IsBrick f x B) : ∃ B' ⊆ B, IsSensitiveBlock f x B' := by
  by_cases hs : IsSensitiveBlock f x B
  · exact ⟨B, Finset.Subset.rfl, hs⟩
  · obtain ⟨i, hi⟩ := hB.nonempty
    refine ⟨B.erase i, Finset.erase_subset i B, ?_⟩
    have hfx : f (flipBlock B x) = f x := by
      rw [isSensitiveBlock_iff] at hs
      push Not at hs
      exact hs
    intro heq
    exact hB.ne_erase hi (hfx.trans heq.symm)

/-- Replacing each block `B` in a pairwise disjoint family `F` by a nonempty subset `g B ⊆ B`
preserves cardinality and pairwise disjointness. -/
private theorem pairwiseDisjoint_image_subset {F : Finset (Block n)}
    (hdisj : (F : Set (Block n)).PairwiseDisjoint id)
    (g : Block n → Block n)
    (hsub : ∀ B ∈ F, g B ⊆ B)
    (hne : ∀ B ∈ F, (g B).Nonempty) :
    (F.image g).card = F.card ∧
      ((F.image g : Finset (Block n)) : Set (Block n)).PairwiseDisjoint id := by
  have hinj : Set.InjOn g (F : Set (Block n)) := by
    intro B₁ h₁ B₂ h₂ heq
    by_contra hneB
    have hd : Disjoint B₁ B₂ := hdisj h₁ h₂ hneB
    have hdg : Disjoint (g B₁) (g B₂) := hd.mono (hsub B₁ h₁) (hsub B₂ h₂)
    rw [heq] at hdg
    obtain ⟨i, hi⟩ := hne B₂ h₂
    exact Finset.disjoint_left.mp hdg hi hi
  refine ⟨Finset.card_image_of_injOn hinj, ?_⟩
  intro A₁ hA₁ A₂ hA₂ hneA
  obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA₁)
  obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA₂)
  have hneB : B₁ ≠ B₂ := fun h => hneA (congrArg g h)
  exact (hdisj hB₁ hB₂ hneB).mono (hsub B₁ hB₁) (hsub B₂ hB₂)

/-- **Observation 15**: The maximum number of pairwise disjoint bricks for `f` at `x` equals the
block sensitivity `bs(f, x)`. -/
theorem disjointBrickNumberAt_eq_blockSensitivityAt (f : BooleanFunction n) (x : BitString n) :
    disjointBrickNumberAt f x = blockSensitivityAt f x := by
  classical
  apply le_antisymm
  · rw [disjointBrickNumberAt_eq_sup]
    refine Finset.sup_le fun F hF => ?_
    obtain ⟨hbr, hdisj⟩ := isBrickFamily_iff.mp (Finset.mem_filter.mp hF).2
    let g : Block n → Block n := fun B =>
      if h : B ∈ F then (hbr B h).exists_sensitive_subset.choose else ∅
    have hsub : ∀ B ∈ F, g B ⊆ B := fun B hB => by
      simp only [g, hB, ↓reduceDIte]
      exact (hbr B hB).exists_sensitive_subset.choose_spec.1
    have hsens : ∀ B ∈ F, IsSensitiveBlock f x (g B) := fun B hB => by
      simp only [g, hB, ↓reduceDIte]
      exact (hbr B hB).exists_sensitive_subset.choose_spec.2
    have hne : ∀ B ∈ F, (g B).Nonempty := fun B hB => IsSensitiveBlock.nonempty (hsens B hB)
    obtain ⟨hcard, hdisj'⟩ := pairwiseDisjoint_image_subset hdisj g hsub hne
    rw [← hcard]
    refine card_le_blockSensitivityAt ⟨?_, hdisj'⟩
    intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact hsens B hB
  · rw [blockSensitivityAt_eq_sup]
    refine Finset.sup_le fun F hF => ?_
    obtain ⟨hsens, hdisj⟩ := (Finset.mem_filter.mp hF).2
    let g : Block n → Block n := fun B =>
      if h : B ∈ F then (exists_minimalSensitiveBlock_subset (hsens B h)).choose else ∅
    have hsub : ∀ B ∈ F, g B ⊆ B := fun B hB => by
      simp only [g, hB, ↓reduceDIte]
      exact (exists_minimalSensitiveBlock_subset (hsens B hB)).choose_spec.1
    have hmin : ∀ B ∈ F, IsMinimalSensitiveBlock f x (g B) := fun B hB => by
      simp only [g, hB, ↓reduceDIte]
      exact (exists_minimalSensitiveBlock_subset (hsens B hB)).choose_spec.2
    have hne : ∀ B ∈ F, (g B).Nonempty := fun B hB => IsSensitiveBlock.nonempty (hmin B hB).1
    obtain ⟨hcard, hdisj'⟩ := pairwiseDisjoint_image_subset hdisj g hsub hne
    rw [← hcard, disjointBrickNumberAt_eq_sup]
    refine Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    refine isBrickFamily_iff.mpr ⟨?_, hdisj'⟩
    intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact IsMinimalSensitiveBlock.isBrick (hmin B hB)

/-- **Observation 15 (`ℓ`-bounded form)**: `dbr_ℓ(f, x) = bs_ℓ(f, x)`. -/
theorem disjointBrickNumberLeAt_eq_blockSensitivityLeAt (f : BooleanFunction n) (x : BitString n)
    (ℓ : ℕ) : disjointBrickNumberLeAt f x ℓ = blockSensitivityLeAt f x ℓ := by
  classical
  apply le_antisymm
  · rw [disjointBrickNumberLeAt_eq_sup]
    refine Finset.sup_le fun F hF => ?_
    obtain ⟨hbf, hle⟩ := (Finset.mem_filter.mp hF).2
    obtain ⟨hbr, hdisj⟩ := isBrickFamily_iff.mp hbf
    let g : Block n → Block n := fun B =>
      if h : B ∈ F then (hbr B h).exists_sensitive_subset.choose else ∅
    have hsub : ∀ B ∈ F, g B ⊆ B := fun B hB => by
      simp only [g, hB, ↓reduceDIte]
      exact (hbr B hB).exists_sensitive_subset.choose_spec.1
    have hsens : ∀ B ∈ F, IsSensitiveBlock f x (g B) := fun B hB => by
      simp only [g, hB, ↓reduceDIte]
      exact (hbr B hB).exists_sensitive_subset.choose_spec.2
    have hne : ∀ B ∈ F, (g B).Nonempty := fun B hB => IsSensitiveBlock.nonempty (hsens B hB)
    obtain ⟨hcard, hdisj'⟩ := pairwiseDisjoint_image_subset hdisj g hsub hne
    rw [← hcard]
    refine card_le_blockSensitivityLeAt (isSensitiveFamilyLe_iff.mpr ⟨⟨?_, hdisj'⟩, ?_⟩)
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact hsens B hB
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact (Finset.card_le_card (hsub B hB)).trans (hle B hB)
  · rw [blockSensitivityLeAt_eq_sup]
    refine Finset.sup_le fun F hF => ?_
    obtain ⟨⟨hsens, hdisj⟩, hle⟩ := isSensitiveFamilyLe_iff.mp (Finset.mem_filter.mp hF).2
    let g : Block n → Block n := fun B =>
      if h : B ∈ F then (exists_minimalSensitiveBlock_subset (hsens B h)).choose else ∅
    have hsub : ∀ B ∈ F, g B ⊆ B := fun B hB => by
      simp only [g, hB, ↓reduceDIte]
      exact (exists_minimalSensitiveBlock_subset (hsens B hB)).choose_spec.1
    have hmin : ∀ B ∈ F, IsMinimalSensitiveBlock f x (g B) := fun B hB => by
      simp only [g, hB, ↓reduceDIte]
      exact (exists_minimalSensitiveBlock_subset (hsens B hB)).choose_spec.2
    have hne : ∀ B ∈ F, (g B).Nonempty := fun B hB => IsSensitiveBlock.nonempty (hmin B hB).1
    obtain ⟨hcard, hdisj'⟩ := pairwiseDisjoint_image_subset hdisj g hsub hne
    rw [← hcard, disjointBrickNumberLeAt_eq_sup]
    refine Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
    · refine isBrickFamily_iff.mpr ⟨?_, hdisj'⟩
      intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact IsMinimalSensitiveBlock.isBrick (hmin B hB)
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact (Finset.card_le_card (hsub B hB)).trans (hle B hB)

/-- **Observation 16**: The maximum number of pairwise disjoint blocks giving non-constant
sub-functions `f_{B, x}` equals `bs(f, x)`. -/
theorem nonConstSubfunctionDisjointAt_eq_blockSensitivityAt (f : BooleanFunction n)
    (x : BitString n) : nonConstSubfunctionDisjointAt f x = blockSensitivityAt f x := by
  classical
  apply le_antisymm
  · rw [nonConstSubfunctionDisjointAt_eq_sup]
    refine Finset.sup_le fun F hF => ?_
    obtain ⟨hnc, hdisj⟩ := isNonConstSubfunctionFamily_iff.mp (Finset.mem_filter.mp hF).2
    let g : Block n → Block n := fun B =>
      if h : B ∈ F then
        (isNonConstSubfunctionBlock_iff_exists_sensitive_subset.mp (hnc B h)).choose
      else ∅
    have hsub : ∀ B ∈ F, g B ⊆ B := fun B hB => by
      simp only [g, hB, ↓reduceDIte]
      exact (isNonConstSubfunctionBlock_iff_exists_sensitive_subset.mp (hnc B hB)).choose_spec.1
    have hsens : ∀ B ∈ F, IsSensitiveBlock f x (g B) := fun B hB => by
      simp only [g, hB, ↓reduceDIte]
      exact (isNonConstSubfunctionBlock_iff_exists_sensitive_subset.mp (hnc B hB)).choose_spec.2
    have hne : ∀ B ∈ F, (g B).Nonempty := fun B hB => IsSensitiveBlock.nonempty (hsens B hB)
    obtain ⟨hcard, hdisj'⟩ := pairwiseDisjoint_image_subset hdisj g hsub hne
    rw [← hcard]
    refine card_le_blockSensitivityAt ⟨?_, hdisj'⟩
    intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    exact hsens B hB
  · rw [blockSensitivityAt_eq_sup]
    refine Finset.sup_le fun F hF => ?_
    obtain ⟨hsens, hdisj⟩ := (Finset.mem_filter.mp hF).2
    rw [nonConstSubfunctionDisjointAt_eq_sup]
    refine Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    refine isNonConstSubfunctionFamily_iff.mpr ⟨fun B hB => ?_, hdisj⟩
    exact isNonConstSubfunctionBlock_iff_exists_sensitive_subset.mpr
      ⟨B, Finset.Subset.rfl, hsens B hB⟩

/-- **Observation 16 (`ℓ`-bounded form)**: The maximum number of pairwise disjoint blocks of size
at most `ℓ` giving non-constant sub-functions `f_{B, x}` equals `bs_ℓ(f, x)`. -/
theorem nonConstSubfunctionDisjointLeAt_eq_blockSensitivityLeAt (f : BooleanFunction n)
    (x : BitString n) (ℓ : ℕ) :
    nonConstSubfunctionDisjointLeAt f x ℓ = blockSensitivityLeAt f x ℓ := by
  classical
  apply le_antisymm
  · rw [nonConstSubfunctionDisjointLeAt_eq_sup]
    refine Finset.sup_le fun F hF => ?_
    obtain ⟨hncf, hle⟩ := (Finset.mem_filter.mp hF).2
    obtain ⟨hnc, hdisj⟩ := isNonConstSubfunctionFamily_iff.mp hncf
    let g : Block n → Block n := fun B =>
      if h : B ∈ F then
        (isNonConstSubfunctionBlock_iff_exists_sensitive_subset.mp (hnc B h)).choose
      else ∅
    have hsub : ∀ B ∈ F, g B ⊆ B := fun B hB => by
      simp only [g, hB, ↓reduceDIte]
      exact (isNonConstSubfunctionBlock_iff_exists_sensitive_subset.mp (hnc B hB)).choose_spec.1
    have hsens : ∀ B ∈ F, IsSensitiveBlock f x (g B) := fun B hB => by
      simp only [g, hB, ↓reduceDIte]
      exact (isNonConstSubfunctionBlock_iff_exists_sensitive_subset.mp (hnc B hB)).choose_spec.2
    have hne : ∀ B ∈ F, (g B).Nonempty := fun B hB => IsSensitiveBlock.nonempty (hsens B hB)
    obtain ⟨hcard, hdisj'⟩ := pairwiseDisjoint_image_subset hdisj g hsub hne
    rw [← hcard]
    refine card_le_blockSensitivityLeAt (isSensitiveFamilyLe_iff.mpr ⟨⟨?_, hdisj'⟩, ?_⟩)
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact hsens B hB
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      exact (Finset.card_le_card (hsub B hB)).trans (hle B hB)
  · rw [blockSensitivityLeAt_eq_sup]
    refine Finset.sup_le fun F hF => ?_
    obtain ⟨⟨hsens, hdisj⟩, hle⟩ := isSensitiveFamilyLe_iff.mp (Finset.mem_filter.mp hF).2
    rw [nonConstSubfunctionDisjointLeAt_eq_sup]
    refine Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hle⟩)
    refine isNonConstSubfunctionFamily_iff.mpr ⟨fun B hB => ?_, hdisj⟩
    exact isNonConstSubfunctionBlock_iff_exists_sensitive_subset.mpr
      ⟨B, Finset.Subset.rfl, hsens B hB⟩

/-! ## Section 4: Parity separation and monotone equivalence (Lemma 17, Obs. 18, Claim 19) -/

/-- Flipping a block `B` on `x` flips `parity n` iff `B` has odd cardinality. -/
theorem parity_flipBlock (B : Block n) (x : BitString n) :
    parity n (flipBlock B x) = (parity n x ^^ decide (B.card % 2 = 1)) := by
  have hadd : flipBlock B x = x + fun i => decide (i ∈ B) := by
    funext i
    by_cases hi : i ∈ B
    · simp [flipBlock, hi, Bool.add_eq_xor]
    · simp [flipBlock, hi, Bool.add_eq_xor]
  rw [hadd, parity, parityOn_add]
  congr 1
  unfold parityOn
  congr 1
  have : Finset.univ.filter (fun i : Fin n => decide (i ∈ B) = true) = B := by
    ext i; simp
  rw [this]

/-- A block is sensitive for `parity n` at `x` iff its cardinality is odd. -/
theorem isSensitiveBlock_parity_iff (x : BitString n) (B : Block n) :
    IsSensitiveBlock (parity n) x B ↔ B.card % 2 = 1 := by
  rw [isSensitiveBlock_iff, parity_flipBlock]
  rcases Nat.mod_two_eq_zero_or_one B.card with h | h <;> simp [h]

/-- The minimal sensitive blocks of `parity n` at any `x` are precisely the singletons. -/
theorem isMinimalSensitiveBlock_parity_iff (x : BitString n) (B : Block n) :
    IsMinimalSensitiveBlock (parity n) x B ↔ B.card = 1 := by
  constructor
  · rintro ⟨hsens, hmin⟩
    have hodd : B.card % 2 = 1 := (isSensitiveBlock_parity_iff x B).mp hsens
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    by_contra hne1
    have hlt : ({i} : Block n) ⊂ B :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hi, fun heq => by
        rw [← heq, Finset.card_singleton] at hne1; exact hne1 rfl⟩
    exact hmin {i} hlt ((isSensitiveBlock_parity_iff x {i}).mpr (by simp))
  · intro hcard
    refine ⟨(isSensitiveBlock_parity_iff x B).mpr (by omega), fun C hCB hCsens => ?_⟩
    have hlt : C.card < 1 := hcard ▸ Finset.card_lt_card hCB
    have hodd : C.card % 2 = 1 := (isSensitiveBlock_parity_iff x C).mp hCsens
    omega

/-- `Nbs(PARITY_n, x) = n` for every input `x`. -/
theorem blockNumberAt_parity (x : BitString n) : blockNumberAt (parity n) x = n := by
  rw [blockNumberAt_eq_card]
  have heq : minimalSensitiveBlocks (parity n) x =
      Finset.univ.image (fun i : Fin n => ({i} : Block n)) := by
    ext B
    simp only [mem_minimalSensitiveBlocks, isMinimalSensitiveBlock_parity_iff, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.card_eq_one, eq_comm]
  rw [heq, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
    Fintype.card_fin]

/-- `Nbs(PARITY_n) = n`. -/
theorem blockNumber_parity (n : ℕ) : blockNumber (parity n) = n := by
  rw [blockNumber_eq_sup]
  refine le_antisymm (Finset.sup_le fun x _ => (blockNumberAt_parity x).le) ?_
  have hx : (fun _ : Fin n => false) ∈ (Finset.univ : Finset (BitString n)) := Finset.mem_univ _
  calc n = blockNumberAt (parity n) (fun _ => false) := (blockNumberAt_parity _).symm
    _ ≤ Finset.univ.sup (blockNumberAt (parity n)) := Finset.le_sup hx

/-- Every nonempty block is a brick for `parity n` at every input `x`. -/
theorem isBrick_parity_iff (x : BitString n) (B : Block n) :
    IsBrick (parity n) x B ↔ B.Nonempty := by
  rw [isBrick_iff_forall_isSensitiveCoord, and_iff_left_iff_imp]
  intro _ i _
  rw [isSensitiveCoord_iff, parity, parityOn_update_not (Finset.mem_univ i)]
  cases parityOn Finset.univ (flipBlock B x) <;> decide

/-- `Nbr(PARITY_n, x) = 2 ^ n - 1` for every input `x`. -/
theorem brickNumberAt_parity (x : BitString n) : brickNumberAt (parity n) x = 2 ^ n - 1 := by
  rw [brickNumberAt_eq_card]
  have heq : bricksAt (parity n) x = (Finset.univ : Finset (Block n)).erase ∅ := by
    ext B
    simp [mem_bricksAt, isBrick_parity_iff, Finset.nonempty_iff_ne_empty]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

/-- `Nbr(PARITY_n) = 2 ^ n - 1`. -/
theorem brickNumber_parity (n : ℕ) : brickNumber (parity n) = 2 ^ n - 1 := by
  rw [brickNumber_eq_sup]
  refine le_antisymm (Finset.sup_le fun x _ => (brickNumberAt_parity x).le) ?_
  have hx : (fun _ : Fin n => false) ∈ (Finset.univ : Finset (BitString n)) := Finset.mem_univ _
  calc 2 ^ n - 1 = brickNumberAt (parity n) (fun _ => false) := (brickNumberAt_parity _).symm
    _ ≤ Finset.univ.sup (brickNumberAt (parity n)) := Finset.le_sup hx

/-- `Nbr_ℓ(PARITY_n, x) = ∑ k ∈ Icc 1 ℓ, n.choose k`. -/
theorem brickNumberLeAt_parity (x : BitString n) (ℓ : ℕ) :
    brickNumberLeAt (parity n) x ℓ = ∑ k ∈ Finset.Icc 1 ℓ, n.choose k := by
  rw [brickNumberLeAt_eq_card]
  have heq : bricksLeAt (parity n) x ℓ =
      (Finset.Icc 1 ℓ).biUnion fun k => (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext B
    simp only [mem_bricksLeAt, isBrick_parity_iff, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨hne, hle⟩
      exact ⟨B.card, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne), hle⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hkℓ⟩, hcard⟩
      refine ⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega)), by omega⟩
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun B h₁ h₂ => hne ?_
    rw [← (Finset.mem_powersetCard.mp h₁).2, (Finset.mem_powersetCard.mp h₂).2]

/-- **Observation 18**: If `f` is monotone and `x ≤ y ≤ z` with `f x = f z`, then `f y = f x`. -/
theorem monotone_eq_of_le_of_le_of_eq {f : BooleanFunction n} (hf : Monotone f)
    {x y z : BitString n} (hxy : x ≤ y) (hyz : y ≤ z) (hxz : f x = f z) : f y = f x :=
  le_antisymm (hxz ▸ hf hyz) (hf hxy)

/-- **Claim 19**: For a monotone Boolean function `f`, every brick `B` at `x` is monochromatic in
`x`: either every bit in `B` is `false` at `x`, or every bit in `B` is `true` at `x`. -/
theorem isBrick_subset_zero_or_one_of_monotone {f : BooleanFunction n} (hf : Monotone f)
    {x : BitString n} {B : Block n} (hB : IsBrick f x B) :
    (∀ i ∈ B, x i = false) ∨ (∀ i ∈ B, x i = true) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨i, hiB, hxi⟩, ⟨j, hjB, hxj⟩⟩ := hnot
  have hxi' : x i = true := by cases h : x i <;> simp_all
  have hxj' : x j = false := by cases h : x j <;> simp_all
  have hle₁ : flipBlock (B.erase j) x ≤ flipBlock B x := fun k => by
    by_cases hkj : k = j
    · subst hkj
      simp [flipBlock, hjB, hxj']
    · by_cases hkB : k ∈ B <;> simp [flipBlock, hkj, hkB]
  have hle₂ : flipBlock B x ≤ flipBlock (B.erase i) x := fun k => by
    by_cases hki : k = i
    · subst hki
      simp [flipBlock, hiB, hxi']
    · by_cases hkB : k ∈ B <;> simp [flipBlock, hki, hkB]
  have hnej : f (flipBlock B x) ≠ f (flipBlock (B.erase j) x) := hB.ne_erase hjB
  have hnei : f (flipBlock B x) ≠ f (flipBlock (B.erase i) x) := hB.ne_erase hiB
  have heq : f (flipBlock (B.erase j) x) = f (flipBlock (B.erase i) x) := by
    cases h1 : f (flipBlock B x) <;>
    cases h2 : f (flipBlock (B.erase j) x) <;>
    cases h3 : f (flipBlock (B.erase i) x) <;> simp_all
  exact hnej (monotone_eq_of_le_of_le_of_eq hf hle₁ hle₂ heq)

/-- **Lemma 17 (block-level equivalence)**: For a monotone Boolean function `f`, a block `B` is a
brick for `f` at `x` iff it is a minimal sensitive block for `f` at `x`. -/
theorem isBrick_iff_isMinimalSensitiveBlock_of_monotone {f : BooleanFunction n} (hf : Monotone f)
    {x : BitString n} {B : Block n} :
    IsBrick f x B ↔ IsMinimalSensitiveBlock f x B := by
  constructor
  · intro hB
    rcases isBrick_subset_zero_or_one_of_monotone hf hB with hzero | hone
    · obtain ⟨i₀, hi₀⟩ := hB.nonempty
      have hle_i₀ : flipBlock (B.erase i₀) x ≤ flipBlock B x := fun k => by
        by_cases hk : k = i₀
        · subst hk; simp [flipBlock, hi₀, hzero k hi₀]
        · by_cases hkB : k ∈ B <;> simp [flipBlock, hk, hkB]
      have hx_le_i₀ : x ≤ flipBlock (B.erase i₀) x := fun k => by
        by_cases hk : k ∈ B.erase i₀
        · have hkB : k ∈ B := Finset.mem_of_mem_erase hk
          simp [flipBlock, hk, hzero k hkB]
        · simp [flipBlock, hk]
      have hne_i₀ := hB.ne_erase hi₀
      have hfx : f x = false ∧ f (flipBlock B x) = true := by
        have h1 : f (flipBlock (B.erase i₀) x) ≤ f (flipBlock B x) := hf hle_i₀
        have h2 : f x ≤ f (flipBlock (B.erase i₀) x) := hf hx_le_i₀
        cases ha : f x <;> cases hb : f (flipBlock (B.erase i₀) x) <;>
          cases hc : f (flipBlock B x) <;> simp_all [Bool.le_iff_imp]
      refine ⟨by rw [isSensitiveBlock_iff, hfx.1, hfx.2]; decide, fun C hCB hCsens => ?_⟩
      obtain ⟨j, hjB, hjC⟩ := Finset.exists_of_ssubset hCB
      have hCsub : C ⊆ B.erase j := fun k hk =>
        Finset.mem_erase.mpr ⟨fun hkj => hjC (hkj ▸ hk), hCB.subset hk⟩
      have hCj : flipBlock C x ≤ flipBlock (B.erase j) x := fun k => by
        by_cases hkC : k ∈ C
        · simp [flipBlock, hkC, hCsub hkC]
        · by_cases hkj : k ∈ B.erase j
          · simp [flipBlock, hkC, hkj, hzero k (Finset.mem_of_mem_erase hkj)]
          · simp [flipBlock, hkC, hkj]
      have hfj : f (flipBlock (B.erase j) x) = false := by
        have := hB.ne_erase hjB
        rw [hfx.2] at this
        cases h : f (flipBlock (B.erase j) x) <;> simp_all
      have hfC : f (flipBlock C x) = false := by
        have h2 : f (flipBlock C x) ≤ f (flipBlock (B.erase j) x) := hf hCj
        rw [hfj] at h2
        exact le_antisymm h2 (Bool.false_le _)
      exact hCsens (hfC.trans hfx.1.symm)
    · obtain ⟨i₀, hi₀⟩ := hB.nonempty
      have hle_i₀ : flipBlock B x ≤ flipBlock (B.erase i₀) x := fun k => by
        by_cases hk : k = i₀
        · subst hk; simp [flipBlock, hi₀, hone k hi₀]
        · by_cases hkB : k ∈ B <;> simp [flipBlock, hk, hkB]
      have hi₀_le_x : flipBlock (B.erase i₀) x ≤ x := fun k => by
        by_cases hk : k ∈ B.erase i₀
        · have hkB : k ∈ B := Finset.mem_of_mem_erase hk
          simp [flipBlock, hk, hone k hkB]
        · simp [flipBlock, hk]
      have hne_i₀ := hB.ne_erase hi₀
      have hfx : f x = true ∧ f (flipBlock B x) = false := by
        have h1 : f (flipBlock B x) ≤ f (flipBlock (B.erase i₀) x) := hf hle_i₀
        have h2 : f (flipBlock (B.erase i₀) x) ≤ f x := hf hi₀_le_x
        cases ha : f x <;> cases hb : f (flipBlock (B.erase i₀) x) <;>
          cases hc : f (flipBlock B x) <;> simp_all [Bool.le_iff_imp]
      refine ⟨by rw [isSensitiveBlock_iff, hfx.1, hfx.2]; decide, fun C hCB hCsens => ?_⟩
      obtain ⟨j, hjB, hjC⟩ := Finset.exists_of_ssubset hCB
      have hCsub : C ⊆ B.erase j := fun k hk =>
        Finset.mem_erase.mpr ⟨fun hkj => hjC (hkj ▸ hk), hCB.subset hk⟩
      have hjC' : flipBlock (B.erase j) x ≤ flipBlock C x := fun k => by
        by_cases hkC : k ∈ C
        · simp [flipBlock, hkC, hCsub hkC]
        · by_cases hkj : k ∈ B.erase j
          · simp [flipBlock, hkC, hkj, hone k (Finset.mem_of_mem_erase hkj)]
          · simp [flipBlock, hkC, hkj]
      have hfj : f (flipBlock (B.erase j) x) = true := by
        have := hB.ne_erase hjB
        rw [hfx.2] at this
        cases h : f (flipBlock (B.erase j) x) <;> simp_all
      have hfC : f (flipBlock C x) = true := by
        have h1 : f (flipBlock (B.erase j) x) ≤ f (flipBlock C x) := hf hjC'
        rw [hfj] at h1
        exact le_antisymm (Bool.le_true _) h1
      exact hCsens (hfC.trans hfx.1.symm)
  · exact IsMinimalSensitiveBlock.isBrick

/-- **Lemma 17**: For a monotone Boolean function `f`, `Nbr(f, x) = Nbs(f, x)`. -/
theorem brickNumberAt_eq_blockNumberAt_of_monotone {f : BooleanFunction n} (hf : Monotone f)
    (x : BitString n) : brickNumberAt f x = blockNumberAt f x := by
  rw [brickNumberAt_eq_card, blockNumberAt_eq_card]
  congr 1; ext B
  rw [mem_bricksAt, mem_minimalSensitiveBlocks]
  exact isBrick_iff_isMinimalSensitiveBlock_of_monotone hf

/-- **Lemma 17 (`ℓ`-bounded form)**: For a monotone Boolean function `f`,
`Nbr_ℓ(f, x) = Nbs_ℓ(f, x)`. -/
theorem brickNumberLeAt_eq_blockNumberLeAt_of_monotone {f : BooleanFunction n} (hf : Monotone f)
    (x : BitString n) (ℓ : ℕ) : brickNumberLeAt f x ℓ = blockNumberLeAt f x ℓ := by
  rw [brickNumberLeAt_eq_card, blockNumberLeAt_eq_card]
  congr 1; ext B
  rw [mem_bricksLeAt, mem_minimalSensitiveBlocksLe]
  exact and_congr_left fun _ => isBrick_iff_isMinimalSensitiveBlock_of_monotone hf

/-- **Lemma 17 (global form)**: For a monotone Boolean function `f`, `Nbr(f) = Nbs(f)`. -/
theorem brickNumber_eq_blockNumber_of_monotone {f : BooleanFunction n} (hf : Monotone f) :
    brickNumber f = blockNumber f := by
  rw [brickNumber_eq_sup, blockNumber_eq_sup]
  exact Finset.sup_congr rfl fun x _ => brickNumberAt_eq_blockNumberAt_of_monotone hf x

/-- **Lemma 17 (global `ℓ`-bounded form)**: For a monotone Boolean function `f`,
`Nbr_ℓ(f) = Nbs_ℓ(f)`. -/
theorem brickNumberLe_eq_blockNumberLe_of_monotone {f : BooleanFunction n} (hf : Monotone f)
    (ℓ : ℕ) : brickNumberLe f ℓ = blockNumberLe f ℓ := by
  rw [brickNumberLe_eq_sup, blockNumberLe_eq_sup]
  exact Finset.sup_congr rfl fun x _ => brickNumberLeAt_eq_blockNumberLeAt_of_monotone hf x ℓ

/-! ## Section 5: Tightness — threshold functions and disjoint CNF -/

/-- Flipping a block `S` of `false` coordinates increases weight by `S.card`. -/
private theorem weight_flipBlock_of_false {x : BitString n} {S : Block n}
    (hS : ∀ i ∈ S, x i = false) :
    weight (flipBlock S x) = weight x + S.card := by
  unfold weight
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => x i = true) S :=
    Finset.disjoint_left.mpr fun i h1 h2 => by
      have ht := (Finset.mem_filter.mp h1).2
      have hf := hS i h2
      simp_all
  have heq : (Finset.univ.filter fun i : Fin n => flipBlock S x i = true) =
      (Finset.univ.filter fun i : Fin n => x i = true) ∪ S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hi : i ∈ S
    · simp [flipBlock, hi, hS i hi]
    · simp [flipBlock, hi]
  rw [heq, Finset.card_union_of_disjoint hdisj]

/-- Flipping a block `S` of `true` coordinates decreases weight by `S.card`. -/
private theorem weight_flipBlock_of_true {x : BitString n} {S : Block n}
    (hS : ∀ i ∈ S, x i = true) :
    weight (flipBlock S x) = weight x - S.card := by
  unfold weight
  have hsub : S ⊆ Finset.univ.filter fun i : Fin n => x i = true := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS i hi⟩
  have heq : (Finset.univ.filter fun i : Fin n => flipBlock S x i = true) =
      (Finset.univ.filter fun i : Fin n => x i = true) \ S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hi : i ∈ S
    · simp [flipBlock, hi, hS i hi]
    · simp [flipBlock, hi]
  rw [heq, Finset.card_sdiff_of_subset hsub]

/-- **Section 5 (Threshold, below `t`)**: For `x` with `weight x < t` and `t - weight x ≤ ℓ`,
`Nbr_ℓ(Threshold_t^n, x) ≥ (n - weight x).choose (t - weight x)`. -/
theorem brickNumberLeAt_threshold_ge_of_lt {t ℓ : ℕ} {x : BitString n}
    (hlt : weight x < t) (hℓ : t - weight x ≤ ℓ) :
    (n - weight x).choose (t - weight x) ≤ brickNumberLeAt (threshold n t) x ℓ := by
  set Z : Finset (Fin n) := Finset.univ.filter fun i => x i = false
  have hZcard : Z.card = n - weight x := by
    rw [card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin]
  have hsub : Z.powersetCard (t - weight x) ⊆ bricksLeAt (threshold n t) x ℓ := by
    intro S hS
    obtain ⟨hSZ, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hzero : ∀ i ∈ S, x i = false := fun i hi => (Finset.mem_filter.mp (hSZ hi)).2
    refine mem_bricksLeAt.mpr ⟨isBrick_iff.mpr ⟨?_, fun i hi => ?_⟩, hScard.le.trans hℓ⟩
    · exact Finset.card_pos.mp (by omega)
    · have h1 : weight (flipBlock S x) = t := by
        rw [weight_flipBlock_of_false hzero, hScard]; omega
      have h2 : weight (flipBlock (S.erase i) x) = t - 1 := by
        rw [weight_flipBlock_of_false (fun j hj => hzero j (Finset.mem_of_mem_erase hj)),
          Finset.card_erase_of_mem hi, hScard]
        omega
      rw [threshold_apply, threshold_apply, h1, h2]
      have hnot : ¬ t ≤ t - 1 := by omega
      simp [hnot]
  rw [brickNumberLeAt_eq_card, ← hZcard, ← Finset.card_powersetCard]
  exact Finset.card_le_card hsub

/-- **Section 5 (Threshold, at or above `t`)**: For `x` with `1 ≤ t ≤ weight x` and
`weight x - t + 1 ≤ ℓ`, `Nbr_ℓ(Threshold_t^n, x) ≥ (weight x).choose (weight x - t + 1)`. -/
theorem brickNumberLeAt_threshold_ge_of_ge {t ℓ : ℕ} {x : BitString n}
    (ht : 1 ≤ t) (hge : t ≤ weight x) (hℓ : weight x - t + 1 ≤ ℓ) :
    (weight x).choose (weight x - t + 1) ≤ brickNumberLeAt (threshold n t) x ℓ := by
  set O : Finset (Fin n) := Finset.univ.filter fun i => x i = true
  have hOcard : O.card = weight x := rfl
  have hsub : O.powersetCard (weight x - t + 1) ⊆ bricksLeAt (threshold n t) x ℓ := by
    intro S hS
    obtain ⟨hSO, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hone : ∀ i ∈ S, x i = true := fun i hi => (Finset.mem_filter.mp (hSO hi)).2
    refine mem_bricksLeAt.mpr ⟨isBrick_iff.mpr ⟨?_, fun i hi => ?_⟩, hScard.le.trans hℓ⟩
    · exact Finset.card_pos.mp (by omega)
    · have h1 : weight (flipBlock S x) = t - 1 := by
        rw [weight_flipBlock_of_true hone, hScard]; omega
      have h2 : weight (flipBlock (S.erase i) x) = t := by
        rw [weight_flipBlock_of_true (fun j hj => hone j (Finset.mem_of_mem_erase hj)),
          Finset.card_erase_of_mem hi, hScard]
        omega
      rw [threshold_apply, threshold_apply, h1, h2]
      have hlt' : ¬ t ≤ t - 1 := by omega
      simp [hlt']
  rw [brickNumberLeAt_eq_card, ← hOcard, ← Finset.card_powersetCard]
  exact Finset.card_le_card hsub

/-- Existence of a bit string of any specified weight `k ≤ n`. -/
private theorem exists_bitString_weight_eq {k : ℕ} (hk : k ≤ n) :
    ∃ x : BitString n, weight x = k := by
  refine ⟨fun i : Fin n => decide (i.1 < k), ?_⟩
  unfold weight
  have hcard : (Finset.univ.filter fun i : Fin n => decide (i.1 < k) = true).card = k := by
    have hbij : (Finset.univ.filter fun i : Fin n => decide (i.1 < k) = true).card =
        (Finset.range k).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ heq; exact Fin.ext heq
      · intro m hm
        have hmk : m < k := Finset.mem_range.mp hm
        refine ⟨⟨m, hmk.trans_le hk⟩, ?_, rfl⟩
        simp [hmk]
    rw [hbij, Finset.card_range]
  exact hcard

/-- **Section 5 (Threshold lower bound)**: For `1 ≤ ℓ`, `ℓ ≤ t`, and `t + ℓ - 1 ≤ n`,
`max ((t + ℓ - 1).choose ℓ) ((n - t + ℓ).choose ℓ) ≤ Nbr_ℓ(Threshold_t^n)` (and the same holds
for `Nbs_ℓ` since threshold functions are monotone). -/
theorem brickNumberLe_threshold_ge {t ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓt : ℓ ≤ t) (htn : t + ℓ - 1 ≤ n) :
    max ((t + ℓ - 1).choose ℓ) ((n - t + ℓ).choose ℓ) ≤ brickNumberLe (threshold n t) ℓ := by
  refine max_le ?_ ?_
  · obtain ⟨x, hx⟩ := exists_bitString_weight_eq (n := n) (k := t + ℓ - 1) htn
    have h1 := brickNumberLeAt_threshold_ge_of_ge (n := n) (t := t) (ℓ := ℓ) (x := x)
      (by omega) (by omega) (by omega)
    rw [hx, show t + ℓ - 1 - t + 1 = ℓ by omega] at h1
    exact h1.trans (brickNumberLeAt_le_brickNumberLe _ x ℓ)
  · obtain ⟨x, hx⟩ := exists_bitString_weight_eq (n := n) (k := t - ℓ) (by omega)
    have h1 := brickNumberLeAt_threshold_ge_of_lt (n := n) (t := t) (ℓ := ℓ) (x := x)
      (by omega) (by omega)
    rw [hx, show n - (t - ℓ) = n - t + ℓ by omega, show t - (t - ℓ) = ℓ by omega] at h1
    exact h1.trans (brickNumberLeAt_le_brickNumberLe _ x ℓ)

/-- The monotone `s`-clause, `w`-width disjoint CNF on `s * w` variables (Section 5):
`f(x) = ⋀_{a : Fin s} ⋁_{b : Fin w} x_{a, b}`. -/
def tribesCNF (w s : ℕ) : BooleanFunction (s * w) :=
  fun x => decide (∀ a : Fin s, ∃ b : Fin w, x (finProdFinEquiv (a, b)) = true)

/-- `tribesCNF w s` is monotone. -/
theorem monotone_tribesCNF (w s : ℕ) : Monotone (tribesCNF w s) := by
  intro x y hxy
  unfold tribesCNF
  refine Bool.le_iff_imp.mpr fun hx => ?_
  rw [decide_eq_true_eq] at hx ⊢
  intro a
  obtain ⟨b, hb⟩ := hx a
  exact ⟨b, le_antisymm (Bool.le_true _) (hb ▸ hxy (finProdFinEquiv (a, b)))⟩

/-- Sensitivity of `tribesCNF w s` is `max w s` for `1 ≤ w` and `1 ≤ s`. -/
theorem sensitivity_tribesCNF {w s : ℕ} (hw : 1 ≤ w) (hs : 1 ≤ s) :
    sensitivity (tribesCNF w s) = max w s := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ => ?_
    by_cases hfx : tribesCNF w s x = true
    · have hclauses : ∀ a : Fin s, ∃ b : Fin w, x (finProdFinEquiv (a, b)) = true :=
        of_decide_eq_true hfx
      have hcard : (sensitiveCoords (tribesCNF w s) x).card ≤ s := by
        have hinj : Set.InjOn (fun i : Fin (s * w) => (finProdFinEquiv.symm i).1)
            (sensitiveCoords (tribesCNF w s) x : Set (Fin (s * w))) := by
          intro i₁ h₁ i₂ h₂ heq
          dsimp only at heq
          have hs₁ := mem_sensitiveCoords.mp (Finset.mem_coe.mp h₁)
          have hs₂ := mem_sensitiveCoords.mp (Finset.mem_coe.mp h₂)
          by_contra hne
          have htrue : ∀ i, IsSensitiveCoord (tribesCNF w s) x i → x i = true := fun i hsi => by
            by_contra hf
            have hxf : x i = false := Bool.eq_false_iff.mpr hf
            have hle : x ≤ Function.update x i (!x i) := fun j => by
              by_cases hj : j = i
              · subst hj; simp [hxf]
              · simp [hj]
            have hmon := monotone_tribesCNF w s hle
            rw [hfx] at hmon
            exact hsi ((le_antisymm (Bool.le_true _) hmon).trans hfx.symm)
          have ht₂ := htrue i₂ hs₂
          have hf1 : tribesCNF w s (Function.update x i₁ (!x i₁)) = true := by
            unfold tribesCNF
            rw [decide_eq_true_eq]
            intro a
            by_cases ha : a = (finProdFinEquiv.symm i₁).1
            · refine ⟨(finProdFinEquiv.symm i₂).2, ?_⟩
              have hpair : finProdFinEquiv (a, (finProdFinEquiv.symm i₂).2) = i₂ := by
                rw [ha, heq, Prod.mk.eta, Equiv.apply_symm_apply]
              rw [hpair, Function.update_of_ne (Ne.symm hne), ht₂]
            · obtain ⟨b, hb⟩ := hclauses a
              refine ⟨b, ?_⟩
              have hne' : finProdFinEquiv (a, b) ≠ i₁ := fun h => by
                apply ha
                have hsym := congrArg (fun z => (finProdFinEquiv.symm z).1) h
                rw [Equiv.symm_apply_apply] at hsym
                exact hsym
              rw [Function.update_of_ne hne', hb]
          exact hs₁ (hf1.trans hfx.symm)
        calc (sensitiveCoords (tribesCNF w s) x).card
            = ((sensitiveCoords (tribesCNF w s) x).image
                fun i => (finProdFinEquiv.symm i).1).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = s := by simp
      exact hcard.trans (le_max_right w s)
    · have hnot : ¬ ∀ a : Fin s, ∃ b : Fin w, x (finProdFinEquiv (a, b)) = true := by
        unfold tribesCNF at hfx; simpa using hfx
      push Not at hnot
      obtain ⟨a₀, ha₀⟩ := hnot
      have hsub : sensitiveCoords (tribesCNF w s) x ⊆
          Finset.univ.image fun b : Fin w => finProdFinEquiv (a₀, b) := by
        intro i hi
        have hsi := mem_sensitiveCoords.mp hi
        have hfx' : tribesCNF w s x = false := Bool.eq_false_iff.mpr hfx
        have hftrue : tribesCNF w s (Function.update x i (!x i)) = true := by
          rw [isSensitiveCoord_iff, hfx'] at hsi
          cases h : tribesCNF w s (Function.update x i (!x i)) <;> simp_all
        have hcl := of_decide_eq_true hftrue a₀
        obtain ⟨b, hb⟩ := hcl
        have hi_eq : finProdFinEquiv (a₀, b) = i := by
          by_contra hne
          rw [Function.update_of_ne hne] at hb
          exact ha₀ b hb
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hi_eq⟩
      have hcard : (sensitiveCoords (tribesCNF w s) x).card ≤ w := by
        calc (sensitiveCoords (tribesCNF w s) x).card
            ≤ (Finset.univ.image fun b : Fin w => finProdFinEquiv (a₀, b)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin w)).card := Finset.card_image_le
          _ = w := by simp
      exact hcard.trans (le_max_left w s)
  · refine max_le ?_ ?_
    · let x : BitString (s * w) := fun i => decide ((finProdFinEquiv.symm i).1.1 ≠ 0)
      have hx_apply : ∀ a b, x (finProdFinEquiv (a, b)) = decide (a.1 ≠ 0) := fun a b => by
        dsimp only [x]; rw [Equiv.symm_apply_apply]
      have hfx : tribesCNF w s x = false := by
        unfold tribesCNF
        rw [decide_eq_false_iff_not]
        intro h
        obtain ⟨b, hb⟩ := h ⟨0, hs⟩
        rw [hx_apply] at hb
        simp at hb
      have hsub : Finset.univ.image (fun b : Fin w => finProdFinEquiv (⟨0, hs⟩, b)) ⊆
          sensitiveCoords (tribesCNF w s) x := by
        intro i hi
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hi
        rw [mem_sensitiveCoords, isSensitiveCoord_iff, hfx]
        suffices h : tribesCNF w s
            (Function.update x (finProdFinEquiv (⟨0, hs⟩, b)) (!x (finProdFinEquiv (⟨0, hs⟩, b)))) =
            true by rw [h]; decide
        unfold tribesCNF
        rw [decide_eq_true_eq]
        intro a
        by_cases ha : a.1 = 0
        · refine ⟨b, ?_⟩
          have ha0 : a = ⟨0, hs⟩ := Fin.ext ha
          subst ha0
          rw [Function.update_self, hx_apply]
          simp
        · refine ⟨⟨0, hw⟩, ?_⟩
          have hne : finProdFinEquiv (a, ⟨0, hw⟩) ≠ finProdFinEquiv (⟨0, hs⟩, b) := fun h => by
            have hsym := congrArg (fun z => (finProdFinEquiv.symm z).1.1) h
            rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hsym
            exact ha hsym
          rw [Function.update_of_ne hne, hx_apply]
          simp [ha]
      have hcard : w ≤ sensitivityAt (tribesCNF w s) x := by
        calc w = (Finset.univ.image fun b : Fin w => finProdFinEquiv (⟨0, hs⟩, b)).card := by
              rw [Finset.card_image_of_injective _ (fun b₁ b₂ h => by
                have := finProdFinEquiv.injective h; exact (Prod.mk.inj this).2)]
              simp
          _ ≤ (sensitiveCoords (tribesCNF w s) x).card := Finset.card_le_card hsub
      exact hcard.trans (sensitivityAt_le_sensitivity _ x)
    · let x : BitString (s * w) := fun i => decide ((finProdFinEquiv.symm i).2.1 = 0)
      have hx_apply : ∀ a b, x (finProdFinEquiv (a, b)) = decide (b.1 = 0) := fun a b => by
        dsimp only [x]; rw [Equiv.symm_apply_apply]
      have hfx : tribesCNF w s x = true := by
        unfold tribesCNF
        rw [decide_eq_true_eq]
        intro a
        exact ⟨⟨0, hw⟩, by rw [hx_apply]; simp⟩
      have hsub : Finset.univ.image (fun a : Fin s => finProdFinEquiv (a, ⟨0, hw⟩)) ⊆
          sensitiveCoords (tribesCNF w s) x := by
        intro i hi
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
        rw [mem_sensitiveCoords, isSensitiveCoord_iff, hfx]
        suffices h : tribesCNF w s
            (Function.update x (finProdFinEquiv (a, ⟨0, hw⟩)) (!x (finProdFinEquiv (a, ⟨0, hw⟩)))) =
            false by rw [h]; decide
        unfold tribesCNF
        rw [decide_eq_false_iff_not]
        intro h
        obtain ⟨b, hb⟩ := h a
        by_cases hb0 : b.1 = 0
        · have hb' : b = ⟨0, hw⟩ := Fin.ext hb0
          subst hb'
          rw [Function.update_self, hx_apply] at hb
          simp at hb
        · have hne : finProdFinEquiv (a, b) ≠ finProdFinEquiv (a, ⟨0, hw⟩) := fun heq => by
            have := finProdFinEquiv.injective heq
            exact hb0 (congrArg (fun z : Fin w => z.1) (Prod.mk.inj this).2)
          rw [Function.update_of_ne hne, hx_apply] at hb
          simp [hb0] at hb
      have hcard : s ≤ sensitivityAt (tribesCNF w s) x := by
        calc s = (Finset.univ.image fun a : Fin s => finProdFinEquiv (a, ⟨0, hw⟩)).card := by
              rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => by
                have := finProdFinEquiv.injective h; exact (Prod.mk.inj this).1)]
              simp
          _ ≤ (sensitiveCoords (tribesCNF w s) x).card := Finset.card_le_card hsub
      exact hcard.trans (sensitivityAt_le_sensitivity _ x)

/-- **Section 5 (CNF lower bound on `ℓ`-block number)**: For `1 ≤ w` and `1 ≤ ℓ ≤ s`,
`w ^ ℓ ≤ Nbs_ℓ(tribesCNF w s)`. In particular, setting `w = s` gives `s(f) = s` and
`Nbs_ℓ(f) ≥ s ^ ℓ`. -/
theorem blockNumberLe_tribesCNF_ge {w s ℓ : ℕ} (hw : 1 ≤ w) (hℓ1 : 1 ≤ ℓ) (hℓs : ℓ ≤ s) :
    w ^ ℓ ≤ blockNumberLe (tribesCNF w s) ℓ := by
  let x : BitString (s * w) := fun i => decide (ℓ ≤ (finProdFinEquiv.symm i).1.1)
  have hx_apply : ∀ a b, x (finProdFinEquiv (a, b)) = decide (ℓ ≤ a.1) := fun a b => by
    dsimp only [x]; rw [Equiv.symm_apply_apply]
  let mkBlock : (Fin ℓ → Fin w) → Block (s * w) := fun φ =>
    Finset.univ.image fun a : Fin ℓ => finProdFinEquiv (⟨a.1, by omega⟩, φ a)
  have hcard_mk : ∀ φ : Fin ℓ → Fin w, (mkBlock φ).card = ℓ := fun φ => by
    unfold mkBlock
    rw [Finset.card_image_of_injective _ (fun a₁ a₂ h => by
      have h1 := congrArg (fun p : Fin s × Fin w => p.1.1) (finProdFinEquiv.injective h)
      exact Fin.ext h1)]
    simp
  have hinj_mk : Function.Injective mkBlock := by
    intro φ₁ φ₂ heq
    funext a
    have hmem : finProdFinEquiv (⟨a.1, by omega⟩, φ₁ a) ∈ mkBlock φ₂ := by
      rw [← heq]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    obtain ⟨a', _, ha'⟩ := Finset.mem_image.mp hmem
    have hpair := finProdFinEquiv.injective ha'
    have ha_eq : a' = a := Fin.ext (congrArg (fun z : Fin s => z.1) (Prod.mk.inj hpair).1)
    subst ha_eq
    exact (Prod.mk.inj hpair).2.symm
  have hmem_msb : ∀ φ : Fin ℓ → Fin w,
      mkBlock φ ∈ minimalSensitiveBlocksLe (tribesCNF w s) x ℓ := by
    intro φ
    rw [mem_minimalSensitiveBlocksLe]
    refine ⟨?_, (hcard_mk φ).le⟩
    rw [← isBrick_iff_isMinimalSensitiveBlock_of_monotone (monotone_tribesCNF w s), isBrick_iff]
    refine ⟨Finset.card_pos.mp (by rw [hcard_mk]; omega), fun i hi => ?_⟩
    obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hi
    have hf1 : tribesCNF w s (flipBlock (mkBlock φ) x) = true := by
      unfold tribesCNF
      rw [decide_eq_true_eq]
      intro a
      by_cases ha : a.1 < ℓ
      · refine ⟨φ ⟨a.1, ha⟩, ?_⟩
        have hmem : finProdFinEquiv (a, φ ⟨a.1, ha⟩) ∈ mkBlock φ :=
          Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, by congr 1⟩
        rw [flipBlock_apply_of_mem hmem, hx_apply]
        simp [Nat.not_le.mpr ha]
      · refine ⟨⟨0, hw⟩, ?_⟩
        have hnot : finProdFinEquiv (a, ⟨0, hw⟩) ∉ mkBlock φ := by
          intro hmem
          obtain ⟨a', _, ha'⟩ := Finset.mem_image.mp hmem
          have h1 := congrArg (fun p : Fin s × Fin w => p.1.1) (finProdFinEquiv.injective ha')
          exact ha (h1 ▸ a'.2)
        rw [flipBlock_apply_of_notMem hnot, hx_apply]
        simp [Nat.le_of_not_lt ha]
    have hf2 : tribesCNF w s (flipBlock ((mkBlock φ).erase
        (finProdFinEquiv (⟨a₀.1, by omega⟩, φ a₀))) x) = false := by
      unfold tribesCNF
      rw [decide_eq_false_iff_not]
      intro h
      obtain ⟨b, hb⟩ := h ⟨a₀.1, by omega⟩
      have hnot : finProdFinEquiv (⟨a₀.1, by omega⟩, b) ∉
          (mkBlock φ).erase (finProdFinEquiv (⟨a₀.1, by omega⟩, φ a₀)) := by
        intro hmem
        obtain ⟨hne, hmem'⟩ := Finset.mem_erase.mp hmem
        obtain ⟨a', _, ha'⟩ := Finset.mem_image.mp hmem'
        have hpair := finProdFinEquiv.injective ha'
        have ha_eq : a' = a₀ := Fin.ext (congrArg (fun z : Fin s => z.1) (Prod.mk.inj hpair).1)
        subst ha_eq
        exact hne ha'.symm
      rw [flipBlock_apply_of_notMem hnot, hx_apply] at hb
      simp [Nat.not_le.mpr a₀.2] at hb
    rw [hf1, hf2]; decide
  have hle_at : w ^ ℓ ≤ blockNumberLeAt (tribesCNF w s) x ℓ := by
    rw [blockNumberLeAt_eq_card]
    calc w ^ ℓ = Fintype.card (Fin ℓ → Fin w) := by simp
      _ = (Finset.univ.image mkBlock).card := by
          rw [Finset.card_image_of_injective _ hinj_mk, Finset.card_univ]
      _ ≤ (minimalSensitiveBlocksLe (tribesCNF w s) x ℓ).card :=
          Finset.card_le_card fun B hB => by
            obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hB
            exact hmem_msb φ
  exact hle_at.trans (blockNumberLeAt_le_blockNumberLe _ x ℓ)

/-- **Section 5 (CNF lower bound on total block number)**: For `1 ≤ s`,
`s(tribesCNF s s) = s` and `s ^ s ≤ Nbs(tribesCNF s s)`. -/
theorem blockNumber_tribesCNF_ge {s : ℕ} (hs : 1 ≤ s) :
    s ^ s ≤ blockNumber (tribesCNF s s) := by
  rw [blockNumber_eq_blockNumberLe_sensitivity, sensitivity_tribesCNF hs hs, max_self]
  exact blockNumberLe_tribesCNF_ge hs hs le_rfl

end Papers.lipics_mfcs_2026_61
