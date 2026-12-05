module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani, "On The Number of
   Irreducible FAT Colorings", arXiv:2606.22374, https://arxiv.org/abs/2606.22374v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2606_22374.Coarsening
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Irreducible FAT Colorings of Complete Graphs and the Six-Cycle

This module formalizes the `s = 1` and `s = 2` cases in Section 3 of Saeed Shaebani, *On The
Number of Irreducible FAT Colorings* (`arXiv:2606.22374`), classifying all irreducible Fair and
Tolerant (FAT) colorings of complete graphs `K_n` (`n > 1`) and of the six-cycle `C_6`.

## Main declarations

* `Papers.arxiv_2606_22374.isFatColoringWith_completeGraph_singletonPartition`,
  `isIrreducibleFatColoring_completeGraph_iff`, `ncard_irreducibleFatColorings_completeGraph`,
  `ncard_irreducibleFatColorings_completeGraph_fin`: unique irreducible FAT coloring of `K_n`.
* `Papers.arxiv_2606_22374.c6Coloring1`, `c6Coloring2`, `c6Coloring3`,
  `isFatColoringWith_c6Coloring1`, `isFatColoringWith_c6Coloring2`,
  `isFatColoringWith_c6Coloring3`: the three explicit FAT colorings `φ₁, φ₂, φ₃` of `cycleGraph 6`.
* `Papers.arxiv_2606_22374.isFatColoring_cycleGraph_six_iff`,
  `isIrreducibleFatColoring_cycleGraph_six_iff`, `irreducibleFatColorings_cycleGraph_six`,
  `ncard_irreducibleFatColorings_cycleGraph_six`: complete classification showing `C_6` has
  precisely three FAT colorings and two irreducible FAT colorings.

## Source correspondence

* `Irreducible.tex`, Lines 192–198: `completeGraph` (`s = 1`).
* `Irreducible.tex`, Lines 200–288: `cycleGraph 6` (`s = 2`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_22374

open Finset SimpleGraph

/-! ### Case `s = 1`: complete graphs `K_n` (`n > 1`) -/

private theorem ncard_neighborSet_completeGraph {V : Type*} [Finite V] (v : V) :
    ((completeGraph V).neighborSet v).ncard = Nat.card V - 1 := by
  have heq : (completeGraph V).neighborSet v = Set.univ \ {v} := by ext w; simp [ne_comm]
  rw [heq, Set.ncard_sdiff (Set.subset_univ {v}), Set.ncard_univ, Set.ncard_singleton]

/-- On a complete graph `K_n` with `n = Nat.card V > 1`, the singleton partition `{{v} : v ∈ V}`
is a FAT coloring with parameters `α = 1 / (n - 1)` and `β = 0`. -/
theorem isFatColoringWith_completeGraph_singletonPartition {V : Type*} [Finite V]
    (hV : 1 < Nat.card V) :
    IsFatColoringWith (completeGraph V) (singletonPartition V)
      (1 / ((Nat.card V : ℝ) - 1)) 0 := by
  have h1le : (1 : ℝ) ≤ (Nat.card V : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ Nat.card V := by exact_mod_cast hV
    linarith
  have hpos : (0 : ℝ) < (Nat.card V : ℝ) - 1 := by linarith
  refine isFatColoringWith_iff.mpr
    ⟨div_nonneg zero_le_one hpos.le, div_le_one_of_le₀ h1le hpos.le, le_rfl, zero_le_one,
      fun v U hU ↦ ?_⟩
  obtain ⟨u, rfl⟩ := mem_parts_singletonPartition.mp hU
  refine ⟨fun hvu ↦ ?_, fun hvu ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hvu, edgeCount_singleton_of_not_adj (completeGraph V).irrefl]
    simp
  · have hadj : (completeGraph V).Adj v u := by
      simpa [completeGraph_eq_top] using fun h : v = u ↦ hvu (Set.mem_singleton_iff.mpr h)
    rw [edgeCount_singleton_of_adj hadj, ncard_neighborSet_completeGraph v,
      Nat.cast_sub hV.le, Nat.cast_one]
    exact (one_div_mul_cancel hpos.ne').symm

/-- On `completeGraph V` with `1 < Nat.card V`, `singletonPartition V` is a FAT `n`-coloring. -/
theorem isFatKColoring_completeGraph_singletonPartition {V : Type*} [Finite V]
    (hV : 1 < Nat.card V) :
    IsFatKColoring (completeGraph V) (Nat.card V) (singletonPartition V) :=
  isFatKColoring_iff.mpr ⟨card_parts_singletonPartition, _, _,
    isFatColoringWith_completeGraph_singletonPartition hV⟩

/-- On `completeGraph V` with `1 < Nat.card V`, `singletonPartition V` is irreducible. -/
theorem isIrreducibleFatColoring_completeGraph_singletonPartition {V : Type*} [Finite V]
    (hV : 1 < Nat.card V) :
    IsIrreducibleFatColoring (completeGraph V) (singletonPartition V) :=
  isIrreducibleFatColoring_iff.mpr
    ⟨(isFatColoringWith_completeGraph_singletonPartition hV).isFatColoring,
      fun Q _ hPQ ↦ hPQ.antisymm (coarsens_singletonPartition Q)⟩

/-- A partition `P` of `V` (`1 < Nat.card V`) is an irreducible FAT coloring of `completeGraph V`
if and only if `P = singletonPartition V`. -/
theorem isIrreducibleFatColoring_completeGraph_iff {V : Type*} [Finite V]
    (hV : 1 < Nat.card V) {P : Finpartition (Set.univ : Set V)} :
    IsIrreducibleFatColoring (completeGraph V) P ↔ P = singletonPartition V :=
  ⟨fun hP ↦ (isIrreducibleFatColoring_iff.mp hP).2 (singletonPartition V)
      (isFatColoringWith_completeGraph_singletonPartition hV).isFatColoring
      (coarsens_singletonPartition P),
    fun h ↦ h ▸ isIrreducibleFatColoring_completeGraph_singletonPartition hV⟩

/-- The set of irreducible FAT colorings of `completeGraph V` (`1 < Nat.card V`) is
`{singletonPartition V}`. -/
theorem irreducibleFatColorings_completeGraph {V : Type*} [Finite V] (hV : 1 < Nat.card V) :
    {P : Finpartition (Set.univ : Set V) |
      IsIrreducibleFatColoring (completeGraph V) P} = {singletonPartition V} := by
  ext P; simp [isIrreducibleFatColoring_completeGraph_iff hV]

/-- Every complete graph `K_n` with `n = Nat.card V > 1` possesses exactly `1` irreducible FAT
coloring. -/
theorem ncard_irreducibleFatColorings_completeGraph {V : Type*} [Finite V]
    (hV : 1 < Nat.card V) :
    {P : Finpartition (Set.univ : Set V) |
      IsIrreducibleFatColoring (completeGraph V) P}.ncard = 1 := by
  rw [irreducibleFatColorings_completeGraph hV, Set.ncard_singleton]

/-- Specialization to `Fin n`: for `1 < n`, `completeGraph (Fin n)` possesses `1` irreducible FAT
coloring. -/
theorem ncard_irreducibleFatColorings_completeGraph_fin {n : ℕ} (hn : 1 < n) :
    {P : Finpartition (Set.univ : Set (Fin n)) |
      IsIrreducibleFatColoring (completeGraph (Fin n)) P}.ncard = 1 :=
  ncard_irreducibleFatColorings_completeGraph (by simpa using hn)

/-! ### Case `s = 2`: the three explicit FAT colorings of `C_6` -/

/-- The `1`-class FAT coloring `φ₁` of `cycleGraph 6` with single color class `Set.univ`. -/
noncomputable def c6Coloring1 : Finpartition (Set.univ : Set (Fin 6)) := ⊤

theorem c6Coloring1_def : c6Coloring1 = (⊤ : Finpartition (Set.univ : Set (Fin 6))) := by rfl

/-- The `2`-class FAT coloring `φ₂` of `cycleGraph 6` with color classes `{0, 2, 4}` and
`{1, 3, 5}`. -/
noncomputable def c6Coloring2 : Finpartition (Set.univ : Set (Fin 6)) :=
  Finpartition.ofFibers (fun v : Fin 6 ↦ (⟨v.val % 2, by omega⟩ : Fin 2))

theorem c6Coloring2_def :
    c6Coloring2 = Finpartition.ofFibers (fun v : Fin 6 ↦ (⟨v.val % 2, by omega⟩ : Fin 2)) := by rfl

/-- The `3`-class FAT coloring `φ₃` of `cycleGraph 6` with color classes `{0, 3}`, `{1, 4}`, and
`{2, 5}`. -/
noncomputable def c6Coloring3 : Finpartition (Set.univ : Set (Fin 6)) :=
  Finpartition.ofFibers (fun v : Fin 6 ↦ (⟨v.val % 3, by omega⟩ : Fin 3))

theorem c6Coloring3_def :
    c6Coloring3 = Finpartition.ofFibers (fun v : Fin 6 ↦ (⟨v.val % 3, by omega⟩ : Fin 3)) := by rfl

theorem c6Coloring1_parts : c6Coloring1.parts = {Set.univ} := by
  classical
  exact c6Coloring1_def ▸ Finpartition.parts_top Set.univ_nonempty.ne_empty

@[simp]
theorem card_parts_c6Coloring1 : #c6Coloring1.parts = 1 := by
  rw [c6Coloring1_parts, Finset.card_singleton]

theorem mem_parts_c6Coloring2 {U : Set (Fin 6)} :
    U ∈ c6Coloring2.parts ↔ U = {0, 2, 4} ∨ U = {1, 3, 5} := by
  have hf0 : (fun v : Fin 6 ↦ (⟨v.val % 2, by omega⟩ : Fin 2)) ⁻¹' {0} = {0, 2, 4} := by
    ext x; fin_cases x <;> simp
  have hf1 : (fun v : Fin 6 ↦ (⟨v.val % 2, by omega⟩ : Fin 2)) ⁻¹' {1} = {1, 3, 5} := by
    ext x; fin_cases x <;> simp
  rw [c6Coloring2_def, Finpartition.mem_ofFibers_parts]
  exact ⟨fun ⟨v, hv⟩ ↦ by subst hv; fin_cases v <;> simp [hf0, hf1],
    by rintro (rfl | rfl); exacts [⟨0, hf0⟩, ⟨1, hf1⟩]⟩

theorem coe_c6Coloring2_parts :
    (c6Coloring2.parts : Set (Set (Fin 6))) =
      {({0, 2, 4} : Set (Fin 6)), ({1, 3, 5} : Set (Fin 6))} := by
  ext U; simp [mem_parts_c6Coloring2]

@[simp]
theorem card_parts_c6Coloring2 : #c6Coloring2.parts = 2 := by
  rw [← Set.ncard_coe_finset, coe_c6Coloring2_parts, Set.ncard_pair]
  intro h; have h0 : (0 : Fin 6) ∈ ({1, 3, 5} : Set (Fin 6)) := h ▸ (by simp)
  simp at h0

theorem mem_parts_c6Coloring3 {U : Set (Fin 6)} :
    U ∈ c6Coloring3.parts ↔ U = {0, 3} ∨ U = {1, 4} ∨ U = {2, 5} := by
  have hf0 : (fun v : Fin 6 ↦ (⟨v.val % 3, by omega⟩ : Fin 3)) ⁻¹' {0} = {0, 3} := by
    ext x; fin_cases x <;> simp
  have hf1 : (fun v : Fin 6 ↦ (⟨v.val % 3, by omega⟩ : Fin 3)) ⁻¹' {1} = {1, 4} := by
    ext x; fin_cases x <;> simp
  have hf2 : (fun v : Fin 6 ↦ (⟨v.val % 3, by omega⟩ : Fin 3)) ⁻¹' {2} = {2, 5} := by
    ext x; fin_cases x <;> simp
  rw [c6Coloring3_def, Finpartition.mem_ofFibers_parts]
  exact ⟨fun ⟨v, hv⟩ ↦ by subst hv; fin_cases v <;> simp [hf0, hf1, hf2],
    by rintro (rfl | rfl | rfl); exacts [⟨0, hf0⟩, ⟨1, hf1⟩, ⟨2, hf2⟩]⟩

theorem coe_c6Coloring3_parts :
    (c6Coloring3.parts : Set (Set (Fin 6))) =
      {({0, 3} : Set (Fin 6)), ({1, 4} : Set (Fin 6)), ({2, 5} : Set (Fin 6))} := by
  ext U; simp [mem_parts_c6Coloring3]

@[simp]
theorem card_parts_c6Coloring3 : #c6Coloring3.parts = 3 := by
  rw [← Set.ncard_coe_finset, coe_c6Coloring3_parts, Set.ncard_insert_of_notMem, Set.ncard_pair]
  · intro h12; have h1 : (1 : Fin 6) ∈ ({2, 5} : Set (Fin 6)) := h12 ▸ (by simp)
    simp at h1
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun h01 ↦ ?_, fun h02 ↦ ?_⟩
    · have h0 : (0 : Fin 6) ∈ ({1, 4} : Set (Fin 6)) := h01 ▸ (by simp)
      simp at h0
    · have h0 : (0 : Fin 6) ∈ ({2, 5} : Set (Fin 6)) := h02 ▸ (by simp)
      simp at h0

private theorem ncard_neighborSet_cycleGraph_six (v : Fin 6) :
    ((cycleGraph 6).neighborSet v).ncard = 2 := by
  rw [SimpleGraph.ncard_neighborSet]
  exact SimpleGraph.cycleGraph_degree_three_le (n := 3)

private theorem neighborSet_cycleGraph_six_add_one (x : Fin 6) :
    (cycleGraph 6).neighborSet (x + 1) = {x, x + 2} := by
  rw [SimpleGraph.cycleGraph_neighborSet (n := 4)]
  have h1 : x + 1 - 1 = x := by revert x; decide
  have h2 : x + 1 + 1 = x + 2 := by revert x; decide
  rw [h1, h2]

private theorem check_fat_finset (F : Finset (Fin 6)) (α : ℝ) (m : ℕ) (hm : (m : ℝ) = α * 2)
    (hin : ∀ v : Fin 6, v ∈ F → #({v - 1, v + 1} ∩ F) = 0)
    (hout : ∀ v : Fin 6, v ∉ F → #({v - 1, v + 1} ∩ F) = m) (v : Fin 6) :
    (v ∈ (F : Set (Fin 6)) → (edgeCount (cycleGraph 6) v (F : Set (Fin 6)) : ℝ) = 0 * (2 : ℝ)) ∧
      (v ∉ (F : Set (Fin 6)) →
        (edgeCount (cycleGraph 6) v (F : Set (Fin 6)) : ℝ) = α * (2 : ℝ)) := by
  have he : edgeCount (cycleGraph 6) v (F : Set (Fin 6)) = #({v - 1, v + 1} ∩ F) := by
    rw [edgeCount_def, SimpleGraph.cycleGraph_neighborSet (n := 4)]
    have hc : ({v - 1, v + 1} : Set (Fin 6)) = (({v - 1, v + 1} : Finset (Fin 6)) : Set (Fin 6)) :=
      by simp
    rw [hc, ← Finset.coe_inter, Set.ncard_coe_finset]
  rw [Finset.mem_coe, he]
  exact ⟨fun hv ↦ by rw [hin v hv]; norm_num, fun hv ↦ by rw [hout v hv, hm]⟩

/-- The `1`-coloring `c6Coloring1` of `cycleGraph 6` is a FAT coloring with `α = 0, β = 1`. -/
theorem isFatColoringWith_c6Coloring1 : IsFatColoringWith (cycleGraph 6) c6Coloring1 0 1 :=
  c6Coloring1_def ▸ isFatColoringWith_top (cycleGraph 6)

/-- The `2`-coloring `c6Coloring2` of `cycleGraph 6` is a FAT coloring with `α = 1, β = 0`. -/
theorem isFatColoringWith_c6Coloring2 : IsFatColoringWith (cycleGraph 6) c6Coloring2 1 0 := by
  refine isFatColoringWith_iff.mpr ⟨zero_le_one, le_rfl, le_rfl, zero_le_one, fun v U hU ↦ ?_⟩
  rw [mem_parts_c6Coloring2] at hU
  rw [ncard_neighborSet_cycleGraph_six v, Nat.cast_ofNat]
  rcases hU with rfl | rfl
  · rw [show ({0, 2, 4} : Set (Fin 6)) = (({0, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) by simp]
    exact check_fat_finset {0, 2, 4} 1 2 (by norm_num) (by decide) (by decide) v
  · rw [show ({1, 3, 5} : Set (Fin 6)) = (({1, 3, 5} : Finset (Fin 6)) : Set (Fin 6)) by simp]
    exact check_fat_finset {1, 3, 5} 1 2 (by norm_num) (by decide) (by decide) v

/-- The `3`-coloring `c6Coloring3` of `cycleGraph 6` is a FAT coloring with `α = 1 / 2, β = 0`. -/
theorem isFatColoringWith_c6Coloring3 :
    IsFatColoringWith (cycleGraph 6) c6Coloring3 (1 / 2) 0 := by
  refine isFatColoringWith_iff.mpr ⟨by norm_num, by norm_num, le_rfl, zero_le_one, fun v U hU ↦ ?_⟩
  rw [mem_parts_c6Coloring3] at hU
  rw [ncard_neighborSet_cycleGraph_six v, Nat.cast_ofNat]
  rcases hU with rfl | rfl | rfl
  · rw [show ({0, 3} : Set (Fin 6)) = (({0, 3} : Finset (Fin 6)) : Set (Fin 6)) by simp]
    exact check_fat_finset {0, 3} (1 / 2) 1 (by norm_num) (by decide) (by decide) v
  · rw [show ({1, 4} : Set (Fin 6)) = (({1, 4} : Finset (Fin 6)) : Set (Fin 6)) by simp]
    exact check_fat_finset {1, 4} (1 / 2) 1 (by norm_num) (by decide) (by decide) v
  · rw [show ({2, 5} : Set (Fin 6)) = (({2, 5} : Finset (Fin 6)) : Set (Fin 6)) by simp]
    exact check_fat_finset {2, 5} (1 / 2) 1 (by norm_num) (by decide) (by decide) v

theorem isFatKColoring_c6Coloring1 : IsFatKColoring (cycleGraph 6) 1 c6Coloring1 :=
  isFatKColoring_iff.mpr ⟨card_parts_c6Coloring1, 0, 1, isFatColoringWith_c6Coloring1⟩

theorem isFatKColoring_c6Coloring2 : IsFatKColoring (cycleGraph 6) 2 c6Coloring2 :=
  isFatKColoring_iff.mpr ⟨card_parts_c6Coloring2, 1, 0, isFatColoringWith_c6Coloring2⟩

theorem isFatKColoring_c6Coloring3 : IsFatKColoring (cycleGraph 6) 3 c6Coloring3 :=
  isFatKColoring_iff.mpr ⟨card_parts_c6Coloring3, 1 / 2, 0, isFatColoringWith_c6Coloring3⟩

/-! ### Classification of all FAT colorings of `C_6` -/

private theorem params_of_one_lt_card_isFatColoringWith_cycleGraph_six
    {P : Finpartition (Set.univ : Set (Fin 6))} {α β : ℝ}
    (hfat : IsFatColoringWith (cycleGraph 6) P α β) (hk : 1 < #P.parts) :
    (#P.parts = 3 ∧ α = 1 / 2 ∧ β = 0) ∨
      (#P.parts = 2 ∧ α = 1 ∧ β = 0) ∨
      (#P.parts = 2 ∧ α = 1 / 2 ∧ β = 1 / 2) := by
  have hle : #P.parts ≤ 2 + 1 :=
    card_parts_le_deg_add_one_of_connected_regular
      (SimpleGraph.connected_cycleGraph_add_one (n := 5)) (by omega)
      ncard_neighborSet_cycleGraph_six hfat.isFatColoring
  have hk23 : #P.parts = 2 ∨ #P.parts = 3 := by omega
  have hαpos : 0 < α :=
    alpha_pos_of_connected (SimpleGraph.connected_cycleGraph_add_one (n := 5)) hfat hk
  obtain ⟨U₂, hU₂, hne⟩ := Finset.exists_mem_ne hk (partOf P 0)
  have hedge := hfat.edgeCount_eq_of_notMem hU₂ (fun h0 ↦ hne (eq_partOf_of_mem hU₂ h0))
  rw [ncard_neighborSet_cycleGraph_six 0] at hedge
  have hedge_le : edgeCount (cycleGraph 6) 0 U₂ ≤ 2 := by
    simpa [ncard_neighborSet_cycleGraph_six 0] using
      edgeCount_le_ncard_neighborSet (cycleGraph 6) 0 U₂
  have hedge_pos : 1 ≤ edgeCount (cycleGraph 6) 0 U₂ := by
    by_contra h0
    have hz : edgeCount (cycleGraph 6) 0 U₂ = 0 := by omega
    rw [hz] at hedge; norm_num at hedge; linarith
  have hα_cases : α = 1 / 2 ∨ α = 1 := by
    have h12 : edgeCount (cycleGraph 6) 0 U₂ = 1 ∨ edgeCount (cycleGraph 6) 0 U₂ = 2 := by omega
    rcases h12 with h1 | h2
    · rw [h1] at hedge; norm_num at hedge; left; linarith
    · rw [h2] at hedge; norm_num at hedge; right; linarith
  have hid := add_sub_one_mul_eq_one_of_isFatColoringWith hfat (v := (0 : Fin 6))
    (by rw [ncard_neighborSet_cycleGraph_six]; omega)
  have hβ_nonneg := hfat.beta_nonneg
  rcases hk23 with hk2 | hk3
  · rw [hk2] at hid; norm_num at hid
    rcases hα_cases with rfl | rfl
    · exact Or.inr (Or.inr ⟨hk2, rfl, by linarith⟩)
    · exact Or.inr (Or.inl ⟨hk2, rfl, by linarith⟩)
  · rw [hk3] at hid; norm_num at hid
    rcases hα_cases with rfl | rfl
    · exact Or.inl ⟨hk3, rfl, by linarith⟩
    · linarith

private theorem add_one_notMem_partOf_of_beta_zero
    {P : Finpartition (Set.univ : Set (Fin 6))} {α : ℝ}
    (hfat : IsFatColoringWith (cycleGraph 6) P α 0) (v : Fin 6) :
    v + 1 ∉ partOf P v := by
  have h0_real := hfat.edgeCount_eq_of_mem (partOf_mem P v) (mem_partOf_self P v)
  rw [zero_mul] at h0_real
  have h0 : edgeCount (cycleGraph 6) v (partOf P v) = 0 := by exact_mod_cast h0_real
  have hadj : v + 1 ∈ (cycleGraph 6).neighborSet v := by
    rw [SimpleGraph.cycleGraph_neighborSet (n := 4)]; simp
  exact Set.disjoint_left.mp (edgeCount_eq_zero_iff.mp h0) hadj

private theorem fin6_add_sub_cancel (v u : Fin 6) : v + (u - v) = u := by
  revert v u; decide

private theorem partOf_add_eq_iff_of_card_three_isFatColoringWith
    {P : Finpartition (Set.univ : Set (Fin 6))}
    (hk : #P.parts = 3) (hfat : IsFatColoringWith (cycleGraph 6) P (1 / 2) 0)
    (v d : Fin 6) :
    partOf P (v + d) = partOf P v ↔ d = 0 ∨ d = 3 := by
  classical
  have hne1 : ∀ x : Fin 6, partOf P (x + 1) ≠ partOf P x :=
    fun x h ↦ add_one_notMem_partOf_of_beta_zero hfat x (partOf_eq_partOf_iff.mp h)
  have hne2 : ∀ x : Fin 6, partOf P (x + 2) ≠ partOf P x := by
    intro x h
    have hx2_mem : x + 2 ∈ partOf P x := partOf_eq_partOf_iff.mp h
    have he1_real := hfat.edgeCount_eq_of_notMem (partOf_mem P x)
      (add_one_notMem_partOf_of_beta_zero hfat x)
    rw [ncard_neighborSet_cycleGraph_six (x + 1)] at he1_real; norm_num at he1_real
    have he1 : edgeCount (cycleGraph 6) (x + 1) (partOf P x) = 1 := by exact_mod_cast he1_real
    have hsub : (cycleGraph 6).neighborSet (x + 1) ⊆ partOf P x := by
      rw [neighborSet_cycleGraph_six_add_one]
      rintro y (hyx | hy2)
      · exact hyx ▸ mem_partOf_self P x
      · exact Set.mem_singleton_iff.mp hy2 ▸ hx2_mem
    have he2 : edgeCount (cycleGraph 6) (x + 1) (partOf P x) = 2 := by
      rw [edgeCount_def, Set.inter_eq_self_of_subset_left hsub, ncard_neighborSet_cycleGraph_six]
    omega
  have hperiod : ∀ x : Fin 6, partOf P (x + 3) = partOf P x := by
    intro x
    let S : Finset (Set (Fin 6)) := {partOf P x, partOf P (x + 1), partOf P (x + 2)}
    have hS_sub : S ⊆ P.parts := by
      intro U hU; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl | rfl <;> exact partOf_mem P _
    have hS_card : #S = 3 := by
      simp only [S]; rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h12; have h12' : x + 2 = (x + 1) + 1 := by fin_cases x <;> rfl
        exact hne1 (x + 1) (h12' ▸ h12.symm)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(hne1 x).symm, (hne2 x).symm⟩
    have hmemS : partOf P (x + 3) ∈ S :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega) ▸ partOf_mem P (x + 3)
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmemS
    rcases hmemS with h0 | h1 | h2
    · exact h0
    · have h3 : x + 3 = (x + 1) + 2 := by fin_cases x <;> rfl
      exact False.elim (hne2 (x + 1) (h3 ▸ h1))
    · have h3 : x + 3 = (x + 2) + 1 := by fin_cases x <;> rfl
      exact False.elim (hne1 (x + 2) (h3 ▸ h2))
  fin_cases d <;> dsimp only
  · simp
  · simp [hne1 v]
  · simp [hne2 v]
  · simp [hperiod v]
  · have h4 : v + (4 : Fin 6) = (v + 1) + 3 := by revert v; decide
    change partOf P (v + 4) = partOf P v ↔ (4 : Fin 6) = 0 ∨ (4 : Fin 6) = 3
    rw [h4, hperiod (v + 1)]; simp [hne1 v]
  · have h5 : v + (5 : Fin 6) = (v + 2) + 3 := by revert v; decide
    change partOf P (v + 5) = partOf P v ↔ (5 : Fin 6) = 0 ∨ (5 : Fin 6) = 3
    rw [h5, hperiod (v + 2)]; simp [hne2 v]

private theorem eq_c6Coloring3_of_card_three_isFatColoringWith
    {P : Finpartition (Set.univ : Set (Fin 6))}
    (hk : #P.parts = 3) (hfat : IsFatColoringWith (cycleGraph 6) P (1 / 2) 0) :
    P = c6Coloring3 := by
  refine ext_partOf fun v ↦ Set.ext fun u ↦ ?_
  rw [← partOf_eq_partOf_iff, ← partOf_eq_partOf_iff, ← fin6_add_sub_cancel v u,
    partOf_add_eq_iff_of_card_three_isFatColoringWith hk hfat v (u - v),
    partOf_add_eq_iff_of_card_three_isFatColoringWith card_parts_c6Coloring3
      isFatColoringWith_c6Coloring3 v (u - v)]

private theorem partOf_add_eq_iff_of_card_two_isFatColoringWith
    {P : Finpartition (Set.univ : Set (Fin 6))}
    (hfat : IsFatColoringWith (cycleGraph 6) P 1 0) (v d : Fin 6) :
    partOf P (v + d) = partOf P v ↔ d = 0 ∨ d = 2 ∨ d = 4 := by
  have hne1 : ∀ x : Fin 6, partOf P (x + 1) ≠ partOf P x :=
    fun x h ↦ add_one_notMem_partOf_of_beta_zero hfat x (partOf_eq_partOf_iff.mp h)
  have hperiod : ∀ x : Fin 6, partOf P (x + 2) = partOf P x := by
    intro x
    have he2_real := hfat.edgeCount_eq_of_notMem (partOf_mem P x)
      (add_one_notMem_partOf_of_beta_zero hfat x)
    rw [ncard_neighborSet_cycleGraph_six (x + 1), one_mul] at he2_real
    have he2 : ((cycleGraph 6).neighborSet (x + 1) ∩ partOf P x).ncard = 2 := by
      rw [← edgeCount_def]; exact_mod_cast he2_real
    have heq := Set.eq_of_subset_of_ncard_le
      (Set.inter_subset_left : (cycleGraph 6).neighborSet (x + 1) ∩ partOf P x ⊆ _)
      (by rw [he2, ncard_neighborSet_cycleGraph_six])
    have hx2 : x + 2 ∈ (cycleGraph 6).neighborSet (x + 1) ∩ partOf P x := by
      rw [heq, neighborSet_cycleGraph_six_add_one]; simp
    exact partOf_eq_partOf_iff.mpr hx2.2
  fin_cases d <;> dsimp only
  · simp
  · simp [hne1 v]
  · simp [hperiod v]
  · have h3 : v + (3 : Fin 6) = (v + 1) + 2 := by revert v; decide
    change partOf P (v + 3) = partOf P v ↔ (3 : Fin 6) = 0 ∨ (3 : Fin 6) = 2 ∨ (3 : Fin 6) = 4
    rw [h3, hperiod (v + 1)]; simp [hne1 v]
  · have h4 : v + (4 : Fin 6) = (v + 2) + 2 := by revert v; decide
    change partOf P (v + 4) = partOf P v ↔ (4 : Fin 6) = 0 ∨ (4 : Fin 6) = 2 ∨ (4 : Fin 6) = 4
    rw [h4, hperiod (v + 2), hperiod v]; simp
  · have h5 : v + (5 : Fin 6) = ((v + 1) + 2) + 2 := by revert v; decide
    change partOf P (v + 5) = partOf P v ↔ (5 : Fin 6) = 0 ∨ (5 : Fin 6) = 2 ∨ (5 : Fin 6) = 4
    rw [h5, hperiod ((v + 1) + 2), hperiod (v + 1)]; simp [hne1 v]

private theorem eq_c6Coloring2_of_card_two_isFatColoringWith
    {P : Finpartition (Set.univ : Set (Fin 6))}
    (hfat : IsFatColoringWith (cycleGraph 6) P 1 0) :
    P = c6Coloring2 := by
  refine ext_partOf fun v ↦ Set.ext fun u ↦ ?_
  rw [← partOf_eq_partOf_iff, ← partOf_eq_partOf_iff, ← fin6_add_sub_cancel v u,
    partOf_add_eq_iff_of_card_two_isFatColoringWith hfat v (u - v),
    partOf_add_eq_iff_of_card_two_isFatColoringWith isFatColoringWith_c6Coloring2 v (u - v)]

private theorem not_card_two_isFatColoringWith_half_half
    {P : Finpartition (Set.univ : Set (Fin 6))}
    (hk : #P.parts = 2) (hfat : IsFatColoringWith (cycleGraph 6) P (1 / 2) (1 / 2)) : False := by
  classical
  obtain ⟨L₁, L₂, hne, hparts⟩ := Finset.card_eq_two.mp hk
  have hL₁ : L₁ ∈ P.parts := hparts ▸ Finset.mem_insert_self L₁ {L₂}
  have hL₂ : L₂ ∈ P.parts := hparts ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self L₂)
  have hcross_deg : ∀ {A B : Set (Fin 6)}, B ∈ P.parts → Disjoint A B →
      ∀ u ∈ A.toFinset, #((cycleGraph 6).neighborFinset u ∩ B.toFinset) = 1 := by
    intro A B hB hAB u hu
    have he := hfat.edgeCount_eq_of_notMem hB (Set.disjoint_left.mp hAB (Set.mem_toFinset.mp hu))
    rw [ncard_neighborSet_cycleGraph_six u] at he; norm_num at he
    rw [← edgeCount_eq_card_neighborFinset_inter]; exact_mod_cast he
  let F₁ : Finset (Fin 6) := L₁.toFinset
  let F₂ : Finset (Fin 6) := L₂.toFinset
  have hdisj : Disjoint L₁ L₂ := P.disjoint hL₁ hL₂ hne
  have hcard_eq : #F₁ = #F₂ := calc
    #F₁ = ∑ _u ∈ F₁, 1 := by simp
    _ = ∑ u ∈ F₁, #((cycleGraph 6).neighborFinset u ∩ F₂) :=
          (Finset.sum_congr rfl (hcross_deg hL₂ hdisj)).symm
    _ = ∑ u ∈ F₁, ∑ w ∈ F₂, if (cycleGraph 6).Adj u w then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.card_filter]; congr 1; ext w; simp [mem_neighborFinset, and_comm]
    _ = ∑ w ∈ F₂, ∑ u ∈ F₁, if (cycleGraph 6).Adj w u then 1 else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [adj_comm]
    _ = ∑ w ∈ F₂, #((cycleGraph 6).neighborFinset w ∩ F₁) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← Finset.card_filter]; congr 1; ext u; simp [mem_neighborFinset, and_comm]
    _ = ∑ _w ∈ F₂, 1 := Finset.sum_congr rfl (hcross_deg hL₁ hdisj.symm)
    _ = #F₂ := by simp
  have hsum6 : L₁.ncard + L₂.ncard = 6 := by
    have hsum := sum_ncard_parts P Set.univ
    simp only [Set.univ_inter, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    rwa [hparts, Finset.sum_pair hne] at hsum
  have hncard1 : L₁.ncard = #F₁ := Set.ncard_eq_toFinset_card' L₁
  have hncard2 : L₂.ncard = #F₂ := Set.ncard_eq_toFinset_card' L₂
  have hcard3 : #F₁ = 3 := by omega
  let H : SimpleGraph L₁ := (cycleGraph 6).induce L₁
  have hdegH : ∀ u : L₁, H.degree u = 1 := by
    intro u; rw [← SimpleGraph.ncard_neighborSet]
    have himg : Subtype.val '' ((cycleGraph 6).induce L₁).neighborSet u =
        (cycleGraph 6).neighborSet u.1 ∩ L₁ := by
      ext x
      simp only [Set.mem_image, SimpleGraph.neighborSet_induce, Set.mem_preimage,
        Set.mem_inter_iff]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨hy, y.2⟩, fun ⟨hxN, hxL⟩ ↦ ⟨⟨x, hxL⟩, hxN, rfl⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    change (Subtype.val '' ((cycleGraph 6).induce L₁).neighborSet u).ncard = 1
    rw [himg, ← edgeCount_def]
    have he_real := hfat.edgeCount_eq_of_mem hL₁ u.2
    rw [ncard_neighborSet_cycleGraph_six u.1] at he_real; norm_num at he_real
    exact_mod_cast he_real
  have heven : Even #{u : L₁ | Odd (H.degree u)} :=
    SimpleGraph.even_card_odd_degree_vertices (G := H)
  have hfilter_univ : ({u : L₁ | Odd (H.degree u)} : Finset L₁) = Finset.univ := by
    ext u; simp [hdegH u]
  have hcard_L₁ : Fintype.card L₁ = 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hncard1, hcard3]
  rw [hfilter_univ, Finset.card_univ, hcard_L₁] at heven
  obtain ⟨m, hm⟩ := heven; omega

/-- A partition `P` of `Fin 6` is a FAT coloring of `cycleGraph 6` if and only if `P` is one of
`c6Coloring1`, `c6Coloring2`, or `c6Coloring3`. -/
theorem isFatColoring_cycleGraph_six_iff {P : Finpartition (Set.univ : Set (Fin 6))} :
    IsFatColoring (cycleGraph 6) P ↔
      P = c6Coloring1 ∨ P = c6Coloring2 ∨ P = c6Coloring3 := by
  classical
  refine ⟨fun hP ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨α, β, hfat⟩ := isFatColoring_iff.mp hP
    by_cases hk1 : #P.parts ≤ 1
    · have hpos : 1 ≤ #P.parts := Finset.card_pos.mpr ⟨partOf P 0, partOf_mem P 0⟩
      exact Or.inl (c6Coloring1_def.symm ▸
        (Finpartition.card_parts_eq_one_iff Set.univ_nonempty.ne_empty).mp (by omega))
    · push Not at hk1
      rcases params_of_one_lt_card_isFatColoringWith_cycleGraph_six hfat hk1 with
        ⟨hk3, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨hk2, rfl, rfl⟩
      · exact Or.inr (Or.inr (eq_c6Coloring3_of_card_three_isFatColoringWith hk3 hfat))
      · exact Or.inr (Or.inl (eq_c6Coloring2_of_card_two_isFatColoringWith hfat))
      · exact False.elim (not_card_two_isFatColoringWith_half_half hk2 hfat)
  · rcases h with rfl | rfl | rfl
    · exact isFatColoringWith_c6Coloring1.isFatColoring
    · exact isFatColoringWith_c6Coloring2.isFatColoring
    · exact isFatColoringWith_c6Coloring3.isFatColoring

/-! ### Coarsening and irreducibility on `C_6` -/

theorem strictlyCoarsens_c6Coloring1_c6Coloring2 : StrictlyCoarsens c6Coloring1 c6Coloring2 :=
  (strictlyCoarsens_def c6Coloring1 c6Coloring2).symm ▸
    ⟨c6Coloring1_def ▸ top_coarsens c6Coloring2,
      fun h ↦ by have hc := congrArg (fun Q ↦ #Q.parts) h; simp at hc⟩

theorem strictlyCoarsens_c6Coloring1_c6Coloring3 : StrictlyCoarsens c6Coloring1 c6Coloring3 :=
  (strictlyCoarsens_def c6Coloring1 c6Coloring3).symm ▸
    ⟨c6Coloring1_def ▸ top_coarsens c6Coloring3,
      fun h ↦ by have hc := congrArg (fun Q ↦ #Q.parts) h; simp at hc⟩

/-- The `1`-class FAT coloring `c6Coloring1` of `cycleGraph 6` is reducible. -/
theorem isReducibleFatColoring_c6Coloring1 :
    IsReducibleFatColoring (cycleGraph 6) c6Coloring1 :=
  isReducibleFatColoring_iff_exists_strictlyCoarsens.mpr
    ⟨isFatColoringWith_c6Coloring1.isFatColoring, c6Coloring2,
      isFatColoringWith_c6Coloring2.isFatColoring, strictlyCoarsens_c6Coloring1_c6Coloring2⟩

theorem not_coarsens_c6Coloring2_c6Coloring3 : ¬ Coarsens c6Coloring2 c6Coloring3 := by
  intro h
  have hsub := (le_iff_forall_partOf_subset.mp (coarsens_iff.mp h)) 0
  rw [c6Coloring2_def, c6Coloring3_def, partOf_ofFibers, partOf_ofFibers] at hsub
  have h3 : (3 : Fin 6) ∈ (fun v : Fin 6 ↦ (⟨v.val % 2, by omega⟩ : Fin 2)) ⁻¹' {0} :=
    hsub (by simp)
  simp at h3

theorem not_coarsens_c6Coloring3_c6Coloring2 : ¬ Coarsens c6Coloring3 c6Coloring2 := by
  intro h
  have hsub := (le_iff_forall_partOf_subset.mp (coarsens_iff.mp h)) 0
  rw [c6Coloring2_def, c6Coloring3_def, partOf_ofFibers, partOf_ofFibers] at hsub
  have h2 : (2 : Fin 6) ∈ (fun v : Fin 6 ↦ (⟨v.val % 3, by omega⟩ : Fin 3)) ⁻¹' {0} :=
    hsub (by simp)
  simp at h2

theorem c6Coloring2_ne_c6Coloring3 : c6Coloring2 ≠ c6Coloring3 :=
  fun h ↦ not_coarsens_c6Coloring2_c6Coloring3 (h ▸ coarsens_refl c6Coloring2)

theorem isIrreducibleFatColoring_c6Coloring2 :
    IsIrreducibleFatColoring (cycleGraph 6) c6Coloring2 := by
  refine isIrreducibleFatColoring_iff.mpr
    ⟨isFatColoringWith_c6Coloring2.isFatColoring, fun Q hQ hPQ ↦ ?_⟩
  rcases isFatColoring_cycleGraph_six_iff.mp hQ with rfl | rfl | rfl
  · obtain ⟨h12, hne⟩ := strictlyCoarsens_def c6Coloring1 c6Coloring2 ▸
      strictlyCoarsens_c6Coloring1_c6Coloring2
    exact False.elim (hne (h12.antisymm hPQ))
  · rfl
  · exact False.elim (not_coarsens_c6Coloring2_c6Coloring3 hPQ)

theorem isIrreducibleFatColoring_c6Coloring3 :
    IsIrreducibleFatColoring (cycleGraph 6) c6Coloring3 := by
  refine isIrreducibleFatColoring_iff.mpr
    ⟨isFatColoringWith_c6Coloring3.isFatColoring, fun Q hQ hPQ ↦ ?_⟩
  rcases isFatColoring_cycleGraph_six_iff.mp hQ with rfl | rfl | rfl
  · obtain ⟨h13, hne⟩ := strictlyCoarsens_def c6Coloring1 c6Coloring3 ▸
      strictlyCoarsens_c6Coloring1_c6Coloring3
    exact False.elim (hne (h13.antisymm hPQ))
  · exact False.elim (not_coarsens_c6Coloring3_c6Coloring2 hPQ)
  · rfl

/-- A partition `P` of `Fin 6` is an irreducible FAT coloring of `cycleGraph 6` if and only if
`P` is either `c6Coloring2` or `c6Coloring3`. -/
theorem isIrreducibleFatColoring_cycleGraph_six_iff
    {P : Finpartition (Set.univ : Set (Fin 6))} :
    IsIrreducibleFatColoring (cycleGraph 6) P ↔ P = c6Coloring2 ∨ P = c6Coloring3 := by
  refine ⟨fun hP ↦ ?_, fun h ↦ ?_⟩
  · rcases isFatColoring_cycleGraph_six_iff.mp (isIrreducibleFatColoring_iff.mp hP).1 with
      rfl | rfl | rfl
    · exact False.elim ((isReducibleFatColoring_iff.mp isReducibleFatColoring_c6Coloring1).2 hP)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases h with rfl | rfl
    · exact isIrreducibleFatColoring_c6Coloring2
    · exact isIrreducibleFatColoring_c6Coloring3

/-- The set of irreducible FAT colorings of `cycleGraph 6` is `{c6Coloring2, c6Coloring3}`. -/
theorem irreducibleFatColorings_cycleGraph_six :
    {P : Finpartition (Set.univ : Set (Fin 6)) |
      IsIrreducibleFatColoring (cycleGraph 6) P} = {c6Coloring2, c6Coloring3} := by
  ext P; simp [isIrreducibleFatColoring_cycleGraph_six_iff]

/-- The six-cycle `cycleGraph 6` possesses precisely `2` irreducible FAT colorings. -/
theorem ncard_irreducibleFatColorings_cycleGraph_six :
    {P : Finpartition (Set.univ : Set (Fin 6)) |
      IsIrreducibleFatColoring (cycleGraph 6) P}.ncard = 2 := by
  rw [irreducibleFatColorings_cycleGraph_six, Set.ncard_pair c6Coloring2_ne_c6Coloring3]

end Papers.arxiv_2606_22374
