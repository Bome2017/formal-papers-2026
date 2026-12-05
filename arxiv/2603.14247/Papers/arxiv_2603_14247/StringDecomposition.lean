module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen,
   "Towards the characterization of minimum weight codewords of Schubert codes",
   arXiv:2603.14247 (v2), https://arxiv.org/abs/2603.14247v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Grassmannian.SchubertVariety
public import Papers.arxiv_2603_14247.EnumerationBound
public import Papers.arxiv_2603_14247.MissingCells
public import Papers.arxiv_2603_14247.PreliminaryBound
public import Mathlib.Data.Matrix.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# String Decomposition of Schubert Subvarieties and Hyperplane Sections

Formalizes Subsection 3.3 (equations `\eqref{st1}`–`\eqref{t}`, block RREF form `\eqref{cm}`,
string fiber decomposition `\eqref{bij2}`, and Proposition `\label{ineq:dec}` (a)–(b)) from
Datta, Dutta, and Johnsen, *Towards the characterization of minimum weight codewords of Schubert
codes*, `arXiv:2603.14247v2`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_14247

open scoped Finset Grassmannian LinearAlgebra.Projectivization

/-! ### 1. Subset Inclusion and Disjoint Cellular Decomposition (`\eqref{st1}`, `\eqref{pivot}`) -/

section CellularDecomposition

/-- `liftToFullEmb (schubertStepPred α hnc) ≤ α` in the Bruhat order. -/
theorem liftToFullEmb_stepPred_le {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    liftToFullEmb (schubertStepPred α hnc) ≤ α := fun i ↦ Fin.le_iff_val_le_val.mpr <| by
  rw [liftToFullEmb_apply, schubertStepPred_def]
  split_ifs <;> [exact le_rfl; exact Nat.sub_le _ _]

/-- `Ω_{α'}(ℓ, V_{m-1}, b')` embeds as a subset of `Ω_α(ℓ, V_m, b)`. -/
theorem schubertSubvariety_stepPred_subset {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    Grassmannian.map (hyperplaneSubmodule b).subtype (hyperplaneSubmodule b).injective_subtype ''
        Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc) ⊆
      Grassmannian.schubertSubvariety b α := by
  rw [schubertSubvariety_subtype_eq_map]
  exact Grassmannian.schubertSubvariety_mono b (liftToFullEmb_stepPred_le α hnc)

/-- Equation `\eqref{pivot}`: when `α_{ℓ-1} = m - 1`, `∇(α) ∩ Δ(α') = {β ≤ α | β_{ℓ-1} = m - 1}`. -/
theorem diff_index_eq_last_eq {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1) :
    {β : Fin ℓ ↪o Fin m | β ≤ α ∧ ¬ (β ≤ liftToFullEmb (schubertStepPred α hnc))} =
      {β : Fin ℓ ↪o Fin m | β ≤ α ∧
        (β ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
          (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1} := by
  have hℓ := two_le_of_not_isConsecutive hnc
  have hℓm := lt_of_not_isConsecutive hnc
  let lastL : Fin ℓ := ⟨ℓ - 1, by omega⟩
  ext β; simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hβα ↦ ⟨fun hnot ↦ ?_, fun hβlast hle ↦ ?_⟩
  · rw [Grassmannian.orderEmbedding_le_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨i, hi⟩
    have hi_val : (liftToFullEmb (schubertStepPred α hnc) i : ℕ) < (β i : ℕ) := Fin.lt_def.mp hi
    have hβi_le : (β i : ℕ) ≤ (α i : ℕ) := Fin.le_iff_val_le_val.mp (hβα i)
    have hi_gt : lastGapIndex α < (i : ℕ) := by
      by_contra hle
      rw [liftToFullEmb_apply, schubertStepPred_apply_of_le hnc (Nat.le_of_not_lt hle)] at hi_val
      omega
    rw [liftToFullEmb_apply, schubertStepPred_apply_of_gt hnc hi_gt] at hi_val
    have hβi_eq : (β i : ℕ) = (α i : ℕ) := by omega
    have hstrict : StrictMono (fun t : Fin ℓ ↦ (β t : ℕ)) :=
      fun _ _ h ↦ Fin.lt_def.mp (β.strictMono h)
    have hβ_grow := hstrict.add_sub_le_nat (i := i) (j := lastL)
      (Fin.le_iff_val_le_val.mpr (by change (i : ℕ) ≤ ℓ - 1; omega))
    have hα_i := apply_eq_of_lastGapIndex_lt hnc hi_gt
    have hα_last := apply_eq_of_lastGapIndex_lt hnc (i := lastL)
      (by change lastGapIndex α < ℓ - 1; have := lastGapIndex_add_one_lt hnc; omega)
    have hβ_le_last : (β lastL : ℕ) ≤ (α lastL : ℕ) := Fin.le_iff_val_le_val.mp (hβα lastL)
    change (β i : ℕ) + ((ℓ - 1) - (i : ℕ)) ≤ (β lastL : ℕ) at hβ_grow
    change (α lastL : ℕ) = m - 1 at hlast
    change (β lastL : ℕ) = m - 1
    have hlastL_val : (lastL : ℕ) = ℓ - 1 := rfl
    have hi_lt : (i : ℕ) < ℓ := i.isLt
    have := lastGapIndex_add_one_lt hnc
    omega
  · have hle_last := Fin.le_iff_val_le_val.mp (hle lastL)
    rw [liftToFullEmb_apply] at hle_last
    have hlt := (schubertStepPred α hnc lastL).isLt
    change (β lastL : ℕ) = m - 1 at hβlast
    omega

private lemma mem_hyperplaneSubmodule_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (hm : 0 < m) (b : Module.Basis (Fin m) K V) (x : V) :
    x ∈ hyperplaneSubmodule b ↔ b.repr x ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = 0 := by
  let lastM : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hcast : lastM.castSucc = ⟨m - 1, Nat.sub_lt_succ m 1⟩ := Fin.ext rfl
  have hsucc : b.flag lastM.succ = ⊤ := by
    rw [Module.Basis.flag, eq_top_iff]
    intro v _
    rw [← b.span_eq] at *
    refine Submodule.span_mono (fun y hy ↦ ?_) (by rw [b.span_eq]; trivial)
    rcases Set.mem_range.mp hy with ⟨j, rfl⟩
    exact ⟨j, Fin.lt_def.mpr (by simp [lastM]; omega), rfl⟩
  rw [hyperplaneSubmodule_def, ← hcast]
  exact b.mem_flag_castSucc_iff_of_mem_flag_succ (hsucc ▸ trivial)

private lemma coe_repr_truncBasis_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K V) (w : hyperplaneSubmodule b) (p : Fin (m - 1)) :
    b.repr (w : V) ⟨p.1, Nat.lt_of_lt_of_le p.isLt (Nat.sub_le m 1)⟩ =
      (truncBasis b).repr w p := by
  have hw := (truncBasis b).sum_repr w
  have hcoe : (w : V) = ∑ q : Fin (m - 1), (truncBasis b).repr w q •
      b ⟨q.1, Nat.lt_of_lt_of_le q.isLt (Nat.sub_le m 1)⟩ := by
    conv_lhs => rw [← hw]
    change (hyperplaneSubmodule b).subtype (∑ i, ((truncBasis b).repr w) i • truncBasis b i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [coe_truncBasis_apply]
  rw [← b.coord_apply, hcoe, map_sum]
  rw [Finset.sum_eq_single p]
  · simp [b.coord_apply, map_smul, b.repr_self]
  · intro q _ hqp
    have hne : (⟨q.1, Nat.lt_of_lt_of_le q.isLt (Nat.sub_le m 1)⟩ : Fin m) ≠
        ⟨p.1, Nat.lt_of_lt_of_le p.isLt (Nat.sub_le m 1)⟩ := fun h ↦
      hqp (Fin.ext (Fin.mk.inj h))
    simp [b.coord_apply, map_smul, b.repr_self, hne]
  · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma repr_last_eq_zero_of_mem_hyperplane {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {m : ℕ} (hm : 0 < m) (b : Module.Basis (Fin m) K V)
    (w : hyperplaneSubmodule b) :
    b.repr (w : V) ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = 0 :=
  (mem_hyperplaneSubmodule_iff hm b w.1).mp w.2

private lemma last_notMem_flagPivots_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (hm : 0 < m) (b : Module.Basis (Fin m) K V) (W : Submodule K V) :
    ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ∉ b.flagPivots W ↔ W ≤ hyperplaneSubmodule b := by
  let lastM : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hcast : b.flag lastM.castSucc = hyperplaneSubmodule b := by
    rw [hyperplaneSubmodule_def]; congr 1
  have hsucc : b.flag lastM.succ = ⊤ := by
    rw [Module.Basis.flag, eq_top_iff]
    intro v _
    refine Submodule.span_mono (fun y hy ↦ ?_) (by rw [b.span_eq]; trivial)
    rcases Set.mem_range.mp hy with ⟨j, rfl⟩
    exact ⟨j, Fin.lt_def.mpr (by simp [lastM]; omega), rfl⟩
  rw [b.mem_flagPivots_iff_not_le, not_not, hsucc, inf_top_eq, hcast]

private lemma last_val_schubertIndex_eq_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 0 < ℓ) (hm : 0 < m) (b : Module.Basis (Fin m) K V)
    (L : Grassmannian K ℓ V) :
    (Grassmannian.schubertIndex b L ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) = m - 1 ↔
      ¬ (L.submodule ≤ hyperplaneSubmodule b) := by
  let lastM : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  let lastL : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
  rw [← last_notMem_flagPivots_iff hm b L.submodule, not_not]
  have hcell := Grassmannian.mem_schubertCell_iff.mp
    (Grassmannian.mem_schubertCell_schubertIndex b L)
  rw [hcell, Finset.mem_image]
  constructor
  · intro h
    exact ⟨lastL, Finset.mem_univ _, Fin.ext h⟩
  · rintro ⟨i, -, hi⟩
    have hi_le : i ≤ lastL := Fin.le_iff_val_le_val.mpr (by change (i : ℕ) ≤ ℓ - 1; omega)
    have h1 := Fin.le_iff_val_le_val.mp ((Grassmannian.schubertIndex b L).monotone hi_le)
    have h2 := (Grassmannian.schubertIndex b L lastL).isLt
    have h3 : (Grassmannian.schubertIndex b L i : ℕ) = m - 1 := congr_arg Fin.val hi
    change (Grassmannian.schubertIndex b L lastL : ℕ) = m - 1
    omega

/-- `Ω_{α'}(ℓ, V_{m-1}, b') = Ω_α(ℓ, V_m, b) ∩ {L | L ≤ V_{m-1}}` when `α_{ℓ-1} = m - 1`. -/
theorem schubertSubvariety_stepPred_eq_inter {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1) :
    Grassmannian.map (hyperplaneSubmodule b).subtype (hyperplaneSubmodule b).injective_subtype ''
        Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc) =
      Grassmannian.schubertSubvariety b α ∩ {L | L.submodule ≤ hyperplaneSubmodule b} := by
  have hℓ := two_le_of_not_isConsecutive hnc
  have hℓm := lt_of_not_isConsecutive hnc
  ext L
  constructor
  · intro hL
    refine ⟨schubertSubvariety_stepPred_subset b α hnc hL, ?_⟩
    rcases hL with ⟨L', _, rfl⟩
    simp only [Set.mem_ofPred_eq, Grassmannian.map_submodule]
    exact Submodule.map_subtype_le _ _
  · rintro ⟨hLα, hLsub⟩
    rw [schubertSubvariety_subtype_eq_map, Grassmannian.mem_schubertSubvariety_iff_schubertIndex_le]
    rw [Grassmannian.mem_schubertSubvariety_iff_schubertIndex_le] at hLα
    by_contra hnot
    have hmem : Grassmannian.schubertIndex b L ∈
        {β : Fin ℓ ↪o Fin m | β ≤ α ∧ ¬ (β ≤ liftToFullEmb (schubertStepPred α hnc))} :=
      ⟨hLα, hnot⟩
    rw [diff_index_eq_last_eq α hnc hlast] at hmem
    exact (last_val_schubertIndex_eq_iff (by omega) (by omega) b L).mp hmem.2 hLsub

/-- Disjointness of `Ω_{α'}(ℓ, V_{m-1}, b')` and the cells `C_β(b)` with `β_{ℓ-1} = m - 1`. -/
theorem disjoint_map_stepPred_biUnion_last_eq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1) :
    Disjoint
      (Grassmannian.map (hyperplaneSubmodule b).subtype
        (hyperplaneSubmodule b).injective_subtype ''
        Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc))
      (⋃ β ∈ {β : Fin ℓ ↪o Fin m | β ≤ α ∧
        (β ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
          (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1},
        Grassmannian.schubertCell b β) := by
  have hℓ := two_le_of_not_isConsecutive hnc
  have hℓm := lt_of_not_isConsecutive hnc
  rw [Set.disjoint_left]
  intro L hL1 hL2
  rw [schubertSubvariety_stepPred_eq_inter b α hnc hlast] at hL1
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hL2
  rcases hL2 with ⟨β, ⟨_, hβlast⟩, hLβ⟩
  rw [← Grassmannian.schubertIndex_eq_of_mem_schubertCell hLβ] at hβlast
  exact (last_val_schubertIndex_eq_iff (by omega) (by omega) b L).mp hβlast hL1.2

/-- Equation `\eqref{st1}`: `Ω_α(b) = Ω_{α'}(b') ⊔ ⋃_{β ≤ α, β_{ℓ-1} = m - 1} C_β(b)`. -/
theorem schubertSubvariety_eq_union_diff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1) :
    Grassmannian.schubertSubvariety b α =
      (Grassmannian.map (hyperplaneSubmodule b).subtype
          (hyperplaneSubmodule b).injective_subtype ''
          Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) ∪
        ⋃ β ∈ {β : Fin ℓ ↪o Fin m | β ≤ α ∧
          (β ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
            (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1},
          Grassmannian.schubertCell b β := by
  ext L
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hL
    by_cases hmem : L ∈ Grassmannian.map (hyperplaneSubmodule b).subtype
        (hyperplaneSubmodule b).injective_subtype ''
        Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)
    · exact Or.inl hmem
    · right
      rw [schubertSubvariety_subtype_eq_map,
        Grassmannian.mem_schubertSubvariety_iff_schubertIndex_le] at hmem
      have hβα := Grassmannian.mem_schubertSubvariety_iff_schubertIndex_le.mp hL
      have hdiff : Grassmannian.schubertIndex b L ∈
          {β : Fin ℓ ↪o Fin m | β ≤ α ∧ ¬ (β ≤ liftToFullEmb (schubertStepPred α hnc))} :=
        ⟨hβα, hmem⟩
      rw [diff_index_eq_last_eq α hnc hlast] at hdiff
      exact ⟨Grassmannian.schubertIndex b L, hdiff,
        Grassmannian.mem_schubertCell_schubertIndex b L⟩
  · rintro (h1 | ⟨β, ⟨hβα, _⟩, hLβ⟩)
    · exact schubertSubvariety_stepPred_subset b α hnc h1
    · exact Grassmannian.mem_schubertSubvariety_iff_exists_cell.mpr ⟨β, hβα, hLβ⟩

end CellularDecomposition

/-! ### 2. Complement `F_α`, RREF Matrices, and String Decomposition (`\eqref{cm}`–`\eqref{t}`) -/

section StringDecomposition

/-- The complement `F_α(ℓ, V_m, b) := Ω_α(ℓ, V_m, b) \ Ω_{α'}(ℓ, V_{m-1}, b')`. -/
noncomputable def schubertComplement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    Set (Grassmannian K ℓ V) :=
  Grassmannian.schubertSubvariety b α \
    (Grassmannian.map (hyperplaneSubmodule b).subtype (hyperplaneSubmodule b).injective_subtype ''
      Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc))

/-- Definitional unfolding of `schubertComplement`. -/
theorem schubertComplement_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    schubertComplement b α hnc =
      Grassmannian.schubertSubvariety b α \
        (Grassmannian.map (hyperplaneSubmodule b).subtype
          (hyperplaneSubmodule b).injective_subtype ''
          Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) := by rfl

/-- Membership characterization of `schubertComplement`. -/
theorem mem_schubertComplement_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    {b : Module.Basis (Fin m) K V} {α : Fin ℓ ↪o Fin m} {hnc : ¬ IsConsecutive α}
    {L : Grassmannian K ℓ V} :
    L ∈ schubertComplement b α hnc ↔
      L ∈ Grassmannian.schubertSubvariety b α ∧
        L ∉ Grassmannian.map (hyperplaneSubmodule b).subtype
          (hyperplaneSubmodule b).injective_subtype ''
          Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc) := Iff.rfl

/-- Under `α_{ℓ-1} = m - 1`, `L ∈ F_α ↔ L ∈ Ω_α ∧ ¬ (L ≤ V_{m-1})`. -/
theorem mem_schubertComplement_iff_not_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {L : Grassmannian K ℓ V} :
    L ∈ schubertComplement b α hnc ↔
      L ∈ Grassmannian.schubertSubvariety b α ∧ ¬ (L.submodule ≤ hyperplaneSubmodule b) := by
  rw [mem_schubertComplement_iff, schubertSubvariety_stepPred_eq_inter b α hnc hlast]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

/-- Under `α_{ℓ-1} = m - 1`, `L ∈ F_α ↔ L ∈ Ω_α ∧ (schubertIndex b L)_{ℓ-1} = m - 1`. -/
theorem mem_schubertComplement_iff_last_pivot {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {L : Grassmannian K ℓ V} :
    L ∈ schubertComplement b α hnc ↔
      L ∈ Grassmannian.schubertSubvariety b α ∧
        (Grassmannian.schubertIndex b L ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
          (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1 := by
  have hℓ := two_le_of_not_isConsecutive hnc
  have hℓm := lt_of_not_isConsecutive hnc
  rw [mem_schubertComplement_iff_not_le b α hnc hlast,
    last_val_schubertIndex_eq_iff (by omega) (by omega) b L]

/-- Cellular decomposition of `F_α` as the union of cells `C_β(b)` with `β ≤ α` and
`β_{ℓ-1} = m - 1`. -/
theorem schubertComplement_eq_biUnion {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1) :
    schubertComplement b α hnc =
      ⋃ β ∈ {β : Fin ℓ ↪o Fin m | β ≤ α ∧
        (β ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
          (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1},
        Grassmannian.schubertCell b β := by
  rw [schubertComplement_def, schubertSubvariety_eq_union_diff b α hnc hlast,
    Set.union_sdiff_left, (disjoint_map_stepPred_biUnion_last_eq b α hnc hlast).symm.sdiff_eq_left]

/-- The right-row-reduced echelon (RREF) matrix of `L : Grassmannian K ℓ V` relative to `b`. -/
noncomputable def rrefMatrix {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (L : Grassmannian K ℓ V) : Matrix (Fin ℓ) (Fin m) K :=
  fun i j ↦ b.repr (b.flagEchelon L.submodule (Grassmannian.schubertIndex b L i)) j

/-- Definitional unfolding of `rrefMatrix`. -/
theorem rrefMatrix_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (L : Grassmannian K ℓ V) (i : Fin ℓ) (j : Fin m) :
    rrefMatrix b L i j =
      b.repr (b.flagEchelon L.submodule (Grassmannian.schubertIndex b L i)) j := by rfl

/-- Injectivity of the RREF matrix representation `rrefMatrix b`. -/
theorem rrefMatrix_injective {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) : Function.Injective (rrefMatrix (ℓ := ℓ) b) := by
  intro L₁ L₂ hM
  have hrow : ∀ i : Fin ℓ,
      b.flagEchelon L₁.submodule (Grassmannian.schubertIndex b L₁ i) =
        b.flagEchelon L₂.submodule (Grassmannian.schubertIndex b L₂ i) := fun i ↦
    b.repr.injective (Finsupp.ext fun j ↦ congr_fun (congr_fun hM i) j)
  apply Grassmannian.ext
  rw [← Grassmannian.span_flagEchelon_of_mem_schubertCell
        (Grassmannian.mem_schubertCell_schubertIndex b L₁),
      ← Grassmannian.span_flagEchelon_of_mem_schubertCell
        (Grassmannian.mem_schubertCell_schubertIndex b L₂)]
  congr 1; ext v; simp [hrow]

/-- The RREF matrix set `M_α(ℓ, m)` corresponding to `Ω_α(ℓ, V_m, b)`. -/
noncomputable def schubertRREFSet {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) : Set (Matrix (Fin ℓ) (Fin m) K) :=
  rrefMatrix b '' Grassmannian.schubertSubvariety b α

/-- Definitional unfolding of `schubertRREFSet`. -/
theorem schubertRREFSet_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    schubertRREFSet b α = rrefMatrix b '' Grassmannian.schubertSubvariety b α := by rfl

/-- The last-pivot RREF matrix set `T_α(ℓ, m)` corresponding to `F_α(ℓ, V_m, b)`. -/
noncomputable def lastPivotRREFSet {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    Set (Matrix (Fin ℓ) (Fin m) K) :=
  rrefMatrix b '' schubertComplement b α hnc

/-- Definitional unfolding of `lastPivotRREFSet`. -/
theorem lastPivotRREFSet_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) :
    lastPivotRREFSet b α hnc = rrefMatrix b '' schubertComplement b α hnc := by rfl

/-- Natural bijection between `Ω_α(ℓ, V_m, b)` and `M_α(ℓ, m)`. -/
noncomputable def schubertSubvarietyEquivRREF {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    Grassmannian.schubertSubvariety b α ≃ schubertRREFSet b α :=
  Equiv.Set.image (rrefMatrix b) (Grassmannian.schubertSubvariety b α) (rrefMatrix_injective b)

/-- Natural bijection between `F_α(ℓ, V_m, b)` and `T_α(ℓ, m)`. -/
noncomputable def schubertComplementEquivLastPivotRREF {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hnc : ¬ IsConsecutive α) :
    schubertComplement b α hnc ≃ lastPivotRREFSet b α hnc :=
  Equiv.Set.image (rrefMatrix b) (schubertComplement b α hnc) (rrefMatrix_injective b)

private lemma finrank_comap_hyperplane {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 0 < ℓ) (hm : 0 < m) (b : Module.Basis (Fin m) K V)
    (L : Grassmannian K ℓ V) (hnot : ¬ (L.submodule ≤ hyperplaneSubmodule b)) :
    Module.finrank K ↥(L.submodule.comap (hyperplaneSubmodule b).subtype) = ℓ - 1 := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  let f := (hyperplaneSubmodule b).subtype
  have hf := (hyperplaneSubmodule b).injective_subtype
  have hmap : (L.submodule.comap f).map f = L.submodule ⊓ hyperplaneSubmodule b := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
  have heq_fin : Module.finrank K ↥(L.submodule.comap f) =
      Module.finrank K ↥(L.submodule ⊓ hyperplaneSubmodule b) := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective f hf _).finrank_eq
  rw [heq_fin, hyperplaneSubmodule_def, b.finrank_inf_flag]
  have hcell := Grassmannian.mem_schubertCell_iff.mp
    (Grassmannian.mem_schubertCell_schubertIndex b L)
  have hlast := (last_val_schubertIndex_eq_iff hℓ hm b L).mpr hnot
  let γ := Grassmannian.schubertIndex b L
  let lastM : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hfilt : (b.flagPivots L.submodule).filter
      (fun i : Fin m ↦ i.castSucc < ⟨m - 1, Nat.sub_lt_succ m 1⟩) =
      (b.flagPivots L.submodule).erase lastM := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Fin.lt_def, Fin.val_castSucc, ne_eq,
      Fin.ext_iff, lastM]
    constructor
    · rintro ⟨hi, hlt⟩; exact ⟨by omega, hi⟩
    · rintro ⟨hne, hi⟩; exact ⟨hi, by omega⟩
  have hmem_last : lastM ∈ b.flagPivots L.submodule := by
    rw [hcell, Finset.mem_image]
    exact ⟨⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩, Finset.mem_univ _, Fin.ext hlast⟩
  rw [hfilt, Finset.card_erase_of_mem hmem_last, b.card_flagPivots, L.finrank_submodule]

private lemma intersect_mem_schubertCell {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 0 < ℓ) (hm : 0 < m) (b : Module.Basis (Fin m) K V)
    (L : Grassmannian K ℓ V) (hnot : ¬ (L.submodule ≤ hyperplaneSubmodule b))
    (L' : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b))
    (hL' : L'.submodule = L.submodule.comap (hyperplaneSubmodule b).subtype) :
    L' ∈ Grassmannian.schubertCell (truncBasis b)
      (schubertTrunc (Grassmannian.schubertIndex b L)) := by
  let f := (hyperplaneSubmodule b).subtype
  have hf := (hyperplaneSubmodule b).injective_subtype
  let γ := Grassmannian.schubertIndex b L
  have hlast := (last_val_schubertIndex_eq_iff hℓ hm b L).mpr hnot
  rw [Grassmannian.mem_schubertCell_iff_finrank_inf_flag]
  intro j
  have hmap : (L'.submodule ⊓ (truncBasis b).flag j).map f =
      L.submodule ⊓ b.flag ⟨j.1, by have := j.isLt; omega⟩ := by
    rw [Submodule.map_inf _ hf, hL', Submodule.map_comap_eq, Submodule.range_subtype,
      map_truncBasis_flag b j, inf_assoc]
    have hle : b.flag ⟨j.1, by have := j.isLt; omega⟩ ≤ hyperplaneSubmodule b := by
      rw [hyperplaneSubmodule_def]
      exact b.flag_mono (Fin.le_iff_val_le_val.mpr (by have := j.isLt; change j.1 ≤ m - 1; omega))
    exact inf_eq_right.mpr (le_trans inf_le_right hle)
  have hfin : Module.finrank K ↥(L'.submodule ⊓ (truncBasis b).flag j) =
      Module.finrank K ↥(L.submodule ⊓ b.flag ⟨j.1, by have := j.isLt; omega⟩) := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective f hf _).finrank_eq
  rw [hfin]
  have hLcell := (Grassmannian.mem_schubertCell_iff_finrank_inf_flag b γ L).mp
    (Grassmannian.mem_schubertCell_schubertIndex b L) ⟨j.1, by have := j.isLt; omega⟩
  rw [hLcell]
  refine Finset.card_bij (fun (i : Fin ℓ) hi ↦
      ⟨i.1, by
        have hlt : (γ i : ℕ) < j.1 := by simpa [Fin.lt_def] using (Finset.mem_filter.mp hi).2
        have hj := j.isLt
        have hi_lt := i.isLt
        by_contra hge
        have heq : i = ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ := Fin.ext (by dsimp only; omega)
        rw [heq] at hlt
        change (γ ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) = m - 1 at hlast
        omega⟩)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc,
        val_schubertTrunc] at hi ⊢
      exact hi)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le ℓ 1)⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castSucc,
        val_schubertTrunc] at hi ⊢
      exact hi, Fin.ext rfl⟩)

/-- Intersection map `L ↦ L ∩ V_{m-1}` from `F_α(ℓ, V_m, b)` to
`Ω_{\widecheck{α}}(ℓ - 1, V_{m-1}, b')`. -/
noncomputable def intersectHyperplane {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (L : schubertComplement b α hnc) :
    Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α) :=
  have hℓ := two_le_of_not_isConsecutive hnc
  have hℓm := lt_of_not_isConsecutive hnc
  have hnot := ((mem_schubertComplement_iff_not_le b α hnc hlast).mp L.2).2
  have hfin := finrank_comap_hyperplane (by omega) (by omega) b L.1 hnot
  have : FiniteDimensional K V := Module.Finite.of_basis b
  let L' : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b) :=
    ⟨L.1.submodule.comap (hyperplaneSubmodule b).subtype, inferInstance, hfin⟩
  have hcell := intersect_mem_schubertCell (by omega) (by omega) b L.1 hnot L' rfl
  have hβα := Grassmannian.mem_schubertSubvariety_iff_schubertIndex_le.mp
    ((mem_schubertComplement_iff_not_le b α hnc hlast).mp L.2).1
  ⟨L', Grassmannian.mem_schubertSubvariety_iff_exists_cell.mpr
    ⟨schubertTrunc (Grassmannian.schubertIndex b L.1),
      fun i ↦ Fin.le_iff_val_le_val.mpr (by
        rw [val_schubertTrunc, val_schubertTrunc]
        exact Fin.le_iff_val_le_val.mp (hβα _)), hcell⟩⟩

/-- The image of `(intersectHyperplane ... L).submodule` in `V` is `L.submodule ⊓ V_{m-1}`. -/
theorem intersectHyperplane_submodule_map {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (L : schubertComplement b α hnc) :
    (intersectHyperplane b α hnc hlast L).1.submodule.map (hyperplaneSubmodule b).subtype =
      L.1.submodule ⊓ hyperplaneSubmodule b := by
  rw [Grassmannian.submodule_def]
  dsimp only [intersectHyperplane]
  rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]

/-- The Schubert index of `intersectHyperplane ... L` is `schubertTrunc (schubertIndex b L)`. -/
theorem schubertIndex_intersectHyperplane {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (L : schubertComplement b α hnc) :
    Grassmannian.schubertIndex (truncBasis b) (intersectHyperplane b α hnc hlast L).1 =
      schubertTrunc (Grassmannian.schubertIndex b L.1) := by
  have hℓ := two_le_of_not_isConsecutive hnc
  have hℓm := lt_of_not_isConsecutive hnc
  have hnot := ((mem_schubertComplement_iff_not_le b α hnc hlast).mp L.2).2
  exact Grassmannian.schubertIndex_eq_of_mem_schubertCell
    (intersect_mem_schubertCell (by omega) (by omega) b L.1 hnot _
      (by rw [Grassmannian.submodule_def]; dsimp only [intersectHyperplane]))

/-- The `i`-th flag echelon vector of `L ∩ V_{m-1}` equals the `i`-th flag echelon vector of `L`. -/
theorem flagEchelon_intersectHyperplane {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (L : schubertComplement b α hnc) (i : Fin (ℓ - 1)) :
    (((truncBasis b).flagEchelon (intersectHyperplane b α hnc hlast L).1.submodule
        (schubertTrunc (Grassmannian.schubertIndex b L.1) i) : hyperplaneSubmodule b) : V) =
      b.flagEchelon L.1.submodule
        (Grassmannian.schubertIndex b L.1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le ℓ 1)⟩) := by
  have hℓ := two_le_of_not_isConsecutive hnc
  have hℓm := lt_of_not_isConsecutive hnc
  let Lc := (intersectHyperplane b α hnc hlast L).1
  let γ := Grassmannian.schubertIndex b L.1
  let γc := schubertTrunc γ
  have hγL : b.flagPivots L.1.submodule = Finset.univ.image γ :=
    Grassmannian.mem_schubertCell_iff.mp (Grassmannian.mem_schubertCell_schubertIndex b L.1)
  have hγLc : (truncBasis b).flagPivots Lc.submodule = Finset.univ.image γc := by
    dsimp only [γc, γ]
    rw [← schubertIndex_intersectHyperplane b α hnc hlast L]
    exact Grassmannian.mem_schubertCell_iff.mp
      (Grassmannian.mem_schubertCell_schubertIndex (truncBasis b) Lc)
  let pi : Fin m := γ ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le ℓ 1)⟩
  let w : hyperplaneSubmodule b := (truncBasis b).flagEchelon Lc.submodule (γc i)
  have hw_mem_L : (w : V) ∈ L.1.submodule := by
    have hmem : (w : V) ∈ Lc.submodule.map (hyperplaneSubmodule b).subtype :=
      Submodule.mem_map_of_mem ((truncBasis b).flagEchelon_mem Lc.submodule (γc i))
    rw [intersectHyperplane_submodule_map b α hnc hlast L] at hmem
    exact hmem.1
  refine b.eq_flagEchelon (i := pi) hw_mem_L fun j hj ↦ ?_
  rw [hγL, Finset.mem_image] at hj
  rcases hj with ⟨r, -, rfl⟩
  by_cases hr : (r : ℕ) < ℓ - 1
  · have hr' : γ r = ⟨(γc ⟨r.1, hr⟩ : ℕ),
        Nat.lt_of_lt_of_le (γc ⟨r.1, hr⟩).isLt (Nat.sub_le m 1)⟩ :=
      Fin.ext (by simp [γc, val_schubertTrunc])
    rw [hr', coe_repr_truncBasis_eq b w (γc ⟨r.1, hr⟩),
      (truncBasis b).repr_flagEchelon (γc i)
        (hγLc ▸ Finset.mem_image_of_mem γc (Finset.mem_univ (⟨r.1, hr⟩ : Fin (ℓ - 1))))]
    simp only [Finsupp.single_apply, Fin.ext_iff, pi, γc, val_schubertTrunc]
  · have hrlast : r = ⟨ℓ - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ :=
      Fin.ext (by have := r.isLt; dsimp only; omega)
    have hγlast := ((mem_schubertComplement_iff_last_pivot b α hnc hlast).mp L.2).2
    have hγr : γ r = ⟨m - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ :=
      Fin.ext (by rw [hrlast]; exact hγlast)
    rw [hγr, repr_last_eq_zero_of_mem_hyperplane (by omega) b w]
    have hne : pi ≠ ⟨m - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := fun h ↦ by
      have h1 := congr_arg Fin.val h
      have h2 := (γc i).isLt
      have h3 : (γc i : ℕ) = (pi : ℕ) := val_schubertTrunc γ i
      dsimp only at h1
      omega
    simp [hne]

private lemma card_compl_flagPivots_trunc {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (b : Module.Basis (Fin m) K V)
    (Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b)) :
    ((truncBasis b).flagPivots Lc.submodule)ᶜ.card = m - ℓ := by
  rw [Finset.card_compl, Fintype.card_fin, (truncBasis b).card_flagPivots, Lc.finrank_submodule]
  omega

/-- The increasing enumeration `Fin (m - ℓ) ↪o Fin (m - 1)` of the non-pivot columns of
`Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b)`. -/
noncomputable def nonPivotEmb {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (b : Module.Basis (Fin m) K V)
    (Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b)) : Fin (m - ℓ) ↪o Fin (m - 1) :=
  ((truncBasis b).flagPivots Lc.submodule)ᶜ.orderEmbOfFin
    (card_compl_flagPivots_trunc hℓ hℓm b Lc)

/-- Every value of `nonPivotEmb` is not a flag pivot of `Lc`. -/
theorem nonPivotEmb_notMem_flagPivots {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (b : Module.Basis (Fin m) K V)
    (Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b)) (j : Fin (m - ℓ)) :
    nonPivotEmb hℓ hℓm b Lc j ∉ (truncBasis b).flagPivots Lc.submodule :=
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ (card_compl_flagPivots_trunc hℓ hℓm b Lc) j)

/-- The string projection `s : F_α(ℓ, V_m, b) → (Fin (m - ℓ) → K)` extracting the `m - ℓ`
non-pivot entries of the last RREF row in increasing column order. -/
noncomputable def stringProj {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (L : schubertComplement b α hnc) : Fin (m - ℓ) → K :=
  have hℓ := two_le_of_not_isConsecutive hnc
  have hℓm := lt_of_not_isConsecutive hnc
  let Lc := (intersectHyperplane b α hnc hlast L).1
  let lastM : Fin m := ⟨m - 1, by omega⟩
  fun j ↦ b.repr (b.flagEchelon L.1.submodule lastM)
    ⟨(nonPivotEmb (by omega) (by omega) b Lc j : ℕ),
      Nat.lt_of_lt_of_le (nonPivotEmb (by omega) (by omega) b Lc j).isLt (Nat.sub_le m 1)⟩

/-- The vector `c(Lc, ν) ∈ V_{m-1}` placing `ν` on the non-pivot columns of `Lc`. -/
noncomputable def stringVec {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (b : Module.Basis (Fin m) K V)
    (Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b)) (ν : Fin (m - ℓ) → K) :
    hyperplaneSubmodule b :=
  ∑ j : Fin (m - ℓ), ν j • truncBasis b (nonPivotEmb hℓ hℓm b Lc j)

private lemma repr_stringVec_nonPivot {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (b : Module.Basis (Fin m) K V)
    (Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b)) (ν : Fin (m - ℓ) → K)
    (j : Fin (m - ℓ)) :
    (truncBasis b).repr (stringVec hℓ hℓm b Lc ν) (nonPivotEmb hℓ hℓm b Lc j) = ν j := by
  rw [← (truncBasis b).coord_apply, stringVec, map_sum]
  rw [Finset.sum_eq_single j]
  · simp [(truncBasis b).coord_apply, map_smul, (truncBasis b).repr_self]
  · intro i _ hij
    have hne : nonPivotEmb hℓ hℓm b Lc i ≠ nonPivotEmb hℓ hℓm b Lc j :=
      fun h ↦ hij ((nonPivotEmb hℓ hℓm b Lc).injective h)
    simp [(truncBasis b).coord_apply, map_smul, (truncBasis b).repr_self, hne]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma repr_stringVec_pivot {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (b : Module.Basis (Fin m) K V)
    (Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule b)) (ν : Fin (m - ℓ) → K)
    {p : Fin (m - 1)} (hp : p ∈ (truncBasis b).flagPivots Lc.submodule) :
    (truncBasis b).repr (stringVec hℓ hℓm b Lc ν) p = 0 := by
  rw [← (truncBasis b).coord_apply, stringVec, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : nonPivotEmb hℓ hℓm b Lc i ≠ p := fun h ↦
    nonPivotEmb_notMem_flagPivots hℓ hℓm b Lc i (h ▸ hp)
  simp [(truncBasis b).coord_apply, map_smul, (truncBasis b).repr_self, hne]

private def snocLastEmb {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (γc : Fin (ℓ - 1) ↪o Fin (m - 1)) :
    Fin ℓ ↪o Fin m :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin ℓ ↦
      if hi : (i : ℕ) < ℓ - 1 then
        ⟨(γc ⟨i.1, hi⟩ : ℕ), Nat.lt_of_lt_of_le (γc ⟨i.1, hi⟩).isLt (Nat.sub_le m 1)⟩
      else ⟨m - 1, by omega⟩)
    (fun i j hij ↦ by
      have hij' : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hij
      dsimp only
      split_ifs with h1 h2 h2
      · exact Fin.lt_def.mpr (Fin.lt_def.mp (γc.strictMono (Fin.lt_def.mpr hij')))
      · exact Fin.lt_def.mpr (γc ⟨i.1, h1⟩).isLt
      · omega
      · omega)

private lemma snocLastEmb_apply {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (γc : Fin (ℓ - 1) ↪o Fin (m - 1)) (i : Fin ℓ) :
    snocLastEmb hℓ hm γc i =
      if hi : (i : ℕ) < ℓ - 1 then
        ⟨(γc ⟨i.1, hi⟩ : ℕ), Nat.lt_of_lt_of_le (γc ⟨i.1, hi⟩).isLt (Nat.sub_le m 1)⟩
      else ⟨m - 1, by omega⟩ := rfl

private lemma buildSubspace_mem_complement {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (ν : Fin (m - ℓ) → K)
    (Lc : Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) :
    have : FiniteDimensional K V := Module.Finite.of_basis b
    let hℓ := two_le_of_not_isConsecutive hnc
    let hℓm := lt_of_not_isConsecutive hnc
    let lastM : Fin m := ⟨m - 1, by omega⟩
    let u : V := b lastM + (stringVec (by omega) (by omega) b Lc.1 ν : V)
    let W : Submodule K V := (Lc.1.submodule.map (hyperplaneSubmodule b).subtype) ⊔ (K ∙ u)
    ∃ hfin : Module.finrank K W = ℓ,
      (⟨W, inferInstance, hfin⟩ : Grassmannian K ℓ V) ∈ schubertComplement b α hnc ∧
      b.flagEchelon W lastM = u := by
  have hℓ := two_le_of_not_isConsecutive hnc
  have hℓm := lt_of_not_isConsecutive hnc
  have : FiniteDimensional K V := Module.Finite.of_basis b
  let lastM : Fin m := ⟨m - 1, by omega⟩
  let u : V := b lastM + (stringVec (by omega) (by omega) b Lc.1 ν : V)
  let W : Submodule K V := (Lc.1.submodule.map (hyperplaneSubmodule b).subtype) ⊔ (K ∙ u)
  let γc := Grassmannian.schubertIndex (truncBasis b) Lc.1
  let γ := snocLastEmb (by omega) (by omega) γc
  have hγc_piv : (truncBasis b).flagPivots Lc.1.submodule = Finset.univ.image γc :=
    Grassmannian.mem_schubertCell_iff.mp
      (Grassmannian.mem_schubertCell_schubertIndex (truncBasis b) Lc.1)
  have hu_last : b.repr u lastM = 1 := by
    simp only [u, map_add, b.repr_self, Finsupp.add_apply, Finsupp.single_eq_same]
    rw [repr_last_eq_zero_of_mem_hyperplane (by omega) b, add_zero]
  have hu_not_H : u ∉ hyperplaneSubmodule b := fun h ↦ by
    have := (mem_hyperplaneSubmodule_iff (by omega) b u).mp h
    rw [hu_last] at this; exact one_ne_zero this
  have hdisj : Disjoint (Lc.1.submodule.map (hyperplaneSubmodule b).subtype) (K ∙ u) := by
    rw [Submodule.disjoint_span_singleton]
    intro hu_mem
    exact False.elim (hu_not_H (Submodule.map_subtype_le _ _ hu_mem))
  have hfin_map :
      Module.finrank K ↥(Lc.1.submodule.map (hyperplaneSubmodule b).subtype) = ℓ - 1 := by
    rw [(Submodule.equivMapOfInjective (hyperplaneSubmodule b).subtype
      (hyperplaneSubmodule b).injective_subtype _).symm.finrank_eq, Lc.1.finrank_submodule]
  have hu_ne : u ≠ 0 := fun h ↦ hu_not_H (h ▸ Submodule.zero_mem _)
  have hfinW : Module.finrank K W = ℓ := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (Lc.1.submodule.map (hyperplaneSubmodule b).subtype) (K ∙ u)
    rw [hdisj.eq_bot, finrank_bot, add_zero, hfin_map, finrank_span_singleton hu_ne] at hadd
    dsimp only [W]
    omega
  -- Compute flagPivots W = Finset.univ.image γ via flagPivots_span_eq
  let S : Finset (Fin m) := Finset.univ.image γ
  let v : S → V := fun s ↦
    if hs : (s.1 : ℕ) < m - 1 then
      ((truncBasis b).flagEchelon Lc.1.submodule ⟨s.1.1, hs⟩ : V)
    else u
  have hspan_v : Submodule.span K (Set.range v) = W := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      dsimp only [v]
      split_ifs with hs
      · exact Submodule.mem_sup_left
          (Submodule.mem_map_of_mem ((truncBasis b).flagEchelon_mem Lc.1.submodule _))
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
    · refine sup_le ?_ ?_
      · rw [← (truncBasis b).span_flagEchelon (W := Lc.1.submodule), Submodule.map_span,
          Submodule.span_le]
        rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
        have hp : p.1 ∈ Finset.univ.image γc := hγc_piv ▸ p.2
        rcases Finset.mem_image.mp hp with ⟨i, -, hi⟩
        have hmemS : (⟨p.1.1, Nat.lt_of_lt_of_le p.1.isLt (Nat.sub_le m 1)⟩ : Fin m) ∈ S := by
          rw [Finset.mem_image]
          refine ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le ℓ 1)⟩, Finset.mem_univ _, ?_⟩
          ext; rw [snocLastEmb_apply]; simp only [i.isLt, ↓reduceDIte]
          exact congr_arg Fin.val hi
        refine Submodule.subset_span ⟨⟨⟨p.1.1, _⟩, hmemS⟩, ?_⟩
        dsimp only [v]
        simp [p.1.isLt]
      · rw [Submodule.span_singleton_le_iff_mem]
        have hlastS : lastM ∈ S := by
          rw [Finset.mem_image]
          refine ⟨⟨ℓ - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          ext; rw [snocLastEmb_apply]; simp [lastM]
        refine Submodule.subset_span ⟨⟨lastM, hlastS⟩, ?_⟩
        dsimp only [v]
        rw [dite_eq_right_iff.mpr (fun h ↦ by simp [lastM] at h)]
  have hv_flag : ∀ s : S, v s ∈ b.flag s.1.succ := fun s ↦ by
    dsimp only [v]
    split_ifs with hs
    · have hmem :
          (((truncBasis b).flagEchelon Lc.1.submodule ⟨s.1.1, hs⟩ : hyperplaneSubmodule b) : V) ∈
            ((truncBasis b).flag (⟨s.1.1, hs⟩ : Fin (m - 1)).succ).map
              (hyperplaneSubmodule b).subtype :=
        Submodule.mem_map_of_mem ((truncBasis b).flagEchelon_mem_flag Lc.1.submodule ⟨s.1.1, hs⟩)
      rw [map_truncBasis_flag] at hmem
      exact hmem
    · have hs_last : s.1 = lastM := Fin.ext (by have := s.1.isLt; simp only [lastM]; omega)
      rw [hs_last]
      have htop : b.flag lastM.succ = ⊤ := by
        rw [Module.Basis.flag, eq_top_iff]
        intro x _
        refine Submodule.span_mono (fun y hy ↦ ?_) (by rw [b.span_eq]; trivial)
        rcases Set.mem_range.mp hy with ⟨j, rfl⟩
        exact ⟨j, Fin.lt_def.mpr (by simp [lastM]; omega), rfl⟩
      rw [htop]; trivial
  have hmem_piv_of_lt : ∀ t ∈ S, ∀ ht : (t : ℕ) < m - 1,
      (⟨t.1, ht⟩ : Fin (m - 1)) ∈ (truncBasis b).flagPivots Lc.1.submodule := fun t htS ht ↦ by
    rcases Finset.mem_image.mp htS with ⟨i, -, hi⟩
    rw [hγc_piv, Finset.mem_image]
    by_cases hi' : (i : ℕ) < ℓ - 1
    · refine ⟨⟨i.1, hi'⟩, Finset.mem_univ _, Fin.ext ?_⟩
      have h1 := congr_arg Fin.val hi
      dsimp only [γ] at h1
      rw [snocLastEmb_apply] at h1
      simpa [hi'] using h1
    · exfalso
      have h1 := congr_arg Fin.val hi
      dsimp only [γ] at h1
      rw [snocLastEmb_apply] at h1
      simp only [hi', ↓reduceDIte] at h1
      omega
  have hv_repr : ∀ s : S, ∀ t ∈ S, b.repr (v s) t = Finsupp.single s.1 1 t := fun s t htS ↦ by
    dsimp only [v]
    split_ifs with hs
    · by_cases ht : (t : ℕ) < m - 1
      · have ht_eq : t = ⟨(⟨t.1, ht⟩ : Fin (m - 1)).1,
            Nat.lt_of_lt_of_le (⟨t.1, ht⟩ : Fin (m - 1)).isLt (Nat.sub_le m 1)⟩ := Fin.ext rfl
        rw [ht_eq, coe_repr_truncBasis_eq b _ ⟨t.1, ht⟩,
          (truncBasis b).repr_flagEchelon ⟨s.1.1, hs⟩ (hmem_piv_of_lt t htS ht)]
        simp only [Finsupp.single_apply, Fin.ext_iff]
      · have ht_last : t = lastM := Fin.ext (by have := t.isLt; simp only [lastM]; omega)
        rw [ht_last, repr_last_eq_zero_of_mem_hyperplane (by omega) b]
        have hne : s.1 ≠ lastM := fun h ↦ by
          have := congr_arg Fin.val h; simp [lastM] at this; omega
        simp [hne]
    · have hs_last : s.1 = lastM := Fin.ext (by have := s.1.isLt; simp only [lastM]; omega)
      rw [hs_last]
      by_cases ht : (t : ℕ) < m - 1
      · have ht_eq : t = ⟨(⟨t.1, ht⟩ : Fin (m - 1)).1,
            Nat.lt_of_lt_of_le (⟨t.1, ht⟩ : Fin (m - 1)).isLt (Nat.sub_le m 1)⟩ := Fin.ext rfl
        have hne : lastM ≠ t := fun h ↦ by
          have := congr_arg Fin.val h; simp [lastM] at this; omega
        rw [Finsupp.single_eq_of_ne hne.symm]
        simp only [u, map_add, b.repr_self, Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm,
          zero_add]
        rw [ht_eq, coe_repr_truncBasis_eq, repr_stringVec_pivot _ _ _ _ _ (hmem_piv_of_lt t htS ht)]
      · have ht_last : t = lastM := Fin.ext (by have := t.isLt; simp only [lastM]; omega)
        rw [ht_last, hu_last, Finsupp.single_eq_same]
  have hpivW : b.flagPivots W = S := by
    rw [← hspan_v]; exact b.flagPivots_span_eq hv_flag hv_repr
  have hlast_mem_W : lastM ∈ b.flagPivots W := by
    rw [hpivW, Finset.mem_image]
    exact ⟨⟨ℓ - 1, by omega⟩, Finset.mem_univ _,
      Fin.ext (by dsimp only [γ]; rw [snocLastEmb_apply]; simp [lastM])⟩
  have hech_u : b.flagEchelon W lastM = u := by
    refine (b.eq_flagEchelon (i := lastM)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)) fun t ht ↦ ?_).symm
    rw [hpivW] at ht
    have hlastS : lastM ∈ S := hpivW ▸ hlast_mem_W
    have hv := hv_repr ⟨lastM, hlastS⟩ t ht
    dsimp only [v] at hv
    rwa [dite_eq_right_iff.mpr (fun h ↦ by simp [lastM] at h)] at hv
  let L : Grassmannian K ℓ V := ⟨W, inferInstance, hfinW⟩
  have hcellL : L ∈ Grassmannian.schubertCell b γ := Grassmannian.mem_schubertCell_iff.mpr hpivW
  have hγα : γ ≤ α := fun i ↦ Fin.le_iff_val_le_val.mpr <| by
    dsimp only [γ]
    rw [snocLastEmb_apply]
    split_ifs with hi
    · have hle := Grassmannian.mem_schubertSubvariety_iff_schubertIndex_le.mp Lc.2
      have h1 := Fin.le_iff_val_le_val.mp (hle ⟨i.1, hi⟩)
      simpa [val_schubertTrunc] using h1
    · have heq : i = ⟨ℓ - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
      rw [heq]; exact hlast.symm.le
  have hLmem : L ∈ schubertComplement b α hnc := by
    rw [mem_schubertComplement_iff_last_pivot b α hnc hlast]
    refine ⟨Grassmannian.mem_schubertSubvariety_iff_exists_cell.mpr ⟨γ, hγα, hcellL⟩, ?_⟩
    rw [Grassmannian.schubertIndex_eq_of_mem_schubertCell hcellL]
    dsimp only [γ]; rw [snocLastEmb_apply]; simp
  exact ⟨hfinW, hLmem, hech_u⟩

/-- The string decomposition equivalence `F_α(ℓ, V_m, b) ≃ (Fin (m - ℓ) → K) × Ω_{\widecheck{α}}`,
sending `L` to `(stringProj L, L ∩ V_{m-1})`. -/
noncomputable def schubertComplementEquivProd {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1) :
    schubertComplement b α hnc ≃
      (Fin (m - ℓ) → K) × Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α) where
  toFun L := (stringProj b α hnc hlast L, intersectHyperplane b α hnc hlast L)
  invFun p :=
    have : FiniteDimensional K V := Module.Finite.of_basis b
    have hℓ := two_le_of_not_isConsecutive hnc
    have hℓm := lt_of_not_isConsecutive hnc
    let h := buildSubspace_mem_complement b α hnc hlast p.1 p.2
    ⟨⟨(p.2.1.submodule.map (hyperplaneSubmodule b).subtype) ⊔
        (K ∙ (b ⟨m - 1, by omega⟩ + (stringVec (by omega) (by omega) b p.2.1 p.1 : V))),
      inferInstance, h.choose⟩, h.choose_spec.1⟩
  left_inv L := by
    have hℓ := two_le_of_not_isConsecutive hnc
    have hℓm := lt_of_not_isConsecutive hnc
    let lastM : Fin m := ⟨m - 1, by omega⟩
    let Lc := (intersectHyperplane b α hnc hlast L).1
    let ν := stringProj b α hnc hlast L
    let u := b lastM + (stringVec (by omega) (by omega) b Lc ν : V)
    apply Subtype.ext; apply Grassmannian.ext
    change (Lc.submodule.map (hyperplaneSubmodule b).subtype) ⊔ (K ∙ u) = L.1.submodule
    -- Prove `b.flagEchelon L.1.submodule lastM = u`
    let γ := Grassmannian.schubertIndex b L.1
    have hγL : b.flagPivots L.1.submodule = Finset.univ.image γ :=
      Grassmannian.mem_schubertCell_iff.mp (Grassmannian.mem_schubertCell_schubertIndex b L.1)
    have hγlast := ((mem_schubertComplement_iff_last_pivot b α hnc hlast).mp L.2).2
    have hlast_piv : lastM ∈ b.flagPivots L.1.submodule := by
      rw [hγL, Finset.mem_image]
      exact ⟨⟨ℓ - 1, by omega⟩, Finset.mem_univ _, Fin.ext hγlast⟩
    have hγLc : (truncBasis b).flagPivots Lc.submodule = Finset.univ.image (schubertTrunc γ) := by
      rw [← schubertIndex_intersectHyperplane b α hnc hlast L]
      exact Grassmannian.mem_schubertCell_iff.mp
        (Grassmannian.mem_schubertCell_schubertIndex (truncBasis b) Lc)
    have hech_eq : b.flagEchelon L.1.submodule lastM = u := by
      apply b.repr.injective; ext t
      by_cases ht : (t : ℕ) < m - 1
      · let t' : Fin (m - 1) := ⟨t.1, ht⟩
        have ht_eq : t = ⟨t'.1, Nat.lt_of_lt_of_le t'.isLt (Nat.sub_le m 1)⟩ := Fin.ext rfl
        have hne : lastM ≠ t := fun h ↦ by
          have := congr_arg Fin.val h; simp [lastM] at this; omega
        simp only [u, map_add, b.repr_self, Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm,
          zero_add]
        rw [ht_eq, coe_repr_truncBasis_eq b]
        by_cases hp : t' ∈ (truncBasis b).flagPivots Lc.submodule
        · rw [repr_stringVec_pivot _ _ _ _ _ hp]
          rw [hγLc, Finset.mem_image] at hp
          rcases hp with ⟨i, -, hi⟩
          have ht_piv : t ∈ b.flagPivots L.1.submodule := by
            rw [hγL, Finset.mem_image]
            refine ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le ℓ 1)⟩, Finset.mem_univ _, ?_⟩
            ext; rw [← val_schubertTrunc]; exact congr_arg Fin.val hi
          rw [← ht_eq, b.repr_flagEchelon lastM ht_piv, Finsupp.single_eq_of_ne hne.symm]
        · have hmemc : t' ∈ ((truncBasis b).flagPivots Lc.submodule)ᶜ := Finset.mem_compl.mpr hp
          have hrange := Finset.range_orderEmbOfFin ((truncBasis b).flagPivots Lc.submodule)ᶜ
            (card_compl_flagPivots_trunc (by omega) (by omega) b Lc)
          have ht'_mem : t' ∈ Set.range (nonPivotEmb (by omega) (by omega) b Lc) := by
            simpa [nonPivotEmb, hrange] using hmemc
          rcases ht'_mem with ⟨j, hj⟩
          rw [← hj, repr_stringVec_nonPivot]
          simp only [ν, stringProj, Lc, lastM, hj, t']
      · have ht_last : t = lastM := Fin.ext (by have := t.isLt; simp [lastM]; omega)
        rw [ht_last, b.repr_flagEchelon lastM hlast_piv, Finsupp.single_eq_same]
        simp only [u, map_add, b.repr_self, Finsupp.add_apply, Finsupp.single_eq_same]
        rw [repr_last_eq_zero_of_mem_hyperplane (by omega) b, add_zero]
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · rw [intersectHyperplane_submodule_map b α hnc hlast L]; exact inf_le_left
      · rw [Submodule.span_singleton_le_iff_mem, ← hech_eq]
        exact b.flagEchelon_mem L.1.submodule lastM
    · rw [← Grassmannian.span_flagEchelon_of_mem_schubertCell
        (Grassmannian.mem_schubertCell_schubertIndex b L.1), Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : (i : ℕ) < ℓ - 1
      · have h1 := flagEchelon_intersectHyperplane b α hnc hlast L ⟨i.1, hi⟩
        have heq_i : (⟨(⟨i.1, hi⟩ : Fin (ℓ - 1)).1,
            Nat.lt_of_lt_of_le (⟨i.1, hi⟩ : Fin (ℓ - 1)).isLt (Nat.sub_le ℓ 1)⟩ : Fin ℓ) = i :=
          Fin.ext rfl
        rw [heq_i] at h1
        dsimp only
        rw [← h1]
        exact Submodule.mem_sup_left
          (Submodule.mem_map_of_mem ((truncBasis b).flagEchelon_mem Lc.submodule _))
      · have hi_last : i = ⟨ℓ - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
        have hγi : γ i = lastM := Fin.ext (by rw [hi_last]; exact hγlast)
        change b.flagEchelon L.1.submodule (γ i) ∈ _
        rw [hγi, hech_eq]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  right_inv p := by
    rcases p with ⟨ν, Lc⟩
    have : FiniteDimensional K V := Module.Finite.of_basis b
    have hℓ := two_le_of_not_isConsecutive hnc
    have hℓm := lt_of_not_isConsecutive hnc
    let lastM : Fin m := ⟨m - 1, by omega⟩
    let u := b lastM + (stringVec (by omega) (by omega) b Lc.1 ν : V)
    let W : Submodule K V := (Lc.1.submodule.map (hyperplaneSubmodule b).subtype) ⊔ (K ∙ u)
    have hu_not_H : u ∉ hyperplaneSubmodule b := fun h ↦ by
      have h1 := (mem_hyperplaneSubmodule_iff (by omega) b u).mp h
      change b.repr u lastM = 0 at h1
      simp only [u, map_add, b.repr_self, Finsupp.add_apply, Finsupp.single_eq_same] at h1
      rw [repr_last_eq_zero_of_mem_hyperplane (by omega) b, add_zero] at h1
      exact one_ne_zero h1
    have hdisj_H : (K ∙ u) ⊓ hyperplaneSubmodule b = ⊥ := by
      rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx1
      rcases hx1 with ⟨a, rfl⟩
      by_cases ha : a = 0
      · simp [ha]
      · exfalso
        exact hu_not_H (by simpa [ha] using Submodule.smul_mem _ a⁻¹ hx2)
    have hinf : W ⊓ hyperplaneSubmodule b = Lc.1.submodule.map (hyperplaneSubmodule b).subtype := by
      refine le_antisymm ?_ (le_inf le_sup_left (Submodule.map_subtype_le _ _))
      intro x ⟨hxW, hxH⟩
      rcases Submodule.mem_sup.mp hxW with ⟨y, hy, z, hz, rfl⟩
      have hzH : z ∈ hyperplaneSubmodule b := by
        have hyH : y ∈ hyperplaneSubmodule b := Submodule.map_subtype_le _ _ hy
        simpa using Submodule.sub_mem (hyperplaneSubmodule b) hxH hyH
      have hz0 : z = 0 := by
        have hmem : z ∈ (K ∙ u) ⊓ hyperplaneSubmodule b := ⟨hz, hzH⟩
        rwa [hdisj_H, Submodule.mem_bot] at hmem
      simpa [hz0] using hy
    let L0 : schubertComplement b α hnc :=
      ⟨⟨W, inferInstance, (buildSubspace_mem_complement b α hnc hlast ν Lc).choose⟩,
        (buildSubspace_mem_complement b α hnc hlast ν Lc).choose_spec.1⟩
    have hLc_eq : intersectHyperplane b α hnc hlast L0 = Lc := by
      apply Subtype.ext; apply Grassmannian.ext
      apply Submodule.map_injective_of_injective (hyperplaneSubmodule b).injective_subtype
      rw [intersectHyperplane_submodule_map b α hnc hlast]
      change L0.1.submodule ⊓ hyperplaneSubmodule b = _
      rw [Grassmannian.submodule_def]
      exact hinf
    change (stringProj b α hnc hlast L0, intersectHyperplane b α hnc hlast L0) = (ν, Lc)
    apply Prod.ext
    · ext j
      have hech := (buildSubspace_mem_complement b α hnc hlast ν Lc).choose_spec.2
      have hL0_sub : L0.1.submodule = W := Grassmannian.submodule_def L0.1
      have hidx :
          (⟨(nonPivotEmb (by omega) (by omega) b
              (intersectHyperplane b α hnc hlast L0).1 j : ℕ),
            Nat.lt_of_lt_of_le (nonPivotEmb (by omega) (by omega) b _ j).isLt
              (Nat.sub_le m 1)⟩ : Fin m) =
          ⟨(nonPivotEmb (by omega) (by omega) b Lc.1 j : ℕ),
            Nat.lt_of_lt_of_le (nonPivotEmb (by omega) (by omega) b Lc.1 j).isLt
              (Nat.sub_le m 1)⟩ :=
        Fin.ext (by rw [hLc_eq])
      dsimp only [stringProj]
      rw [hidx, hL0_sub, hech]
      have hne : (⟨m - 1, by omega⟩ : Fin m) ≠
          ⟨(nonPivotEmb (by omega) (by omega) b Lc.1 j : ℕ),
            Nat.lt_of_lt_of_le (nonPivotEmb (by omega) (by omega) b Lc.1 j).isLt
              (Nat.sub_le m 1)⟩ :=
        fun h ↦ by
          have h1 := congr_arg Fin.val h
          have h2 := (nonPivotEmb (by omega) (by omega) b Lc.1 j).isLt
          dsimp only at h1
          omega
      simp only [map_add, b.repr_self, Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm,
        zero_add]
      rw [coe_repr_truncBasis_eq, repr_stringVec_nonPivot]
    · exact hLc_eq

/-- First coordinate of `schubertComplementEquivProd` is `stringProj`. -/
@[simp]
theorem schubertComplementEquivProd_fst {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (L : schubertComplement b α hnc) :
    (schubertComplementEquivProd b α hnc hlast L).1 = stringProj b α hnc hlast L := by
  dsimp only [schubertComplementEquivProd]; rfl

/-- Second coordinate of `schubertComplementEquivProd` is `intersectHyperplane`. -/
@[simp]
theorem schubertComplementEquivProd_snd {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (L : schubertComplement b α hnc) :
    (schubertComplementEquivProd b α hnc hlast L).2 = intersectHyperplane b α hnc hlast L := by
  dsimp only [schubertComplementEquivProd]; rfl

/-- Explicit submodule formula for `(schubertComplementEquivProd ...).symm (ν, Lc)`:
`L = Lc ⊔ K ∙ (b_{m-1} + c(Lc, ν))`. -/
theorem submodule_schubertComplementEquivProd_symm {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (ν : Fin (m - ℓ) → K)
    (Lc : Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) :
    ((schubertComplementEquivProd b α hnc hlast).symm (ν, Lc)).1.submodule =
      (Lc.1.submodule.map (hyperplaneSubmodule b).subtype) ⊔
        (K ∙ (b ⟨m - 1, Nat.sub_lt (Nat.lt_trans (Nat.lt_trans Nat.zero_lt_one
          (two_le_of_not_isConsecutive hnc)) (lt_of_not_isConsecutive hnc)) Nat.one_pos⟩ +
          (stringVec (Nat.le_trans (Nat.le_succ 1) (two_le_of_not_isConsecutive hnc))
            (le_of_lt (lt_of_not_isConsecutive hnc)) b Lc.1 ν : V))) := by
  rw [Grassmannian.submodule_def]
  dsimp only [schubertComplementEquivProd, Equiv.symm]
  rfl

/-- Block form `\eqref{cm}` of the RREF matrix of `L ∈ F_α`: top-left block is `\widecheck{M}`,
top-right column is `0`, bottom-right entry is `1`, and bottom-left vanishes on pivots of `Lc`. -/
theorem rrefMatrix_block_form {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (L : schubertComplement b α hnc) :
    let hℓ := two_le_of_not_isConsecutive hnc
    let _hℓm := lt_of_not_isConsecutive hnc
    let Lc := (intersectHyperplane b α hnc hlast L).1
    (∀ (i : Fin (ℓ - 1)) (j : Fin (m - 1)),
      rrefMatrix b L.1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le ℓ 1)⟩
        ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩ = rrefMatrix (truncBasis b) Lc i j) ∧
    (∀ i : Fin (ℓ - 1),
      rrefMatrix b L.1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le ℓ 1)⟩
        ⟨m - 1, by omega⟩ = 0) ∧
    rrefMatrix b L.1 ⟨ℓ - 1, by omega⟩ ⟨m - 1, by omega⟩ = 1 ∧
    (∀ p ∈ (truncBasis b).flagPivots Lc.submodule,
      rrefMatrix b L.1 ⟨ℓ - 1, by omega⟩
        ⟨p.1, Nat.lt_of_lt_of_le p.isLt (Nat.sub_le m 1)⟩ = 0) := by
  have hℓ := two_le_of_not_isConsecutive hnc
  have hℓm := lt_of_not_isConsecutive hnc
  let Lc := (intersectHyperplane b α hnc hlast L).1
  let lastM : Fin m := ⟨m - 1, by omega⟩
  have hγlast := ((mem_schubertComplement_iff_last_pivot b α hnc hlast).mp L.2).2
  have hγ_last : Grassmannian.schubertIndex b L.1 ⟨ℓ - 1, by omega⟩ = lastM := Fin.ext hγlast
  have hlast_piv : lastM ∈ b.flagPivots L.1.submodule := by
    rw [Grassmannian.mem_schubertCell_iff.mp (Grassmannian.mem_schubertCell_schubertIndex b L.1),
      Finset.mem_image]
    exact ⟨⟨ℓ - 1, by omega⟩, Finset.mem_univ _, hγ_last⟩
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, ?_, fun p hp ↦ ?_⟩
  · rw [rrefMatrix_def, rrefMatrix_def, schubertIndex_intersectHyperplane b α hnc hlast L,
      ← flagEchelon_intersectHyperplane b α hnc hlast L i, coe_repr_truncBasis_eq]
  · rw [rrefMatrix_def, ← flagEchelon_intersectHyperplane b α hnc hlast L i]
    exact repr_last_eq_zero_of_mem_hyperplane (by omega) b _
  · rw [rrefMatrix_def, hγ_last, b.repr_flagEchelon lastM hlast_piv, Finsupp.single_eq_same]
  · rw [rrefMatrix_def, hγ_last]
    have hp_piv : (⟨p.1, Nat.lt_of_lt_of_le p.isLt (Nat.sub_le m 1)⟩ : Fin m) ∈
        b.flagPivots L.1.submodule := by
      have hLc_piv := Grassmannian.mem_schubertCell_iff.mp
        (Grassmannian.mem_schubertCell_schubertIndex (truncBasis b) Lc)
      rw [schubertIndex_intersectHyperplane b α hnc hlast L] at hLc_piv
      rw [hLc_piv, Finset.mem_image] at hp
      rcases hp with ⟨i, -, rfl⟩
      rw [Grassmannian.mem_schubertCell_iff.mp (Grassmannian.mem_schubertCell_schubertIndex b L.1),
        Finset.mem_image]
      exact ⟨⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le ℓ 1)⟩, Finset.mem_univ _,
        Fin.ext (val_schubertTrunc _ i).symm⟩
    have hne : lastM ≠ ⟨p.1, Nat.lt_of_lt_of_le p.isLt (Nat.sub_le m 1)⟩ := fun h ↦ by
      have h1 := congr_arg Fin.val h
      have h2 := p.isLt
      dsimp only [lastM] at h1
      omega
    rw [b.repr_flagEchelon lastM hp_piv, Finsupp.single_eq_of_ne hne.symm]

/-- Surjectivity of the string map `s : F_α → K^{m - ℓ}`. -/
theorem stringProj_surjective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1) :
    Function.Surjective (stringProj b α hnc hlast) := fun ν ↦ by
  let Lc₀ : Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α) :=
    ⟨Grassmannian.coordSubspace (truncBasis b) (schubertTrunc α),
      Grassmannian.schubertCell_subset_schubertSubvariety _ _
        (Grassmannian.coordSubspace_mem_schubertCell _ _)⟩
  refine ⟨(schubertComplementEquivProd b α hnc hlast).symm (ν, Lc₀), ?_⟩
  rw [← schubertComplementEquivProd_fst b α hnc hlast, Equiv.apply_symm_apply]

/-- Equation `\eqref{bij2}`: for every string parameter `ν : Fin (m - ℓ) → K`, the fiber
`s⁻¹(ν)` is in bijection with `Ω_{\widecheck{α}}(ℓ - 1, V_{m-1}, b')`. -/
noncomputable def stringFiberEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (ν : Fin (m - ℓ) → K) :
    Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α) ≃
      {L : schubertComplement b α hnc // stringProj b α hnc hlast L = ν} where
  toFun Lc := ⟨(schubertComplementEquivProd b α hnc hlast).symm (ν, Lc), by
    rw [← schubertComplementEquivProd_fst b α hnc hlast, Equiv.apply_symm_apply]⟩
  invFun L := intersectHyperplane b α hnc hlast L.1
  left_inv Lc := by
    dsimp only
    rw [← schubertComplementEquivProd_snd b α hnc hlast, Equiv.apply_symm_apply]
  right_inv L := by
    apply Subtype.ext
    dsimp only
    have h1 : (ν, intersectHyperplane b α hnc hlast L.1) =
        schubertComplementEquivProd b α hnc hlast L.1 :=
      Prod.ext L.2.symm rfl
    rw [h1, Equiv.symm_apply_apply]

end StringDecomposition

/-! ### 3. Proposition `\label{ineq:dec}` -/

section PropIneqDec

/-- Proposition `\label{ineq:dec}` (a): `|Ω_α| = |Ω_{α'}| + q^{m - ℓ} * |Ω_{\widecheck{α}}|`. -/
theorem prop_ineq_dec_a {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1) :
    Nat.card (Grassmannian.schubertSubvariety b α) =
      Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) +
        Fintype.card K ^ (m - ℓ) *
          Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) := by
  classical
  have : Finite V := Finite.of_equiv (Fin m → K) b.equivFun.symm.toEquiv
  have : Finite (Submodule K V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have : Finite (Grassmannian K ℓ V) :=
    Finite.of_injective Grassmannian.submodule (fun _ _ h ↦ Grassmannian.ext h)
  let A := Grassmannian.map (hyperplaneSubmodule b).subtype
    (hyperplaneSubmodule b).injective_subtype ''
    Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)
  let B := schubertComplement b α hnc
  have hsub : A ⊆ Grassmannian.schubertSubvariety b α := schubertSubvariety_stepPred_subset b α hnc
  have hunion : Grassmannian.schubertSubvariety b α = A ∪ B := (Set.union_sdiff_cancel hsub).symm
  have hdisj : Disjoint A B := disjoint_sdiff_self_right
  have heq_sum : A ⊕ B ≃ Grassmannian.schubertSubvariety b α :=
    hunion.symm ▸ (Equiv.Set.union hdisj).symm
  rw [← Nat.card_congr heq_sum, Nat.card_sum]
  have hcardA : Nat.card A =
      Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) := by
    refine (Nat.card_congr (Equiv.Set.image _ _ ?_)).symm
    exact Grassmannian.map_injective _ (hyperplaneSubmodule b).injective_subtype
  have hcardB : Nat.card B = Fintype.card K ^ (m - ℓ) *
      Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) := by
    rw [Nat.card_congr (schubertComplementEquivProd b α hnc hlast), Nat.card_prod,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  rw [hcardA, hcardB]

/-- Proposition `\label{ineq:dec}` (b) in `ℝ`:
`q^{α_{k+1} - α_k - 1}(|Ω_α| - q^{ℓ - k}|Ω_{α'}|) > q^{δ(α')} + (|Ω_α| - |Ω_{α'}|) - q^{δ(α)}`. -/
theorem prop_ineq_dec_b_real {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (hq : thresholdQ₀ ℓ < (Fintype.card K : ℝ)) :
    (Fintype.card K : ℝ) ^ Grassmannian.schubertDim (schubertStepPred α hnc) +
        ((Nat.card (Grassmannian.schubertSubvariety b α) : ℝ) -
          (Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
            (schubertStepPred α hnc)) : ℝ)) -
        (Fintype.card K : ℝ) ^ Grassmannian.schubertDim α <
      (Fintype.card K : ℝ) ^
          ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
            (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1) *
        ((Nat.card (Grassmannian.schubertSubvariety b α) : ℝ) -
          (Fintype.card K : ℝ) ^ (ℓ - (lastGapIndex α + 1)) *
            (Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
              (schubertStepPred α hnc)) : ℝ)) := by
  have hdec := congr_arg (Nat.cast (R := ℝ)) (prop_ineq_dec_a b α hnc hlast)
  push_cast at hdec
  have hdiff : (Nat.card (Grassmannian.schubertSubvariety b α) : ℝ) -
      (Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) : ℝ) =
      (Fintype.card K : ℝ) ^ (m - ℓ) *
        (Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) : ℝ) := by
    linarith
  rw [hdiff]
  exact thm_ineq_prel_real b α hnc hlast hq

/-- Proposition `\label{ineq:dec}` (b) in `ℕ`:
`q^{δ(α')} + (|Ω_α| - |Ω_{α'}|) - q^{δ(α)} < q^{α_{k+1} - α_k - 1}(|Ω_α| - q^{ℓ - k}|Ω_{α'}|)`. -/
theorem prop_ineq_dec_b {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (hq : thresholdQ₀ ℓ < (Fintype.card K : ℝ)) :
    Fintype.card K ^ Grassmannian.schubertDim (schubertStepPred α hnc) +
        (Nat.card (Grassmannian.schubertSubvariety b α) -
          Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc))) -
        Fintype.card K ^ Grassmannian.schubertDim α <
      Fintype.card K ^ ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
          (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1) *
        (Nat.card (Grassmannian.schubertSubvariety b α) -
          Fintype.card K ^ (ℓ - (lastGapIndex α + 1)) *
            Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
              (schubertStepPred α hnc))) := by
  have hdec := prop_ineq_dec_a b α hnc hlast
  have hdiff : Nat.card (Grassmannian.schubertSubvariety b α) -
      Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) =
      Fintype.card K ^ (m - ℓ) *
        Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) := by
    omega
  rw [hdiff]
  exact thm_ineq_prel b α hnc hlast hq

end PropIneqDec

end Papers.arxiv_2603_14247
