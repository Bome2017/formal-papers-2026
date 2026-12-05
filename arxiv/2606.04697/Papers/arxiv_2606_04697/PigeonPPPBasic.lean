module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kiselev, "Randomized separations in
   black-box TFNP", arXiv:2606.04697, https://arxiv.org/abs/2606.04697. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04697.Symmetry
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Foundations and Symmetry for `Pigeon` (`PPP`)

This module formalizes the foundational definitions, partial-injection structure, hard input set,
and permutation-group symmetry for `Pigeon` and `PPP` (Section 4.1, `arxiv_1.tex:399-430`):

* `pigeonInst`, `pigeonProblem`, `InPPP`: the `Pigeon` search problem and `PPP` (Definition 9),
  together with `pigeonProblem_inTFNP`.
* `IsPigeonPartialInj`, `pigeonHoleImg`, `pigeonHard`, `pigeonP`: partial injections, hard
  bijective inputs `X_N`, and partial assignment families `P₁(N)` / `P₂(N)`, with
  `pigeon_not_isWitnessing_iff` and `pigeon_exists_refine`.
* `pigeonActInput`, `pigeonActPA`, `exists_stab_perm_pigeon`, `pigeon_uniformExtension`:
  symmetry action of `Perm (Fin n) × Perm (Fin (n - 1))`, stabilizer transitivity on strata, and
  Condition (2c) (`UniformExtension`).
-/

public section

namespace Papers.arxiv_2606_04697

/-! ### Definition of `Pigeon` and `PPP` -/

/-- The size-`n` instance of `Pigeon` (`n` pigeons mapped into `n - 1` holes or `⊥ = none`).
Solutions are homeless pigeons (`inl i` with `x i = none`) or collisions (`inr ⟨(i, j), hij⟩`
with `x i = x j`). -/
abbrev pigeonInst (n : ℕ) : SearchProblemInstance where
  Alphabet := Option (Fin (n - 1))
  inputLen := n
  Sol := Fin n ⊕ { p : Fin n × Fin n // p.1 ≠ p.2 }
  rel x o :=
    match o with
    | .inl i => x i = none
    | .inr ⟨⟨i, j⟩, _⟩ => x i = x j

/-- The black-box search problem `Pigeon = {Pigeon_N}` (indexed at `max N 1` so `N = 0` is
well-posed and total, and `max N 1 = N` for every `N ≥ 1`). -/
abbrev pigeonProblem : SearchProblem where
  inst N := pigeonInst (max N 1)

/-- The black-box complexity class `PPP`: search problems in `TFNP` reducible to `Pigeon`
(Section 4.1, `arxiv_1.tex:400-406`). -/
@[expose] def InPPP (R : SearchProblem) : Prop :=
  R.InTFNP ∧ Reducible R pigeonProblem

theorem pigeonInst_isTotal {n : ℕ} (hn : 1 ≤ n) : (pigeonInst n).IsTotal := by
  intro x
  by_cases hnone : ∃ i : Fin n, x i = none
  · obtain ⟨i, hi⟩ := hnone
    exact ⟨Sum.inl i, hi⟩
  · push Not at hnone
    let f : Fin n → Fin (n - 1) := fun i ↦ (x i).get (Option.isSome_iff_ne_none.mpr (hnone i))
    have hlt : Fintype.card (Fin (n - 1)) < Fintype.card (Fin n) := by
      simp only [Fintype.card_fin]
      omega
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    refine ⟨Sum.inr ⟨(i, j), hij⟩, ?_⟩
    change x i = x j
    have hxi : x i = some (f i) := (Option.some_get _).symm
    have hxj : x j = some (f j) := (Option.some_get _).symm
    rw [hxi, hxj, hfeq]

/-- `Pigeon` belongs to black-box `TFNP` (verifiable in depth at most `2`). -/
theorem pigeonProblem_inTFNP : pigeonProblem.InTFNP := by
  refine ⟨fun N ↦ pigeonInst_isTotal (le_max_right N 1), fun _ ↦ 2, isPolyLog_const 2, fun N ↦ ?_⟩
  let n := max N 1
  let T : (pigeonInst n).Sol →
      QueryTree (Fin n) (Option (Fin (n - 1))) Bool := fun o ↦
    match o with
    | .inl i => QueryTree.queryCoord i fun a ↦ a.isNone
    | .inr ⟨⟨i, j⟩, _⟩ =>
      .branch i fun a ↦ .branch j fun b ↦ .leaf (decide (a = b))
  refine ⟨T, fun o ↦ ?_⟩
  cases o with
  | inl i =>
    refine ⟨(QueryTree.depth_queryCoord_le i _).trans (Nat.le_succ 1), fun x ↦ ?_⟩
    simp [T, Option.isNone_iff_eq_none]
  | inr p =>
    rcases p with ⟨⟨i, j⟩, hij⟩
    refine ⟨?_, fun x ↦ ?_⟩
    · refine QueryTree.depth_branch_le (d := 1) fun _ ↦ ?_
      exact QueryTree.depth_branch_le (d := 0) fun _ ↦ by simp
    · simp [T]

/-! ### Partial Injections, Hard Inputs, and Non-Witnessing Characterization -/

/-- A partial assignment `ρ` for `pigeonInst n` is a partial injection if it assigns no pigeon to
`⊥` (`none`) and maps distinct assigned pigeons to distinct holes. -/
@[expose] def IsPigeonPartialInj (n : ℕ) (ρ : (pigeonInst n).PA) : Prop :=
  (∀ i : Fin n, ρ i ≠ some none) ∧
  (∀ i j : Fin n, ∀ h : Fin (n - 1), ρ i = some (some h) → ρ j = some (some h) → i = j)

/-- The set of holes assigned by a partial assignment `ρ` for `pigeonInst n`. -/
def pigeonHoleImg {n : ℕ} (ρ : (pigeonInst n).PA) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun h ↦ ∃ i : Fin n, ρ i = some (some h)

/-- The hard input set `X_n` for `pigeonInst n`: all bijections `Fin n → Option (Fin (n - 1))`. -/
@[expose] def pigeonHard (n : ℕ) : Set (pigeonInst n).Input :=
  { x | Function.Bijective x }

/-- Family of all partial injections of size `m` for `pigeonInst n`. -/
noncomputable def pigeonP (n m : ℕ) : Finset (pigeonInst n).PA :=
  cfilter Finset.univ fun ρ ↦ IsPigeonPartialInj n ρ ∧ ρ.size = m

@[simp] theorem mem_pigeonP_iff {n m : ℕ} {ρ : (pigeonInst n).PA} :
    ρ ∈ pigeonP n m ↔ IsPigeonPartialInj n ρ ∧ ρ.size = m := by
  simp [pigeonP]

theorem mem_pigeonHoleImg_iff {n : ℕ} {ρ : (pigeonInst n).PA} {h : Fin (n - 1)} :
    h ∈ pigeonHoleImg ρ ↔ ∃ i : Fin n, ρ i = some (some h) := by
  simp [pigeonHoleImg]

/-- Every pigeon in the support of a partial injection maps to a concrete hole `h : Fin (n - 1)`. -/
theorem pigeonHoleOf_spec {n : ℕ} {ρ : (pigeonInst n).PA} (hρ : IsPigeonPartialInj n ρ)
    {i : Fin n} (hi : i ∈ ρ.support) :
    ∃ h : Fin (n - 1), ρ i = some (some h) := by
  cases hρi : ρ i with
  | none =>
    rw [PartialAssignment.mem_support_iff, hρi] at hi
    simp at hi
  | some a =>
    cases a with
    | none => exact False.elim (hρ.1 i hρi)
    | some h => exact ⟨h, rfl⟩

/-- Extract the hole assigned to a pigeon `i ∈ ρ.support` under a partial injection `ρ`. -/
noncomputable def pigeonHoleOf {n : ℕ} {ρ : (pigeonInst n).PA} (hρ : IsPigeonPartialInj n ρ)
    (i : Fin n) (hi : i ∈ ρ.support) : Fin (n - 1) :=
  (pigeonHoleOf_spec hρ hi).choose

theorem pigeonHoleOf_eq {n : ℕ} {ρ : (pigeonInst n).PA} (hρ : IsPigeonPartialInj n ρ)
    {i : Fin n} (hi : i ∈ ρ.support) :
    ρ i = some (some (pigeonHoleOf hρ i hi)) :=
  (pigeonHoleOf_spec hρ hi).choose_spec

theorem pigeonHoleOf_mem_img {n : ℕ} {ρ : (pigeonInst n).PA} (hρ : IsPigeonPartialInj n ρ)
    {i : Fin n} (hi : i ∈ ρ.support) :
    pigeonHoleOf hρ i hi ∈ pigeonHoleImg ρ :=
  mem_pigeonHoleImg_iff.mpr ⟨i, pigeonHoleOf_eq hρ hi⟩

theorem card_pigeonHoleImg_eq_size {n : ℕ} {ρ : (pigeonInst n).PA}
    (hρ : IsPigeonPartialInj n ρ) :
    (pigeonHoleImg ρ).card = ρ.size := by
  rw [PartialAssignment.size_eq_card_support]
  symm
  refine Finset.card_bij
    (fun i hi ↦ pigeonHoleOf hρ i hi)
    (fun i hi ↦ pigeonHoleOf_mem_img hρ hi)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
    (fun h hh ↦ ?_)
  · exact hρ.2 i₁ i₂ (pigeonHoleOf hρ i₁ hi₁)
      (pigeonHoleOf_eq hρ hi₁) (heq ▸ pigeonHoleOf_eq hρ hi₂)
  · rw [mem_pigeonHoleImg_iff] at hh
    obtain ⟨i, hi⟩ := hh
    have hiS : i ∈ ρ.support := PartialAssignment.mem_support_iff.mpr (by simp [hi])
    refine ⟨i, hiS, ?_⟩
    have hEq := (pigeonHoleOf_eq hρ hiS).symm.trans hi
    exact Option.some.inj (Option.some.inj hEq)

theorem size_le_sub_one_of_partialInj {n : ℕ} {ρ : (pigeonInst n).PA}
    (hρ : IsPigeonPartialInj n ρ) : ρ.size ≤ n - 1 := by
  rw [← card_pigeonHoleImg_eq_size hρ]
  simpa [Fintype.card_fin] using Finset.card_le_univ (pigeonHoleImg ρ)

theorem exists_hard_extends_of_partialInj {n : ℕ} (hn : 1 ≤ n) {ρ : (pigeonInst n).PA}
    (hρ : IsPigeonPartialInj n ρ) :
    ∃ x ∈ pigeonHard n, PartialAssignment.Extends x ρ := by
  classical
  let usedY : Finset (Option (Fin (n - 1))) := (pigeonHoleImg ρ).image some
  have hcardY : usedY.card = ρ.size := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Option.some.inj h),
      card_pigeonHoleImg_eq_size hρ]
  have hcard_free_eq :
      Fintype.card { i : Fin n // i ∉ ρ.support } =
      Fintype.card { y : Option (Fin (n - 1)) // y ∉ usedY } := by
    have h1 : Fintype.card { i : Fin n // i ∉ ρ.support } = n - ρ.size := by
      have hc : (Finset.univ \ ρ.support).card = n - ρ.size := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          PartialAssignment.size_eq_card_support]
      rw [← hc, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp)
    have h2 : Fintype.card { y : Option (Fin (n - 1)) // y ∉ usedY } = n - ρ.size := by
      have hc : (Finset.univ \ usedY).card = n - ρ.size := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_option, Fintype.card_fin, hcardY]
        omega
      rw [← hc, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun y ↦ by simp)
    rw [h1, h2]
  let eCompl : { i : Fin n // i ∉ ρ.support } ≃ { y : Option (Fin (n - 1)) // y ∉ usedY } :=
    Fintype.equivOfCardEq hcard_free_eq
  let x : (pigeonInst n).Input := fun i ↦
    if hi : i ∈ ρ.support then some (pigeonHoleOf hρ i hi) else (eCompl ⟨i, hi⟩).val
  have hext : PartialAssignment.Extends x ρ := by
    rw [PartialAssignment.extends_iff]
    intro i a hρi
    have hi : i ∈ ρ.support := PartialAssignment.mem_support_iff.mpr (by simp [hρi])
    simp only [x, hi, ↓reduceDIte]
    exact Option.some.inj ((pigeonHoleOf_eq hρ hi).symm.trans hρi)
  have hinj : Function.Injective x := by
    intro i₁ i₂ heq
    by_cases h1 : i₁ ∈ ρ.support <;> by_cases h2 : i₂ ∈ ρ.support
    · simp only [x, h1, h2, ↓reduceDIte, Option.some.injEq] at heq
      exact hρ.2 i₁ i₂ (pigeonHoleOf hρ i₁ h1)
        (pigeonHoleOf_eq hρ h1) (heq ▸ pigeonHoleOf_eq hρ h2)
    · simp only [x, h1, h2, ↓reduceDIte] at heq
      exfalso
      have hmem : some (pigeonHoleOf hρ i₁ h1) ∈ usedY :=
        Finset.mem_image.mpr ⟨_, pigeonHoleOf_mem_img hρ h1, rfl⟩
      exact (eCompl ⟨i₂, h2⟩).property (heq ▸ hmem)
    · simp only [x, h1, h2, ↓reduceDIte] at heq
      exfalso
      have hmem : some (pigeonHoleOf hρ i₂ h2) ∈ usedY :=
        Finset.mem_image.mpr ⟨_, pigeonHoleOf_mem_img hρ h2, rfl⟩
      exact (eCompl ⟨i₁, h1⟩).property (heq.symm ▸ hmem)
    · simp only [x, h1, h2, ↓reduceDIte] at heq
      exact congrArg Subtype.val (eCompl.injective (Subtype.ext heq))
  have hbij : Function.Bijective x := by
    have hcard : Fintype.card (Fin n) = Fintype.card (Option (Fin (n - 1))) := by
      simp only [Fintype.card_fin, Fintype.card_option]
      omega
    exact (Fintype.bijective_iff_injective_and_card x).mpr ⟨hinj, hcard⟩
  exact ⟨x, hbij, hext⟩

/-- For `n ≥ 2`, a partial assignment `ρ` for `pigeonInst n` is non-witnessing iff it is a partial
injection (`IsPigeonPartialInj n ρ`). -/
theorem pigeon_not_isWitnessing_iff {n : ℕ} (hn : 2 ≤ n) (ρ : (pigeonInst n).PA) :
    ¬ (pigeonInst n).IsWitnessing ρ ↔ IsPigeonPartialInj n ρ := by
  constructor
  · intro hnw
    refine ⟨fun i hnone ↦ hnw ⟨Sum.inl i, fun x hx ↦ ?_⟩,
      fun i j h hi hj ↦ ?_⟩
    · exact PartialAssignment.extends_iff.mp hx i none hnone
    · by_contra hij
      apply hnw
      refine ⟨Sum.inr ⟨(i, j), hij⟩, fun x hx ↦ ?_⟩
      have hxi := PartialAssignment.extends_iff.mp hx i (some h) hi
      have hxj := PartialAssignment.extends_iff.mp hx j (some h) hj
      exact hxi.trans hxj.symm
  · rintro hρ ⟨o, ho⟩
    cases o with
    | inl i =>
      let h₀ : Fin (n - 1) := ⟨0, by omega⟩
      let x : (pigeonInst n).Input := fun j ↦ (ρ j).getD (some h₀)
      have hext : PartialAssignment.Extends x ρ :=
        PartialAssignment.extends_iff.mpr fun j a hj ↦ by simp [x, hj]
      have hrel : x i = none := ho x hext
      cases hρi : ρ i with
      | none => simp [x, hρi] at hrel
      | some a =>
        simp only [x, hρi, Option.getD_some] at hrel
        exact hρ.1 i (hrel ▸ hρi)
    | inr p =>
      rcases p with ⟨⟨i, j⟩, hij⟩
      obtain ⟨x, hxHard, hext⟩ := exists_hard_extends_of_partialInj (by omega) hρ
      have hrel : x i = x j := ho x hext
      exact hij (hxHard.1 hrel)

/-- Extending any partial injection `ρ` of size `≤ m` that extends to `x ∈ pigeonHard n` to an
element `τ ∈ pigeonP n m` with `ρ ⊑ τ ⊑ x` (when `m ≤ n - 1`). -/
theorem pigeon_exists_refine {n m : ℕ} {ρ : (pigeonInst n).PA} {x : (pigeonInst n).Input}
    (hx : x ∈ pigeonHard n) (hρ : IsPigeonPartialInj n ρ) (hsz : ρ.size ≤ m) (hm : m ≤ n - 1)
    (hext : PartialAssignment.Extends x ρ) :
    ∃ τ ∈ pigeonP n m, PartialAssignment.ExtendsPA τ ρ ∧ PartialAssignment.Extends x τ := by
  classical
  let nonNone : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ none
  have hcard_nn : nonNone.card = n - 1 := by
    have huniq : ∃! i₀ : Fin n, x i₀ = none := by
      obtain ⟨i₀, hi₀⟩ := hx.2 none
      exact ⟨i₀, hi₀, fun j hj ↦ hx.1 (hj.trans hi₀.symm)⟩
    obtain ⟨i₀, hi₀, huniq'⟩ := huniq
    have heq : nonNone = Finset.univ.erase i₀ := by
      ext i
      simp only [nonNone, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun hne h ↦ hne (h ▸ hi₀), fun hne h ↦ hne (huniq' i h)⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hsub : ρ.support ⊆ nonNone := by
    intro i hi
    simp only [nonNone, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hρi : ρ i with
    | none =>
      rw [PartialAssignment.mem_support_iff, hρi] at hi
      simp at hi
    | some a =>
      have hxa : x i = a := PartialAssignment.extends_iff.mp hext i a hρi
      intro hnone
      rw [hxa] at hnone
      exact hρ.1 i (hnone ▸ hρi)
  obtain ⟨S, hρS, hSnn, hScard⟩ :=
    exists_subset_between_card_eq hsub (by simpa [PartialAssignment.size_eq_card_support] using hsz)
      (by omega)
  let τ : (pigeonInst n).PA := fun i ↦ if i ∈ S then some (x i) else none
  have hτ_supp : τ.support = S := by
    ext i
    by_cases hi : i ∈ S <;> simp [τ, hi]
  have hτ_pinj : IsPigeonPartialInj n τ := by
    refine ⟨fun i hnone ↦ ?_, fun i j h hi hj ↦ ?_⟩
    · by_cases hiS : i ∈ S
      · simp only [τ, hiS, ↓reduceIte, Option.some.injEq] at hnone
        have hnn := hSnn hiS
        simp only [nonNone, Finset.mem_filter, Finset.mem_univ, true_and] at hnn
        exact hnn hnone
      · simp [τ, hiS] at hnone
    · by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
      · simp only [τ, hiS, hjS, ↓reduceIte, Option.some.injEq] at hi hj
        exact hx.1 (hi.trans hj.symm)
      · simp [τ, hjS] at hj
      · simp [τ, hiS] at hi
      · simp [τ, hiS] at hi
  refine ⟨τ, ?_, ?_, ?_⟩
  · rw [mem_pigeonP_iff]
    exact ⟨hτ_pinj, by rw [PartialAssignment.size_eq_card_support, hτ_supp, hScard]⟩
  · rw [PartialAssignment.extendsPA_iff]
    intro i a hρi
    have hiS : i ∈ S := hρS (PartialAssignment.mem_support_iff.mpr (by simp [hρi]))
    have hxa : x i = a := PartialAssignment.extends_iff.mp hext i a hρi
    simp [τ, hiS, hxa]
  · rw [PartialAssignment.extends_iff]
    intro i a hτi
    by_cases hiS : i ∈ S
    · simp only [τ, hiS, ↓reduceIte, Option.some.injEq] at hτi
      exact hτi
    · simp [τ, hiS] at hτi

/-! ### Symmetry Action of `Perm (Fin n) × Perm (Fin (n - 1))` -/

/-- Action of `(σ, π) : Perm (Fin n) × Perm (Fin (n - 1))` on `pigeonInst n` inputs. -/
def pigeonActInput {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin (n - 1))) :
    (pigeonInst n).Input ≃ (pigeonInst n).Input where
  toFun x i := (x (σ.symm i)).map π
  invFun y i := (y (σ i)).map π.symm
  left_inv x := by
    funext i
    simp [Option.map_map]
  right_inv y := by
    funext i
    simp [Option.map_map]

/-- Action of `(σ, π) : Perm (Fin n) × Perm (Fin (n - 1))` on `pigeonInst n` partial assignments. -/
def pigeonActPA {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin (n - 1))) :
    (pigeonInst n).PA ≃ (pigeonInst n).PA where
  toFun ρ i := (ρ (σ.symm i)).map (Option.map π)
  invFun ρ i := (ρ (σ i)).map (Option.map π.symm)
  left_inv ρ := by
    funext i
    cases h : ρ i with
    | none => simp [h]
    | some a => cases a <;> simp [h]
  right_inv ρ := by
    funext i
    cases h : ρ i with
    | none => simp [h]
    | some a => cases a <;> simp [h]

theorem pigeonActInput_hard_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin (n - 1))) (x : (pigeonInst n).Input) :
    pigeonActInput σ π x ∈ pigeonHard n ↔ x ∈ pigeonHard n := by
  have hcomp : pigeonActInput σ π x = (Equiv.optionCongr π) ∘ x ∘ σ.symm := by
    funext i
    rfl
  change Function.Bijective (pigeonActInput σ π x) ↔ Function.Bijective x
  rw [hcomp]
  constructor
  · intro h
    have h1 := ((Equiv.optionCongr π).symm.bijective.comp h).comp σ.bijective
    have h2 :
        ((Equiv.optionCongr π).symm ∘ (Equiv.optionCongr π) ∘ x ∘ σ.symm) ∘ σ = x := by
      funext i
      change (Equiv.optionCongr π).symm ((Equiv.optionCongr π) (x (σ.symm (σ i)))) = x i
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rwa [h2] at h1
  · intro h
    exact (Equiv.optionCongr π).bijective.comp (h.comp σ.symm.bijective)

theorem pigeonAct_extends_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin (n - 1))) (x : (pigeonInst n).Input) (ρ : (pigeonInst n).PA) :
    PartialAssignment.Extends (pigeonActInput σ π x) (pigeonActPA σ π ρ) ↔
      PartialAssignment.Extends x ρ := by
  simp only [PartialAssignment.extends_iff, pigeonActInput, pigeonActPA, Equiv.coe_fn_mk]
  constructor
  · intro h i a hρi
    have h1 := h (σ i) (a.map π) (by simp [hρi])
    simp only [Equiv.symm_apply_apply] at h1
    exact (Equiv.optionCongr π).injective h1
  · intro h i b hρi
    cases h' : ρ (σ.symm i) with
    | none => simp [h'] at hρi
    | some a =>
      simp only [h', Option.map_some, Option.some.injEq] at hρi
      rw [← hρi, h (σ.symm i) a h']

theorem pigeonAct_extendsPA_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin (n - 1))) (ρ₁ ρ₂ : (pigeonInst n).PA) :
    PartialAssignment.ExtendsPA (pigeonActPA σ π ρ₁) (pigeonActPA σ π ρ₂) ↔
      PartialAssignment.ExtendsPA ρ₁ ρ₂ := by
  simp only [PartialAssignment.extendsPA_iff, pigeonActPA, Equiv.coe_fn_mk]
  constructor
  · intro h i a h2
    have h1 := h (σ i) (a.map π) (by simp [h2])
    simp only [Equiv.symm_apply_apply] at h1
    cases h' : ρ₁ i with
    | none => simp [h'] at h1
    | some b =>
      simp only [h', Option.map_some, Option.some.injEq] at h1
      rw [(Equiv.optionCongr π).injective h1]
  · intro h i b h2
    cases h' : ρ₂ (σ.symm i) with
    | none => simp [h'] at h2
    | some a =>
      simp only [h', Option.map_some, Option.some.injEq] at h2
      rw [h (σ.symm i) a h', Option.map_some, h2]

theorem pigeonAct_consistentOn_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin (n - 1))) (ρ₁ ρ₂ : (pigeonInst n).PA) :
    PartialAssignment.ConsistentOn (pigeonHard n) (pigeonActPA σ π ρ₁) (pigeonActPA σ π ρ₂) ↔
      PartialAssignment.ConsistentOn (pigeonHard n) ρ₁ ρ₂ := by
  simp only [PartialAssignment.consistentOn_iff]
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    let x := (pigeonActInput σ π).symm y
    have hyx : pigeonActInput σ π x = y := (pigeonActInput σ π).apply_symm_apply y
    rw [← hyx] at hy h1 h2
    exact ⟨x, (pigeonActInput_hard_iff σ π x).mp hy,
      (pigeonAct_extends_iff σ π x ρ₁).mp h1, (pigeonAct_extends_iff σ π x ρ₂).mp h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨pigeonActInput σ π x, (pigeonActInput_hard_iff σ π x).mpr hx,
      (pigeonAct_extends_iff σ π x ρ₁).mpr h1, (pigeonAct_extends_iff σ π x ρ₂).mpr h2⟩

theorem pigeonActPA_support {n : ℕ} (σ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin (n - 1))) (ρ : (pigeonInst n).PA) :
    (pigeonActPA σ π ρ).support = ρ.support.map σ.toEmbedding := by
  ext i
  simp only [PartialAssignment.mem_support_iff, Finset.mem_map, Equiv.coe_toEmbedding,
    pigeonActPA, Equiv.coe_fn_mk]
  constructor
  · intro hi
    refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
    cases h : ρ (σ.symm i) <;> simp [h] at hi ⊢
  · rintro ⟨j, hj, rfl⟩
    simp [hj]

theorem pigeonActPA_size {n : ℕ} (σ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin (n - 1))) (ρ : (pigeonInst n).PA) :
    (pigeonActPA σ π ρ).size = ρ.size := by
  rw [PartialAssignment.size_eq_card_support, PartialAssignment.size_eq_card_support,
    pigeonActPA_support, Finset.card_map]

theorem pigeonActPA_partialInj_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin (n - 1))) (ρ : (pigeonInst n).PA) :
    IsPigeonPartialInj n (pigeonActPA σ π ρ) ↔ IsPigeonPartialInj n ρ := by
  have himp : ∀ (σ' : Equiv.Perm (Fin n)) (π' : Equiv.Perm (Fin (n - 1)))
      (ρ' : (pigeonInst n).PA),
      IsPigeonPartialInj n ρ' → IsPigeonPartialInj n (pigeonActPA σ' π' ρ') := by
    intro σ' π' ρ' hρ'
    refine ⟨fun i hnone ↦ ?_, fun i j h hi hj ↦ ?_⟩
    · simp only [pigeonActPA, Equiv.coe_fn_mk] at hnone
      cases h' : ρ' (σ'.symm i) with
      | none => simp [h'] at hnone
      | some a =>
        cases a with
        | none => exact hρ'.1 (σ'.symm i) h'
        | some b => simp [h'] at hnone
    · simp only [pigeonActPA, Equiv.coe_fn_mk] at hi hj
      cases hi' : ρ' (σ'.symm i) with
      | none => simp [hi'] at hi
      | some ai =>
        cases ai with
        | none => exact False.elim (hρ'.1 _ hi')
        | some bi =>
          cases hj' : ρ' (σ'.symm j) with
          | none => simp [hj'] at hj
          | some aj =>
            cases aj with
            | none => exact False.elim (hρ'.1 _ hj')
            | some bj =>
              simp only [hi', Option.map_some, Option.some.injEq] at hi
              simp only [hj', Option.map_some, Option.some.injEq] at hj
              have hbeq : bi = bj := π'.injective (hi.trans hj.symm)
              have hseq : σ'.symm i = σ'.symm j := hρ'.2 _ _ bj (hbeq ▸ hi') hj'
              exact σ'.symm.injective hseq
  refine ⟨fun h ↦ ?_, himp σ π ρ⟩
  have hback := himp σ.symm π.symm (pigeonActPA σ π ρ) h
  have hid : pigeonActPA σ.symm π.symm (pigeonActPA σ π ρ) = ρ := by
    funext i
    simp only [pigeonActPA, Equiv.coe_fn_mk, Equiv.symm_symm, Equiv.symm_apply_apply]
    cases h' : ρ i with
    | none => simp
    | some a => cases a <;> simp
  rwa [hid] at hback

theorem pigeonActPA_mem_pigeonP_iff {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin (n - 1))) (ρ : (pigeonInst n).PA) :
    pigeonActPA σ π ρ ∈ pigeonP n m ↔ ρ ∈ pigeonP n m := by
  rw [mem_pigeonP_iff, mem_pigeonP_iff, pigeonActPA_partialInj_iff, pigeonActPA_size]

theorem pigeon_consistentOn_iff_disjoint_images {n : ℕ} (hn : 1 ≤ n)
    {κ τ : (pigeonInst n).PA} (hκ : IsPigeonPartialInj n κ) (hτ : IsPigeonPartialInj n τ) :
    PartialAssignment.ConsistentOn (pigeonHard n) κ τ ↔
      (∀ i a b, κ i = some a → τ i = some b → a = b) ∧
      (∀ i j h, κ i = some (some h) → τ j = some (some h) → i = j) := by
  rw [PartialAssignment.consistentOn_iff]
  constructor
  · rintro ⟨x, hxHard, hxk, hxt⟩
    refine ⟨fun i a b h1 h2 ↦ ?_, fun i j h h1 h2 ↦ ?_⟩
    · have hxa := PartialAssignment.extends_iff.mp hxk i a h1
      have hxb := PartialAssignment.extends_iff.mp hxt i b h2
      exact hxa.symm.trans hxb
    · have hxi := PartialAssignment.extends_iff.mp hxk i (some h) h1
      have hxj := PartialAssignment.extends_iff.mp hxt j (some h) h2
      exact hxHard.1 (hxi.trans hxj.symm)
  · rintro ⟨hagree, hinj⟩
    let ρ := PartialAssignment.union κ τ
    have hρ : IsPigeonPartialInj n ρ := by
      refine ⟨fun i hnone ↦ ?_, fun i j h hi hj ↦ ?_⟩
      · simp only [ρ, PartialAssignment.union_apply] at hnone
        cases hκi : κ i with
        | none =>
          simp only [hκi, Option.none_or] at hnone
          exact hτ.1 i hnone
        | some a =>
          simp only [hκi, Option.some_or] at hnone
          exact hκ.1 i (hnone ▸ hκi)
      · simp only [ρ, PartialAssignment.union_apply] at hi hj
        cases hκi : κ i <;> cases hκj : κ j
        · simp only [hκi, Option.none_or] at hi
          simp only [hκj, Option.none_or] at hj
          exact hτ.2 i j h hi hj
        · simp only [hκi, Option.none_or] at hi
          simp only [hκj, Option.some_or] at hj
          exact (hinj j i h (hj ▸ hκj) hi).symm
        · simp only [hκi, Option.some_or] at hi
          simp only [hκj, Option.none_or] at hj
          exact hinj i j h (hi ▸ hκi) hj
        · simp only [hκi, Option.some_or] at hi
          simp only [hκj, Option.some_or] at hj
          exact hκ.2 i j h (hi ▸ hκi) (hj ▸ hκj)
    obtain ⟨x, hxHard, hxρ⟩ := exists_hard_extends_of_partialInj hn hρ
    refine ⟨x, hxHard, PartialAssignment.extends_of_extendsPA hxρ
      (PartialAssignment.extendsPA_union_left κ τ), ?_⟩
    rw [PartialAssignment.extends_iff]
    intro i a hτi
    cases hκi : κ i with
    | none =>
      exact PartialAssignment.extends_iff.mp hxρ i a
        (by simp [ρ, PartialAssignment.union_apply, hκi, hτi])
    | some b =>
      have hba : b = a := hagree i b a hκi hτi
      exact PartialAssignment.extends_iff.mp hxρ i a
        (by simp [ρ, PartialAssignment.union_apply, hκi, hba])

private noncomputable def pigeonHoleEquiv {n : ℕ} {ρ : (pigeonInst n).PA}
    (hρ : IsPigeonPartialInj n ρ) : ρ.support ≃ pigeonHoleImg ρ :=
  Equiv.ofBijective
    (fun i ↦ ⟨pigeonHoleOf hρ i.val i.property, pigeonHoleOf_mem_img hρ i.property⟩)
    ⟨fun i j hij ↦ by
      have hEq : pigeonHoleOf hρ i.val i.property = pigeonHoleOf hρ j.val j.property :=
        congrArg Subtype.val hij
      exact Subtype.ext (hρ.2 i.val j.val (pigeonHoleOf hρ i.val i.property)
        (pigeonHoleOf_eq hρ i.property) (hEq ▸ pigeonHoleOf_eq hρ j.property)),
      fun h ↦ by
        obtain ⟨i, hi⟩ := mem_pigeonHoleImg_iff.mp h.property
        have hiS : i ∈ ρ.support := PartialAssignment.mem_support_iff.mpr (by simp [hi])
        refine ⟨⟨i, hiS⟩, Subtype.ext ?_⟩
        exact Option.some.inj (Option.some.inj ((pigeonHoleOf_eq hρ hiS).symm.trans hi))⟩

private theorem pigeonHoleEquiv_spec {n : ℕ} {ρ : (pigeonInst n).PA}
    (hρ : IsPigeonPartialInj n ρ) (i : ρ.support) :
    ρ i.val = some (some (pigeonHoleEquiv hρ i).val) :=
  pigeonHoleOf_eq hρ i.property

/-- Transitivity of `Perm (Fin n) × Perm (Fin (n - 1))` on partial injections of equal size. -/
theorem exists_perm_map_pigeon_pa {n : ℕ} {ρ₁ ρ₂ : (pigeonInst n).PA}
    (h₁ : IsPigeonPartialInj n ρ₁) (h₂ : IsPigeonPartialInj n ρ₂) (hsz : ρ₁.size = ρ₂.size) :
    ∃ (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin (n - 1))),
      pigeonActPA σ π ρ₁ = ρ₂ := by
  classical
  have hcard : Fintype.card ρ₁.support = Fintype.card ρ₂.support := by
    rw [Fintype.card_coe, Fintype.card_coe, ← PartialAssignment.size_eq_card_support,
      ← PartialAssignment.size_eq_card_support, hsz]
  let eS : ρ₁.support ≃ ρ₂.support := Fintype.equivOfCardEq hcard
  let eH₁ : ρ₁.support ≃ pigeonHoleImg ρ₁ := pigeonHoleEquiv h₁
  let eH₂ : ρ₂.support ≃ pigeonHoleImg ρ₂ := pigeonHoleEquiv h₂
  let eH : pigeonHoleImg ρ₁ ≃ pigeonHoleImg ρ₂ := (eH₁.symm.trans eS).trans eH₂
  obtain ⟨σ, hσ⟩ := exists_perm_extending_equiv eS
  obtain ⟨π, hπ⟩ := exists_perm_extending_equiv eH
  refine ⟨σ, π, ?_⟩
  funext j
  by_cases hj : j ∈ ρ₂.support
  · let i : ρ₁.support := eS.symm ⟨j, hj⟩
    have hσi : σ i.val = j := by
      rw [hσ i.val i.property]
      simp [i]
    have hsymm : σ.symm j = i.val := by rw [← hσi, Equiv.symm_apply_apply]
    simp only [pigeonActPA, Equiv.coe_fn_mk, hsymm, pigeonHoleEquiv_spec h₁ i, Option.map_some]
    have hπh : π (eH₁ i).val = (eH₂ ⟨j, hj⟩).val := by
      rw [hπ (eH₁ i).val (eH₁ i).property]
      simp [eH, eH₁, eH₂, i]
    rw [hπh, pigeonHoleEquiv_spec h₂ ⟨j, hj⟩]
  · have hnot : σ.symm j ∉ ρ₁.support := by
      intro hmem
      have hσin : σ (σ.symm j) ∈ ρ₂.support := by
        rw [hσ (σ.symm j) hmem]
        exact (eS ⟨σ.symm j, hmem⟩).property
      rw [Equiv.apply_symm_apply] at hσin
      exact hj hσin
    have h1n : ρ₁ (σ.symm j) = none := by
      rw [PartialAssignment.mem_support_iff] at hnot
      exact Option.not_isSome_iff_eq_none.mp hnot
    have h2n : ρ₂ j = none := by
      rw [PartialAssignment.mem_support_iff] at hj
      exact Option.not_isSome_iff_eq_none.mp hj
    simp [pigeonActPA, h1n, h2n]

/-- Stabilizer transitivity on strata for `pigeonInst n`: given `τ ∈ pigeonP n r` and two
`κ₁, κ₂ ∈ pigeonP n k` consistent with `τ` on `pigeonHard n` sharing the same number of common
support positions with `τ`, there exist `(σ, π)` fixing `τ` and sending `κ₁` to `κ₂`. -/
theorem exists_stab_perm_pigeon {n r k l : ℕ} (hn : 1 ≤ n)
    {τ κ₁ κ₂ : (pigeonInst n).PA}
    (hτ : τ ∈ pigeonP n r) (hκ₁ : κ₁ ∈ pigeonP n k) (hκ₂ : κ₂ ∈ pigeonP n k)
    (hc₁ : PartialAssignment.ConsistentOn (pigeonHard n) κ₁ τ)
    (hc₂ : PartialAssignment.ConsistentOn (pigeonHard n) κ₂ τ)
    (hl₁ : (κ₁.support ∩ τ.support).card = l)
    (hl₂ : (κ₂.support ∩ τ.support).card = l) :
    ∃ (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin (n - 1))),
      pigeonActPA σ π τ = τ ∧ pigeonActPA σ π κ₁ = κ₂ := by
  classical
  have hτp : IsPigeonPartialInj n τ := (mem_pigeonP_iff.mp hτ).1
  have hκ₁p : IsPigeonPartialInj n κ₁ := (mem_pigeonP_iff.mp hκ₁).1
  have hκ₂p : IsPigeonPartialInj n κ₂ := (mem_pigeonP_iff.mp hκ₂).1
  have hsz₁ : κ₁.support.card = k := by
    rw [← PartialAssignment.size_eq_card_support]
    exact (mem_pigeonP_iff.mp hκ₁).2
  have hsz₂ : κ₂.support.card = k := by
    rw [← PartialAssignment.size_eq_card_support]
    exact (mem_pigeonP_iff.mp hκ₂).2
  have hcons₁ := (pigeon_consistentOn_iff_disjoint_images hn hκ₁p hτp).mp hc₁
  have hcons₂ := (pigeon_consistentOn_iff_disjoint_images hn hκ₂p hτp).mp hc₂
  let C₁ := κ₁.support ∩ τ.support
  let C₂ := κ₂.support ∩ τ.support
  let A₁ := τ.support \ C₁
  let A₂ := τ.support \ C₂
  let B₁ := κ₁.support \ C₁
  let B₂ := κ₂.support \ C₂
  have hC : C₁.card = C₂.card := hl₁.trans hl₂.symm
  have hA : A₁.card = A₂.card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right,
      Finset.card_sdiff_of_subset Finset.inter_subset_right, hC]
  have hB : B₁.card = B₂.card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left,
      Finset.card_sdiff_of_subset Finset.inter_subset_left, hsz₁, hsz₂, hC]
  let eC : C₁ ≃ C₂ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hC])
  let eA : A₁ ≃ A₂ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hA])
  let eB : B₁ ≃ B₂ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hB])
  let U₁ := τ.support ∪ κ₁.support
  let U₂ := τ.support ∪ κ₂.support
  let eS_to : U₁ → U₂ := fun x ↦
    if h1 : x.val ∈ C₁ then ⟨(eC ⟨x.val, h1⟩).val,
      Finset.mem_union_left _ (Finset.mem_inter.mp (eC ⟨x.val, h1⟩).property).2⟩
    else if h2 : x.val ∈ τ.support then ⟨(eA ⟨x.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩).val,
      Finset.mem_union_left _ (Finset.mem_sdiff.mp (eA ⟨x.val, _⟩).property).1⟩
    else ⟨(eB ⟨x.val,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp x.property).resolve_left h2, h1⟩⟩).val,
      Finset.mem_union_right _ (Finset.mem_sdiff.mp (eB ⟨x.val, _⟩).property).1⟩
  let eS_inv : U₂ → U₁ := fun y ↦
    if h1 : y.val ∈ C₂ then ⟨(eC.symm ⟨y.val, h1⟩).val,
      Finset.mem_union_left _ (Finset.mem_inter.mp (eC.symm ⟨y.val, h1⟩).property).2⟩
    else if h2 : y.val ∈ τ.support then ⟨(eA.symm ⟨y.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩).val,
      Finset.mem_union_left _ (Finset.mem_sdiff.mp (eA.symm ⟨y.val, _⟩).property).1⟩
    else ⟨(eB.symm ⟨y.val,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp y.property).resolve_left h2, h1⟩⟩).val,
      Finset.mem_union_right _ (Finset.mem_sdiff.mp (eB.symm ⟨y.val, _⟩).property).1⟩
  let eS : U₁ ≃ U₂ :=
    { toFun := eS_to
      invFun := eS_inv
      left_inv := fun x ↦ by
        apply Subtype.ext
        by_cases h1 : x.val ∈ C₁
        · have hmem : (eC ⟨x.val, h1⟩).val ∈ C₂ := (eC ⟨x.val, h1⟩).property
          simp [eS_to, eS_inv, h1, hmem]
        · by_cases h2 : x.val ∈ τ.support
          · set a := eA ⟨x.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩
            have hnotC : a.val ∉ C₂ := (Finset.mem_sdiff.mp a.property).2
            have hmemT : a.val ∈ τ.support := (Finset.mem_sdiff.mp a.property).1
            simp only [eS_to, eS_inv, h1, h2, ↓reduceDIte]
            split_ifs with h1'
            · exact False.elim (hnotC h1')
            · dsimp only
              exact congrArg Subtype.val
                (eA.symm_apply_apply ⟨x.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩)
          · set b := eB ⟨x.val,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp x.property).resolve_left h2, h1⟩⟩
            have hnotC : b.val ∉ C₂ := (Finset.mem_sdiff.mp b.property).2
            have hnotT : b.val ∉ τ.support := fun ht ↦
              hnotC (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp b.property).1, ht⟩)
            simp only [eS_to, eS_inv, h1, h2, ↓reduceDIte]
            split_ifs with h1'
            · exact False.elim (hnotC h1')
            · dsimp only
              exact congrArg Subtype.val
                (eB.symm_apply_apply ⟨x.val, Finset.mem_sdiff.mpr
                  ⟨(Finset.mem_union.mp x.property).resolve_left h2, h1⟩⟩)
      right_inv := fun y ↦ by
        apply Subtype.ext
        by_cases h1 : y.val ∈ C₂
        · have hmem : (eC.symm ⟨y.val, h1⟩).val ∈ C₁ := (eC.symm ⟨y.val, h1⟩).property
          simp [eS_to, eS_inv, h1, hmem]
        · by_cases h2 : y.val ∈ τ.support
          · set a := eA.symm ⟨y.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩
            have hnotC : a.val ∉ C₁ := (Finset.mem_sdiff.mp a.property).2
            have hmemT : a.val ∈ τ.support := (Finset.mem_sdiff.mp a.property).1
            simp only [eS_to, eS_inv, h1, h2, ↓reduceDIte]
            split_ifs with h1'
            · exact False.elim (hnotC h1')
            · dsimp only
              exact congrArg Subtype.val
                (eA.apply_symm_apply ⟨y.val, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩)
          · set b := eB.symm ⟨y.val,
              Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp y.property).resolve_left h2, h1⟩⟩
            have hnotC : b.val ∉ C₁ := (Finset.mem_sdiff.mp b.property).2
            have hnotT : b.val ∉ τ.support := fun ht ↦
              hnotC (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp b.property).1, ht⟩)
            simp only [eS_to, eS_inv, h1, h2, ↓reduceDIte]
            split_ifs with h1'
            · exact False.elim (hnotC h1')
            · dsimp only
              exact congrArg Subtype.val
                (eB.apply_symm_apply ⟨y.val, Finset.mem_sdiff.mpr
                  ⟨(Finset.mem_union.mp y.property).resolve_left h2, h1⟩⟩) }
  let ρ₁ := PartialAssignment.union τ κ₁
  let ρ₂ := PartialAssignment.union τ κ₂
  have hρ_pinj : ∀ (κ : (pigeonInst n).PA) (hκp : IsPigeonPartialInj n κ),
      (∀ i a b, κ i = some a → τ i = some b → a = b) →
      (∀ i j h, κ i = some (some h) → τ j = some (some h) → i = j) →
      IsPigeonPartialInj n (PartialAssignment.union τ κ) := by
    intro κ hκp _ hinj
    refine ⟨fun i hnone ↦ ?_, fun i j h hi hj ↦ ?_⟩
    · simp only [PartialAssignment.union_apply] at hnone
      cases hτi : τ i with
      | none => simp only [hτi, Option.none_or] at hnone; exact hκp.1 i hnone
      | some a => simp only [hτi, Option.some_or] at hnone; exact hτp.1 i (hnone ▸ hτi)
    · simp only [PartialAssignment.union_apply] at hi hj
      cases hτi : τ i <;> cases hτj : τ j
      · simp only [hτi, Option.none_or] at hi; simp only [hτj, Option.none_or] at hj
        exact hκp.2 i j h hi hj
      · simp only [hτi, Option.none_or] at hi; simp only [hτj, Option.some_or] at hj
        exact hinj i j h hi (hj ▸ hτj)
      · simp only [hτi, Option.some_or] at hi; simp only [hτj, Option.none_or] at hj
        exact (hinj j i h hj (hi ▸ hτi)).symm
      · simp only [hτi, Option.some_or] at hi; simp only [hτj, Option.some_or] at hj
        exact hτp.2 i j h (hi ▸ hτi) (hj ▸ hτj)
  have hρ₁p : IsPigeonPartialInj n ρ₁ := hρ_pinj κ₁ hκ₁p hcons₁.1 hcons₁.2
  have hρ₂p : IsPigeonPartialInj n ρ₂ := hρ_pinj κ₂ hκ₂p hcons₂.1 hcons₂.2
  have hρ_supp : ∀ κ : (pigeonInst n).PA,
      (PartialAssignment.union τ κ).support = τ.support ∪ κ.support := by
    intro κ; ext i
    simp only [PartialAssignment.mem_support_iff, Finset.mem_union, PartialAssignment.union_apply]
    cases τ i <;> cases κ i <;> simp
  have hρ₁_supp : ρ₁.support = U₁ := hρ_supp κ₁
  have hρ₂_supp : ρ₂.support = U₂ := hρ_supp κ₂
  let eU₁ : ρ₁.support ≃ U₁ := Equiv.subtypeEquivRight fun i ↦ by rw [hρ₁_supp]
  let eU₂ : ρ₂.support ≃ U₂ := Equiv.subtypeEquivRight fun i ↦ by rw [hρ₂_supp]
  let eH₁ : U₁ ≃ pigeonHoleImg ρ₁ := eU₁.symm.trans (pigeonHoleEquiv hρ₁p)
  let eH₂ : U₂ ≃ pigeonHoleImg ρ₂ := eU₂.symm.trans (pigeonHoleEquiv hρ₂p)
  let eH : pigeonHoleImg ρ₁ ≃ pigeonHoleImg ρ₂ := (eH₁.symm.trans eS).trans eH₂
  obtain ⟨σ, hσ⟩ := exists_perm_extending_equiv eS
  obtain ⟨π, hπ⟩ := exists_perm_extending_equiv eH
  have hact_ρ : pigeonActPA σ π ρ₁ = ρ₂ := by
    funext j
    by_cases hj : j ∈ U₂
    · let i : U₁ := eS.symm ⟨j, hj⟩
      have hσi : σ i.val = j := by rw [hσ i.val i.property]; simp [i]
      have hsymm : σ.symm j = i.val := by rw [← hσi, Equiv.symm_apply_apply]
      have hρ₁i : ρ₁ i.val = some (some (eH₁ i).val) := by
        simpa [eH₁, eU₁] using pigeonHoleEquiv_spec hρ₁p (eU₁.symm i)
      have hρ₂j : ρ₂ j = some (some (eH₂ ⟨j, hj⟩).val) := by
        simpa [eH₂, eU₂] using pigeonHoleEquiv_spec hρ₂p (eU₂.symm ⟨j, hj⟩)
      simp only [pigeonActPA, Equiv.coe_fn_mk, hsymm, hρ₁i, Option.map_some]
      have hπh : π (eH₁ i).val = (eH₂ ⟨j, hj⟩).val := by
        rw [hπ (eH₁ i).val (eH₁ i).property]
        simp [eH, i]
      rw [hπh, hρ₂j]
    · have hnot : σ.symm j ∉ U₁ := fun hmem ↦ by
        have hσin : σ (σ.symm j) ∈ U₂ := by rw [hσ _ hmem]; exact (eS ⟨_, hmem⟩).property
        rw [Equiv.apply_symm_apply] at hσin; exact hj hσin
      have h1n : ρ₁ (σ.symm j) = none :=
        Option.not_isSome_iff_eq_none.mp
          (by rw [← PartialAssignment.mem_support_iff, hρ₁_supp]; exact hnot)
      have h2n : ρ₂ j = none :=
        Option.not_isSome_iff_eq_none.mp
          (by rw [← PartialAssignment.mem_support_iff, hρ₂_supp]; exact hj)
      simp [pigeonActPA, h1n, h2n]
  have hσ_τ : ∀ j : Fin n, σ.symm j ∈ τ.support ↔ j ∈ τ.support := by
    intro j
    constructor
    · intro hmem
      have hjU₁ : σ.symm j ∈ U₁ := Finset.mem_union_left _ hmem
      have hEq : j = (eS ⟨σ.symm j, hjU₁⟩).val :=
        (Equiv.apply_symm_apply σ j).symm.trans (hσ (σ.symm j) hjU₁)
      rw [hEq]
      dsimp only [eS, eS_to, Equiv.coe_fn_mk]
      split_ifs with h1
      · exact (Finset.mem_inter.mp (eC ⟨σ.symm j, h1⟩).property).2
      · exact (Finset.mem_sdiff.mp (eA ⟨σ.symm j, Finset.mem_sdiff.mpr ⟨hmem, h1⟩⟩).property).1
    · intro hmem
      have hjU₂ : j ∈ U₂ := Finset.mem_union_left _ hmem
      let i := eS.symm ⟨j, hjU₂⟩
      have hi_eq : σ.symm j = i.val := by
        have h1 : σ i.val = j := by rw [hσ i.val i.property]; simp [i]
        rw [← h1, Equiv.symm_apply_apply]
      rw [hi_eq]
      dsimp only [i, eS, eS_inv, Equiv.coe_fn_symm_mk]
      split_ifs with h1
      · exact (Finset.mem_inter.mp (eC.symm ⟨j, h1⟩).property).2
      · exact (Finset.mem_sdiff.mp (eA.symm ⟨j, Finset.mem_sdiff.mpr ⟨hmem, h1⟩⟩).property).1
  have hσ_κ : ∀ j : Fin n, σ.symm j ∈ κ₁.support ↔ j ∈ κ₂.support := by
    intro j
    constructor
    · intro hmem
      have hjU₁ : σ.symm j ∈ U₁ := Finset.mem_union_right _ hmem
      have hEq : j = (eS ⟨σ.symm j, hjU₁⟩).val :=
        (Equiv.apply_symm_apply σ j).symm.trans (hσ (σ.symm j) hjU₁)
      rw [hEq]
      dsimp only [eS, eS_to, Equiv.coe_fn_mk]
      split_ifs with h1 h2
      · exact (Finset.mem_inter.mp (eC ⟨σ.symm j, h1⟩).property).1
      · exact False.elim (h1 (Finset.mem_inter.mpr ⟨hmem, h2⟩))
      · exact (Finset.mem_sdiff.mp (eB ⟨σ.symm j, Finset.mem_sdiff.mpr ⟨hmem, h1⟩⟩).property).1
    · intro hmem
      have hjU₂ : j ∈ U₂ := Finset.mem_union_right _ hmem
      let i := eS.symm ⟨j, hjU₂⟩
      have hi_eq : σ.symm j = i.val := by
        have h1 : σ i.val = j := by rw [hσ i.val i.property]; simp [i]
        rw [← h1, Equiv.symm_apply_apply]
      rw [hi_eq]
      dsimp only [i, eS, eS_inv, Equiv.coe_fn_symm_mk]
      split_ifs with h1 h2
      · exact (Finset.mem_inter.mp (eC.symm ⟨j, h1⟩).property).1
      · exact False.elim (h1 (Finset.mem_inter.mpr ⟨hmem, h2⟩))
      · exact (Finset.mem_sdiff.mp (eB.symm ⟨j, Finset.mem_sdiff.mpr ⟨hmem, h1⟩⟩).property).1
  have hρ₁_eq_τ : ∀ i ∈ τ.support, ρ₁ i = τ i := fun i hi ↦ by
    cases h : τ i with
    | none => rw [PartialAssignment.mem_support_iff, h] at hi; simp at hi
    | some a => simp [ρ₁, PartialAssignment.union_apply, h]
  have hρ₂_eq_τ : ∀ i ∈ τ.support, ρ₂ i = τ i := fun i hi ↦ by
    cases h : τ i with
    | none => rw [PartialAssignment.mem_support_iff, h] at hi; simp at hi
    | some a => simp [ρ₂, PartialAssignment.union_apply, h]
  have hρ₁_eq_κ₁ : ∀ i ∈ κ₁.support, ρ₁ i = κ₁ i := fun i hi ↦ by
    cases hκ : κ₁ i with
    | none => rw [PartialAssignment.mem_support_iff, hκ] at hi; simp at hi
    | some a =>
      cases hτi : τ i with
      | none => simp [ρ₁, PartialAssignment.union_apply, hτi, hκ]
      | some b =>
        have hba : a = b := hcons₁.1 i a b hκ hτi
        simp [ρ₁, PartialAssignment.union_apply, hτi, hba]
  have hρ₂_eq_κ₂ : ∀ i ∈ κ₂.support, ρ₂ i = κ₂ i := fun i hi ↦ by
    cases hκ : κ₂ i with
    | none => rw [PartialAssignment.mem_support_iff, hκ] at hi; simp at hi
    | some a =>
      cases hτi : τ i with
      | none => simp [ρ₂, PartialAssignment.union_apply, hτi, hκ]
      | some b =>
        have hba : a = b := hcons₂.1 i a b hκ hτi
        simp [ρ₂, PartialAssignment.union_apply, hτi, hba]
  refine ⟨σ, π, ?_, ?_⟩
  · funext j
    by_cases hj : j ∈ τ.support
    · have hi : σ.symm j ∈ τ.support := (hσ_τ j).mpr hj
      have hact := congrFun hact_ρ j
      simp only [pigeonActPA, Equiv.coe_fn_mk] at hact ⊢
      rw [← hρ₁_eq_τ (σ.symm j) hi, hact, hρ₂_eq_τ j hj]
    · have hi : σ.symm j ∉ τ.support := fun h ↦ hj ((hσ_τ j).mp h)
      have h1 : τ (σ.symm j) = none :=
        Option.not_isSome_iff_eq_none.mp (by rwa [← PartialAssignment.mem_support_iff])
      have h2 : τ j = none :=
        Option.not_isSome_iff_eq_none.mp (by rwa [← PartialAssignment.mem_support_iff])
      simp [pigeonActPA, h1, h2]
  · funext j
    by_cases hj : j ∈ κ₂.support
    · have hi : σ.symm j ∈ κ₁.support := (hσ_κ j).mpr hj
      have hact := congrFun hact_ρ j
      simp only [pigeonActPA, Equiv.coe_fn_mk] at hact ⊢
      rw [← hρ₁_eq_κ₁ (σ.symm j) hi, hact, hρ₂_eq_κ₂ j hj]
    · have hi : σ.symm j ∉ κ₁.support := fun h ↦ hj ((hσ_κ j).mp h)
      have h1 : κ₁ (σ.symm j) = none :=
        Option.not_isSome_iff_eq_none.mp (by rwa [← PartialAssignment.mem_support_iff])
      have h2 : κ₂ j = none :=
        Option.not_isSome_iff_eq_none.mp (by rwa [← PartialAssignment.mem_support_iff])
      simp [pigeonActPA, h1, h2]

/-- Condition (2c) for `pigeonInst n` whenever `1 ≤ n` and `k ≤ n - 1`. -/
theorem pigeon_uniformExtension {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    UniformExtension (pigeonHard n) (pigeonP n k) := by
  classical
  let κ₀ : (pigeonInst n).PA := fun i ↦
    if hi : i.val < k then some (some ⟨i.val, by omega⟩) else none
  have hκ₀_pinj : IsPigeonPartialInj n κ₀ := by
    refine ⟨fun i hnone ↦ ?_, fun i j h hi hj ↦ ?_⟩
    · by_cases hlt : i.val < k <;> simp [κ₀, hlt] at hnone
    · by_cases hi' : i.val < k <;> by_cases hj' : j.val < k
      · simp only [κ₀, hi', hj', ↓reduceDIte, Option.some.injEq] at hi hj
        exact Fin.ext ((congrArg Fin.val hi).trans (congrArg Fin.val hj).symm)
      · simp [κ₀, hj'] at hj
      · simp [κ₀, hi'] at hi
      · simp [κ₀, hi'] at hi
  have hκ₀_mem : κ₀ ∈ pigeonP n k := by
    rw [mem_pigeonP_iff]
    refine ⟨hκ₀_pinj, ?_⟩
    rw [PartialAssignment.size_eq_card_support]
    have hsupp : κ₀.support = Finset.univ.filter fun i : Fin n ↦ i.val < k := by
      ext i; by_cases hlt : i.val < k <;> simp [κ₀, hlt]
    rw [hsupp]
    refine (Finset.card_bij (fun (i : Fin n) _ ↦ i.val) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ?_)).trans (Finset.card_range k)
    · simpa using hi
    · have hm' : m < k := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, by simp [hm'], rfl⟩
  obtain ⟨x₀, hx₀, hext₀⟩ := exists_hard_extends_of_partialInj hn hκ₀_pinj
  refine uniformExtension_of_symm hκ₀_mem hx₀ hext₀ ?_ ?_
  · intro κ₁ hκ₁ κ₂ hκ₂
    have h1 := mem_pigeonP_iff.mp hκ₁
    have h2 := mem_pigeonP_iff.mp hκ₂
    obtain ⟨σ, π, hact⟩ := exists_perm_map_pigeon_pa h1.1 h2.1 (h1.2.trans h2.2.symm)
    refine ⟨pigeonActInput σ π, fun x ↦ pigeonActInput_hard_iff σ π x, fun x ↦ ?_⟩
    rw [← hact]
    exact pigeonAct_extends_iff σ π x κ₁
  · intro x₁ hx₁ x₂ hx₂
    let e₁ : Fin n ≃ Option (Fin (n - 1)) := Equiv.ofBijective x₁ hx₁
    let e₂ : Fin n ≃ Option (Fin (n - 1)) := Equiv.ofBijective x₂ hx₂
    let σ : Equiv.Perm (Fin n) := e₁.trans e₂.symm
    have hact : pigeonActInput σ 1 x₁ = x₂ := by
      funext i
      simp only [pigeonActInput, Equiv.coe_fn_mk, Equiv.Perm.coe_one, Option.map_id_fun, id_eq]
      change x₁ (e₁.symm (e₂ i)) = x₂ i
      have h1 : x₁ (e₁.symm (e₂ i)) = e₁ (e₁.symm (e₂ i)) := rfl
      rw [h1, Equiv.apply_symm_apply]
      rfl
    refine ⟨pigeonActPA σ 1, fun κ ↦ pigeonActPA_mem_pigeonP_iff σ 1 κ, fun κ ↦ ?_⟩
    rw [← hact]
    exact pigeonAct_extends_iff σ 1 x₁ κ

end Papers.arxiv_2606_04697
