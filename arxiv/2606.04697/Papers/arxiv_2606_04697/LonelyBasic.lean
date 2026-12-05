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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations, Self-Reduction, and Symmetry for `Lonely` (`PPA`)

This module formalizes the foundational definitions, totality, `TFNP` membership, consistent-input
self-reduction, hard-input density, full-pair partial assignment families, and permutation-group
symmetry for `Lonely` and `PPA` (Section 4.4, `arxiv_1.tex:762-846`):

* `lonelyInst`, `lonelyProblem`, `InPPA`, `lonelyInst_isTotal`, `lonelyProblem_inTFNP`: the
  `Lonely` search problem and black-box complexity class `PPA` (Definition 13).
* `lonelyConsistent`, `lonely_reducible_consistent`: depth-2 self-reduction from `Lonely` to
  symmetric irreflexive consistent inputs `X'_N`.
* `lonelyHard`, `IsLonelyFullPair`, `lonelyP`: unique-lonely-node hard inputs `X_N`, exact
  extension and refinement lemmas (`lonely_exists_hard_extends`, `lonely_dense_extends`,
  `lonely_exists_refine`).
* `lonelyActInput`, `lonelyActPA`, `lonely_consistentOn_iff`, `exists_stab_perm_lonely`,
  `lonely_uniformExtension`: permutation action of `Perm (Fin (2 * N + 1))`, consistency
  characterization, stabilizer transitivity on strata, and Condition (2c).
-/

public section

namespace Papers.arxiv_2606_04697

/-! ### Definition of `Lonely` and `PPA` -/

/-- The size-`N` instance of `Lonely` (`arxiv_1.tex:764-766`): `2 * N + 1` nodes each pointing to
either `none` (`⊥`) or a partner `some j`; a valid solution is any node `i` with `x i = none`,
`x i = some i`, or `x i = some j` with `x j ≠ some i`. -/
abbrev lonelyInst (N : ℕ) : SearchProblemInstance where
  Alphabet := Option (Fin (2 * N + 1))
  inputLen := 2 * N + 1
  Sol := Fin (2 * N + 1)
  rel x i :=
    match x i with
    | none => True
    | some j => j = i ∨ x j ≠ some i

/-- The black-box search problem `Lonely = {Lonely_N}_N`. -/
abbrev lonelyProblem : SearchProblem where
  inst := lonelyInst

theorem lonelyInst_rel_some {N : ℕ} {x : (lonelyInst N).Input} {i j : Fin (2 * N + 1)}
    (h : x i = some j) :
    (lonelyInst N).rel x i ↔ j = i ∨ x j ≠ some i := by
  simp [lonelyInst, h]

/-- Black-box complexity class `PPA`: `TFNP` problems deterministically reducible to `Lonely`. -/
@[expose] def InPPA (R : SearchProblem) : Prop :=
  R.InTFNP ∧ Reducible R lonelyProblem

/-- Helper: any finite set with a fixed-point-free involution has even cardinality. -/
theorem card_even_of_fpf_involution {α : Type*} [LinearOrder α]
    {S : Finset α} {f : α → α}
    (hmem : ∀ a ∈ S, f a ∈ S) (hinv : ∀ a ∈ S, f (f a) = a) (hne : ∀ a ∈ S, f a ≠ a) :
    ∃ m : ℕ, S.card = 2 * m := by
  classical
  let L := S.filter fun a ↦ a < f a
  let R := S.filter fun a ↦ f a < a
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro a haL haR
    have h1 := (Finset.mem_filter.mp haL).2
    have h2 := (Finset.mem_filter.mp haR).2
    exact lt_asymm h1 h2
  have hunion : L ∪ R = S := by
    ext a
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · intro ha
      rcases lt_or_gt_of_ne (hne a ha) with h | h
      · exact Or.inr ⟨ha, h⟩
      · exact Or.inl ⟨ha, h⟩
  have hcardLR : L.card = R.card := by
    refine Finset.card_bij (fun a _ ↦ f a) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
      (fun b hb ↦ ?_)
    · obtain ⟨haS, hlt⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hmem a haS, by rwa [hinv a haS]⟩
    · have h1 := (Finset.mem_filter.mp ha₁).1
      have h2 := (Finset.mem_filter.mp ha₂).1
      rw [← hinv a₁ h1, ← hinv a₂ h2, heq]
    · obtain ⟨hbS, hlt⟩ := Finset.mem_filter.mp hb
      exact ⟨f b, Finset.mem_filter.mpr ⟨hmem b hbS, by rwa [hinv b hbS]⟩, hinv b hbS⟩
  refine ⟨L.card, ?_⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcardLR]
  omega

/-- `Lonely_N` is total for every `N : ℕ`: a graph on `2 * N + 1` vertices cannot decompose into
disjoint matched pairs. -/
theorem lonelyInst_isTotal (N : ℕ) : (lonelyInst N).IsTotal := by
  classical
  intro x
  by_contra hno
  push Not at hno
  have hsome : ∀ i : Fin (2 * N + 1), ∃ j, x i = some j ∧ j ≠ i ∧ x j = some i := fun i ↦ by
    have hi := hno i
    cases hxi : x i with
    | none => simp [hxi] at hi
    | some j =>
      simp only [hxi, not_or, not_not] at hi
      exact ⟨j, rfl, hi.1, hi.2⟩
  let f : Fin (2 * N + 1) → Fin (2 * N + 1) := fun i ↦ (hsome i).choose
  have hf_val : ∀ i, x i = some (f i) := fun i ↦ (hsome i).choose_spec.1
  have hf_ne : ∀ i, f i ≠ i := fun i ↦ (hsome i).choose_spec.2.1
  have hf_inv : ∀ i, f (f i) = i := fun i ↦ by
    have h1 := (hsome i).choose_spec.2.2
    have h2 := hf_val (f i)
    exact Option.some.inj (h2.symm.trans h1)
  obtain ⟨m, hm⟩ := card_even_of_fpf_involution (S := (Finset.univ : Finset (Fin (2 * N + 1))))
    (f := f) (fun _ _ ↦ Finset.mem_univ _) (fun a _ ↦ hf_inv a) (fun a _ ↦ hf_ne a)
  rw [Finset.card_univ, Fintype.card_fin] at hm
  omega

/-- `Lonely` belongs to black-box `TFNP` (verifier depth at most `2`). -/
theorem lonelyProblem_inTFNP : lonelyProblem.InTFNP := by
  refine ⟨lonelyInst_isTotal, fun _ ↦ 2, isPolyLog_const 2, fun N ↦ ?_⟩
  let T : (lonelyInst N).Sol → QueryTree (Fin (2 * N + 1)) (Option (Fin (2 * N + 1))) Bool :=
    fun i ↦
      .branch i fun a ↦
        match a with
        | none => .leaf true
        | some j =>
          if j = i then .leaf true
          else QueryTree.queryCoord j fun b ↦ decide (b ≠ some i)
  refine ⟨T, fun i ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · simp only [T]
    refine QueryTree.depth_branch_le fun a ↦ ?_
    cases a with
    | none => simp
    | some j =>
      dsimp only
      split_ifs
      · simp
      · exact (QueryTree.depth_queryCoord_le j _).trans (by omega)
  · simp only [T, QueryTree.eval_branch]
    cases hxi : x i with
    | none => simp
    | some j =>
      by_cases hji : j = i
      · simp [hji]
      · simp [hji]

/-! ### Consistent Inputs `X'_N` and Depth-2 Self-Reduction -/

/-- Consistent inputs `X'_N` for `Lonely_N` (`arxiv_1.tex:767`): symmetric irreflexive partial
matchings on `Fin (2 * N + 1)`. -/
@[expose] def lonelyConsistent (N : ℕ) : Set (lonelyInst N).Input :=
  { x | (∀ i j, x i = some j ↔ x j = some i) ∧ ∀ i, x i ≠ some i }

/-- Depth-2 self-reduction from `Lonely` (all inputs) to `(Lonely, lonelyConsistent)`
(`arxiv_1.tex:767`). -/
theorem lonely_reducible_consistent :
    ReducibleOn lonelyProblem (fun _ ↦ Set.univ) lonelyProblem lonelyConsistent := by
  refine ⟨id, fun N ↦ max 2 (Nat.log 2 N), (isPolyLog_const 2).max isPolyLog_log, fun N ↦ ?_⟩
  let pr : PseudoReduction (lonelyInst N) (lonelyInst N) :=
    { f := fun i ↦
        .branch i fun a ↦
          match a with
          | none => .leaf none
          | some j =>
            if j = i then .leaf none
            else QueryTree.queryCoord j fun b ↦ if b = some i then some j else none
      g := fun i ↦ .leaf i }
  have hev_some : ∀ (x : (lonelyInst N).Input) (i j : Fin (2 * N + 1)),
      pr.evalF x i = some j ↔ j ≠ i ∧ x i = some j ∧ x j = some i := fun x i j ↦ by
    rw [PseudoReduction.evalF_apply]
    dsimp only [pr]
    rw [QueryTree.eval_branch]
    cases hxi : x i with
    | none => simp
    | some k =>
      by_cases hki : k = i
      · simp only [hki, ↓reduceIte, QueryTree.eval_leaf, reduceCtorEq, false_iff, not_and]
        rintro hne hEq _
        exact hne (Option.some.inj hEq).symm
      · simp only [hki, ↓reduceIte, QueryTree.eval_queryCoord]
        by_cases hxk : x k = some i
        · simp only [hxk, ↓reduceIte, Option.some.injEq]
          constructor
          · rintro rfl; exact ⟨hki, rfl, hxk⟩
          · rintro ⟨_, hk, _⟩; exact hk
        · simp only [hxk, ↓reduceIte, reduceCtorEq, false_iff, not_and]
          rintro _ hk hxj
          exact hxk (Option.some.inj hk ▸ hxj)
  refine ⟨pr, ?_, ?_, ?_⟩
  · intro x _
    refine ⟨fun i j ↦ ?_, fun i hEq ↦ ?_⟩
    · rw [hev_some, hev_some]
      exact ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩, fun ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
    · exact ((hev_some x i i).mp hEq).1 rfl
  · intro x _ i ho
    rw [PseudoReduction.evalG_apply]
    dsimp only [pr]
    rw [QueryTree.eval_leaf]
    have hcons : pr.evalF x ∈ lonelyConsistent N :=
      ⟨fun a b ↦ by
        rw [hev_some, hev_some]
        exact ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩, fun ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩,
        fun a hEq ↦ ((hev_some x a a).mp hEq).1 rfl⟩
    have hy_none : pr.evalF x i = none := by
      cases hyi : pr.evalF x i with
      | none => rfl
      | some j =>
        change match pr.evalF x i with
          | none => True | some j => j = i ∨ pr.evalF x j ≠ some i at ho
        rw [hyi] at ho
        rcases ho with rfl | hne
        · exact False.elim (hcons.2 j hyi)
        · exact False.elim (hne ((hcons.1 i j).mp hyi))
    cases hxi : x i with
    | none => trivial
    | some j =>
      by_cases hji : j = i
      · exact Or.inl hji
      · refine Or.inr fun hxj ↦ ?_
        have hsome := (hev_some x i j).mpr ⟨hji, hxi, hxj⟩
        rw [hy_none] at hsome
        cases hsome
  · rw [PseudoReduction.complexity_le_iff]
    refine ⟨le_trans ?_ (le_max_left 2 (Nat.log 2 N)), le_max_right _ _⟩
    rw [PseudoReduction.depth_le_iff]
    refine ⟨fun i ↦ ?_, fun _ ↦ by simp [pr]⟩
    dsimp only [pr]
    refine QueryTree.depth_branch_le fun a ↦ ?_
    cases a with
    | none => simp
    | some j =>
      dsimp only
      split_ifs
      · simp
      · exact (QueryTree.depth_queryCoord_le j _).trans (by omega)

/-! ### Hard Inputs `X_N` and Full-Pair Partial Assignment Families `P_m` -/

/-- Hard inputs `X_N ⊆ X'_N` for `Lonely_N` (`arxiv_1.tex:767`): consistent inputs with a unique
lonely node (`N` disjoint matched pairs and `1` node pointing to `⊥`). -/
@[expose] def lonelyHard (N : ℕ) : Set (lonelyInst N).Input :=
  { x ∈ lonelyConsistent N | ∃! i, x i = none }

/-- A partial assignment `ρ` for `Lonely_N` is *full-pair* if every revealed coordinate points to a
distinct partner that also points back to it. -/
@[expose] def IsLonelyFullPair (N : ℕ) (ρ : (lonelyInst N).PA) : Prop :=
  (∀ i, ρ i ≠ some none) ∧
  (∀ i, ρ i ≠ some (some i)) ∧
  (∀ i j, ρ i = some (some j) ↔ ρ j = some (some i))

/-- Family `P_m` for `Lonely_N`: full-pair partial assignments revealing exactly `m` pairs
(i.e. `2 * m` coordinates, `arxiv_1.tex:769`). -/
noncomputable def lonelyP (N m : ℕ) : Finset (lonelyInst N).PA :=
  cfilter Finset.univ fun ρ ↦ IsLonelyFullPair N ρ ∧ ρ.size = 2 * m

@[simp] theorem mem_lonelyP_iff {N m : ℕ} {ρ : (lonelyInst N).PA} :
    ρ ∈ lonelyP N m ↔ IsLonelyFullPair N ρ ∧ ρ.size = 2 * m := by
  simp [lonelyP, mem_cfilter]

/-- Every full-pair partial assignment `ρ` has even support size. -/
theorem lonelyFullPair_size_even {N : ℕ} {ρ : (lonelyInst N).PA} (hρ : IsLonelyFullPair N ρ) :
    ∃ m : ℕ, ρ.size = 2 * m := by
  classical
  have hpartner : ∀ i ∈ ρ.support, ∃ j, ρ i = some (some j) ∧ j ≠ i ∧ j ∈ ρ.support := by
    intro i hi
    cases hρi : ρ i with
    | none => simp [PartialAssignment.mem_support_iff, hρi] at hi
    | some a =>
      cases a with
      | none => exact False.elim (hρ.1 i hρi)
      | some j =>
        have hji : j ≠ i := fun heq ↦ hρ.2.1 i (heq ▸ hρi)
        have hρj : ρ j = some (some i) := (hρ.2.2 i j).mp hρi
        exact ⟨j, rfl, hji, PartialAssignment.mem_support_iff.mpr (by simp [hρj])⟩
  let f : Fin (2 * N + 1) → Fin (2 * N + 1) := fun i ↦
    if hi : i ∈ ρ.support then (hpartner i hi).choose else i
  have hf_val : ∀ i (hi : i ∈ ρ.support), ρ i = some (some (f i)) := fun i hi ↦ by
    simp only [f, hi, ↓reduceDIte]
    exact (hpartner i hi).choose_spec.1
  have hf_mem : ∀ i ∈ ρ.support, f i ∈ ρ.support := fun i hi ↦ by
    simp only [f, hi, ↓reduceDIte]
    exact (hpartner i hi).choose_spec.2.2
  have hf_ne : ∀ i ∈ ρ.support, f i ≠ i := fun i hi ↦ by
    simp only [f, hi, ↓reduceDIte]
    exact (hpartner i hi).choose_spec.2.1
  have hf_inv : ∀ i ∈ ρ.support, f (f i) = i := fun i hi ↦ by
    have h1 : ρ (f i) = some (some i) := (hρ.2.2 i (f i)).mp (hf_val i hi)
    have h2 : ρ (f i) = some (some (f (f i))) := hf_val (f i) (hf_mem i hi)
    exact Option.some.inj (Option.some.inj (h2.symm.trans h1))
  rw [PartialAssignment.size_eq_card_support]
  exact card_even_of_fpf_involution hf_mem hf_inv hf_ne

/-- Every full-pair partial assignment `ρ` extends to some hard input `x ∈ lonelyHard N`. -/
theorem lonely_exists_hard_extends {N : ℕ} {ρ : (lonelyInst N).PA} (hρ : IsLonelyFullPair N ρ) :
    ∃ x ∈ lonelyHard N, PartialAssignment.Extends x ρ := by
  classical
  obtain ⟨m, hm⟩ := lonelyFullPair_size_even hρ
  have hmN : 2 * m ≤ 2 * N + 1 := by
    rw [← hm, PartialAssignment.size_eq_card_support]
    exact (Finset.card_le_univ _).trans (by simp [Fintype.card_fin])
  have hm_le : m ≤ N := by omega
  let Free := { i : Fin (2 * N + 1) // i ∉ ρ.support }
  have hcard_free : Fintype.card Free = Fintype.card (Option (Fin (N - m) × Bool)) := by
    have hc : (Finset.univ \ ρ.support).card = 2 * (N - m) + 1 := by
      have hlen : (lonelyInst N).inputLen = 2 * N + 1 := rfl
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        ← PartialAssignment.size_eq_card_support, hm]
      omega
    have hF : Fintype.card Free = (Finset.univ \ ρ.support).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp)
    rw [hF, hc, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  let e : Free ≃ Option (Fin (N - m) × Bool) := Fintype.equivOfCardEq hcard_free
  let x : (lonelyInst N).Input := fun i ↦
    if hi : i ∈ ρ.support then
      (ρ i).get (PartialAssignment.mem_support_iff.mp hi)
    else
      match e ⟨i, hi⟩ with
      | none => none
      | some (k, b) => some (e.symm (some (k, !b))).val
  have hext : PartialAssignment.Extends x ρ := by
    rw [PartialAssignment.extends_iff]
    intro i a hρi
    have hi : i ∈ ρ.support := PartialAssignment.mem_support_iff.mpr (by simp [hρi])
    simp only [x, hi, ↓reduceDIte]
    exact Option.some.inj (by rw [Option.some_get, hρi])
  have hx_ne_self : ∀ i, x i ≠ some i := fun i hEq ↦ by
    by_cases hi : i ∈ ρ.support
    · have hρi : ρ i = some (some i) := by
        simp only [x, hi, ↓reduceDIte] at hEq
        rw [← Option.some_get (PartialAssignment.mem_support_iff.mp hi), hEq]
      exact hρ.2.1 i hρi
    · simp only [x, hi, ↓reduceDIte] at hEq
      cases he : e ⟨i, hi⟩ with
      | none => simp [he] at hEq
      | some p =>
        rcases p with ⟨k, b⟩
        simp only [he, Option.some.injEq] at hEq
        have hsub : e.symm (some (k, !b)) = ⟨i, hi⟩ := Subtype.ext hEq
        have h1 : some (k, !b) = some (k, b) := by
          rw [← e.apply_symm_apply (some (k, !b)), hsub, he]
        have h2 : (!b) = b := (Prod.mk.inj (Option.some.inj h1)).2
        cases b <;> simp at h2
  have hx_symm : ∀ i j, x i = some j → x j = some i := fun i j hEq ↦ by
    by_cases hi : i ∈ ρ.support
    · have hρi : ρ i = some (some j) := by
        simp only [x, hi, ↓reduceDIte] at hEq
        rw [← Option.some_get (PartialAssignment.mem_support_iff.mp hi), hEq]
      exact PartialAssignment.extends_iff.mp hext j (some i) ((hρ.2.2 i j).mp hρi)
    · simp only [x, hi, ↓reduceDIte] at hEq
      cases he : e ⟨i, hi⟩ with
      | none => simp [he] at hEq
      | some p =>
        rcases p with ⟨k, b⟩
        simp only [he, Option.some.injEq] at hEq
        have hj : j ∉ ρ.support := hEq ▸ (e.symm (some (k, !b))).property
        have hej : e ⟨j, hj⟩ = some (k, !b) := by
          have hsub : (⟨j, hj⟩ : Free) = e.symm (some (k, !b)) := Subtype.ext hEq.symm
          rw [hsub, Equiv.apply_symm_apply]
        simp only [x, hj, ↓reduceDIte, hej, Bool.not_not, Option.some.injEq]
        have hsubi : e.symm (some (k, b)) = ⟨i, hi⟩ := by
          rw [← he, Equiv.symm_apply_apply]
        exact congrArg Subtype.val hsubi
  have hx_uniq : ∃! i, x i = none := by
    refine ⟨(e.symm none).val, ?_, fun j hj ↦ ?_⟩
    · have hfree : (e.symm none).val ∉ ρ.support := (e.symm none).property
      simp only [x, hfree, ↓reduceDIte]
      have heq : e ⟨(e.symm none).val, hfree⟩ = none := e.apply_symm_apply none
      rw [heq]
    · by_cases hjS : j ∈ ρ.support
      · have hρj : ρ j = some none := by
          simp only [x, hjS, ↓reduceDIte] at hj
          rw [← Option.some_get (PartialAssignment.mem_support_iff.mp hjS), hj]
        exact False.elim (hρ.1 j hρj)
      · simp only [x, hjS, ↓reduceDIte] at hj
        cases he : e ⟨j, hjS⟩ with
        | none =>
          have hsub : (⟨j, hjS⟩ : Free) = e.symm none := by rw [← he, Equiv.symm_apply_apply]
          exact congrArg Subtype.val hsub
        | some p => rcases p with ⟨k, b⟩; simp [he] at hj
  exact ⟨x, ⟨⟨fun i j ↦ ⟨hx_symm i j, hx_symm j i⟩, hx_ne_self⟩, hx_uniq⟩, hext⟩

/-- Dense-subset extension from `lonelyConsistent N` to `lonelyHard N` (`arxiv_1.tex:767`):
every non-witnessing partial assignment extending to some `x ∈ lonelyConsistent N` also extends
to some `y ∈ lonelyHard N`. -/
theorem lonely_dense_extends {N : ℕ} {ρ : (lonelyInst N).PA}
    (hnw : ¬ (lonelyInst N).IsWitnessing ρ)
    (hext : ∃ x ∈ lonelyConsistent N, PartialAssignment.Extends x ρ) :
    ∃ y ∈ lonelyHard N, PartialAssignment.Extends y ρ := by
  classical
  obtain ⟨x, hxCons, hxρ⟩ := hext
  -- Close `ρ` under `x`-partners to obtain a full-pair assignment `τ ⊑ x` extending `ρ`.
  let τ : (lonelyInst N).PA := fun i ↦
    match x i with
    | none => none
    | some j => if i ∈ ρ.support ∨ j ∈ ρ.support then some (some j) else none
  have hτ_full : IsLonelyFullPair N τ := by
    refine ⟨fun i hnone ↦ ?_, fun i hself ↦ ?_, fun i j ↦ ?_⟩
    · simp only [τ] at hnone
      cases hxi : x i with
      | none => simp [hxi] at hnone
      | some j =>
        by_cases h : i ∈ ρ.support ∨ j ∈ ρ.support
        · simp only [hxi, h, ↓reduceIte, Option.some.injEq, reduceCtorEq] at hnone
        · simp only [hxi, h, ↓reduceIte, reduceCtorEq] at hnone
    · simp only [τ] at hself
      cases hxi : x i with
      | none => simp [hxi] at hself
      | some j =>
        by_cases h : i ∈ ρ.support ∨ j ∈ ρ.support
        · simp only [hxi, h, ↓reduceIte, Option.some.injEq] at hself
          exact hxCons.2 i (hself ▸ hxi)
        · simp only [hxi, h, ↓reduceIte, reduceCtorEq] at hself
    · simp only [τ]
      constructor
      · intro h1
        cases hxi : x i with
        | none => simp [hxi] at h1
        | some k =>
          by_cases h : i ∈ ρ.support ∨ k ∈ ρ.support
          · simp only [hxi, h, ↓reduceIte, Option.some.injEq] at h1
            subst h1
            have hxj : x k = some i := (hxCons.1 i k).mp hxi
            have h' : k ∈ ρ.support ∨ i ∈ ρ.support := h.symm
            simp only [hxj, h', ↓reduceIte]
          · simp only [hxi, h, ↓reduceIte, reduceCtorEq] at h1
      · intro h1
        cases hxj : x j with
        | none => simp [hxj] at h1
        | some k =>
          by_cases h : j ∈ ρ.support ∨ k ∈ ρ.support
          · simp only [hxj, h, ↓reduceIte, Option.some.injEq] at h1
            subst h1
            have hxi : x k = some j := (hxCons.1 j k).mp hxj
            have h' : k ∈ ρ.support ∨ j ∈ ρ.support := h.symm
            simp only [hxi, h', ↓reduceIte]
          · simp only [hxj, h, ↓reduceIte, reduceCtorEq] at h1
  have hτρ : PartialAssignment.ExtendsPA τ ρ := by
    rw [PartialAssignment.extendsPA_iff]
    intro i a hρi
    have hxa : x i = a := PartialAssignment.extends_iff.mp hxρ i a hρi
    cases a with
    | none =>
      exact False.elim (hnw ⟨i, fun z hz ↦ by
        have hzi : z i = none := PartialAssignment.extends_iff.mp hz i none hρi
        simp [hzi]⟩)
    | some j =>
      have hi : i ∈ ρ.support ∨ j ∈ ρ.support :=
        Or.inl (PartialAssignment.mem_support_iff.mpr (by simp [hρi]))
      simp only [τ, hxa, hi, ↓reduceIte]
  obtain ⟨y, hyHard, hyτ⟩ := lonely_exists_hard_extends hτ_full
  exact ⟨y, hyHard, PartialAssignment.extends_of_extendsPA hyτ hτρ⟩

/-- Refinement into `lonelyP N r` (`arxiv_1.tex:771`): if `x ∈ lonelyHard N` extends a
non-witnessing partial assignment `ρ` of size `≤ r` (with `r ≤ N`), then there exists
`τ ∈ lonelyP N r` with `ρ ⊑ τ ⊑ x`. -/
theorem lonely_exists_refine {N r : ℕ} {ρ : (lonelyInst N).PA} {x : (lonelyInst N).Input}
    (hx : x ∈ lonelyHard N) (hnw : ¬ (lonelyInst N).IsWitnessing ρ)
    (hsz : ρ.size ≤ r) (hrN : r ≤ N) (hext : PartialAssignment.Extends x ρ) :
    ∃ τ ∈ lonelyP N r, PartialAssignment.ExtendsPA τ ρ ∧ PartialAssignment.Extends x τ := by
  classical
  -- Consider the `N` pairs of `x`, represented canonically by the smaller endpoint `i < j`.
  let Pairs : Finset (Fin (2 * N + 1)) :=
    Finset.univ.filter fun i ↦ ∃ j : Fin (2 * N + 1), x i = some j ∧ i.val < j.val
  let UsedPairs : Finset (Fin (2 * N + 1)) :=
    Pairs.filter fun i ↦ ∃ j : Fin (2 * N + 1), x i = some j ∧ (i ∈ ρ.support ∨ j ∈ ρ.support)
  have hPairs_card : Pairs.card = N := by
    obtain ⟨i₀, hi₀, huniq⟩ := hx.2
    let Matched := Finset.univ.erase i₀
    let R := Finset.univ.filter fun i : Fin (2 * N + 1) ↦
      ∃ j : Fin (2 * N + 1), x i = some j ∧ j.val < i.val
    have hdisj : Disjoint Pairs R := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨j₁, hxj₁, hlt₁⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨j₂, hxj₂, hlt₂⟩ := (Finset.mem_filter.mp h2).2
      have hEq := Option.some.inj (hxj₁.symm.trans hxj₂)
      subst hEq
      omega
    have hunion : Pairs ∪ R = Matched := by
      ext i
      simp only [Pairs, R, Matched, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_erase, and_true]
      constructor
      · rintro (⟨j, hxj, _⟩ | ⟨j, hxj, _⟩)
        · rintro rfl; rw [hi₀] at hxj; cases hxj
        · rintro rfl; rw [hi₀] at hxj; cases hxj
      · intro hne
        cases hxi : x i with
        | none => exact False.elim (hne (huniq i hxi))
        | some j =>
          have hji : j ≠ i := fun h ↦ hx.1.2 i (h ▸ hxi)
          rcases lt_or_gt_of_ne (fun h ↦ hji (Fin.ext h.symm)) with hlt | hlt
          · exact Or.inl ⟨j, rfl, hlt⟩
          · exact Or.inr ⟨j, rfl, hlt⟩
    have hcard_eq : Pairs.card = R.card := by
      let partner : Fin (2 * N + 1) → Fin (2 * N + 1) := fun i ↦ (x i).getD i
      refine Finset.card_bij (fun i _ ↦ partner i) (fun i hi ↦ ?_) (fun i₁ h₁ i₂ h₂ heq ↦ ?_)
        (fun j hj ↦ ?_)
      · obtain ⟨j, hxj, hlt⟩ := (Finset.mem_filter.mp hi).2
        have hp : partner i = j := by simp [partner, hxj]
        rw [hp]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, (hx.1.1 i j).mp hxj, hlt⟩
      · obtain ⟨j₁, hxj₁, _⟩ := (Finset.mem_filter.mp h₁).2
        obtain ⟨j₂, hxj₂, _⟩ := (Finset.mem_filter.mp h₂).2
        have hp1 : partner i₁ = j₁ := by simp [partner, hxj₁]
        have hp2 : partner i₂ = j₂ := by simp [partner, hxj₂]
        rw [hp1, hp2] at heq
        subst heq
        exact Option.some.inj (((hx.1.1 i₁ j₁).mp hxj₁).symm.trans ((hx.1.1 i₂ j₁).mp hxj₂))
      · obtain ⟨i, hxi, hlt⟩ := (Finset.mem_filter.mp hj).2
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, (hx.1.1 j i).mp hxi, hlt⟩, ?_⟩
        simp [partner, (hx.1.1 j i).mp hxi]
    have hM : Matched.card = 2 * N := by
      have hlen : (lonelyInst N).inputLen = 2 * N + 1 := rfl
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq] at hM
    omega
  have hUsed_le : UsedPairs.card ≤ r := by
    have hle_supp : UsedPairs.card ≤ ρ.support.card := by
      let pick : Fin (2 * N + 1) → Fin (2 * N + 1) := fun i ↦
        if i ∈ ρ.support then i else (x i).getD i
      have hmaps : ∀ i ∈ UsedPairs, pick i ∈ ρ.support := fun i hi ↦ by
        obtain ⟨_, j, hxj, hmem⟩ := Finset.mem_filter.mp hi
        by_cases hiS : i ∈ ρ.support
        · simp only [pick, hiS, ↓reduceIte]
        · have hjS : j ∈ ρ.support := hmem.resolve_left hiS
          simp only [pick, hiS, ↓reduceIte, hxj, Option.getD_some]; exact hjS
      have hinj : Set.InjOn pick UsedPairs := fun i₁ h₁ i₂ h₂ heq ↦ by
        obtain ⟨hi₁P, j₁, hxj₁, _⟩ := Finset.mem_filter.mp h₁
        obtain ⟨hi₂P, j₂, hxj₂, _⟩ := Finset.mem_filter.mp h₂
        obtain ⟨j₁', hxj₁', hlt₁⟩ := (Finset.mem_filter.mp hi₁P).2
        obtain ⟨j₂', hxj₂', hlt₂⟩ := (Finset.mem_filter.mp hi₂P).2
        have hEq1 : j₁' = j₁ := Option.some.inj (hxj₁'.symm.trans hxj₁)
        have hEq2 : j₂' = j₂ := Option.some.inj (hxj₂'.symm.trans hxj₂)
        rw [hEq1] at hlt₁
        rw [hEq2] at hlt₂
        dsimp only [pick] at heq
        split_ifs at heq with hs1 hs2
        · exact heq
        · simp only [hxj₂, Option.getD_some] at heq
          have h12 : i₁ = j₂ := heq
          rw [h12] at hxj₁ hlt₁
          have := (hx.1.1 i₂ j₂).mp hxj₂
          have hEq := Option.some.inj (hxj₁.symm.trans this)
          rw [hEq] at hlt₁
          omega
        · simp only [hxj₁, Option.getD_some] at heq
          have h12 : j₁ = i₂ := heq
          rw [← h12] at hxj₂ hlt₂
          have := (hx.1.1 i₁ j₁).mp hxj₁
          have hEq := Option.some.inj (hxj₂.symm.trans this)
          rw [hEq] at hlt₂
          omega
        · simp only [hxj₁, hxj₂, Option.getD_some] at heq
          rw [heq] at hxj₁
          exact Option.some.inj (((hx.1.1 i₁ j₂).mp hxj₁).symm.trans ((hx.1.1 i₂ j₂).mp hxj₂))
      calc
        UsedPairs.card = (UsedPairs.image pick).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ρ.support.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    rw [← PartialAssignment.size_eq_card_support] at hle_supp
    exact hle_supp.trans hsz
  obtain ⟨S, hUS, hSP, hScard⟩ :=
    exists_subset_between_card_eq (A := UsedPairs) (B := Pairs)
      (Finset.filter_subset _ _) hUsed_le (by omega)
  let τ : (lonelyInst N).PA := fun i ↦
    match x i with
    | none => none
    | some j => if i ∈ S ∨ j ∈ S then some (some j) else none
  have hτ_full : IsLonelyFullPair N τ := by
    refine ⟨fun i hnone ↦ ?_, fun i hself ↦ ?_, fun i j ↦ ?_⟩
    · simp only [τ] at hnone
      cases hxi : x i with
      | none => simp [hxi] at hnone
      | some j => by_cases h : i ∈ S ∨ j ∈ S <;> simp [hxi, h] at hnone
    · simp only [τ] at hself
      cases hxi : x i with
      | none => simp [hxi] at hself
      | some j =>
        by_cases h : i ∈ S ∨ j ∈ S
        · simp only [hxi, h, ↓reduceIte, Option.some.injEq] at hself
          exact hx.1.2 i (hself ▸ hxi)
        · simp [hxi, h] at hself
    · simp only [τ]
      constructor
      · intro h1
        cases hxi : x i with
        | none => simp [hxi] at h1
        | some k =>
          by_cases h : i ∈ S ∨ k ∈ S
          · simp only [hxi, h, ↓reduceIte, Option.some.injEq] at h1
            subst h1
            have hxj := (hx.1.1 i k).mp hxi
            have h' : k ∈ S ∨ i ∈ S := h.symm
            simp [hxj, h']
          · simp [hxi, h] at h1
      · intro h1
        cases hxj : x j with
        | none => simp [hxj] at h1
        | some k =>
          by_cases h : j ∈ S ∨ k ∈ S
          · simp only [hxj, h, ↓reduceIte, Option.some.injEq] at h1
            subst h1
            have hxi := (hx.1.1 j k).mp hxj
            have h' : k ∈ S ∨ j ∈ S := h.symm
            simp [hxi, h']
          · simp [hxj, h] at h1
  have hτ_size : τ.size = 2 * r := by
    let partner : Fin (2 * N + 1) → Fin (2 * N + 1) := fun i ↦ (x i).getD i
    let S' := S.image partner
    have hdisj : Disjoint S S' := by
      rw [Finset.disjoint_left]
      intro a haS haS'
      obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp haS'
      obtain ⟨jb, hxjb, hltb⟩ := (Finset.mem_filter.mp (hSP hbS)).2
      obtain ⟨ja, hxja, hlta⟩ := (Finset.mem_filter.mp (hSP haS)).2
      have hpb : partner b = jb := by simp [partner, hxjb]
      rw [hpb] at hxja hlta
      have := (hx.1.1 b jb).mp hxjb
      have hEq := Option.some.inj (hxja.symm.trans this)
      subst hEq
      omega
    have hsupp : τ.support = S ∪ S' := by
      ext i
      simp only [PartialAssignment.mem_support_iff, Finset.mem_union, S', Finset.mem_image, τ]
      constructor
      · intro hne
        cases hxi : x i with
        | none => simp [hxi] at hne
        | some j =>
          by_cases hiS : i ∈ S
          · exact Or.inl hiS
          · by_cases hjS : j ∈ S
            · refine Or.inr ⟨j, hjS, ?_⟩
              simp [partner, (hx.1.1 i j).mp hxi]
            · simp [hxi, hiS, hjS] at hne
      · rintro (hiS | ⟨b, hbS, rfl⟩)
        · obtain ⟨j, hxj, _⟩ := (Finset.mem_filter.mp (hSP hiS)).2
          simp [hxj, hiS]
        · obtain ⟨j, hxj, _⟩ := (Finset.mem_filter.mp (hSP hbS)).2
          have hpb : partner b = j := by simp [partner, hxj]
          rw [hpb]
          simp [(hx.1.1 b j).mp hxj, hbS]
    have hcardS' : S'.card = r := by
      rw [← hScard]
      refine Finset.card_image_of_injOn fun b₁ h₁ b₂ h₂ heq ↦ ?_
      obtain ⟨j₁, hxj₁, _⟩ := (Finset.mem_filter.mp (hSP h₁)).2
      obtain ⟨j₂, hxj₂, _⟩ := (Finset.mem_filter.mp (hSP h₂)).2
      have hp1 : partner b₁ = j₁ := by simp [partner, hxj₁]
      have hp2 : partner b₂ = j₂ := by simp [partner, hxj₂]
      rw [hp1, hp2] at heq
      subst heq
      exact Option.some.inj (((hx.1.1 b₁ j₁).mp hxj₁).symm.trans ((hx.1.1 b₂ j₁).mp hxj₂))
    rw [PartialAssignment.size_eq_card_support, hsupp, Finset.card_union_of_disjoint hdisj,
      hScard, hcardS']
    omega
  refine ⟨τ, mem_lonelyP_iff.mpr ⟨hτ_full, hτ_size⟩, ?_, ?_⟩
  · rw [PartialAssignment.extendsPA_iff]
    intro i a hρi
    have hxa := PartialAssignment.extends_iff.mp hext i a hρi
    cases a with
    | none =>
      exact False.elim (hnw ⟨i, fun z hz ↦ by
        have hzi := PartialAssignment.extends_iff.mp hz i none hρi
        simp [hzi]⟩)
    | some j =>
      have hiS : i ∈ ρ.support := PartialAssignment.mem_support_iff.mpr (by simp [hρi])
      have hji : j ≠ i := fun h ↦ hx.1.2 i (h ▸ hxa)
      have hmemS : i ∈ S ∨ j ∈ S := by
        rcases lt_or_gt_of_ne (fun h ↦ hji (Fin.ext h.symm)) with hlt | hlt
        · left
          exact hUS (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hxa, hlt⟩, j, hxa, Or.inl hiS⟩)
        · right
          have hxj := (hx.1.1 i j).mp hxa
          exact hUS (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hxj, hlt⟩, i, hxj, Or.inr hiS⟩)
      simp [τ, hxa, hmemS]
  · rw [PartialAssignment.extends_iff]
    intro i a hτi
    simp only [τ] at hτi
    cases hxi : x i with
    | none => simp [hxi] at hτi
    | some j =>
      by_cases h : i ∈ S ∨ j ∈ S
      · simp only [hxi, h, ↓reduceIte, Option.some.injEq] at hτi
        exact hτi
      · simp [hxi, h] at hτi


end Papers.arxiv_2606_04697
