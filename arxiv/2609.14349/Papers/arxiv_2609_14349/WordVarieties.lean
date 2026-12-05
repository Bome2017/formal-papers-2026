module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aifa Wang and Lili Wang, "Finite identity bases
   for flat semirings of linear words", arXiv:2609.14349, https://arxiv.org/abs/2609.14349.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2609_14349.IntervalSemirings
public import Papers.arxiv_2609_14349.ExpandedSignature

/-!
# Equational Varieties of Linear Word Semirings and Linear-Word Characterization

Formalizes the varietal join decomposition of flat word semirings, the strictly increasing chain
`Var(A_1) ⊂ Var(A_2) ⊂ ⋯` with join `Var(A_∞)`, the complete variety classification of flat
semirings `S(W)` of linear words, and the equational characterization of the linear-word
hypothesis via `xy + zx ≈ 0` in `(+, *, 0)`, under standard Lean axioms.

## Main declarations

- `instCompleteLatticeHspCloseds`, `coe_iSup_hspCloseds`, `varietyClosed`, `coe_varietyClosed`,
  `varietyClosed_flatWordSemiring_eq_iSup`, `variety_flatWordSemiring_eq_classHSP_biUnion`,
  `finEqTheory_flatWordSemiring_eq_biInter`
- `variety_intervalSemiringFin_mono`, `variety_intervalSemiringFin_mono_of_proj`,
  `nilpotentBinEq`, `satisfies_nilpotentBinEq_intervalFin`,
  `not_satisfies_nilpotentBinEq_intervalFin_succ`, `variety_intervalSemiringFin_ssubset`,
  `variety_intervalSemiringFin_strictMono`, `varietyClosed_intervalSemiringInf_eq_iSup`,
  `variety_intervalSemiringInf_eq_classHSP_iUnion`
- `one_le_sSup_length_of_bddAbove`, `finEqTheory_flatWordSemiring_of_bddAbove`,
  `variety_flatWordSemiring_of_bddAbove`, `finEqTheory_flatWordSemiring_of_not_bddAbove`,
  `variety_flatWordSemiring_of_not_bddAbove`, `variety_flatWordSemiring_classification`,
  `linearCharLhs`, `satisfies_xy_add_zx_eq_zero_iff_forall_isLinearWord`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.14349`):
- Section 1 (`\label{eq:classification}`), Section 6.2 (`\label{lem:join}`, strict chain),
  Section 7 (`\label{prop:linear-characterization}`).
-/

public section

namespace Papers.arxiv_2609_14349

universe u v

open CategoryTheory FirstOrder FirstOrder.Language AddIdempSemiring

/-! ### 1. Complete Lattice of Equational Varieties and General Theory-Variety Bridges -/

/-- Complete lattice structure on `(hspClosureOperator.{0, 0, u} addIdempSemiring).Closeds`. -/
scoped instance instCompleteLatticeHspCloseds :
    CompleteLattice (hspClosureOperator.{0, 0, u} addIdempSemiring).Closeds :=
  (hspClosureOperator.{0, 0, u} addIdempSemiring).gi.liftCompleteLattice

/-- Coercing `⨆ i, V i` in `(hspClosureOperator.{0, 0, u} addIdempSemiring).Closeds` yields
`classHSP (⋃ i, V i)`. -/
@[simp, grind =] theorem coe_iSup_hspCloseds {ι : Sort*}
    (V : ι → (hspClosureOperator.{0, 0, u} addIdempSemiring).Closeds) :
    ((⨆ i, V i : (hspClosureOperator.{0, 0, u} addIdempSemiring).Closeds) :
      Set (Bundled.{u} addIdempSemiring.Structure)) =
      classHSP.{0, 0, u} (⋃ i, (V i : Set (Bundled.{u} addIdempSemiring.Structure))) := by
  change classHSP.{0, 0, u} (sSup (Subtype.val '' Set.range V)) = classHSP.{0, 0, u} (⋃ i, (V i).1)
  congr 1; ext A; simp

/-- The equational variety `Var(S)` bundled in `(hspClosureOperator addIdempSemiring).Closeds`. -/
def varietyClosed (S : Type u) [AddIdempSemiring S] :
    (hspClosureOperator.{0, 0, u} addIdempSemiring).Closeds :=
  ⟨AddIdempSemiring.variety S, hspClosureOperator_isClosed_iff.mpr
    (isEquationalVariety_iff_eq_classHSP.mp (AddIdempSemiring.isEquationalVariety_variety S)).symm⟩

/-- Definitional equation for `varietyClosed`. -/
theorem varietyClosed_def (S : Type u) [AddIdempSemiring S] : (varietyClosed S :
    Set (Bundled.{u} addIdempSemiring.Structure)) = AddIdempSemiring.variety S := by
  dsimp only [varietyClosed]

/-- Underlying class of `varietyClosed S` is `AddIdempSemiring.variety S`. -/
@[simp, grind =] theorem coe_varietyClosed (S : Type u) [AddIdempSemiring S] : (varietyClosed S :
    Set (Bundled.{u} addIdempSemiring.Structure)) = AddIdempSemiring.variety S := by
  dsimp only [varietyClosed]

/-- Order comparison on `varietyClosed` coincides with class inclusion on `variety`. -/
@[simp, grind =] theorem varietyClosed_le_iff {S T : Type u} [AddIdempSemiring S]
    [AddIdempSemiring T] : varietyClosed S ≤ varietyClosed T ↔
      AddIdempSemiring.variety S ⊆ AddIdempSemiring.variety T := Iff.rfl

/-- Strict order comparison on `varietyClosed` coincides with strict class inclusion. -/
@[simp, grind =] theorem varietyClosed_lt_iff {S T : Type u} [AddIdempSemiring S]
    [AddIdempSemiring T] : varietyClosed S < varietyClosed T ↔
      AddIdempSemiring.variety S ⊂ AddIdempSemiring.variety T := Iff.rfl

/-- Equality of `varietyClosed` elements coincides with equality of underlying varieties. -/
theorem varietyClosed_eq_iff {S T : Type u} [AddIdempSemiring S] [AddIdempSemiring T] :
    varietyClosed S = varietyClosed T ↔ AddIdempSemiring.variety S = AddIdempSemiring.variety T :=
  Subtype.ext_iff

private lemma bundled_mem_variety (S : Type u) [AddIdempSemiring S] :
    AddIdempSemiring.bundled S ∈ AddIdempSemiring.variety S :=
  subset_classHSP _ (Set.mem_singleton _)

/-- Variety inclusion `Var(S) ⊆ Var(T)` holds if and only if `Id(T) ⊆ Id(S)`. -/
theorem variety_subset_iff_finEqTheory_subset {S T : Type u} [AddIdempSemiring S]
    [AddIdempSemiring T] : AddIdempSemiring.variety S ⊆ AddIdempSemiring.variety T ↔
      finEqTheory addIdempSemiring T ⊆ finEqTheory addIdempSemiring S := by
  refine ⟨fun h e he ↦ ?_, fun h A hA ↦ ?_⟩
  · rw [mem_finEqTheory_iff] at he ⊢
    exact (AddIdempSemiring.mem_variety_iff.mp (h (bundled_mem_variety S))) e he
  · rw [AddIdempSemiring.mem_variety_iff] at hA ⊢
    exact fun e he ↦ hA e (mem_finEqTheory_iff.mp (h (mem_finEqTheory_iff.mpr he)))

/-- Generated varieties `Var(S)` and `Var(T)` coincide if and only if `Id(S) = Id(T)`. -/
theorem variety_eq_iff_finEqTheory_eq {S T : Type u} [AddIdempSemiring S] [AddIdempSemiring T] :
    AddIdempSemiring.variety S = AddIdempSemiring.variety T ↔
      finEqTheory addIdempSemiring S = finEqTheory addIdempSemiring T := by
  rw [Set.Subset.antisymm_iff, Set.Subset.antisymm_iff, variety_subset_iff_finEqTheory_subset,
    variety_subset_iff_finEqTheory_subset, and_comm]

/-- Universe lifting `ULift` preserves the finitary equational theory of an `AddIdempSemiring`. -/
@[simp, grind =] theorem finEqTheory_ulift_addIdempSemiring (S : Type v) [AddIdempSemiring S] :
    @finEqTheory addIdempSemiring (ULift.{u} S) AddIdempSemiring.toStructure =
      finEqTheory addIdempSemiring S := by
  rw [AddIdempSemiring.toStructure_ulift_eq_uliftStructure S, FirstOrder.Language.finEqTheory_ulift]

private lemma variety_eq_classHSP_iUnion_of_finEqTheory_eq {ι : Sort*} (T : Type u)
    [AddIdempSemiring T] (S : ι → Type u) [∀ i, AddIdempSemiring (S i)]
    (h : finEqTheory addIdempSemiring T = ⋂ i, finEqTheory addIdempSemiring (S i)) :
    AddIdempSemiring.variety T = classHSP.{0, 0, u} (⋃ i, AddIdempSemiring.variety (S i)) := by
  have hsingle : finEquationalTheory {AddIdempSemiring.bundled T} =
      finEqTheory addIdempSemiring T := by
    ext e; simp [mem_finEquationalTheory_iff, mem_finEqTheory_iff, AddIdempSemiring.bundled_def]
  have hUnion : finEquationalTheory (⋃ i, AddIdempSemiring.variety (S i)) =
      ⋂ i, finEqTheory addIdempSemiring (S i) := by
    ext e; simp only [mem_finEquationalTheory_iff, Set.mem_iUnion, Set.mem_iInter,
      mem_finEqTheory_iff]
    exact ⟨fun h i ↦ h (AddIdempSemiring.bundled (S i)) ⟨i, bundled_mem_variety (S i)⟩,
      fun h A ⟨i, hA⟩ ↦ (AddIdempSemiring.mem_variety_iff.mp hA) e (h i)⟩
  rw [AddIdempSemiring.variety_def, ← modelsFinEquations_finEquationalTheory_eq_classHSP,
    ← modelsFinEquations_finEquationalTheory_eq_classHSP, hsingle, hUnion, h]

/-! ### 2. Varietal Join Decomposition of `S(W)` -/

/-- Equational theory decomposition of `S(W)`: `Id(S(W)) = ⋂ w ∈ W, Id(S(w))`. -/
theorem finEqTheory_flatWordSemiring_eq_biInter {α : Type u} (W : Set (FreeSemigroup α)) :
    finEqTheory addIdempSemiring (FlatWordSemiring W) =
      ⋂ w ∈ W, finEqTheory addIdempSemiring (FlatWordSemiring ({w} : Set (FreeSemigroup α))) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.subset_iInter₂ fun w hw ↦ ?_
    have hsub : ({w} : Set (FreeSemigroup α)) ⊆ wordSubwords W :=
      Set.singleton_subset_iff.mpr (subset_wordSubwords W hw)
    exact finEqTheory_subset_of_surjective (FlatWordSemiring.projOfSubset hsub)
      (FlatWordSemiring.projOfSubset_surjective hsub)
  · have hpi := finEqTheory_subset_of_embedding (FlatWordSemiring.subdirectEmbedding W)
    have heq : finEqTheory addIdempSemiring
        (∀ w : W, FlatWordSemiring ({w.1} : Set (FreeSemigroup α))) =
        ⋂ w ∈ W, finEqTheory addIdempSemiring (FlatWordSemiring ({w} : Set (FreeSemigroup α))) := by
      ext e; simp only [mem_finEqTheory_iff, Set.mem_iInter, satisfiesEquation_iff]
      have hreal : ∀ (t : addIdempSemiring.Term (Fin e.1))
          (g : Fin e.1 → ∀ w' : W, FlatWordSemiring ({w'.1} : Set (FreeSemigroup α))) (w' : W),
          (Term.realize g t) w' = Term.realize (fun i ↦ g i w') t := by
        intro t g w'; induction t using AddIdempSemiring.term_ind with
        | var _ => rfl
        | add _ _ ih₁ ih₂ => rw [realize_addTerm, realize_addTerm, ← ih₁, ← ih₂]; rfl
        | mul _ _ ih₁ ih₂ => rw [realize_mulTerm, realize_mulTerm, ← ih₁, ← ih₂]; rfl
      refine ⟨fun h w hw v ↦ ?_, fun h v ↦ ?_⟩
      · classical
        let g : Fin e.1 → ∀ w' : W, FlatWordSemiring ({w'.1} : Set (FreeSemigroup α)) :=
          fun i w' ↦ if hww' : w'.1 = w then hww' ▸ v i else 0
        have hv' := congrFun (h g) ⟨w, hw⟩
        have hg : (fun i ↦ g i ⟨w, hw⟩) = v := funext fun i ↦ by simp [g]
        rw [hreal, hreal, hg] at hv'; exact hv'
      · funext w'; rw [hreal, hreal]; exact h w'.1 w'.2 (fun i ↦ v i w')
    rwa [heq] at hpi

/-- Class-level varietal join decomposition: `Var(S(W)) = HSP(⋃ w ∈ W, Var(S(w)))`. -/
theorem variety_flatWordSemiring_eq_classHSP_biUnion {α : Type u} (W : Set (FreeSemigroup α)) :
    AddIdempSemiring.variety (FlatWordSemiring W) = classHSP.{0, 0, u}
      (⋃ w ∈ W, AddIdempSemiring.variety (FlatWordSemiring ({w} : Set (FreeSemigroup α)))) := by
  have heq : (⋃ w ∈ W, AddIdempSemiring.variety (FlatWordSemiring ({w} : Set (FreeSemigroup α)))) =
      ⋃ w : W, AddIdempSemiring.variety (FlatWordSemiring ({w.1} : Set (FreeSemigroup α))) := by
    ext A; simp only [Set.mem_iUnion, Subtype.exists]
  rw [heq]
  exact variety_eq_classHSP_iUnion_of_finEqTheory_eq (FlatWordSemiring W)
    (fun w : W ↦ FlatWordSemiring ({w.1} : Set (FreeSemigroup α)))
    (by rw [finEqTheory_flatWordSemiring_eq_biInter, Set.biInter_eq_iInter])

/-- Varietal join decomposition in the variety lattice: `Var(S(W)) = ⨆ w : W, Var(S(w))`
(generalizing the nonempty decomposition to arbitrary `W`). -/
theorem varietyClosed_flatWordSemiring_eq_iSup {α : Type u} (W : Set (FreeSemigroup α)) :
    varietyClosed (FlatWordSemiring W) =
      ⨆ w : W, varietyClosed (FlatWordSemiring ({w.1} : Set (FreeSemigroup α))) := by
  apply Subtype.ext
  rw [coe_varietyClosed, coe_iSup_hspCloseds, variety_flatWordSemiring_eq_classHSP_biUnion W]
  congr 1; ext A; simp only [coe_varietyClosed, Set.mem_iUnion, Subtype.exists]

/-! ### 3. Interval Variety Inclusions, Strict Chain, and Varietal Join -/

/-- For `k ≤ m`, `A_k` embeds as a subsemiring into `A_m`, placing `A_k` in `S({A_m})`. -/
theorem bundled_intervalSemiringFin_mem_classS {k m : ℕ} (hkm : k ≤ m) :
    AddIdempSemiring.bundled (IntervalSemiringFin k) ∈
      classS.{0, 0, 0} {AddIdempSemiring.bundled (IntervalSemiringFin m)} :=
  mem_classS_of_embedding (Set.mem_singleton _) (intervalFinEmbedding hkm)

/-- For `k ≤ m`, `A_k` is a surjective homomorphic image of `A_m`, placing `A_k` in `H({A_m})`. -/
theorem bundled_intervalSemiringFin_mem_classH {k m : ℕ} (hkm : k ≤ m) :
    AddIdempSemiring.bundled (IntervalSemiringFin k) ∈
      classH.{0, 0, 0} {AddIdempSemiring.bundled (IntervalSemiringFin m)} :=
  mem_classH_of_surjective (Set.mem_singleton _) (intervalFinProj hkm)
    (intervalFinProj_surjective hkm)

/-- Monotonicity `Var(A_k) ⊆ Var(A_m)` (`k ≤ m`) via `intervalFinEmbedding hkm`. -/
theorem variety_intervalSemiringFin_mono {k m : ℕ} (hkm : k ≤ m) :
    AddIdempSemiring.variety (IntervalSemiringFin k) ⊆
      AddIdempSemiring.variety (IntervalSemiringFin m) := by
  have hcl := isEquationalVariety_iff_closed.mp
    (AddIdempSemiring.isEquationalVariety_variety (IntervalSemiringFin m))
  rw [AddIdempSemiring.variety_def (IntervalSemiringFin k),
    classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2, Set.singleton_subset_iff]
  exact hcl.2.1 (classS_mono (subset_classHSP _) (bundled_intervalSemiringFin_mem_classS hkm))

/-- Alternative proof of `Var(A_k) ⊆ Var(A_m)` (`k ≤ m`) via `intervalFinProj hkm`. -/
theorem variety_intervalSemiringFin_mono_of_proj {k m : ℕ} (hkm : k ≤ m) :
    AddIdempSemiring.variety (IntervalSemiringFin k) ⊆
      AddIdempSemiring.variety (IntervalSemiringFin m) := by
  have hcl := isEquationalVariety_iff_closed.mp
    (AddIdempSemiring.isEquationalVariety_variety (IntervalSemiringFin m))
  rw [AddIdempSemiring.variety_def (IntervalSemiringFin k),
    classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2, Set.singleton_subset_iff]
  exact hcl.1 (classH_mono (subset_classHSP _) (bundled_intervalSemiringFin_mem_classH hkm))

/-- Antitonicity of equational theories `Id(A_m) ⊆ Id(A_k)` for `k ≤ m`. -/
theorem finEqTheory_intervalSemiringFin_anti {k m : ℕ} (hkm : k ≤ m) :
    finEqTheory addIdempSemiring (IntervalSemiringFin m) ⊆
      finEqTheory addIdempSemiring (IntervalSemiringFin k) :=
  finEqTheory_subset_of_embedding (intervalFinEmbedding hkm)

/-- Universe-lifted monotonicity `Var(ULift A_k) ⊆ Var(ULift A_m)` for `k ≤ m`. -/
theorem variety_ulift_intervalSemiringFin_mono {k m : ℕ} (hkm : k ≤ m) :
    AddIdempSemiring.variety (ULift.{u} (IntervalSemiringFin k)) ⊆
      AddIdempSemiring.variety (ULift.{u} (IntervalSemiringFin m)) := by
  rw [variety_subset_iff_finEqTheory_subset, finEqTheory_ulift_addIdempSemiring,
    finEqTheory_ulift_addIdempSemiring]
  exact finEqTheory_intervalSemiringFin_anti hkm

/-- Every finite interval variety `Var(A_m)` is contained in `Var(A_∞)`. -/
theorem variety_intervalSemiringFin_subset_inf (m : ℕ) :
    AddIdempSemiring.variety (IntervalSemiringFin m) ⊆
      AddIdempSemiring.variety IntervalSemiringInf := by
  rw [variety_subset_iff_finEqTheory_subset]
  exact finEqTheory_subset_of_embedding (intervalFinToInfEmbedding m)

/-- Left-hand side term `x₁ ⋯ x_{m+1}` of the separating identity `nilpotentBinEq m`. -/
def nilpotentBinLhs (m : ℕ) : addIdempSemiring.Term (Fin (m + 2)) :=
  AddIdempSemiring.termListProd ((List.finRange (m + 1)).map fun i ↦ Term.var i.castSucc) (by simp)

/-- Right-hand side term `z^{m+1}` of the separating identity `nilpotentBinEq m`. -/
def nilpotentBinRhs (m : ℕ) : addIdempSemiring.Term (Fin (m + 2)) :=
  powSuccTerm (.var (Fin.last (m + 1))) m

/-- Finitary `(+, *)`-identity `x₁ ⋯ x_{m+1} ≈ z^{m+1}` on `Fin (m + 2)` separating `Var(A_m)`
from `Var(A_{m+1})`. -/
def nilpotentBinEq (m : ℕ) : addIdempSemiring.FinEquation :=
  ⟨m + 2, nilpotentBinLhs m, nilpotentBinRhs m⟩

/-- Definitional equation for `nilpotentBinEq`. -/
theorem nilpotentBinEq_def (m : ℕ) :
    nilpotentBinEq m = ⟨m + 2, nilpotentBinLhs m, nilpotentBinRhs m⟩ := by
  dsimp only [nilpotentBinEq]

/-- Arity of `nilpotentBinEq m` is `m + 2`. -/
@[simp, grind =] theorem nilpotentBinEq_fst (m : ℕ) : (nilpotentBinEq m).1 = m + 2 := by
  dsimp only [nilpotentBinEq]

private lemma listProd_cons_eq {S : Type*} [Mul S] (a : S) (l : List S) (hl : l ≠ []) :
    AddIdempSemiring.listProd (a :: l) (List.cons_ne_nil a l) =
      a * AddIdempSemiring.listProd l hl := by
  cases l with | nil => exact (hl rfl).elim | cons _ _ => rfl

private lemma powSucc_mul_comm {S : Type*} [Semigroup S] (x : S) (n : ℕ) :
    powSucc x n * x = x * powSucc x n := by
  induction n with | zero => rfl | succ n ih => rw [powSucc_succ, ← mul_assoc, ← ih]

private lemma powSucc_eq_listProd_replicate {S : Type*} [Semigroup S] (x : S) (n : ℕ) :
    powSucc x n = AddIdempSemiring.listProd (List.replicate (n + 1) x) (by simp) := by
  induction n with
  | zero => exact (AddIdempSemiring.listProd_singleton x).symm
  | succ n ih =>
    rw [powSucc_succ, powSucc_mul_comm]
    have hcons : List.replicate (n + 2) x = x :: List.replicate (n + 1) x := rfl
    have hne : List.replicate (n + 1) x ≠ [] := by simp
    rw [AddIdempSemiring.listProd_eq_of_eq hcons (by simp) (List.cons_ne_nil _ _),
      listProd_cons_eq x _ hne, ← ih]

/-- For `1 ≤ m`, `IntervalSemiringFin m` satisfies `nilpotentBinEq m` by `(m + 1)`-nilpotency. -/
theorem satisfies_nilpotentBinEq_intervalFin {m : ℕ} (hm : 1 ≤ m) :
    SatisfiesEquation (IntervalSemiringFin m) (nilpotentBinEq m).2.1 (nilpotentBinEq m).2.2 := by
  dsimp only [nilpotentBinEq]; rw [satisfiesEquation_iff]; intro v
  let instFlat := IntervalSemiringFin.isFlatSemiring hm
  have hnil := (@AddIdempSemiring.isNilpotentOf_def (IntervalSemiringFin m) _ instFlat (m + 1)).mp
    (isNilpotentOf_intervalSemiringFin hm)
  let ts := (List.finRange (m + 1)).map fun i ↦ (Term.var i.castSucc : addIdempSemiring.Term _)
  dsimp only [nilpotentBinLhs, nilpotentBinRhs]
  rw [AddIdempSemiring.realize_termListProd, realize_powSuccTerm, Term.realize_var,
    powSucc_eq_listProd_replicate]
  have h1 := hnil.2 (ts.map (Term.realize v)) (by simp [ts]) (by simp [ts])
  have h2 := hnil.2 (List.replicate (m + 1) (v (Fin.last (m + 1)))) (by simp) List.length_replicate
  rw [IntervalSemiringFin.flatZero_eq hm] at h1 h2; exact h1.trans h2.symm

private lemma powSucc_zero_elem {M : Type*} [MulZeroClass M] (n : ℕ) : powSucc (0 : M) n = 0 := by
  induction n with | zero => rfl | succ n ih => rw [powSucc_succ, ih, zero_mul]

private def stepIntervalChain (M s n : ℕ) (h : s + n + 1 ≤ M) : List (IntervalSemiringFin M) :=
  (List.finRange (n + 1)).map fun i ↦
    IntervalSemiringFin.interval (s + i.1) (s + i.1 + 1) (Nat.lt_succ_self _)
      (by have := i.2; omega)

private lemma listProd_stepIntervalChain (M s n : ℕ) (h : s + n + 1 ≤ M)
    (hne : stepIntervalChain M s n h ≠ []) :
    AddIdempSemiring.listProd (stepIntervalChain M s n h) hne =
      IntervalSemiringFin.interval s (s + n + 1) (by omega) h := by
  induction n generalizing s with
  | zero =>
    have h0 : stepIntervalChain M s 0 h =
        [IntervalSemiringFin.interval s (s + 1) (Nat.lt_succ_self s) (by omega)] := by
      simp [stepIntervalChain, List.finRange_succ]
    rw [AddIdempSemiring.listProd_eq_of_eq h0 hne (List.cons_ne_nil _ []),
      AddIdempSemiring.listProd_singleton]
  | succ n ih =>
    have hcons : stepIntervalChain M s (n + 1) h =
        IntervalSemiringFin.interval s (s + 1) (Nat.lt_succ_self s) (by omega) ::
          stepIntervalChain M (s + 1) n (by omega) := by
      apply List.ext_getElem
      · simp [stepIntervalChain]
      intro i _ _; cases i with
      | zero => simp [stepIntervalChain]
      | succ j =>
        simp only [stepIntervalChain, List.getElem_cons_succ, List.getElem_map,
          List.getElem_finRange, Fin.val_cast]
        exact IntervalSemiringFin.interval_inj.mpr ⟨by omega, by omega⟩
    have hne' : stepIntervalChain M (s + 1) n (by omega) ≠ [] := by simp [stepIntervalChain]
    rw [AddIdempSemiring.listProd_eq_of_eq hcons hne (List.cons_ne_nil _ _),
      listProd_cons_eq _ _ hne', ih (s + 1) (by omega) hne', IntervalSemiringFin.mul_interval_same]
    exact IntervalSemiringFin.interval_inj.mpr ⟨rfl, by omega⟩

/-- For every `m : ℕ`, `IntervalSemiringFin (m + 1)` refutes `nilpotentBinEq m`: under
`x_i ↦ [i, i + 1]` and `z ↦ 0`, the LHS is `[0, m + 1] ≠ 0` while the RHS is `0`. -/
theorem not_satisfies_nilpotentBinEq_intervalFin_succ (m : ℕ) :
    ¬ SatisfiesEquation (IntervalSemiringFin (m + 1))
        (nilpotentBinEq m).2.1 (nilpotentBinEq m).2.2 := by
  dsimp only [nilpotentBinEq]; rw [satisfiesEquation_iff]; intro h
  let v : Fin (m + 2) → IntervalSemiringFin (m + 1) := fun i ↦
    if hi : i.1 < m + 1 then
      IntervalSemiringFin.interval i.1 (i.1 + 1) (Nat.lt_succ_self i.1) (Nat.succ_le_of_lt hi)
    else 0
  have hv := h v; dsimp only [nilpotentBinLhs, nilpotentBinRhs] at hv
  rw [AddIdempSemiring.realize_termListProd, realize_powSuccTerm, Term.realize_var] at hv
  have hv_last : v (Fin.last (m + 1)) = 0 := by simp [v]
  have hmap : (((List.finRange (m + 1)).map fun i : Fin (m + 1) ↦
      (Term.var i.castSucc : addIdempSemiring.Term (Fin (m + 2)))).map (Term.realize v)) =
      stepIntervalChain (m + 1) 0 m (by omega) := by
    simp only [stepIntervalChain, List.map_map]; refine List.map_congr_left fun i _ ↦ ?_
    dsimp only [Function.comp_apply, Term.realize_var, v, Fin.val_castSucc, Nat.zero_add]
    rw [dite_eq_left i.2]; exact IntervalSemiringFin.interval_inj.mpr ⟨by omega, by omega⟩
  have hne : stepIntervalChain (m + 1) 0 m (by omega) ≠ [] := by simp [stepIntervalChain]
  rw [hv_last, powSucc_zero_elem, AddIdempSemiring.listProd_eq_of_eq hmap _ hne,
    listProd_stepIntervalChain] at hv
  exact IntervalSemiringFin.interval_ne_zero 0 (0 + m + 1) _ _ hv

/-- Step strictness `Var(A_m) ⊂ Var(A_{m+1})` for every `m ≥ 1`. -/
theorem variety_intervalSemiringFin_ssubset_succ {m : ℕ} (hm : 1 ≤ m) :
    AddIdempSemiring.variety (IntervalSemiringFin m) ⊂
      AddIdempSemiring.variety (IntervalSemiringFin (m + 1)) := by
  refine ⟨variety_intervalSemiringFin_mono (Nat.le_succ m), fun hsub ↦ ?_⟩
  have hmem := bundled_mem_variety (IntervalSemiringFin (m + 1))
  exact not_satisfies_nilpotentBinEq_intervalFin_succ m
    ((AddIdempSemiring.mem_variety_iff.mp (hsub hmem)) (nilpotentBinEq m)
      (satisfies_nilpotentBinEq_intervalFin hm))

/-- Strict inclusion `Var(A_k) ⊂ Var(A_m)` whenever `1 ≤ k` and `k < m`. -/
theorem variety_intervalSemiringFin_ssubset {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    AddIdempSemiring.variety (IntervalSemiringFin k) ⊂
      AddIdempSemiring.variety (IntervalSemiringFin m) :=
  Set.ssubset_of_ssubset_of_subset (variety_intervalSemiringFin_ssubset_succ hk)
    (variety_intervalSemiringFin_mono (Nat.succ_le_of_lt hkm))

/-- Universe-lifted strict inclusion `Var(ULift A_k) ⊂ Var(ULift A_m)` for `1 ≤ k` and `k < m`. -/
theorem variety_ulift_intervalSemiringFin_ssubset {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    AddIdempSemiring.variety (ULift.{u} (IntervalSemiringFin k)) ⊂
      AddIdempSemiring.variety (ULift.{u} (IntervalSemiringFin m)) := by
  refine ⟨variety_ulift_intervalSemiringFin_mono (le_of_lt hkm), fun hsub ↦ ?_⟩
  rw [variety_subset_iff_finEqTheory_subset, finEqTheory_ulift_addIdempSemiring,
    finEqTheory_ulift_addIdempSemiring, ← variety_subset_iff_finEqTheory_subset] at hsub
  exact (variety_intervalSemiringFin_ssubset hk hkm).2 hsub

/-- The finite interval varieties `(Var(A_m))_{m ≥ 1}` form a strictly increasing chain in
`(hspClosureOperator addIdempSemiring).Closeds`. -/
theorem variety_intervalSemiringFin_strictMono :
    StrictMono (fun m : {m : ℕ // 1 ≤ m} ↦ varietyClosed (IntervalSemiringFin m.1)) :=
  fun m₁ _ hlt ↦ varietyClosed_lt_iff.mpr (variety_intervalSemiringFin_ssubset m₁.2 hlt)

/-- Universe-lifted strict monotonicity of `(Var(ULift A_m))_{m ≥ 1}`. -/
theorem variety_ulift_intervalSemiringFin_strictMono :
    StrictMono (fun m : {m : ℕ // 1 ≤ m} ↦ varietyClosed (ULift.{u} (IntervalSemiringFin m.1))) :=
  fun m₁ _ hlt ↦ varietyClosed_lt_iff.mpr (variety_ulift_intervalSemiringFin_ssubset m₁.2 hlt)

/-- Every finite interval variety `Var(A_m)` is strictly contained in `Var(A_∞)`. -/
theorem variety_intervalSemiringFin_ssubset_inf (m : ℕ) :
    AddIdempSemiring.variety (IntervalSemiringFin m) ⊂
      AddIdempSemiring.variety IntervalSemiringInf :=
  Set.ssubset_of_subset_of_ssubset (variety_intervalSemiringFin_mono (le_max_right 1 m))
    (Set.ssubset_of_ssubset_of_subset (variety_intervalSemiringFin_ssubset_succ (le_max_left 1 m))
      (variety_intervalSemiringFin_subset_inf (max 1 m + 1)))

/-- Class-level join of the finite interval variety chain: `Var(A_∞) = HSP(⋃_{m ≥ 1} Var(A_m))`. -/
theorem variety_intervalSemiringInf_eq_classHSP_iUnion :
    AddIdempSemiring.variety IntervalSemiringInf = classHSP.{0, 0, 0}
      (⋃ (m : ℕ) (_ : 1 ≤ m), AddIdempSemiring.variety (IntervalSemiringFin m)) := by
  have hiUnion : (⋃ (m : ℕ) (_ : 1 ≤ m), AddIdempSemiring.variety (IntervalSemiringFin m)) =
      ⋃ m : {m : ℕ // 1 ≤ m}, AddIdempSemiring.variety (IntervalSemiringFin m.1) := by
    ext A; simp only [Set.mem_iUnion, Subtype.exists]
  rw [hiUnion]
  refine variety_eq_classHSP_iUnion_of_finEqTheory_eq IntervalSemiringInf
    (fun m : {m : ℕ // 1 ≤ m} ↦ IntervalSemiringFin m.1) ?_
  rw [finEqTheory_intervalInf_eq_iInter]; ext e; simp only [Set.mem_iInter, Subtype.forall]

/-- Universe-lifted class-level join: `Var(ULift A_∞) = HSP(⋃_{m ≥ 1} Var(ULift A_m))`. -/
theorem variety_ulift_intervalSemiringInf_eq_classHSP_iUnion :
    AddIdempSemiring.variety (ULift.{u} IntervalSemiringInf) = classHSP.{0, 0, u}
      (⋃ (m : ℕ) (_ : 1 ≤ m), AddIdempSemiring.variety (ULift.{u} (IntervalSemiringFin m))) := by
  have hiUnion : (⋃ (m : ℕ) (_ : 1 ≤ m),
      AddIdempSemiring.variety (ULift.{u} (IntervalSemiringFin m))) =
      ⋃ m : {m : ℕ // 1 ≤ m}, AddIdempSemiring.variety (ULift.{u} (IntervalSemiringFin m.1)) := by
    ext A; simp only [Set.mem_iUnion, Subtype.exists]
  rw [hiUnion]
  refine variety_eq_classHSP_iUnion_of_finEqTheory_eq (ULift.{u} IntervalSemiringInf)
    (fun m : {m : ℕ // 1 ≤ m} ↦ ULift.{u} (IntervalSemiringFin m.1)) ?_
  simp only [finEqTheory_ulift_addIdempSemiring]
  rw [finEqTheory_intervalInf_eq_iInter]; ext e; simp only [Set.mem_iInter, Subtype.forall]

/-- Varietal join of `(Var(A_m))_{m ≥ 1}` equals `Var(A_∞)`. -/
theorem varietyClosed_intervalSemiringInf_eq_iSup :
    varietyClosed IntervalSemiringInf =
      ⨆ m : {m : ℕ // 1 ≤ m}, varietyClosed (IntervalSemiringFin m.1) := by
  apply Subtype.ext
  rw [coe_varietyClosed, coe_iSup_hspCloseds, variety_intervalSemiringInf_eq_classHSP_iUnion]
  congr 1; ext A; simp only [coe_varietyClosed, Set.mem_iUnion, Subtype.exists]

/-- Universe-lifted varietal join of `(Var(ULift A_m))_{m ≥ 1}` equals `Var(ULift A_∞)`. -/
theorem varietyClosed_ulift_intervalSemiringInf_eq_iSup :
    varietyClosed (ULift.{u} IntervalSemiringInf) =
      ⨆ m : {m : ℕ // 1 ≤ m}, varietyClosed (ULift.{u} (IntervalSemiringFin m.1)) := by
  apply Subtype.ext
  rw [coe_varietyClosed, coe_iSup_hspCloseds, variety_ulift_intervalSemiringInf_eq_classHSP_iUnion]
  congr 1; ext A; simp only [coe_varietyClosed, Set.mem_iUnion, Subtype.exists]

/-! ### 4. Variety Classification of Flat Semirings of Linear Words -/

/-- For a single linear word `w`, `Id(S(w)) = Id(A_{|w|})`. -/
theorem finEqTheory_flatWordSemiring_singleton_of_isLinearWord {α : Type u}
    {w : FreeSemigroup α} (hw : IsLinearWord w) :
    finEqTheory addIdempSemiring (FlatWordSemiring ({w} : Set (FreeSemigroup α))) =
      finEqTheory addIdempSemiring (IntervalSemiringFin w.length) :=
  (linearWordEquivInterval hw).finEqTheory_eq

/-- For a single linear word `w`, `Var(S(w)) = Var(ULift A_{|w|})`. -/
theorem variety_flatWordSemiring_singleton_of_isLinearWord {α : Type u}
    {w : FreeSemigroup α} (hw : IsLinearWord w) :
    AddIdempSemiring.variety (FlatWordSemiring ({w} : Set (FreeSemigroup α))) =
      AddIdempSemiring.variety (ULift.{u} (IntervalSemiringFin w.length)) := by
  rw [variety_eq_iff_finEqTheory_eq, finEqTheory_flatWordSemiring_singleton_of_isLinearWord hw]
  exact (finEqTheory_ulift_addIdempSemiring.{u, 0} (IntervalSemiringFin w.length)).symm

/-- When `W` is nonempty and `{|w| : w ∈ W}` is bounded above, `sSup` is attained in `W`. -/
theorem exists_mem_length_eq_sSup_of_bddAbove {α : Type u} {W : Set (FreeSemigroup α)}
    (hW : W.Nonempty) (hbdd : BddAbove (FreeSemigroup.length '' W)) :
    ∃ w₀ ∈ W, w₀.length = sSup (FreeSemigroup.length '' W) :=
  (Set.mem_image _ _ _).mp (Nat.sSup_mem (hW.image FreeSemigroup.length) hbdd)

/-- When `W` is nonempty and `{|w| : w ∈ W}` is bounded above, `1 ≤ sSup {|w| : w ∈ W}`. -/
theorem one_le_sSup_length_of_bddAbove {α : Type u} {W : Set (FreeSemigroup α)}
    (hW : W.Nonempty) (hbdd : BddAbove (FreeSemigroup.length '' W)) :
    1 ≤ sSup (FreeSemigroup.length '' W) := by
  obtain ⟨w₀, _, hlen⟩ := exists_mem_length_eq_sSup_of_bddAbove hW hbdd
  rw [← hlen, ← FreeSemigroup.length_toList, FreeSemigroup.toList_def, List.length_cons]; omega

/-- Bounded-length equational theory classification: `Id(S(W)) = Id(A_m)` for
`m = sSup (FreeSemigroup.length '' W)`. -/
theorem finEqTheory_flatWordSemiring_of_bddAbove {α : Type u} {W : Set (FreeSemigroup α)}
    (hW : W.Nonempty) (hlin : ∀ w ∈ W, IsLinearWord w)
    (hbdd : BddAbove (FreeSemigroup.length '' W)) :
    finEqTheory addIdempSemiring (FlatWordSemiring W) =
      finEqTheory addIdempSemiring (IntervalSemiringFin (sSup (FreeSemigroup.length '' W))) := by
  rw [finEqTheory_flatWordSemiring_eq_biInter]; refine Set.Subset.antisymm ?_ ?_
  · obtain ⟨w₀, hw₀, hlen⟩ := exists_mem_length_eq_sSup_of_bddAbove hW hbdd
    refine (Set.biInter_subset_of_mem hw₀).trans ?_
    rw [finEqTheory_flatWordSemiring_singleton_of_isLinearWord (hlin w₀ hw₀), hlen]
  · refine Set.subset_iInter₂ fun w hw ↦ ?_
    rw [finEqTheory_flatWordSemiring_singleton_of_isLinearWord (hlin w hw)]
    exact finEqTheory_intervalSemiringFin_anti
      (le_csSup hbdd (Set.mem_image_of_mem FreeSemigroup.length hw))

/-- Bounded-length variety classification: `Var(S(W)) = Var(ULift A_m)`. -/
theorem variety_flatWordSemiring_of_bddAbove {α : Type u} {W : Set (FreeSemigroup α)}
    (hW : W.Nonempty) (hlin : ∀ w ∈ W, IsLinearWord w)
    (hbdd : BddAbove (FreeSemigroup.length '' W)) :
    AddIdempSemiring.variety (FlatWordSemiring W) = AddIdempSemiring.variety
      (ULift.{u} (IntervalSemiringFin (sSup (FreeSemigroup.length '' W)))) := by
  rw [variety_eq_iff_finEqTheory_eq, finEqTheory_flatWordSemiring_of_bddAbove hW hlin hbdd]
  exact (finEqTheory_ulift_addIdempSemiring.{u, 0} _).symm

/-- `Type 0` specialization of bounded-length variety classification: `Var(S(W)) = Var(A_m)`. -/
theorem variety_flatWordSemiring_of_bddAbove_type0 {α : Type} {W : Set (FreeSemigroup α)}
    (hW : W.Nonempty) (hlin : ∀ w ∈ W, IsLinearWord w)
    (hbdd : BddAbove (FreeSemigroup.length '' W)) :
    AddIdempSemiring.variety (FlatWordSemiring W) =
      AddIdempSemiring.variety (IntervalSemiringFin (sSup (FreeSemigroup.length '' W))) := by
  rw [variety_eq_iff_finEqTheory_eq, finEqTheory_flatWordSemiring_of_bddAbove hW hlin hbdd]

/-- Any set of words whose lengths are not bounded above is automatically nonempty. -/
theorem nonempty_of_not_bddAbove_length {α : Type u} {W : Set (FreeSemigroup α)}
    (hunbdd : ¬ BddAbove (FreeSemigroup.length '' W)) : W.Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; subst h
  exact hunbdd ⟨0, by simp [upperBounds]⟩

/-- Unbounded-length equational theory classification: `Id(S(W)) = Id(A_∞)`. -/
theorem finEqTheory_flatWordSemiring_of_not_bddAbove {α : Type u} {W : Set (FreeSemigroup α)}
    (hlin : ∀ w ∈ W, IsLinearWord w) (hunbdd : ¬ BddAbove (FreeSemigroup.length '' W)) :
    finEqTheory addIdempSemiring (FlatWordSemiring W) =
      finEqTheory addIdempSemiring IntervalSemiringInf := by
  rw [finEqTheory_flatWordSemiring_eq_biInter]; refine Set.Subset.antisymm ?_ ?_
  · rw [finEqTheory_intervalInf_eq_iInter]
    refine Set.subset_iInter fun m ↦ Set.subset_iInter fun _ ↦ ?_
    have hnotub : m ∉ upperBounds (FreeSemigroup.length '' W) := fun hm ↦ hunbdd ⟨m, hm⟩
    simp only [mem_upperBounds, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, not_forall, not_le] at hnotub
    obtain ⟨w, hw, hmw⟩ := hnotub
    exact (Set.biInter_subset_of_mem hw).trans
      ((finEqTheory_flatWordSemiring_singleton_of_isLinearWord (hlin w hw)).symm ▸
        finEqTheory_intervalSemiringFin_anti hmw.le)
  · refine Set.subset_iInter₂ fun w hw ↦ ?_
    rw [finEqTheory_flatWordSemiring_singleton_of_isLinearWord (hlin w hw)]
    exact finEqTheory_subset_of_embedding (intervalFinToInfEmbedding w.length)

/-- Unbounded-length variety classification: `Var(S(W)) = Var(ULift A_∞)`. -/
theorem variety_flatWordSemiring_of_not_bddAbove {α : Type u} {W : Set (FreeSemigroup α)}
    (hlin : ∀ w ∈ W, IsLinearWord w) (hunbdd : ¬ BddAbove (FreeSemigroup.length '' W)) :
    AddIdempSemiring.variety (FlatWordSemiring W) =
      AddIdempSemiring.variety (ULift.{u} IntervalSemiringInf) := by
  rw [variety_eq_iff_finEqTheory_eq, finEqTheory_flatWordSemiring_of_not_bddAbove hlin hunbdd]
  exact (finEqTheory_ulift_addIdempSemiring.{u, 0} IntervalSemiringInf).symm

/-- `Type 0` specialization of unbounded-length variety classification: `Var(S(W)) = Var(A_∞)`. -/
theorem variety_flatWordSemiring_of_not_bddAbove_type0 {α : Type} {W : Set (FreeSemigroup α)}
    (hlin : ∀ w ∈ W, IsLinearWord w) (hunbdd : ¬ BddAbove (FreeSemigroup.length '' W)) :
    AddIdempSemiring.variety (FlatWordSemiring W) =
      AddIdempSemiring.variety IntervalSemiringInf := by
  rw [variety_eq_iff_finEqTheory_eq, finEqTheory_flatWordSemiring_of_not_bddAbove hlin hunbdd]

/-- In the unbounded linear-word regime, `Var(S(W))` equals `⨆_{m ≥ 1} Var(ULift A_m)`. -/
theorem varietyClosed_flatWordSemiring_eq_iSup_of_not_bddAbove {α : Type u}
    {W : Set (FreeSemigroup α)} (hlin : ∀ w ∈ W, IsLinearWord w)
    (hunbdd : ¬ BddAbove (FreeSemigroup.length '' W)) :
    varietyClosed (FlatWordSemiring W) =
      ⨆ m : {m : ℕ // 1 ≤ m}, varietyClosed (ULift.{u} (IntervalSemiringFin m.1)) := by
  rw [← varietyClosed_ulift_intervalSemiringInf_eq_iSup, varietyClosed_eq_iff]
  exact variety_flatWordSemiring_of_not_bddAbove hlin hunbdd

/-- Piecewise equational-theory classification of `S(W)` for a nonempty set `W` of linear words. -/
theorem finEqTheory_flatWordSemiring_classification {α : Type u} {W : Set (FreeSemigroup α)}
    (hW : W.Nonempty) (hlin : ∀ w ∈ W, IsLinearWord w) :
    finEqTheory addIdempSemiring (FlatWordSemiring W) =
      @ite _ (BddAbove (FreeSemigroup.length '' W)) (Classical.propDecidable _)
        (finEqTheory addIdempSemiring (IntervalSemiringFin (sSup (FreeSemigroup.length '' W))))
        (finEqTheory addIdempSemiring IntervalSemiringInf) := by
  classical
  split_ifs with hbdd
  exacts [finEqTheory_flatWordSemiring_of_bddAbove hW hlin hbdd,
    finEqTheory_flatWordSemiring_of_not_bddAbove hlin hbdd]

/-- Complete piecewise variety classification of `S(W)` for a nonempty set `W` of linear words:
`Var(S(W)) = Var(ULift A_m)` when `m = max {|w| : w ∈ W} < ∞`, and
`Var(S(W)) = Var(ULift A_∞)` when `{|w| : w ∈ W}` is unbounded. -/
theorem variety_flatWordSemiring_classification {α : Type u} {W : Set (FreeSemigroup α)}
    (hW : W.Nonempty) (hlin : ∀ w ∈ W, IsLinearWord w) :
    AddIdempSemiring.variety (FlatWordSemiring W) =
      @ite _ (BddAbove (FreeSemigroup.length '' W)) (Classical.propDecidable _)
        (AddIdempSemiring.variety
          (ULift.{u} (IntervalSemiringFin (sSup (FreeSemigroup.length '' W)))))
        (AddIdempSemiring.variety (ULift.{u} IntervalSemiringInf)) := by
  classical
  split_ifs with hbdd
  exacts [variety_flatWordSemiring_of_bddAbove hW hlin hbdd,
    variety_flatWordSemiring_of_not_bddAbove hlin hbdd]

/-- `Type 0` specialization of the complete piecewise variety classification of `S(W)`. -/
theorem variety_flatWordSemiring_classification_type0 {α : Type} {W : Set (FreeSemigroup α)}
    (hW : W.Nonempty) (hlin : ∀ w ∈ W, IsLinearWord w) :
    AddIdempSemiring.variety (FlatWordSemiring W) =
      @ite _ (BddAbove (FreeSemigroup.length '' W)) (Classical.propDecidable _)
        (AddIdempSemiring.variety (IntervalSemiringFin (sSup (FreeSemigroup.length '' W))))
        (AddIdempSemiring.variety IntervalSemiringInf) := by
  classical
  split_ifs with hbdd
  exacts [variety_flatWordSemiring_of_bddAbove_type0 hW hlin hbdd,
    variety_flatWordSemiring_of_not_bddAbove_type0 hlin hbdd]

/-! ### 5. Equational Characterization of Linear Word Sets via `xy + zx ≈ 0` -/

/-- Left-hand side term `x * y + z * x` (`0 = x, 1 = y, 2 = z`) of `xy + zx ≈ 0` in
`(+, *, 0)` (`aiZeroLang`). -/
def linearCharLhs : aiZeroLang.Term (Fin 3) :=
  addTerm₀ (mulTerm₀ (.var 0) (.var 1)) (mulTerm₀ (.var 2) (.var 0))

/-- Definitional equation for `linearCharLhs`. -/
theorem linearCharLhs_def : linearCharLhs =
    addTerm₀ (mulTerm₀ (.var 0) (.var 1)) (mulTerm₀ (.var 2) (.var 0)) := by
  dsimp only [linearCharLhs]

/-- Realizing `linearCharLhs` in a compatible `(+, *, 0)`-structure computes
`v 0 * v 1 + v 2 * v 0`. -/
@[simp, grind =] theorem realize_linearCharLhs {S : Type*} [Add S] [Mul S] [Zero S]
    [aiZeroLang.Structure S] [CompatibleAiZero S] (v : Fin 3 → S) :
    linearCharLhs.realize v = v 0 * v 1 + v 2 * v 0 := by simp [linearCharLhs_def]

private lemma not_nodup_of_mul_eq_mul {α : Type*} {x y z : FreeSemigroup α}
    (h : x * y = z * x) (hnodup : (x * y).toList.Nodup) : False := by
  have hl : x.toList ++ y.toList = z.toList ++ x.toList := by
    simpa only [FreeSemigroup.toList_mul] using congrArg FreeSemigroup.toList h
  have h0 : 0 < (x.toList ++ y.toList).length := by simp [FreeSemigroup.toList_def]
  have hz : z.toList.length < (x.toList ++ y.toList).length := by
    rw [hl]; simp [FreeSemigroup.toList_def]
  have val0 : (x.toList ++ y.toList)[0]'h0 = x.head := by simp [FreeSemigroup.toList_def]
  have valz : (x.toList ++ y.toList)[z.toList.length]'hz = x.head := by
    have hr : (z.toList ++ x.toList)[z.toList.length]'(hl ▸ hz) = x.head := by
      rw [List.getElem_append_right le_rfl]; simp [FreeSemigroup.toList_def]
    simpa only [hl] using hr
  have hnodup' : (x.toList ++ y.toList).Nodup := by
    simpa only [FreeSemigroup.toList_mul] using hnodup
  exact z.toList_ne_nil (List.eq_nil_of_length_eq_zero
    ((List.Nodup.getElem_inj_iff hnodup').mp (val0.trans valz.symm)).symm)

private lemma exists_infix_repeat_of_not_nodup {α : Type*} :
    ∀ {l : List α}, ¬ l.Nodup → ∃ (a : α) (mid : List α), (a :: (mid ++ [a])) <:+: l
  | [], h => (h List.nodup_nil).elim
  | a :: t, h => by
    rw [List.nodup_cons] at h; by_cases hat : a ∈ t
    · obtain ⟨mid, suf, rfl⟩ := List.append_of_mem hat
      exact ⟨a, mid, [], suf, by simp [List.append_assoc]⟩
    · obtain ⟨b, mid, pre, suf, heq⟩ := exists_infix_repeat_of_not_nodup (fun ht ↦ h ⟨hat, ht⟩)
      exact ⟨b, mid, a :: pre, suf, by rw [List.cons_append, List.cons_append, heq]⟩

/-- Equational characterization of the linear-word hypothesis (generalized to arbitrary word sets
`W`): in `(+, *, 0)`, `FlatWordSemiring W` satisfies `xy + zx ≈ 0` iff every word in `W` is
linear. -/
theorem satisfies_xy_add_zx_eq_zero_iff_forall_isLinearWord {α : Type u}
    (W : Set (FreeSemigroup α)) :
    SatisfiesEquation (FlatWordSemiring W) linearCharLhs zeroTerm ↔ ∀ w ∈ W, IsLinearWord w := by
  rw [satisfiesEquation_iff]; simp only [realize_linearCharLhs, realize_zeroTerm]
  refine ⟨fun hsat w hw ↦ ?_, fun hlin v ↦ ?_⟩
  · rw [isLinearWord_iff]; by_contra hnot
    obtain ⟨a, mid, hinf⟩ := exists_infix_repeat_of_not_nodup hnot
    let x := FreeSemigroup.of a; let y := FreeSemigroup.ofList (mid ++ [a]) (by simp)
    let z := FreeSemigroup.ofList (a :: mid) (List.cons_ne_nil a mid)
    have hxy_list : (x * y).toList = a :: (mid ++ [a]) := by simp [x, y]
    have hzx_eq : z * x = x * y := FreeSemigroup.toList_injective (by simp [x, y, z])
    have hxy_sub : (x * y).IsSubword w :=
      (FreeSemigroup.isSubword_iff (x * y) w).mpr (hxy_list.symm ▸ hinf)
    have hxy : x * y ∈ wordSubwords W := mem_wordSubwords_iff.mpr ⟨w, hw, hxy_sub⟩
    have hx : x ∈ wordSubwords W :=
      mem_wordSubwords_iff.mpr ⟨w, hw, (FreeSemigroup.IsSubword.left_of_mul x y).trans hxy_sub⟩
    have hy : y ∈ wordSubwords W :=
      mem_wordSubwords_iff.mpr ⟨w, hw, (FreeSemigroup.IsSubword.right_of_mul x y).trans hxy_sub⟩
    have hz : z ∈ wordSubwords W := mem_wordSubwords_iff.mpr
      ⟨w, hw, (FreeSemigroup.IsSubword.left_of_mul z x).trans (hzx_eq.symm ▸ hxy_sub)⟩
    have heval := hsat ![FlatWordSemiring.word x hx, FlatWordSemiring.word y hy,
      FlatWordSemiring.word z hz]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at heval
    have hzx : z * x ∈ wordSubwords W := hzx_eq.symm ▸ hxy
    rw [FlatWordSemiring.mul_word_word_of_mem hx hy hxy,
      FlatWordSemiring.mul_word_word_of_mem hz hx hzx,
      show FlatWordSemiring.word (z * x) hzx = FlatWordSemiring.word (x * y) hxy from
        FlatWordSemiring.word_inj.mpr hzx_eq, AddIdempSemiring.add_self] at heval
    exact FlatWordSemiring.word_ne_zero (x * y) hxy heval
  · by_contra hne
    have heq : v 0 * v 1 = v 2 * v 0 := by
      by_contra hdiff; exact hne (FlatWordSemiring.add_eq_of_ne hdiff)
    have hmul_ne : v 0 * v 1 ≠ 0 := fun h0 ↦ hne (by rw [← heq, h0, AddIdempSemiring.add_self])
    rcases hv0 : v 0 with _ | ⟨x, hx⟩
    · rw [hv0, FlatWordSemiring.zero_eq, zero_mul] at hmul_ne; exact hmul_ne rfl
    rcases hv1 : v 1 with _ | ⟨y, hy⟩
    · rw [hv1, FlatWordSemiring.zero_eq, mul_zero] at hmul_ne; exact hmul_ne rfl
    rcases hv2 : v 2 with _ | ⟨z, hz⟩
    · rw [hv0, hv1, hv2, FlatWordSemiring.zero_eq, zero_mul] at heq
      rw [hv0, hv1, heq] at hmul_ne; exact hmul_ne rfl
    rw [hv0, hv1] at hmul_ne; rw [hv0, hv1, hv2] at heq
    have hxy : x * y ∈ wordSubwords W := by
      by_contra hnot; exact hmul_ne (FlatWordSemiring.mul_word_word_of_notMem hx hy hnot)
    rw [FlatWordSemiring.mul_word_word_of_mem hx hy hxy] at heq
    have hzx : z * x ∈ wordSubwords W := by
      by_contra hnot; rw [FlatWordSemiring.mul_word_word_of_notMem hz hx hnot] at heq
      exact FlatWordSemiring.word_ne_zero (x * y) hxy heq
    rw [FlatWordSemiring.mul_word_word_of_mem hz hx hzx] at heq
    exact not_nodup_of_mul_eq_mul (FlatWordSemiring.word_inj.mp heq)
      (isLinearWord_iff.mp (isLinearWord_of_mem_wordSubwords hlin hxy))

/-! ### 6. Non-Vacuity Witnesses Across Bounded, Unbounded, and Non-Linear Regimes -/

private lemma wordVarieties_nonvacuity_witness :
    let w₄ := FreeSemigroup.of (0 : Fin 4) * .of 1 * .of 2 * .of 3
    let w₂ := FreeSemigroup.of (0 : Fin 2) * .of 1 * .of 0
    let W_inf : Set (FreeSemigroup ℕ) := {w | IsLinearWord w}
    (SatisfiesEquation (FlatWordSemiring ({w₄} : Set (FreeSemigroup (Fin 4))))
      linearCharLhs zeroTerm ∧
     AddIdempSemiring.variety (FlatWordSemiring ({w₄} : Set (FreeSemigroup (Fin 4)))) =
       AddIdempSemiring.variety (IntervalSemiringFin 4)) ∧
    ¬ SatisfiesEquation (FlatWordSemiring ({w₂} : Set (FreeSemigroup (Fin 2))))
        linearCharLhs zeroTerm ∧
    (W_inf.Nonempty ∧ ¬ BddAbove (FreeSemigroup.length '' W_inf) ∧
     SatisfiesEquation (FlatWordSemiring W_inf) linearCharLhs zeroTerm ∧
     AddIdempSemiring.variety (FlatWordSemiring W_inf) =
       AddIdempSemiring.variety IntervalSemiringInf) := by
  intro w₄ w₂ W_inf
  have hlin4 : ∀ w ∈ ({w₄} : Set (FreeSemigroup (Fin 4))), IsLinearWord w := fun w hw ↦ by
    rw [Set.mem_singleton_iff.mp hw, isLinearWord_iff]; change [0, 1, 2, 3].Nodup; decide
  have hbdd4 : BddAbove (FreeSemigroup.length '' ({w₄} : Set (FreeSemigroup (Fin 4)))) :=
    ((Set.finite_singleton w₄).image FreeSemigroup.length).bddAbove
  have hsup4 : sSup (FreeSemigroup.length '' ({w₄} : Set (FreeSemigroup (Fin 4)))) = 4 := by
    rw [Set.image_singleton, csSup_singleton]; rfl
  have hnotlin : ¬ ∀ w ∈ ({w₂} : Set (FreeSemigroup (Fin 2))), IsLinearWord w := fun h ↦ by
    have ha := isLinearWord_iff.mp (h w₂ (Set.mem_singleton _))
    change [(0 : Fin 2), 1, 0].Nodup at ha; revert ha; decide
  have hunbdd : ¬ BddAbove (FreeSemigroup.length '' W_inf) := by
    rintro ⟨B, hB⟩; let wB : FreeSemigroup ℕ := FreeSemigroup.ofList (List.range (B + 1)) (by simp)
    have hwB : wB ∈ W_inf := by
      rw [Set.mem_ofPred_eq, isLinearWord_iff]; simpa [wB] using List.nodup_range
    have hle := hB (Set.mem_image_of_mem FreeSemigroup.length hwB)
    have hlen : wB.length = B + 1 := by simp [wB]
    omega
  refine ⟨⟨(satisfies_xy_add_zx_eq_zero_iff_forall_isLinearWord _).mpr hlin4, ?_⟩,
    mt (satisfies_xy_add_zx_eq_zero_iff_forall_isLinearWord _).mp hnotlin,
    nonempty_of_not_bddAbove_length hunbdd, hunbdd,
    (satisfies_xy_add_zx_eq_zero_iff_forall_isLinearWord _).mpr (fun _ hw ↦ hw),
    variety_flatWordSemiring_of_not_bddAbove_type0 (fun _ hw ↦ hw) hunbdd⟩
  rw [variety_flatWordSemiring_of_bddAbove_type0 (Set.singleton_nonempty _) hlin4 hbdd4, hsup4]
end Papers.arxiv_2609_14349
