module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Unate Boolean Functions: Structural Gadget and Two-Parameter Distribution

This module formalizes the Section 5.2 unate structural gadget (`monotonicity/s.unate.tex`)
and Appendix D.1 two-parameter unate distribution (`appendix/s.unate.tex`) of arXiv:2604.22742:

* `domUp`, `domDown`, `isUnate_iff_domUp_union_domDown`, `mem_domUp_inter_domDown_iff`
* `relStructUL`, `relStructUR`, `unate_structural_gadget` (**Lemma 5.3a**)
* Examples: `unate_minor_counterexample`, `relStructTNeq`, `relStructH2Neq`,
  `unateExample_isUnatePCSP`, `anFun`, `anFun_isUnate`, `anFun_biasedAverage`
* `unateParam`, `unateExpect`, `unateInfluence`, `unateTotalInfluence`, `unate_partial_deriv`
  (**Lemma D.1**), `unateExpect_mono` (**Corollary D.1a**), `unateExpect_strictMono_p`
-/

public section

open scoped BigOperators
open Cslib.BitString

namespace Papers.arxiv_2604_22742

/-! ### Unate Coordinates, Structural Gadget `(U_L, U_R)`, and Section 5.2 Examples -/

/-- Set `dom↑(f)` of increasing coordinates of `f : {0, 1}^n → {0, 1}`. -/
@[expose] def domUp {n : ℕ} (f : (Fin n → Bool) → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    ∀ x : Fin n → Bool, f (Function.update x i false) ≤ f (Function.update x i true)

/-- Set `dom↓(f)` of decreasing coordinates of `f : {0, 1}^n → {0, 1}`. -/
@[expose] def domDown {n : ℕ} (f : (Fin n → Bool) → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i =>
    ∀ x : Fin n → Bool, f (Function.update x i true) ≤ f (Function.update x i false)

theorem mem_domUp_iff {n : ℕ} {f : (Fin n → Bool) → Bool} {i : Fin n} :
    i ∈ domUp f ↔
      ∀ x : Fin n → Bool, f (Function.update x i false) ≤ f (Function.update x i true) := by
  classical simp [domUp]

theorem mem_domDown_iff {n : ℕ} {f : (Fin n → Bool) → Bool} {i : Fin n} :
    i ∈ domDown f ↔
      ∀ x : Fin n → Bool, f (Function.update x i true) ≤ f (Function.update x i false) := by
  classical simp [domDown]

theorem isUnate_iff_domUp_union_domDown {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsUnate f ↔ domUp f ∪ domDown f = Finset.univ := by
  constructor
  · intro hf
    ext i; simp only [Finset.mem_union, mem_domUp_iff, mem_domDown_iff, Finset.mem_univ, iff_true]
    exact hf i
  · intro h i
    have hi : i ∈ domUp f ∪ domDown f := by rw [h]; exact Finset.mem_univ i
    exact (Finset.mem_union.1 hi).imp mem_domUp_iff.1 mem_domDown_iff.1

theorem mem_domUp_inter_domDown_iff {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    i ∈ domUp f ∩ domDown f ↔ ¬ IsEssential f i := by
  simp only [Finset.mem_inter, mem_domUp_iff, mem_domDown_iff, isEssential_iff, not_exists]
  constructor
  · rintro ⟨hup, hdn⟩ x b
    have heq : f (Function.update x i false) = f (Function.update x i true) :=
      le_antisymm (hup x) (hdn x)
    have hx : f x = f (Function.update x i (x i)) := by simp
    rw [hx]; cases x i <;> cases b <;> simp [heq]
  · intro h
    have heq (x : Fin n → Bool) :
        f (Function.update x i false) = f (Function.update x i true) := by
      have h1 := h (Function.update x i false) true
      simp only [Function.update_idem, not_ne_iff] at h1
      exact h1
    exact ⟨fun x => (heq x).le, fun x => (heq x).symm.le⟩

/-- Section 5.2 example: `(x_1, x_2, x_3, x_4) ↦ (x_1 ∧ ¬x_2) ∨ (x_3 ∧ ¬x_4)` is unate, yet its
minor identifying `x_2 = x_3` is not unate (`monotonicity/s.unate.tex:13-16`). -/
theorem unate_minor_counterexample :
    ∃ (f : (Fin 4 → Bool) → Bool) (π : Fin 4 → Fin 3),
      IsUnate f ∧ ¬ IsUnate (minor f π) := by
  let f : (Fin 4 → Bool) → Bool := fun x => (x 0 && !x 1) || (x 2 && !x 3)
  let π : Fin 4 → Fin 3 := ![0, 1, 1, 2]
  refine ⟨f, π, fun i => ?_, fun hu => ?_⟩
  · fin_cases i
    · left; intro x; dsimp only [f]
      cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
        simp [Function.update, h1, h2, h3]
    · right; intro x; dsimp only [f]
      cases h0 : x 0 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
        simp [Function.update, h0, h2, h3]
    · left; intro x; dsimp only [f]
      cases h0 : x 0 <;> cases h1 : x 1 <;> cases h3 : x 3 <;>
        simp [Function.update, h0, h1, h3]
    · right; intro x; dsimp only [f]
      cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
        simp [Function.update, h0, h1, h2]
  · rcases hu 1 with hup | hdn
    · have h1 := hup ![true, false, true]
      have ha : minor f π (Function.update ![true, false, true] 1 false) = true := by decide
      have hb : minor f π (Function.update ![true, false, true] 1 true) = false := by decide
      rw [ha, hb] at h1; exact absurd h1 (by decide)
    · have h1 := hdn ![false, false, false]
      have ha : minor f π (Function.update ![false, false, false] 1 true) = true := by decide
      have hb : minor f π (Function.update ![false, false, false] 1 false) = false := by decide
      rw [ha, hb] at h1; exact absurd h1 (by decide)

/-- Structural gadget `U_L` (`monotonicity/s.unate.tex:27-44`). -/
@[expose] def relStructUL : RelStruct Bool [4] where
  rels
    | ⟨0, _⟩ => { ![false, false, false, false], ![false, false, true, true],
      ![true, true, false, false], ![true, true, true, true], ![false, true, false, true] }

/-- Structural gadget `U_R = {0, 1}^4 \ {(0, 1, 1, 0)}` (`monotonicity/s.unate.tex:27-44`). -/
@[expose] def relStructUR : RelStruct Bool [4] where
  rels
    | ⟨0, _⟩ => { t | t ≠ ![false, true, true, false] }

/-- **Lemma 5.3a** (`monotonicity/s.unate.tex:47-98`): a Boolean minion `M` is compatible with
`(U_L, U_R)` if and only if every member of `M` is unate. -/
theorem unate_structural_gadget (M : Minion Bool Bool) :
    M.Sub (Pol relStructUL relStructUR) ↔ IsUnateMinion M := by
  constructor
  · intro hsub n hn f hf
    have hpol : IsPolymorphism relStructUL relStructUR f := hsub hn f hf
    intro i
    by_contra hnot
    simp only [IsUnateIn, not_or, not_forall, not_le] at hnot
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hnot
    have hx0 : f (Function.update x i false) = true := by
      cases h0 : f (Function.update x i false)
      · rw [h0] at hx; exact absurd hx (by cases f (Function.update x i true) <;> decide)
      · rfl
    have hx1 : f (Function.update x i true) = false := by
      cases h1 : f (Function.update x i true)
      · rfl
      · rw [hx0, h1] at hx; exact absurd hx (by decide)
    have hy0 : f (Function.update y i false) = false := by
      cases h0 : f (Function.update y i false)
      · rfl
      · rw [h0] at hy; exact absurd hy (by cases f (Function.update y i true) <;> decide)
    have hy1 : f (Function.update y i true) = true := by
      cases h1 : f (Function.update y i true)
      · rw [hy0, h1] at hy; exact absurd hy (by decide)
      · rfl
    -- Build the `4 × n` matrix with column `i` = `(0,1,0,1)`, column `j ≠ i` = `(y_j,y_j,x_j,x_j)`.
    let mat : Fin 4 → Fin n → Bool := fun r j =>
      if j = i then ![false, true, false, true] r else ![y j, y j, x j, x j] r
    have hmat : ∀ j : Fin n, (fun r => mat r j) ∈ relStructUL.rels ⟨0, by decide⟩ := fun j => by
      dsimp only [mat, relStructUL]
      split_ifs
      · simp
      · cases y j <;> cases x j <;> simp
    have hout : (fun r : Fin 4 => f (mat r)) ∈ relStructUR.rels ⟨0, by decide⟩ :=
      hpol ⟨0, by decide⟩ mat hmat
    have heq : (fun r : Fin 4 => f (mat r)) = ![false, true, true, false] := by
      ext r; fin_cases r
      · have : mat 0 = Function.update y i false := by
          ext j; by_cases hj : j = i <;> simp [mat, hj]
        simpa [this] using hy0
      · have : mat 1 = Function.update y i true := by
          ext j; by_cases hj : j = i <;> simp [mat, hj]
        simpa [this] using hy1
      · have : mat 2 = Function.update x i false := by
          ext j; by_cases hj : j = i <;> simp [mat, hj]
        simpa [this] using hx0
      · have : mat 3 = Function.update x i true := by
          ext j; by_cases hj : j = i <;> simp [mat, hj]
        simpa [this] using hx1
    exact hout heq
  · intro hun n hn f hf idx mat hmat
    fin_cases idx
    -- Encode each column `fun r => mat r j ∈ U_L` by its index `π j : Fin 5`.
    let cols : Fin 5 → Fin 4 → Bool :=
      ![![false, false, false, false], ![false, false, true, true],
        ![true, true, false, false], ![true, true, true, true], ![false, true, false, true]]
    have hex_col (j : Fin n) : ∃ k : Fin 5, (fun r => mat r j) = cols k := by
      have hj := hmat j
      simp only [relStructUL, Set.mem_insert_iff, Set.mem_singleton_iff] at hj
      rcases hj with h | h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    choose π hπ using hex_col
    let g : (Fin 5 → Bool) → Bool := minor f π
    have hg_unate : IsUnate g := hun (by decide) g (M.minor_closed hn (by decide) π hf)
    change (fun r : Fin 4 => f (mat r)) ≠ ![false, true, true, false]
    intro hbad
    have hrow (r : Fin 4) : g (fun k => cols k r) = f (mat r) := by
      simp only [g, minor]; congr 1; ext j; exact (congrFun (hπ j) r).symm
    have h0 : g ![false, false, true, true, false] = false := by
      have h' := congrFun hbad 0
      rw [← hrow 0] at h'
      have hv : (fun k : Fin 5 => cols k 0) = ![false, false, true, true, false] := by
        ext k; fin_cases k <;> rfl
      rw [hv] at h'; exact h'
    have h1 : g ![false, false, true, true, true] = true := by
      have h' := congrFun hbad 1
      rw [← hrow 1] at h'
      have hv : (fun k : Fin 5 => cols k 1) = ![false, false, true, true, true] := by
        ext k; fin_cases k <;> rfl
      rw [hv] at h'; exact h'
    have h2 : g ![false, true, false, true, false] = true := by
      have h' := congrFun hbad 2
      rw [← hrow 2] at h'
      have hv : (fun k : Fin 5 => cols k 2) = ![false, true, false, true, false] := by
        ext k; fin_cases k <;> rfl
      rw [hv] at h'; exact h'
    have h3 : g ![false, true, false, true, true] = false := by
      have h' := congrFun hbad 3
      rw [← hrow 3] at h'
      have hv : (fun k : Fin 5 => cols k 3) = ![false, true, false, true, true] := by
        ext k; fin_cases k <;> rfl
      rw [hv] at h'; exact h'
    rcases hg_unate 4 with hup | hdn
    · have hu := hup ![false, true, false, true, false]
      have heq0 : Function.update ![false, true, false, true, false] 4 false =
          ![false, true, false, true, false] := by ext k; fin_cases k <;> rfl
      have heq1 : Function.update ![false, true, false, true, false] 4 true =
          ![false, true, false, true, true] := by ext k; fin_cases k <;> rfl
      rw [heq0, heq1, h2, h3] at hu; exact absurd hu (by decide)
    · have hd := hdn ![false, false, true, true, false]
      have heq0 : Function.update ![false, false, true, true, false] 4 false =
          ![false, false, true, true, false] := by ext k; fin_cases k <;> rfl
      have heq1 : Function.update ![false, false, true, true, false] 4 true =
          ![false, false, true, true, true] := by ext k; fin_cases k <;> rfl
      rw [heq0, heq1, h0, h1] at hd; exact absurd hd (by decide)

/-- `T^{≠} = (Bool; ≠, 1in3)` from Section 5.2 (`monotonicity/s.unate.tex:103-105`). -/
@[expose] def relStructTNeq : RelStruct Bool [2, 3] where
  rels
    | ⟨0, _⟩ => ({t : Fin 2 → Bool | t 0 ≠ t 1} : Set (Fin 2 → Bool))
    | ⟨1, _⟩ => ({t : Fin 3 → Bool | (t 0 = true ∧ t 1 = false ∧ t 2 = false) ∨
        (t 0 = false ∧ t 1 = true ∧ t 2 = false) ∨
        (t 0 = false ∧ t 1 = false ∧ t 2 = true)} : Set (Fin 3 → Bool))

/-- `H_2^{≠} = (Bool; ≠, NAE_3)` from Section 5.2 (`monotonicity/s.unate.tex:103-105`). -/
@[expose] def relStructH2Neq : RelStruct Bool [2, 3] where
  rels
    | ⟨0, _⟩ => ({t : Fin 2 → Bool | t 0 ≠ t 1} : Set (Fin 2 → Bool))
    | ⟨1, _⟩ => ({t : Fin 3 → Bool | ¬ (t 0 = t 1 ∧ t 1 = t 2)} : Set (Fin 3 → Bool))

theorem unateExample_hasHom : HasHom relStructTNeq relStructH2Neq := by
  refine ⟨id, fun i t ht => ?_⟩
  fin_cases i
  · exact ht
  · rcases ht with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [relStructH2Neq, h0, h1, h2]

/-- Section 5.2 Example (`monotonicity/s.unate.tex:100-113`): `(T^{≠}, H_2^{≠})` is a Unate PCSP. -/
theorem unateExample_isUnatePCSP : IsUnatePCSP relStructTNeq relStructH2Neq := by
  intro n hn f hf i
  let e_i : Fin n → Bool := fun j => decide (j = i)
  have hneq (x : Fin n → Bool) : f (fun j => !x j) ≠ f x := by
    have h := hf ⟨0, by decide⟩ (fun r j => ![!x j, x j] r) fun j => by
      change (!x j) ≠ x j; cases x j <;> decide
    exact h
  cases hfi : f e_i
  · -- `f(1_i) = 0` ⇒ coordinate `i` is decreasing.
    right; intro x
    let x0 := Function.update x i false
    let x1 := Function.update x i true
    change f x1 ≤ f x0
    cases hfx1 : f x1
    · exact Bool.false_le _
    · have hnae : ¬ (f (fun j => !x1 j) = f e_i ∧ f e_i = f x0) := by
        have h3 := hf ⟨1, by decide⟩ (fun r j => ![!x1 j, e_i j, x0 j] r) fun j => by
          change ((!x1 j) = true ∧ e_i j = false ∧ x0 j = false) ∨
            ((!x1 j) = false ∧ e_i j = true ∧ x0 j = false) ∨
            ((!x1 j) = false ∧ e_i j = false ∧ x0 j = true)
          by_cases hj : j = i
          · subst hj; simp [x1, x0, e_i]
          · cases hxj : x j <;> simp [x1, x0, e_i, hj, hxj]
        exact h3
      have hnx1 : f (fun j => !x1 j) = false := by
        have := hneq x1; rw [hfx1] at this; exact Bool.eq_false_iff.2 this
      rw [hnx1, hfi] at hnae
      have hfx0 : f x0 = true := by
        by_contra h0; exact hnae ⟨rfl, (Bool.eq_false_iff.2 h0).symm⟩
      simp [hfx0]
  · -- `f(1_i) = 1` ⇒ coordinate `i` is increasing.
    left; intro x
    let x0 := Function.update x i false
    let x1 := Function.update x i true
    change f x0 ≤ f x1
    cases hfx0 : f x0
    · exact Bool.false_le _
    · have hnae : ¬ (f x0 = f e_i ∧ f e_i = f (fun j => !x1 j)) := by
        have h3 := hf ⟨1, by decide⟩ (fun r j => ![x0 j, e_i j, !x1 j] r) fun j => by
          change (x0 j = true ∧ e_i j = false ∧ (!x1 j) = false) ∨
            (x0 j = false ∧ e_i j = true ∧ (!x1 j) = false) ∨
            (x0 j = false ∧ e_i j = false ∧ (!x1 j) = true)
          by_cases hj : j = i
          · subst hj; simp [x1, x0, e_i]
          · cases hxj : x j <;> simp [x1, x0, e_i, hj, hxj]
        exact h3
      rw [hfx0, hfi] at hnae
      have hnx1 : f (fun j => !x1 j) = false := by
        by_contra h1; exact hnae ⟨rfl, (Bool.eq_true_of_not_eq_false h1).symm⟩
      have hfx1 : f x1 = true := by
        have := hneq x1; rw [hnx1] at this; exact Bool.eq_true_of_not_eq_false this.symm
      simp [hfx1]

/-- Almost Negation `an^(n)` on `n + 1` variables (`monotonicity/s.unate.tex:122-137`). -/
@[expose] def anFun (n : ℕ) (x : Fin (n + 1) → Bool) : Bool := by
  classical exact if ∀ i : Fin (n + 1), x i = x 0 then x 0 else !x 0

theorem anFun_isUnate (n : ℕ) : IsUnate (anFun n) := by
  rcases n with _ | m
  · intro i; left; intro x
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have h1 : ∀ j : Fin 1, Function.update x 0 false j = false := fun j => by
      rw [Fin.eq_zero j]; simp
    have h2 : ∀ j : Fin 1, Function.update x 0 true j = true := fun j => by
      rw [Fin.eq_zero j]; simp
    simp [anFun, h1, h2]
  · intro i
    by_cases hi : i = 0
    · subst hi; right; intro x
      simp only [anFun, Function.update_self]
      by_cases hall1 : ∀ j : Fin (m + 1 + 1), Function.update x 0 true j = true
      · have h0 : x ⟨1, by omega⟩ = true := by
          have := hall1 ⟨1, by omega⟩; simpa using this
        have hnot0 : ¬ ∀ j : Fin (m + 1 + 1), Function.update x 0 false j = false := by
          intro h; have h1 := h ⟨1, by omega⟩
          have hne10 : (⟨1, by omega⟩ : Fin (m + 1 + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp)
          rw [Function.update_of_ne hne10, h0] at h1
          exact Bool.false_ne_true h1.symm
        have hA : (if ∀ j : Fin (m + 1 + 1), Function.update x 0 true j = true
            then true else !true) = true := by simp [hall1]
        have hB : (if ∀ j : Fin (m + 1 + 1), Function.update x 0 false j = false
            then false else !false) = true := by simp [hnot0]
        rw [hA, hB]
      · simp only [hall1, ↓reduceIte, Bool.not_true, Bool.false_le]
    · left; intro x
      simp only [anFun, Function.update_of_ne (Ne.symm hi)]
      cases hx0 : x 0
      · by_cases hall0 : ∀ j : Fin (m + 1 + 1), Function.update x i false j = false
        · simp [hall0]
        · have hall1 : ¬ ∀ j : Fin (m + 1 + 1), Function.update x i true j = false := by
            intro h; have := h i; simp at this
          simp [hall0, hall1]
      · by_cases hall0 : ∀ j : Fin (m + 1 + 1), Function.update x i false j = true
        · have := hall0 i; simp at this
        · simp [hall0]

theorem anFun_biasedAverage (n : ℕ) (p : ℝ) :
    bernoulliAverage p (boolReal (anFun n)) =
      p ^ (n + 1) + (1 - p) * (1 - (1 - p) ^ n) := by
  let x1 : Fin (n + 1) → Bool := fun _ => true
  let x0 : Fin (n + 1) → Bool := fun _ => false
  have hval (x : Fin (n + 1) → Bool) :
      boolReal (anFun n) x =
        (if x = x1 then 1 else 0) + (if x 0 = false ∧ x ≠ x0 then 1 else 0) := by
    simp only [boolReal_eq_bitVal, anFun]
    cases h0 : x 0
    · have hx1 : x ≠ x1 := fun h => by have := congrFun h 0; simp [x1, h0] at this
      have hx01 : x0 ≠ x1 := fun h => by have := congrFun h 0; simp [x0, x1] at this
      have hall_iff : (∀ i, x i = false) ↔ x = x0 :=
        ⟨fun h => funext h, fun h i => by rw [h]⟩
      by_cases hall : x = x0
      · simp [hall, hx01, bitVal]
      · have h' : ¬ ∀ i, x i = false := fun h => hall (hall_iff.1 h)
        simp [h', hall, hx1, bitVal]
    · have hall_iff : (∀ i, x i = true) ↔ x = x1 :=
        ⟨fun h => funext h, fun h i => by rw [h]⟩
      by_cases hall : x = x1
      · simp [hall, bitVal]
      · have h' : ¬ ∀ i, x i = true := fun h => hall (hall_iff.1 h)
        simp [h', hall, bitVal]
  simp only [bernoulliAverage]
  simp_rw [hval, mul_add, Finset.sum_add_distrib]
  have hS1 : ∑ x : Fin (n + 1) → Bool, bernoulliWeight p x * (if x = x1 then 1 else 0) =
      p ^ (n + 1) := by
    rw [Finset.sum_eq_single x1]
    · simp [bernoulliWeight, x1]
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hS2 : ∑ x : Fin (n + 1) →
    Bool, bernoulliWeight p x * (if x 0 = false ∧ x ≠ x0 then 1 else 0) =
      (1 - p) * (1 - (1 - p) ^ n) := by
    have hall0 : ∑ x : Fin (n + 1) → Bool, bernoulliWeight p x * (if x 0 = false then 1 else 0) =
        1 - p := by
      have h := prodAverage_prod (fun _ : Fin (n + 1) => p)
        (fun i b => if i = 0 then (if b = false then 1 else 0) else 1)
      have hlhs : prodAverage (fun _ : Fin (n + 1) => p)
          (fun x => ∏ i : Fin (n + 1), if i = 0 then (if x i = false then 1 else 0) else 1) =
          ∑ x : Fin (n + 1) → Bool, bernoulliWeight p x * (if x 0 = false then 1 else 0) := by
        simp only [prodAverage_eq_sum, prodWeight_const]
        exact Finset.sum_congr rfl fun x _ => by simp
      rw [← hlhs, h, Finset.prod_eq_single 0]
      · simp
      · intro i _ hi; simp [hi]
      · intro h0; exact (h0 (Finset.mem_univ 0)).elim
    have hx0_wt : bernoulliWeight p x0 = (1 - p) ^ (n + 1) := by simp [bernoulliWeight, x0]
    have hsplit : ∑ x : Fin (n + 1) → Bool, bernoulliWeight p x * (if x 0 = false then 1 else 0) =
        bernoulliWeight p x0 +
          ∑ x : Fin (n + 1) → Bool,
            bernoulliWeight p x * (if x 0 = false ∧ x ≠ x0 then 1 else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
      have hx0_term : bernoulliWeight p x0 * (if x0 0 = false then (1 : ℝ) else 0) =
          bernoulliWeight p x0 := by simp [x0]
      rw [hx0_term]; congr 1
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x0)]
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun x hx => by
        simp [Finset.ne_of_mem_erase hx]
    rw [hall0, hx0_wt, pow_succ'] at hsplit
    linarith
  rw [hS1, hS2]

/-! ### Two-Parameter Unate Distribution `μ_{p, q}`, Lemma D.1, and Corollary D.1a -/

/-- Parameter vector assigning `p` to `i ∈ domUp f` and `q` to `i ∉ domUp f`. -/
@[expose] def unateParam {n : ℕ} (f : (Fin n → Bool) → Bool) (p q : ℝ) (i : Fin n) : ℝ :=
  if i ∈ domUp f then p else q

theorem unateParam_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (p q : ℝ) (i : Fin n) :
    unateParam f p q i = if i ∈ domUp f then p else q := rfl

/-- Two-parameter expectation `E_{p, q}[f]` (`monotonicity/s.unate.tex:140`). -/
@[expose] def unateExpect {n : ℕ} (f : (Fin n → Bool) → Bool) (p q : ℝ) : ℝ :=
  prodAverage (unateParam f p q) (boolReal f)

theorem unateExpect_eq_prodAverage {n : ℕ} (f : (Fin n → Bool) → Bool) (p q : ℝ) :
    unateExpect f p q = prodAverage (unateParam f p q) (boolReal f) := rfl

/-- Two-parameter coordinate influence `Inf_i^{(p, q)}[f]`. -/
@[expose] def unateInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) (p q : ℝ) (i : Fin n) : ℝ :=
  influence (prodWeight (unateParam f p q)) (boolReal f) i

/-- Two-parameter total influence `I^{(p, q)}[f]`. -/
@[expose] def unateTotalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) (p q : ℝ) : ℝ :=
  totalInfluence (prodWeight (unateParam f p q)) (boolReal f)

theorem unateExpect_diag {n : ℕ} (f : (Fin n → Bool) → Bool) (p : ℝ) :
    unateExpect f p p = bernoulliAverage p (boolReal f) := by
  have heq : unateParam f p p = fun _ => p := funext fun i => by simp [unateParam]
  simp [unateExpect, heq, prodAverage_const]

theorem unateExpect_zero_zero {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : f (fun _ => false) = false) :
    unateExpect f 0 0 = 0 := by
  rw [unateExpect_diag, bernoulliAverage_zero, boolReal_eq_bitVal, hf, bitVal_false]

theorem unateExpect_one_one {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : f (fun _ => true) = true) :
    unateExpect f 1 1 = 1 := by
  rw [unateExpect_diag, bernoulliAverage, Finset.sum_eq_single (fun _ => true)]
  · simp [bernoulliWeight, hf]
  · intro x _ hx
    have hex : ∃ i : Fin n, x i = false := by
      by_contra hall; push Not at hall
      exact hx (funext fun i => Bool.eq_true_of_not_eq_false (hall i))
    obtain ⟨i, hi⟩ := hex
    have h0 : bernoulliWeight (1 : ℝ) x = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
    rw [h0, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem unateExpect_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ unateExpect f p q := by
  refine Finset.sum_nonneg fun x _ => mul_nonneg ?_
    (by simp only [boolReal_eq_bitVal]; cases f x <;> norm_num [bitVal])
  exact prodWeight_nonneg (fun i => by dsimp [unateParam]; split_ifs <;> assumption)
    (fun i => by dsimp [unateParam]; split_ifs <;> assumption) x

theorem unateExpect_le_one {n : ℕ} (f : (Fin n → Bool) → Bool) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    unateExpect f p q ≤ 1 := by
  calc unateExpect f p q
      ≤ ∑ x : Fin n → Bool, prodWeight (unateParam f p q) x :=
        Finset.sum_le_sum fun x _ => mul_le_of_le_one_right
          (prodWeight_nonneg (fun i => by dsimp [unateParam]; split_ifs <;> assumption)
            (fun i => by dsimp [unateParam]; split_ifs <;> assumption) x)
          (by simp only [boolReal_eq_bitVal]; cases f x <;> norm_num [bitVal])
    _ = 1 := sum_prodWeight _

/-- General derivative of `prodAverage r (boolReal f)` along a differentiable curve `r(t)`. -/
private theorem hasDerivAt_prodAverage {n : ℕ} (r r' : Fin n → ℝ → ℝ) (t : ℝ)
    (hr : ∀ i, HasDerivAt (r i) (r' i t) t) (f : (Fin n → Bool) → Bool) :
    HasDerivAt (fun s => prodAverage (fun i => r i s) (boolReal f))
      (∑ i : Fin n, r' i t * prodAverage (fun j => r j t)
        (fun x => boolReal f (Function.update x i true) -
          boolReal f (Function.update x i false))) t := by
  -- Differentiate each term `prodWeight (r · s) x * boolReal f x` by the product rule.
  have hterm (x : Fin n → Bool) :
      HasDerivAt (fun s => prodWeight (fun i => r i s) x * boolReal f x)
        ((∑ i : Fin n,
          (if x i = true then r' i t else -r' i t) *
            ∏ j ∈ Finset.univ.erase i, (if x j = true then r j t else 1 - r j t)) *
          boolReal f x) t := by
    refine HasDerivAt.mul_const ?_ _
    have hpi (i : Fin n) :
        HasDerivAt (fun s => if x i = true then r i s else 1 - r i s)
          (if x i = true then r' i t else -r' i t) t := by
      cases x i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simpa [zero_sub] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hr i)
      · simp only [↓reduceIte]; exact hr i
    have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => hpi i
    have hderiv_eq :
        (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, if x j = true then r j t else 1 - r j t) •
          (if x i = true then r' i t else -r' i t)) =
        ∑ i : Fin n, (if x i = true then r' i t else -r' i t) *
          ∏ j ∈ Finset.univ.erase i, (if x j = true then r j t else 1 - r j t) := by
      simp only [smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hderiv_eq] at hp
    exact hp
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n → Bool))) fun x _ => hterm x
  have hderiv_sum :
      (∑ x : Fin n → Bool,
        (∑ i : Fin n, (if x i = true then r' i t else -r' i t) *
          ∏ j ∈ Finset.univ.erase i, (if x j = true then r j t else 1 - r j t)) *
          boolReal f x) =
      ∑ i : Fin n, r' i t * prodAverage (fun j => r j t)
        (fun x => boolReal f (Function.update x i true) -
          boolReal f (Function.update x i false)) := by
    -- Swap sums over `x` and `i` and group `x[i := true]` with `x[i := false]`.
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpair (x : Fin n → Bool) :
        ∏ j ∈ Finset.univ.erase i,
            (if Function.update x i true j = true then r j t else 1 - r j t) =
          ∏ j ∈ Finset.univ.erase i, (if x j = true then r j t else 1 - r j t) ∧
        ∏ j ∈ Finset.univ.erase i,
            (if Function.update x i false j = true then r j t else 1 - r j t) =
          ∏ j ∈ Finset.univ.erase i, (if x j = true then r j t else 1 - r j t) :=
      ⟨Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)],
       Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]⟩
    have hLHS : ∑ x : Fin n → Bool,
          (if x i = true then r' i t else -r' i t) *
            (∏ j ∈ Finset.univ.erase i, if x j = true then r j t else 1 - r j t) *
            boolReal f x =
        r' i t * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false),
          (∏ j ∈ Finset.univ.erase i, if x j = true then r j t else 1 - r j t) *
            (boolReal f (Function.update x i true) - boolReal f (Function.update x i false)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i = true)]
      have hT : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
            (if x i = true then r' i t else -r' i t) *
              (∏ j ∈ Finset.univ.erase i, if x j = true then r j t else 1 - r j t) *
              boolReal f x =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false),
            r' i t * (∏ j ∈ Finset.univ.erase i, if x j = true then r j t else 1 - r j t) *
              boolReal f (Function.update x i true) := by
        refine Finset.sum_bij (fun x _ => Function.update x i false) ?_ ?_ ?_ ?_
        · intro x _; simp
        · intro x₁ h1 x₂ h2 heq
          ext j; by_cases hj : j = i
          · subst hj; rw [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
          · have := congrFun heq j; simpa [hj] using this
        · intro y hy
          refine ⟨Function.update y i true, by simp, ?_⟩
          ext j; by_cases hj : j = i
          · subst hj; simp [(Finset.mem_filter.1 hy).2]
          · simp [hj]
        · intro x hx
          have hxi : x i = true := (Finset.mem_filter.1 hx).2
          have hup : Function.update (Function.update x i false) i true = x := by
            ext j; by_cases hj : j = i
            · subst hj; simp [hxi]
            · simp [hj]
          simp only [hxi, ↓reduceIte]
          rw [(hpair x).2, hup]
      have hF : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ x i = true),
            (if x i = true then r' i t else -r' i t) *
              (∏ j ∈ Finset.univ.erase i, if x j = true then r j t else 1 - r j t) *
              boolReal f x =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false),
            (-r' i t) * (∏ j ∈ Finset.univ.erase i, if x j = true then r j t else 1 - r j t) *
              boolReal f (Function.update x i false) := by
        refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
        have hxi : x i = false := (Finset.mem_filter.1 hx).2
        have hup : Function.update x i false = x := Function.update_eq_self_iff.2 hxi.symm
        simp only [hxi, Bool.false_eq_true, ↓reduceIte, hup]
      rw [hT, hF, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hRHS : prodAverage (fun j => r j t)
          (fun x => boolReal f (Function.update x i true) -
            boolReal f (Function.update x i false)) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false),
          (∏ j ∈ Finset.univ.erase i, if x j = true then r j t else 1 - r j t) *
            (boolReal f (Function.update x i true) - boolReal f (Function.update x i false)) := by
      simp only [prodAverage_eq_sum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i = true)]
      have hT : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
            prodWeight (fun j => r j t) x *
              (boolReal f (Function.update x i true) - boolReal f (Function.update x i false)) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false),
            r i t * (∏ j ∈ Finset.univ.erase i, if x j = true then r j t else 1 - r j t) *
              (boolReal f (Function.update x i true) - boolReal f (Function.update x i false)) := by
        refine Finset.sum_bij (fun x _ => Function.update x i false) ?_ ?_ ?_ ?_
        · intro x _; simp
        · intro x₁ h1 x₂ h2 heq
          ext j; by_cases hj : j = i
          · subst hj; rw [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
          · have := congrFun heq j; simpa [hj] using this
        · intro y hy
          refine ⟨Function.update y i true, by simp, ?_⟩
          ext j; by_cases hj : j = i
          · subst hj; simp [(Finset.mem_filter.1 hy).2]
          · simp [hj]
        · intro x hx
          have hxi : x i = true := (Finset.mem_filter.1 hx).2
          rw [prodWeight_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), (hpair x).2]
          simp only [hxi, ↓reduceIte, Function.update_idem]
      have hF : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ x i = true),
            prodWeight (fun j => r j t) x *
              (boolReal f (Function.update x i true) - boolReal f (Function.update x i false)) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false),
            (1 - r i t) * (∏ j ∈ Finset.univ.erase i, if x j = true then r j t else 1 - r j t) *
              (boolReal f (Function.update x i true) - boolReal f (Function.update x i false)) := by
        refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
        have hxi : x i = false := (Finset.mem_filter.1 hx).2
        rw [prodWeight_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [hxi, Bool.false_eq_true, ↓reduceIte]
      rw [hT, hF, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hLHS, hRHS]
  rw [hderiv_sum] at hsum
  exact hsum

/-- **Lemma D.1** (`appendix/s.unate.tex:11-56`): partial derivatives and smoothness of
`(p, q) ↦ E_{p, q}[f]` for any unate Boolean function `f`. -/
theorem unate_partial_deriv {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsUnate f) (p q : ℝ) :
    HasDerivAt (fun t => unateExpect f t q) (∑ i ∈ domUp f, unateInfluence f p q i) p ∧
    HasDerivAt (fun t => unateExpect f p t) (-(∑ i ∈ domDown f, unateInfluence f p q i)) q ∧
    ContDiff ℝ ⊤ (fun z : ℝ × ℝ => unateExpect f z.1 z.2) := by
  have hup_eq (i : Fin n) (hi : i ∈ domUp f) :
      prodAverage (unateParam f p q)
          (fun x => boolReal f (Function.update x i true) -
            boolReal f (Function.update x i false)) = unateInfluence f p q i := by
    have hinc := mem_domUp_iff.1 hi
    simp only [prodAverage_eq_sum, unateInfluence, influence_eq_distExpect, distExpect_eq_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    have hle := hinc x
    cases hxi : x i
    · have h0 : Function.update x i false = x := Function.update_eq_self_iff.2 hxi.symm
      have h1 : flipBit x i = Function.update x i true := by simp [flipBit_eq_update, hxi]
      rw [h0] at hle ⊢; rw [h1]
      cases hA : f x <;> cases hB : f (Function.update x i true) <;>
        simp only [boolReal_eq_bitVal, bitVal, hA, hB] at hle ⊢
      · norm_num
      · norm_num
      · exact absurd hle (by decide)
      · norm_num
    · have h1 : Function.update x i true = x := Function.update_eq_self_iff.2 hxi.symm
      have h0 : flipBit x i = Function.update x i false := by simp [flipBit_eq_update, hxi]
      rw [h1] at hle ⊢; rw [h0]
      cases hA : f x <;> cases hB : f (Function.update x i false) <;>
        simp only [boolReal_eq_bitVal, bitVal, hA, hB] at hle ⊢
      · norm_num
      · exact absurd hle (by decide)
      · norm_num
      · norm_num
  have hdn_eq (i : Fin n) (hi : i ∈ domDown f) :
      prodAverage (unateParam f p q)
          (fun x => boolReal f (Function.update x i true) -
            boolReal f (Function.update x i false)) = -unateInfluence f p q i := by
    have hdec := mem_domDown_iff.1 hi
    simp only [prodAverage_eq_sum, unateInfluence, influence_eq_distExpect, distExpect_eq_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_neg]; congr 1
    have hle := hdec x
    cases hxi : x i
    · have h0 : Function.update x i false = x := Function.update_eq_self_iff.2 hxi.symm
      have h1 : flipBit x i = Function.update x i true := by simp [flipBit_eq_update, hxi]
      rw [h0] at hle ⊢; rw [h1]
      cases hA : f x <;> cases hB : f (Function.update x i true) <;>
        simp only [boolReal_eq_bitVal, bitVal, hA, hB] at hle ⊢
      · norm_num
      · exact absurd hle (by decide)
      · norm_num
      · norm_num
    · have h1 : Function.update x i true = x := Function.update_eq_self_iff.2 hxi.symm
      have h0 : flipBit x i = Function.update x i false := by simp [flipBit_eq_update, hxi]
      rw [h1] at hle ⊢; rw [h0]
      cases hA : f x <;> cases hB : f (Function.update x i false) <;>
        simp only [boolReal_eq_bitVal, bitVal, hA, hB] at hle ⊢
      · norm_num
      · norm_num
      · exact absurd hle (by decide)
      · norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h := hasDerivAt_prodAverage (fun i t => unateParam f t q i)
      (fun i _ => if i ∈ domUp f then 1 else 0) p
      (fun i => by
        dsimp only [unateParam]; split_ifs
        · exact hasDerivAt_id p
        · exact hasDerivAt_const p q) f
    have hEq : (∑ i : Fin n, (if i ∈ domUp f then (1 : ℝ) else 0) *
          prodAverage (fun j => unateParam f p q j)
            (fun x => boolReal f (Function.update x i true) -
              boolReal f (Function.update x i false))) =
        ∑ i ∈ domUp f, unateInfluence f p q i := by
      have hterm (i : Fin n) :
          (if i ∈ domUp f then (1 : ℝ) else 0) *
            prodAverage (fun j => unateParam f p q j)
              (fun x => boolReal f (Function.update x i true) -
                boolReal f (Function.update x i false)) =
          if i ∈ domUp f then unateInfluence f p q i else 0 := by
        by_cases hi : i ∈ domUp f
        · simp only [hi, ↓reduceIte, one_mul]; exact hup_eq i hi
        · simp only [hi, ↓reduceIte, zero_mul]
      simp_rw [hterm, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp
    rw [hEq] at h; exact h
  · have h := hasDerivAt_prodAverage (fun i t => unateParam f p t i)
      (fun i _ => if i ∈ domUp f then 0 else 1) q
      (fun i => by
        dsimp only [unateParam]; split_ifs
        · exact hasDerivAt_const q p
        · exact hasDerivAt_id q) f
    have hzero_both : ∀ i ∈ domDown f, i ∈ domUp f → unateInfluence f p q i = 0 :=
      fun i hdn hup => by
      have hne := (mem_domUp_inter_domDown_iff f i).1 (Finset.mem_inter.2 ⟨hup, hdn⟩)
      simp only [unateInfluence, influence_eq_distExpect, distExpect_eq_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      have heq : f x = f (flipBit x i) := by
        by_contra hne'; exact hne ⟨x, !x i, hne'⟩
      simp only [boolReal_eq_bitVal, heq, sub_self, zero_pow two_ne_zero, mul_zero]
    have hsum_dn : ∑ i ∈ domDown f, unateInfluence f p q i =
        ∑ i with i ∉ domUp f, unateInfluence f p q i := by
      have hsub : Finset.univ.filter (fun i : Fin n => i ∉ domUp f) ⊆ domDown f := by
        intro i hi
        have hnot : i ∉ domUp f := (Finset.mem_filter.1 hi).2
        rcases hf i with hup | hdn
        · exact absurd (mem_domUp_iff.2 hup) hnot
        · exact mem_domDown_iff.2 hdn
      symm
      refine Finset.sum_subset hsub fun i hi hnot => ?_
      have hup : i ∈ domUp f := by simpa [Finset.mem_filter] using hnot
      exact hzero_both i hi hup
    have hEq : (∑ i : Fin n, (if i ∈ domUp f then (0 : ℝ) else 1) *
          prodAverage (fun j => unateParam f p q j)
            (fun x => boolReal f (Function.update x i true) -
              boolReal f (Function.update x i false))) =
        -(∑ i ∈ domDown f, unateInfluence f p q i) := by
      rw [hsum_dn, ← Finset.sum_neg_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ domUp f
      · simp [hi]
      · have hdn : i ∈ domDown f := by
          rcases hf i with hup | hdn
          · exact absurd (mem_domUp_iff.2 hup) hi
          · exact mem_domDown_iff.2 hdn
        simp only [hi, ↓reduceIte, one_mul]
        exact hdn_eq i hdn
    rw [hEq] at h; exact h
  · simp only [unateExpect, prodAverage_eq_sum, prodWeight_eq_prod]
    refine ContDiff.sum fun x _ => ContDiff.mul ?_ contDiff_const
    refine contDiff_prod (t := Finset.univ) fun i _ => ?_
    dsimp only [unateParam]
    by_cases hi : i ∈ domUp f <;> cases x i
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]; fun_prop
    · simp only [hi, ↓reduceIte]; fun_prop
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]; fun_prop
    · simp only [hi, ↓reduceIte]; fun_prop

/-- **Corollary D.1a** (`appendix/s.unate.tex:59-64`): for unate `f`, `E_{p, q}[f]` is increasing
in `p ∈ [0, 1]` and decreasing in `q ∈ [0, 1]`. -/
theorem unateExpect_mono {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsUnate f)
    {p p' q q' : ℝ} (hp0 : 0 ≤ p) (hpp' : p ≤ p') (hp'1 : p' ≤ 1)
    (hq'0 : 0 ≤ q') (hq'q : q' ≤ q) (hq1 : q ≤ 1) :
    unateExpect f p q ≤ unateExpect f p' q' := by
  have hstep1 : unateExpect f p q ≤ unateExpect f p' q := by
    have hmono : MonotoneOn (fun t => unateExpect f t q) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact (continuous_iff_continuousAt.2
          fun t => (unate_partial_deriv hf t q).1.continuousAt).continuousOn
      · exact fun t _ => (unate_partial_deriv hf t q).1.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(unate_partial_deriv hf t q).1.deriv]
        have htI : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
        exact Finset.sum_nonneg fun i _ =>
          influence_nonneg (prodWeight_nonneg
            (fun j => by dsimp [unateParam]; split_ifs <;> linarith [htI.1])
            (fun j => by dsimp [unateParam]; split_ifs <;> linarith [htI.2])) _ i
    exact hmono ⟨hp0, hpp'.trans hp'1⟩ ⟨hp0.trans hpp', hp'1⟩ hpp'
  have hstep2 : unateExpect f p' q ≤ unateExpect f p' q' := by
    have hanti : AntitoneOn (fun t => unateExpect f p' t) (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
      · exact (continuous_iff_continuousAt.2
          fun t => (unate_partial_deriv hf p' t).2.1.continuousAt).continuousOn
      · exact fun t _ => (unate_partial_deriv hf p' t).2.1.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(unate_partial_deriv hf p' t).2.1.deriv]
        have htI : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
        exact neg_nonpos.2 (Finset.sum_nonneg fun i _ =>
          influence_nonneg (prodWeight_nonneg
            (fun j => by dsimp [unateParam]; split_ifs <;> linarith [htI.1])
            (fun j => by dsimp [unateParam]; split_ifs <;> linarith [htI.2])) _ i)
    exact hanti ⟨hq'0, hq'q.trans hq1⟩ ⟨hq'0.trans hq'q, hq1⟩ hq'q
  exact hstep1.trans hstep2

/-- **Claim inside Lemma D.2** (`appendix/s.unate.tex:83-100`): for any idempotent unate `f` and
`(p, q) ∈ (0, 1) × [0, 1]`, `∂E_{p, q}[f] / ∂p > 0`. -/
theorem unateExpect_deriv_p_pos {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsUnate f)
    (hid : IsIdempotent f) {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 < ∑ i ∈ domUp f, unateInfluence f p q i := by
  -- Define `x₀`: `false` on `domUp f` (or when `q = 0`), `true` on `(domUp f)ᶜ` when `q > 0`.
  let x₀ : Fin n → Bool := fun i => if i ∈ domUp f then false else decide (0 < q)
  have hx0_wt (S : Finset (Fin n)) (hS : S ⊆ domUp f) :
      0 < prodWeight (unateParam f p q) (fun i => if i ∈ S then true else x₀ i) := by
    refine Finset.prod_pos fun i _ => ?_
    dsimp only [unateParam, x₀]
    by_cases hi : i ∈ domUp f
    · simp only [hi, ↓reduceIte]; split_ifs <;> linarith
    · have hiS : i ∉ S := fun h => hi (hS h)
      simp only [hi, hiS, ↓reduceIte]
      by_cases hq : 0 < q
      · simp [hq]
      · have hqeq : q = 0 := le_antisymm (not_lt.1 hq) hq0
        simp [hqeq]
  -- Check `f x₀ = false` (since `x₀ ≤ 0^n` on `domUp` and `x₀ ≥ 0^n` on `domDown`!)
  -- Wait: on `domUp`, `x₀ i = false = 0`; on `(domUp f)ᶜ ⊆ domDown`, `x₀ i ≥ 0` decreases `f`!
  -- So `f x₀ ≤ f (fun _ => false) = false`!
  have hf_x0 : f x₀ = false := by
    have hstep : ∀ (K : Finset (Fin n)), K ⊆ (domUp f)ᶜ →
        f (fun i => if i ∈ K then decide (0 < q) else false) = false := by
      intro K
      induction K using Finset.induction_on with
      | empty => intro _; simpa using hid false
      | insert a K ha ih =>
        intro hK
        have ha_notup : a ∉ domUp f := Finset.mem_compl.1 (hK (Finset.mem_insert_self a K))
        have ha_dn : ∀ y, f (Function.update y a true) ≤ f (Function.update y a false) := by
          rcases hf a with hup | hdn
          · exact absurd (mem_domUp_iff.2 hup) ha_notup
          · exact hdn
        have hprev := ih (Finset.Subset.trans (Finset.subset_insert a K) hK)
        let y : Fin n → Bool := fun i => if i ∈ K then decide (0 < q) else false
        have hle : f (fun i => if i ∈ insert a K then decide (0 < q) else false) ≤ f y := by
          by_cases hq : 0 < q
          · have heq1 : (fun i => if i ∈ insert a K then decide (0 < q) else false) =
                Function.update y a true := by
              ext i; by_cases hia : i = a
              · subst hia; simp [hq]
              · simp [hia, y]
            have heq0 : y = Function.update y a false := by
              ext i; by_cases hia : i = a
              · subst hia; simp [y, ha]
              · simp [hia]
            rw [heq1]; conv_rhs => rw [heq0]
            exact ha_dn y
          · have heq : (fun i => if i ∈ insert a K then decide (0 < q) else false) = y := by
              ext i; by_cases hia : i = a
              · subst hia; simp [hq, y, ha]
              · simp [hia, y]
            rw [heq]
        rw [hprev] at hle; exact Bool.eq_false_of_le_false hle
    have hx0_eq : x₀ = fun i => if i ∈ (domUp f)ᶜ then decide (0 < q) else false := by
      ext i; by_cases hi : i ∈ domUp f <;> simp [x₀, hi]
    rw [hx0_eq]; exact hstep _ (Finset.Subset.refl _)
  -- Symmetrically `f (fun i => if i ∈ domUp f then true else x₀ i) = true`!
  have hf_x1 : f (fun i => if i ∈ domUp f then true else x₀ i) = true := by
    let z : Fin n → Bool := fun i => if i ∈ domUp f then true else x₀ i
    -- Note `z i = true` on `domUp f`, and `z i ≤ true` on `(domUp f)ᶜ ⊆ domDown f`!
    -- So flipping `(domUp f)ᶜ` from `true` down to `z i` can only INCREASE `f` from `f(1^n) =
    -- true`!
    have hstep : ∀ (K : Finset (Fin n)), K ⊆ (domUp f)ᶜ →
        f (fun i => if i ∈ K then z i else true) = true := by
      intro K
      induction K using Finset.induction_on with
      | empty => intro _; simpa using hid true
      | insert a K ha ih =>
        intro hK
        have ha_notup : a ∉ domUp f := Finset.mem_compl.1 (hK (Finset.mem_insert_self a K))
        have ha_dn : ∀ y, f (Function.update y a true) ≤ f (Function.update y a false) := by
          rcases hf a with hup | hdn
          · exact absurd (mem_domUp_iff.2 hup) ha_notup
          · exact hdn
        have hprev := ih (Finset.Subset.trans (Finset.subset_insert a K) hK)
        let y : Fin n → Bool := fun i => if i ∈ K then z i else true
        have hle : f y ≤ f (fun i => if i ∈ insert a K then z i else true) := by
          cases hza : z a
          · have heq0 : (fun i => if i ∈ insert a K then z i else true) =
                Function.update y a false := by
              ext i; by_cases hia : i = a
              · subst hia; simp [hza]
              · simp [hia, y]
            have heq1 : y = Function.update y a true := by
              ext i; by_cases hia : i = a
              · subst hia; simp [y, ha]
              · simp [hia]
            rw [heq0]; conv_lhs => rw [heq1]
            exact ha_dn y
          · have heq : (fun i => if i ∈ insert a K then z i else true) = y := by
              ext i; by_cases hia : i = a
              · subst hia; simp [hza, y, ha]
              · simp [hia, y]
            rw [heq]
        rw [hprev] at hle; exact Bool.eq_true_of_true_le hle
    have hz_eq : z = fun i => if i ∈ (domUp f)ᶜ then z i else true := by
      ext i; by_cases hi : i ∈ domUp f <;> simp [z, hi]
    change f z = true
    rw [hz_eq]; exact hstep _ (Finset.Subset.refl _)
  -- Walk `S ⊆ domUp f` from `∅` (`f = false`) to `domUp f` (`f = true`) to find a pivotal edge!
  have hex_step : ∀ (K : Finset (Fin n)), K ⊆ domUp f →
      ∀ (S : Finset (Fin n)), S ⊆ domUp f →
        f (fun i => if i ∈ S then true else x₀ i) = false →
        f (fun i => if i ∈ S ∪ K then true else x₀ i) = true →
        ∃ j ∈ domUp f, ∃ T : Finset (Fin n), T ⊆ domUp f ∧
          f (fun i => if i ∈ T then true else x₀ i) = false ∧
          f (Function.update (fun i => if i ∈ T then true else x₀ i) j true) = true := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      intro _ S _ h0 h1; simp only [Finset.union_empty] at h1
      rw [h0] at h1; exact absurd h1 Bool.false_ne_true
    | insert a K ha ih =>
      intro hK S hS h0 h1
      have ha_up : a ∈ domUp f := hK (Finset.mem_insert_self a K)
      let y : Fin n → Bool := fun i => if i ∈ S then true else x₀ i
      by_cases hfa : f (Function.update y a true) = true
      · exact ⟨a, ha_up, S, hS, h0, hfa⟩
      · have hfa0 : f (Function.update y a true) = false := Bool.eq_false_iff.2 hfa
        have heq_y : Function.update y a true = fun i => if i ∈ insert a S then true else x₀ i := by
          ext i; by_cases hia : i = a <;> simp [y, hia]
        rw [heq_y] at hfa0
        have hun : insert a S ∪ K = S ∪ insert a K := by ext i; simp [or_comm]
        rw [← hun] at h1
        exact ih (Finset.Subset.trans (Finset.subset_insert a K) hK) (insert a S)
          (Finset.insert_subset ha_up hS) hfa0 h1
  obtain ⟨j, hj_up, T, hT, hT0, hT1⟩ :=
    hex_step (domUp f) (Finset.Subset.refl _) ∅ (Finset.empty_subset _) (by simpa using hf_x0)
      (by simpa using hf_x1)
  -- `y_T` witnesses `unateInfluence f p q j > 0`!
  let y_T : Fin n → Bool := fun i => if i ∈ T then true else x₀ i
  have hjT : j ∉ T := by
    intro hj; have heq : Function.update y_T j true = y_T := by
      ext i; by_cases h : i = j
      · subst h; simp [y_T, hj]
      · simp [h]
    rw [heq, hT0] at hT1; exact Bool.false_ne_true hT1
  have hyTj : y_T j = false := by simp [y_T, hjT, x₀, hj_up]
  have hflip : flipBit y_T j = Function.update y_T j true := by simp [flipBit_eq_update, hyTj]
  have hinf_pos : 0 < unateInfluence f p q j := by
    have hle := Finset.single_le_sum
      (f := fun x : Fin n → Bool =>
        prodWeight (unateParam f p q) x * (boolReal f x - boolReal f (flipBit x j)) ^ 2)
      (fun x _ => mul_nonneg (prodWeight_nonneg
        (fun i => by dsimp [unateParam]; split_ifs <;> linarith)
        (fun i => by dsimp [unateParam]; split_ifs <;> linarith) x) (sq_nonneg _))
      (Finset.mem_univ y_T)
    have hterm : prodWeight (unateParam f p q) y_T *
        (boolReal f y_T - boolReal f (flipBit y_T j)) ^ 2 = prodWeight (unateParam f p q) y_T := by
      rw [hflip]; simp only [boolReal_eq_bitVal, y_T, hT0, hT1, bitVal]; norm_num
    rw [hterm] at hle
    exact lt_of_lt_of_le (hx0_wt T hT) hle
  have hsum_ge := Finset.single_le_sum (f := fun i => unateInfluence f p q i)
    (fun i _ => influence_nonneg (prodWeight_nonneg
      (fun r => by dsimp [unateParam]; split_ifs <;> linarith)
      (fun r => by dsimp [unateParam]; split_ifs <;> linarith)) _ i) hj_up
  exact lt_of_lt_of_le hinf_pos hsum_ge

/-- Strict monotonicity of `p ↦ E_{p, q}[f]` on `[0, 1]` for idempotent unate `f`. -/
theorem unateExpect_strictMono_p {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : IsUnate f)
    (hid : IsIdempotent f) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    StrictMonoOn (fun p => unateExpect f p q) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
  · exact (continuous_iff_continuousAt.2
      fun t => (unate_partial_deriv hf t q).1.continuousAt).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    rw [(unate_partial_deriv hf t q).1.deriv]
    exact unateExpect_deriv_p_pos hf hid ht.1 ht.2 hq0 hq1


end Papers.arxiv_2604_22742
