module

/- Source paper attribution (adapted work):
   Adapted from: Lea Trogni, Gabriele Cecilia, and Alberto Momigliano,
   "Barbed Similarity for the pi-Calculus in Beluga: A Case Study in Coinductive Reasoning",
   arXiv:2607.12652 (v1), https://arxiv.org/abs/2607.12652v1, EPTCS 448, 2026, pp. 1-17,
   DOI: 10.4204/EPTCS.448.1.
   Copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Raw $\pi$-Calculus Syntax, Nominal $\alpha$-Equivalence, and Substitutions (`arXiv:2607.12652v1`)

This module formalizes countably infinite channel names (`Name := ℕ`), raw syntax (`RawProc`),
name permutations (`RawProc.perm`, `RawProc.swap`), nominal $\alpha$-equivalence
(`RawProc.AlphaEq`, `RawProc.alphaSetoid`), and finite-support simultaneous substitutions (`Subst`)
for the replication-extended $\pi$-calculus studied in Trogni, Cecilia, and Momigliano
(*Barbed Similarity for the $\pi$-Calculus in Beluga: A Case Study in Coinductive Reasoning*,
`arXiv:2607.12652v1`, Sections 2.1 and 4).

## Main declarations

- `PiCalculus.Name`, `PiCalculus.freshName`, `PiCalculus.freshName_notMem`: channel names and
  computable fresh-name generation avoiding any finite set of names.
- `PiCalculus.RawProc`, `PiCalculus.RawProc.size`, `PiCalculus.RawProc.freeNames`,
  `PiCalculus.RawProc.boundNames`, `PiCalculus.RawProc.perm`, `PiCalculus.RawProc.swap`:
  raw $\pi$-calculus processes and equivariant permutation actions.
- `PiCalculus.RawProc.AlphaEq`, `PiCalculus.RawProc.alphaSetoid`: nominal $\alpha$-equivalence,
  equivariance, free-name preservation, and fresh-witness renaming lemmas.
- `PiCalculus.Subst`, `PiCalculus.Subst.id`, `PiCalculus.Subst.comp`, `PiCalculus.Subst.single`,
  `PiCalculus.Subst.update`, `PiCalculus.Subst.ofSwap`, `PiCalculus.Subst.support`:
  finite-support simultaneous name substitutions.

## Source correspondence

Corresponds to `sections/pi.tex` (Section 2.1, `fig:proc`) and
`sections/context_lemma.tex` (Section 4, simultaneous
substitutions).
-/

public section

namespace Papers.arxiv_2607_12652.PiCalculus

/-- Countably infinite type of $\pi$-calculus channel names. -/
abbrev Name : Type := ℕ

/-- A canonical name strictly avoiding every element of a finite set `s : Finset Name`. -/
@[expose] def freshName (s : Finset Name) : Name :=
  s.sup id + 1

lemma freshName_def (s : Finset Name) : freshName s = s.sup id + 1 := rfl

lemma freshName_notMem (s : Finset Name) : freshName s ∉ s := by
  intro hmem
  have hle : freshName s ≤ s.sup id := Finset.le_sup (f := id) hmem
  rw [freshName_def] at hle
  exact Nat.not_succ_le_self _ hle

lemma exists_freshName (s : Finset Name) : ∃ z : Name, z ∉ s :=
  ⟨freshName s, freshName_notMem s⟩

/-- Raw $\pi$-calculus process terms prior to quotienting by $\alpha$-equivalence:
`zero` ($\mathbf{0}$), `inp x y P` ($x(y).P$), `out x y P` ($\bar{x}y.P$),
`par P Q` ($P \mid Q$), `res x P` ($(\nu x)P$), and `rep P` ($!P$). -/
inductive RawProc : Type where
  | zero : RawProc
  | inp : Name → Name → RawProc → RawProc
  | out : Name → Name → RawProc → RawProc
  | par : RawProc → RawProc → RawProc
  | res : Name → RawProc → RawProc
  | rep : RawProc → RawProc
  deriving DecidableEq

namespace RawProc

/-- Default raw process (`zero`). -/
instance : Inhabited RawProc := ⟨.zero⟩

/-- Raw processes contain distinct inhabitants (`zero` and `rep zero`). -/
instance : Nontrivial RawProc := ⟨⟨.zero, .rep .zero, by decide⟩⟩

/-- Structural AST size of a raw process, preserved under permutations and $\alpha$-equivalence. -/
@[expose, simp]
def size : RawProc → ℕ
  | .zero => 1
  | .inp _ _ P => P.size + 1
  | .out _ _ P => P.size + 1
  | .par P Q => P.size + Q.size + 1
  | .res _ P => P.size + 1
  | .rep P => P.size + 1

lemma size_pos (P : RawProc) : 0 < P.size := by
  cases P <;> simp

/-- Finite set of free names occurring in a raw process (`fn(P)`). -/
@[expose, simp]
def freeNames : RawProc → Finset Name
  | .zero => ∅
  | .inp x y P => insert x (P.freeNames.erase y)
  | .out x y P => {x, y} ∪ P.freeNames
  | .par P Q => P.freeNames ∪ Q.freeNames
  | .res x P => P.freeNames.erase x
  | .rep P => P.freeNames

lemma freeNames_zero : RawProc.zero.freeNames = ∅ := rfl

lemma freeNames_inp (x y : Name) (P : RawProc) :
    (RawProc.inp x y P).freeNames = insert x (P.freeNames.erase y) := rfl

lemma freeNames_out (x y : Name) (P : RawProc) :
    (RawProc.out x y P).freeNames = {x, y} ∪ P.freeNames := rfl

lemma freeNames_par (P Q : RawProc) :
    (RawProc.par P Q).freeNames = P.freeNames ∪ Q.freeNames := rfl

lemma freeNames_res (x : Name) (P : RawProc) :
    (RawProc.res x P).freeNames = P.freeNames.erase x := rfl

lemma freeNames_rep (P : RawProc) : (RawProc.rep P).freeNames = P.freeNames := rfl

/-- Finite set of bound names occurring in a raw process (`bn(P)`). -/
@[expose, simp]
def boundNames : RawProc → Finset Name
  | .zero => ∅
  | .inp _ y P => insert y P.boundNames
  | .out _ _ P => P.boundNames
  | .par P Q => P.boundNames ∪ Q.boundNames
  | .res x P => insert x P.boundNames
  | .rep P => P.boundNames

/-- All names (free or bound) occurring in a raw process. -/
@[expose] def allNames (P : RawProc) : Finset Name :=
  P.freeNames ∪ P.boundNames

lemma allNames_def (P : RawProc) : P.allNames = P.freeNames ∪ P.boundNames := rfl

/-- Equivariant action of a name permutation `π : Equiv.Perm Name` on raw processes. -/
@[expose, simp]
def perm (π : Equiv.Perm Name) : RawProc → RawProc
  | .zero => .zero
  | .inp x y P => .inp (π x) (π y) (P.perm π)
  | .out x y P => .out (π x) (π y) (P.perm π)
  | .par P Q => .par (P.perm π) (Q.perm π)
  | .res x P => .res (π x) (P.perm π)
  | .rep P => .rep (P.perm π)

/-- Swapping two names `a` and `b` everywhere in a raw process. -/
@[expose] def swap (a b : Name) (P : RawProc) : RawProc :=
  P.perm (Equiv.swap a b)

lemma swap_def (a b : Name) (P : RawProc) : P.swap a b = P.perm (Equiv.swap a b) := rfl

@[simp]
lemma swap_zero (a b : Name) : RawProc.zero.swap a b = .zero := rfl

@[simp]
lemma swap_inp (a b x y : Name) (P : RawProc) :
    (RawProc.inp x y P).swap a b = .inp (Equiv.swap a b x) (Equiv.swap a b y) (P.swap a b) := rfl

@[simp]
lemma swap_out (a b x y : Name) (P : RawProc) :
    (RawProc.out x y P).swap a b = .out (Equiv.swap a b x) (Equiv.swap a b y) (P.swap a b) := rfl

@[simp]
lemma swap_par (a b : Name) (P Q : RawProc) :
    (RawProc.par P Q).swap a b = .par (P.swap a b) (Q.swap a b) := rfl

@[simp]
lemma swap_res (a b x : Name) (P : RawProc) :
    (RawProc.res x P).swap a b = .res (Equiv.swap a b x) (P.swap a b) := rfl

@[simp]
lemma swap_rep (a b : Name) (P : RawProc) :
    (RawProc.rep P).swap a b = .rep (P.swap a b) := rfl

@[simp]
lemma perm_one (P : RawProc) : P.perm 1 = P := by
  induction P <;> simp [*]

@[simp]
lemma perm_mul (π₁ π₂ : Equiv.Perm Name) (P : RawProc) :
    P.perm (π₁ * π₂) = (P.perm π₂).perm π₁ := by
  induction P <;> simp [*]

@[simp]
lemma perm_inv_perm (π : Equiv.Perm Name) (P : RawProc) :
    (P.perm π).perm π⁻¹ = P := by
  rw [← perm_mul, inv_mul_cancel, perm_one]

@[simp]
lemma perm_perm_inv (π : Equiv.Perm Name) (P : RawProc) :
    (P.perm π⁻¹).perm π = P := by
  rw [← perm_mul, mul_inv_cancel, perm_one]

@[simp]
lemma swap_self (a : Name) (P : RawProc) : P.swap a a = P := by
  rw [swap_def, Equiv.swap_self, ← Equiv.Perm.one_def, perm_one]

lemma swap_comm (a b : Name) (P : RawProc) : P.swap a b = P.swap b a := by
  simp [swap_def, Equiv.swap_comm]

@[simp]
lemma swap_swap (a b : Name) (P : RawProc) : (P.swap a b).swap a b = P := by
  simp [swap_def, ← perm_mul]

lemma perm_swap_comm (π : Equiv.Perm Name) (a b : Name) (P : RawProc) :
    (P.swap a b).perm π = (P.perm π).swap (π a) (π b) := by
  simp only [swap_def, ← perm_mul]
  congr 1
  rw [Equiv.swap_apply_apply]
  ext z
  simp

@[simp]
lemma size_perm (π : Equiv.Perm Name) (P : RawProc) : (P.perm π).size = P.size := by
  induction P <;> simp [*]

@[simp]
lemma size_swap (a b : Name) (P : RawProc) : (P.swap a b).size = P.size :=
  size_perm _ P

lemma mem_freeNames_perm {π : Equiv.Perm Name} {P : RawProc} {z : Name} :
    z ∈ (P.perm π).freeNames ↔ π⁻¹ z ∈ P.freeNames := by
  induction P with
  | zero => simp
  | inp x y P ih =>
      simp only [perm, freeNames, Finset.mem_insert, Finset.mem_erase, ne_eq, ih]
      constructor
      · rintro (rfl | ⟨hne, hmem⟩)
        · left; simp
        · right; exact ⟨fun h ↦ hne (π.symm_apply_eq.mp h), hmem⟩
      · rintro (h | ⟨hne, hmem⟩)
        · left; exact ((Equiv.eq_symm_apply π).mp h.symm).symm
        · right; exact ⟨fun h' ↦ hne (by simpa using congrArg (⇑π⁻¹) h'), hmem⟩
  | out x y P ih =>
      simp only [perm, freeNames, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, ih]
      constructor
      · rintro ((rfl | rfl) | h)
        · left; left; simp
        · left; right; simp
        · right; exact h
      · rintro ((h | h) | h)
        · left; left; exact ((Equiv.eq_symm_apply π).mp h.symm).symm
        · left; right; exact ((Equiv.eq_symm_apply π).mp h.symm).symm
        · right; exact h
  | par P Q ihP ihQ =>
      simp [ihP, ihQ]
  | res x P ih =>
      simp only [perm, freeNames, Finset.mem_erase, ne_eq, ih]
      exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun h' ↦ hne (π.symm_apply_eq.mp h'), h⟩,
        fun ⟨hne, h⟩ ↦ ⟨fun h' ↦ hne (by simpa using congrArg (⇑π⁻¹) h'), h⟩⟩
  | rep P ih =>
      simp [ih]

lemma apply_mem_freeNames_perm {π : Equiv.Perm Name} {P : RawProc} {z : Name} :
    π z ∈ (P.perm π).freeNames ↔ z ∈ P.freeNames := by
  simp [mem_freeNames_perm]

@[simp]
lemma mem_freeNames_swap {a b : Name} {P : RawProc} {z : Name} :
    z ∈ (P.swap a b).freeNames ↔ Equiv.swap a b z ∈ P.freeNames := by
  simpa [swap_def] using (mem_freeNames_perm (π := Equiv.swap a b) (P := P) (z := z))

/-- Nominal $\alpha$-equivalence on raw $\pi$-calculus processes (`AlphaEq`). -/
inductive AlphaEq : RawProc → RawProc → Prop where
  | zero : AlphaEq .zero .zero
  | inp {x y₁ y₂ : Name} {P₁ P₂ : RawProc} {z : Name}
      (hz₁ : z ∉ P₁.freeNames.erase y₁) (hz₂ : z ∉ P₂.freeNames.erase y₂)
      (h : AlphaEq (P₁.swap y₁ z) (P₂.swap y₂ z)) :
      AlphaEq (.inp x y₁ P₁) (.inp x y₂ P₂)
  | out {x y : Name} {P₁ P₂ : RawProc} (h : AlphaEq P₁ P₂) :
      AlphaEq (.out x y P₁) (.out x y P₂)
  | par {P₁ P₂ Q₁ Q₂ : RawProc} (hP : AlphaEq P₁ P₂) (hQ : AlphaEq Q₁ Q₂) :
      AlphaEq (.par P₁ Q₁) (.par P₂ Q₂)
  | res {y₁ y₂ : Name} {P₁ P₂ : RawProc} {z : Name}
      (hz₁ : z ∉ P₁.freeNames.erase y₁) (hz₂ : z ∉ P₂.freeNames.erase y₂)
      (h : AlphaEq (P₁.swap y₁ z) (P₂.swap y₂ z)) :
      AlphaEq (.res y₁ P₁) (.res y₂ P₂)
  | rep {P₁ P₂ : RawProc} (h : AlphaEq P₁ P₂) :
      AlphaEq (.rep P₁) (.rep P₂)

lemma AlphaEq.size_eq {P Q : RawProc} (h : AlphaEq P Q) : P.size = Q.size := by
  induction h <;> simp_all

lemma AlphaEq.perm {P Q : RawProc} (π : Equiv.Perm Name) (h : AlphaEq P Q) :
    AlphaEq (P.perm π) (Q.perm π) := by
  induction h generalizing π with
  | zero => exact .zero
  | @inp x y₁ y₂ P₁ P₂ z hz₁ hz₂ _ ih =>
      refine .inp (z := π z) ?_ ?_ ?_
      · simp only [Finset.mem_erase, ne_eq, mem_freeNames_perm, not_and]
        intro hne hmem
        exact hz₁ (Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg (⇑π) h), by simpa using hmem⟩)
      · simp only [Finset.mem_erase, ne_eq, mem_freeNames_perm, not_and]
        intro hne hmem
        exact hz₂ (Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg (⇑π) h), by simpa using hmem⟩)
      · simpa only [← perm_swap_comm] using ih π
  | out _ ih => exact .out (ih π)
  | par _ _ ihP ihQ => exact .par (ihP π) (ihQ π)
  | @res y₁ y₂ P₁ P₂ z hz₁ hz₂ _ ih =>
      refine .res (z := π z) ?_ ?_ ?_
      · simp only [Finset.mem_erase, ne_eq, mem_freeNames_perm, not_and]
        intro hne hmem
        exact hz₁ (Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg (⇑π) h), by simpa using hmem⟩)
      · simp only [Finset.mem_erase, ne_eq, mem_freeNames_perm, not_and]
        intro hne hmem
        exact hz₂ (Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg (⇑π) h), by simpa using hmem⟩)
      · simpa only [← perm_swap_comm] using ih π
  | rep _ ih => exact .rep (ih π)

lemma AlphaEq.swap {P Q : RawProc} (a b : Name) (h : AlphaEq P Q) :
    AlphaEq (P.swap a b) (Q.swap a b) :=
  h.perm (Equiv.swap a b)

lemma AlphaEq.refl (P : RawProc) : AlphaEq P P := by
  induction P with
  | zero => exact .zero
  | inp x y P ih => exact .inp (z := y) (by simp) (by simp) (by simpa using ih)
  | out x y P ih => exact .out ih
  | par P Q ihP ihQ => exact .par ihP ihQ
  | res x P ih => exact .res (z := x) (by simp) (by simp) (by simpa using ih)
  | rep P ih => exact .rep ih

lemma AlphaEq.symm {P Q : RawProc} (h : AlphaEq P Q) : AlphaEq Q P := by
  induction h with
  | zero => exact .zero
  | inp hz₁ hz₂ _ ih => exact .inp hz₂ hz₁ ih
  | out _ ih => exact .out ih
  | par _ _ ihP ihQ => exact .par ihP ihQ
  | res hz₁ hz₂ _ ih => exact .res hz₂ hz₁ ih
  | rep _ ih => exact .rep ih

lemma AlphaEq.freeNames_eq {P Q : RawProc} (h : AlphaEq P Q) : P.freeNames = Q.freeNames := by
  induction h with
  | zero => rfl
  | @inp x y₁ y₂ P₁ P₂ z hz₁ hz₂ _ ih =>
      ext u
      simp only [freeNames, Finset.mem_insert, Finset.mem_erase, ne_eq]
      constructor
      · rintro (rfl | ⟨hne, hu⟩)
        · left; rfl
        · right
          have hz₁' : z ≠ u := fun hzu ↦ hz₁ (by simp [hzu, hne, hu])
          have hmem : Equiv.swap y₁ z u ∈ (P₁.swap y₁ z).freeNames := by
            simpa [Equiv.swap_apply_of_ne_of_ne hne hz₁'.symm] using hu
          rw [ih, mem_freeNames_swap] at hmem
          have hmem' : Equiv.swap y₂ z (Equiv.swap y₁ z u) ∈ P₂.freeNames := hmem
          rw [Equiv.swap_apply_of_ne_of_ne hne hz₁'.symm] at hmem'
          by_cases hu₂ : u = y₂
          · subst hu₂
            exfalso
            by_cases h₂z : u = z
            · exact hz₁' h₂z.symm
            · exact hz₂ (by
                simp only [Finset.mem_erase, ne_eq, Ne.symm h₂z, not_false_eq_true, true_and]
                simpa [Equiv.swap_apply_left] using hmem')
          · exact ⟨hu₂, by simpa [Equiv.swap_apply_of_ne_of_ne hu₂ hz₁'.symm] using hmem'⟩
      · rintro (rfl | ⟨hne, hu⟩)
        · left; rfl
        · right
          have hz₂' : z ≠ u := fun hzu ↦ hz₂ (by simp [hzu, hne, hu])
          have hmem : Equiv.swap y₂ z u ∈ (P₂.swap y₂ z).freeNames := by
            simpa [Equiv.swap_apply_of_ne_of_ne hne hz₂'.symm] using hu
          rw [← ih, mem_freeNames_swap] at hmem
          have hmem' : Equiv.swap y₁ z (Equiv.swap y₂ z u) ∈ P₁.freeNames := hmem
          rw [Equiv.swap_apply_of_ne_of_ne hne hz₂'.symm] at hmem'
          by_cases hu₁ : u = y₁
          · subst hu₁
            exfalso
            by_cases h₁z : u = z
            · exact hz₂' h₁z.symm
            · exact hz₁ (by
                simp only [Finset.mem_erase, ne_eq, Ne.symm h₁z, not_false_eq_true, true_and]
                simpa [Equiv.swap_apply_left] using hmem')
          · exact ⟨hu₁, by simpa [Equiv.swap_apply_of_ne_of_ne hu₁ hz₂'.symm] using hmem'⟩
  | out _ ih => simp [ih]
  | par _ _ ihP ihQ => simp [ihP, ihQ]
  | @res y₁ y₂ P₁ P₂ z hz₁ hz₂ _ ih =>
      ext u
      simp only [freeNames, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨hne, hu⟩
        have hz₁' : z ≠ u := fun hzu ↦ hz₁ (by simp [hzu, hne, hu])
        have hmem : Equiv.swap y₁ z u ∈ (P₁.swap y₁ z).freeNames := by
          simpa [Equiv.swap_apply_of_ne_of_ne hne hz₁'.symm] using hu
        rw [ih, mem_freeNames_swap] at hmem
        rw [Equiv.swap_apply_of_ne_of_ne hne hz₁'.symm] at hmem
        by_cases hu₂ : u = y₂
        · subst hu₂
          exfalso
          by_cases h₂z : u = z
          · exact hz₁' h₂z.symm
          · exact hz₂ (by
              simp only [Finset.mem_erase, ne_eq, Ne.symm h₂z, not_false_eq_true, true_and]
              simpa [Equiv.swap_apply_left] using hmem)
        · exact ⟨hu₂, by simpa [Equiv.swap_apply_of_ne_of_ne hu₂ hz₁'.symm] using hmem⟩
      · rintro ⟨hne, hu⟩
        have hz₂' : z ≠ u := fun hzu ↦ hz₂ (by simp [hzu, hne, hu])
        have hmem : Equiv.swap y₂ z u ∈ (P₂.swap y₂ z).freeNames := by
          simpa [Equiv.swap_apply_of_ne_of_ne hne hz₂'.symm] using hu
        rw [← ih, mem_freeNames_swap] at hmem
        rw [Equiv.swap_apply_of_ne_of_ne hne hz₂'.symm] at hmem
        by_cases hu₁ : u = y₁
        · subst hu₁
          exfalso
          by_cases h₁z : u = z
          · exact hz₂' h₁z.symm
          · exact hz₁ (by
              simp only [Finset.mem_erase, ne_eq, Ne.symm h₁z, not_false_eq_true, true_and]
              simpa [Equiv.swap_apply_left] using hmem)
        · exact ⟨hu₁, by simpa [Equiv.swap_apply_of_ne_of_ne hu₁ hz₂'.symm] using hmem⟩
  | rep _ ih => exact ih

lemma AlphaEq.swap_fresh_of_size {n : ℕ} :
    ∀ {P : RawProc}, P.size ≤ n → ∀ {a b : Name},
      a ∉ P.freeNames → b ∉ P.freeNames → AlphaEq (P.swap a b) P := by
  induction n with
  | zero =>
      intro P hle
      have := P.size_pos
      omega
  | succ n ih =>
      intro P hle a b ha hb
      cases P with
      | zero => exact .zero
      | inp x y P =>
          simp only [size] at hle
          simp only [freeNames, Finset.mem_insert, Finset.mem_erase, ne_eq, not_or,
            not_and] at ha hb
          rcases ha with ⟨hax, haP⟩
          rcases hb with ⟨hbx, hbP⟩
          obtain ⟨z, hz⟩ := exists_freshName (P.freeNames ∪ {a, b, y})
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          rcases hz with ⟨hzP, hza, hzb, _⟩
          have hxa : Equiv.swap a b x = x :=
            Equiv.swap_apply_of_ne_of_ne (Ne.symm hax) (Ne.symm hbx)
          rw [swap_inp, hxa]
          refine .inp (z := z) ?_ ?_ ?_
          · simp [mem_freeNames_swap, Equiv.swap_apply_of_ne_of_ne hza hzb, hzP]
          · simp [hzP]
          · have hcomm : ((P.swap a b).swap (Equiv.swap a b y) z) = ((P.swap y z).swap a b) := by
              have hz_eq : Equiv.swap a b z = z := Equiv.swap_apply_of_ne_of_ne hza hzb
              conv_lhs => rw [← hz_eq]
              exact (perm_swap_comm (Equiv.swap a b) y z P).symm
            rw [hcomm]
            refine ih (by simp; omega) ?_ ?_
            · simp only [mem_freeNames_swap]
              by_cases hay : a = y
              · subst hay; simp [hzP]
              · rw [Equiv.swap_apply_of_ne_of_ne hay (fun h ↦ hza h.symm)]
                exact haP hay
            · simp only [mem_freeNames_swap]
              by_cases hby : b = y
              · subst hby; simp [hzP]
              · rw [Equiv.swap_apply_of_ne_of_ne hby (fun h ↦ hzb h.symm)]
                exact hbP hby
      | out x y P =>
          simp only [size] at hle
          simp only [freeNames, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            not_or] at ha hb
          rcases ha with ⟨⟨hax, hay⟩, haP⟩
          rcases hb with ⟨⟨hbx, hby⟩, hbP⟩
          rw [swap_out, Equiv.swap_apply_of_ne_of_ne (Ne.symm hax) (Ne.symm hbx),
            Equiv.swap_apply_of_ne_of_ne (Ne.symm hay) (Ne.symm hby)]
          exact .out (ih (by omega) haP hbP)
      | par P Q =>
          simp only [size] at hle
          simp only [freeNames, Finset.mem_union, not_or] at ha hb
          exact .par (ih (by omega) ha.1 hb.1) (ih (by omega) ha.2 hb.2)
      | res y P =>
          simp only [size] at hle
          simp only [freeNames, Finset.mem_erase, ne_eq, not_and] at ha hb
          obtain ⟨z, hz⟩ := exists_freshName (P.freeNames ∪ {a, b, y})
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          rcases hz with ⟨hzP, hza, hzb, _⟩
          rw [swap_res]
          refine .res (z := z) ?_ ?_ ?_
          · simp [mem_freeNames_swap, Equiv.swap_apply_of_ne_of_ne hza hzb, hzP]
          · simp [hzP]
          · have hcomm : ((P.swap a b).swap (Equiv.swap a b y) z) = ((P.swap y z).swap a b) := by
              have hz_eq : Equiv.swap a b z = z := Equiv.swap_apply_of_ne_of_ne hza hzb
              conv_lhs => rw [← hz_eq]
              exact (perm_swap_comm (Equiv.swap a b) y z P).symm
            rw [hcomm]
            refine ih (by simp; omega) ?_ ?_
            · simp only [mem_freeNames_swap]
              by_cases hay : a = y
              · subst hay; simp [hzP]
              · rw [Equiv.swap_apply_of_ne_of_ne hay (fun h ↦ hza h.symm)]
                exact ha hay
            · simp only [mem_freeNames_swap]
              by_cases hby : b = y
              · subst hby; simp [hzP]
              · rw [Equiv.swap_apply_of_ne_of_ne hby (fun h ↦ hzb h.symm)]
                exact hb hby
      | rep P =>
          simp only [size] at hle
          exact .rep (ih (by omega) ha hb)

lemma AlphaEq.swap_fresh {P : RawProc} {a b : Name}
    (ha : a ∉ P.freeNames) (hb : b ∉ P.freeNames) :
    AlphaEq (P.swap a b) P :=
  AlphaEq.swap_fresh_of_size le_rfl ha hb

private lemma swap_retarget {S : RawProc} {y z w : Name}
    (hz : z ∉ S.freeNames.erase y) (hw : w ∉ S.freeNames.erase y) :
    AlphaEq ((S.swap y z).swap z w) (S.swap y w) := by
  by_cases hyz : y = z
  · subst hyz; simp [AlphaEq.refl]
  · by_cases hyw : y = w
    · subst hyw; rw [swap_comm z y, swap_swap, swap_self]; exact AlphaEq.refl _
    · by_cases hzw : z = w
      · subst hzw; simp [AlphaEq.refl]
      · have hz' : z ∉ S.freeNames := fun h ↦ hz (Finset.mem_erase.mpr ⟨Ne.symm hyz, h⟩)
        have hw' : w ∉ S.freeNames := fun h ↦ hw (Finset.mem_erase.mpr ⟨Ne.symm hyw, h⟩)
        have hcomm : (S.swap y z).swap z w = (S.swap y w).swap y z := by
          have heq : (S.swap y z).swap z w = S.perm (Equiv.swap z w * Equiv.swap y z) := by
            simp [swap_def, ← perm_mul]
          have heq2 : (S.swap y w).swap y z = S.perm (Equiv.swap y z * Equiv.swap y w) := by
            simp [swap_def, ← perm_mul]
          rw [heq, heq2]
          congr 1
          ext u
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
          split_ifs <;> simp_all
        rw [hcomm]
        refine AlphaEq.swap_fresh ?_ ?_
        · simp [mem_freeNames_swap, hw']
        · rw [mem_freeNames_swap, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hyz h.symm) hzw]
          exact hz'

private lemma alphaEq_trans_aux :
    ∀ n : ℕ, ∀ {P Q R : RawProc}, P.size ≤ n → AlphaEq P Q → AlphaEq Q R → AlphaEq P R := by
  intro n
  induction n with
  | zero =>
      intro P _ _ hle
      have := P.size_pos
      omega
  | succ n ih =>
      intro P Q R hle hPQ hQR
      cases hPQ with
      | zero => exact hQR
      | @inp x y₁ y₂ P₁ P₂ z₁ hz₁ hz₂ h₁ =>
          cases hQR with
          | @inp _ _ y₃ _ P₃ z₂ hz₂' hz₃ h₂ =>
              simp only [size] at hle
              obtain ⟨w, hw⟩ := exists_freshName
                (P₁.freeNames ∪ P₂.freeNames ∪ P₃.freeNames ∪ {y₁, y₂, y₃, z₁, z₂})
              have hwP₁ : w ∉ P₁.freeNames := fun h ↦ hw (by simp [h])
              have hwP₂ : w ∉ P₂.freeNames := fun h ↦ hw (by simp [h])
              have hwP₃ : w ∉ P₃.freeNames := fun h ↦ hw (by simp [h])
              have hw₁ : w ∉ P₁.freeNames.erase y₁ := fun h ↦ hwP₁ (Finset.mem_of_mem_erase h)
              have hw₂ : w ∉ P₂.freeNames.erase y₂ := fun h ↦ hwP₂ (Finset.mem_of_mem_erase h)
              have hw₃ : w ∉ P₃.freeNames.erase y₃ := fun h ↦ hwP₃ (Finset.mem_of_mem_erase h)
              have hs₁ : AlphaEq ((P₁.swap y₁ z₁).swap z₁ w) ((P₂.swap y₂ z₁).swap z₁ w) :=
                h₁.swap z₁ w
              have hs₂ : AlphaEq ((P₂.swap y₂ z₂).swap z₂ w) ((P₃.swap y₃ z₂).swap z₂ w) :=
                h₂.swap z₂ w
              have hsz₁ : (P₁.swap y₁ w).size ≤ n := by simp; omega
              have hsz₂ : (P₂.swap y₂ w).size ≤ n := by
                have := h₁.size_eq
                simp only [size_swap] at this ⊢
                omega
              have hsz₁' : ((P₁.swap y₁ z₁).swap z₁ w).size ≤ n := by simp; omega
              have h₁w : AlphaEq (P₁.swap y₁ w) (P₂.swap y₂ w) := by
                refine ih hsz₁ (swap_retarget hz₁ hw₁).symm ?_
                refine ih hsz₁' hs₁ (swap_retarget hz₂ hw₂)
              have hsz₂' : ((P₂.swap y₂ z₂).swap z₂ w).size ≤ n := by
                have := h₁.size_eq
                simp only [size_swap] at this ⊢
                omega
              have h₂w : AlphaEq (P₂.swap y₂ w) (P₃.swap y₃ w) := by
                refine ih hsz₂ (swap_retarget hz₂' hw₂).symm ?_
                refine ih hsz₂' hs₂ (swap_retarget hz₃ hw₃)
              exact .inp hw₁ hw₃ (ih hsz₁ h₁w h₂w)
      | out h₁ =>
          cases hQR with
          | out h₂ =>
              simp only [size] at hle
              exact .out (ih (by omega) h₁ h₂)
      | par hP₁ hQ₁ =>
          cases hQR with
          | par hP₂ hQ₂ =>
              simp only [size] at hle
              exact .par (ih (by omega) hP₁ hP₂) (ih (by omega) hQ₁ hQ₂)
      | @res y₁ y₂ P₁ P₂ z₁ hz₁ hz₂ h₁ =>
          cases hQR with
          | @res _ y₃ _ P₃ z₂ hz₂' hz₃ h₂ =>
              simp only [size] at hle
              obtain ⟨w, hw⟩ := exists_freshName
                (P₁.freeNames ∪ P₂.freeNames ∪ P₃.freeNames ∪ {y₁, y₂, y₃, z₁, z₂})
              have hwP₁ : w ∉ P₁.freeNames := fun h ↦ hw (by simp [h])
              have hwP₂ : w ∉ P₂.freeNames := fun h ↦ hw (by simp [h])
              have hwP₃ : w ∉ P₃.freeNames := fun h ↦ hw (by simp [h])
              have hw₁ : w ∉ P₁.freeNames.erase y₁ := fun h ↦ hwP₁ (Finset.mem_of_mem_erase h)
              have hw₂ : w ∉ P₂.freeNames.erase y₂ := fun h ↦ hwP₂ (Finset.mem_of_mem_erase h)
              have hw₃ : w ∉ P₃.freeNames.erase y₃ := fun h ↦ hwP₃ (Finset.mem_of_mem_erase h)
              have hs₁ : AlphaEq ((P₁.swap y₁ z₁).swap z₁ w) ((P₂.swap y₂ z₁).swap z₁ w) :=
                h₁.swap z₁ w
              have hs₂ : AlphaEq ((P₂.swap y₂ z₂).swap z₂ w) ((P₃.swap y₃ z₂).swap z₂ w) :=
                h₂.swap z₂ w
              have hsz₁ : (P₁.swap y₁ w).size ≤ n := by simp; omega
              have hsz₂ : (P₂.swap y₂ w).size ≤ n := by
                have := h₁.size_eq
                simp only [size_swap] at this ⊢
                omega
              have hsz₁' : ((P₁.swap y₁ z₁).swap z₁ w).size ≤ n := by simp; omega
              have h₁w : AlphaEq (P₁.swap y₁ w) (P₂.swap y₂ w) := by
                refine ih hsz₁ (swap_retarget hz₁ hw₁).symm ?_
                refine ih hsz₁' hs₁ (swap_retarget hz₂ hw₂)
              have hsz₂' : ((P₂.swap y₂ z₂).swap z₂ w).size ≤ n := by
                have := h₁.size_eq
                simp only [size_swap] at this ⊢
                omega
              have h₂w : AlphaEq (P₂.swap y₂ w) (P₃.swap y₃ w) := by
                refine ih hsz₂ (swap_retarget hz₂' hw₂).symm ?_
                refine ih hsz₂' hs₂ (swap_retarget hz₃ hw₃)
              exact .res hw₁ hw₃ (ih hsz₁ h₁w h₂w)
      | rep h₁ =>
          cases hQR with
          | rep h₂ =>
              simp only [size] at hle
              exact .rep (ih (by omega) h₁ h₂)

lemma AlphaEq.trans {P Q R : RawProc} (hPQ : AlphaEq P Q) (hQR : AlphaEq Q R) : AlphaEq P R :=
  alphaEq_trans_aux P.size le_rfl hPQ hQR

lemma AlphaEq.equivalence : Equivalence AlphaEq where
  refl := AlphaEq.refl
  symm := AlphaEq.symm
  trans := AlphaEq.trans

/-- Setoid of raw $\pi$-calculus processes under nominal $\alpha$-equivalence. -/
instance alphaSetoid : Setoid RawProc where
  r := AlphaEq
  iseqv := AlphaEq.equivalence

lemma AlphaEq.inp_alpha {x y z : Name} {P : RawProc} (hz : z ∉ P.freeNames.erase y) :
    AlphaEq (.inp x y P) (.inp x z (P.swap y z)) := by
  refine .inp hz (by simp [mem_freeNames_swap]) ?_
  rw [swap_self]
  exact AlphaEq.refl _

lemma AlphaEq.res_alpha {y z : Name} {P : RawProc} (hz : z ∉ P.freeNames.erase y) :
    AlphaEq (.res y P) (.res z (P.swap y z)) := by
  refine .res hz (by simp [mem_freeNames_swap]) ?_
  rw [swap_self]
  exact AlphaEq.refl _

lemma AlphaEq.change_witness {y₁ y₂ z w : Name} {P₁ P₂ : RawProc}
    (hz₁ : z ∉ P₁.freeNames.erase y₁) (hz₂ : z ∉ P₂.freeNames.erase y₂)
    (hw₁ : w ∉ P₁.freeNames.erase y₁) (hw₂ : w ∉ P₂.freeNames.erase y₂)
    (h : AlphaEq (P₁.swap y₁ z) (P₂.swap y₂ z)) :
    AlphaEq (P₁.swap y₁ w) (P₂.swap y₂ w) := by
  have hu₁ : AlphaEq (P₁.swap y₁ w) ((P₁.swap y₁ z).swap z w) := (swap_retarget hz₁ hw₁).symm
  have hu₂ : AlphaEq ((P₂.swap y₂ z).swap z w) (P₂.swap y₂ w) := swap_retarget hz₂ hw₂
  exact (hu₁.trans (h.swap z w)).trans hu₂

lemma AlphaEq.inp_forall_fresh {x y₁ y₂ : Name} {P₁ P₂ : RawProc}
    (h : AlphaEq (.inp x y₁ P₁) (.inp x y₂ P₂)) :
    ∀ w, w ∉ P₁.freeNames.erase y₁ → w ∉ P₂.freeNames.erase y₂ →
      AlphaEq (P₁.swap y₁ w) (P₂.swap y₂ w) := by
  cases h with
  | inp hz₁ hz₂ hsub =>
      intro w hw₁ hw₂
      exact AlphaEq.change_witness hz₁ hz₂ hw₁ hw₂ hsub

lemma AlphaEq.res_forall_fresh {y₁ y₂ : Name} {P₁ P₂ : RawProc}
    (h : AlphaEq (.res y₁ P₁) (.res y₂ P₂)) :
    ∀ w, w ∉ P₁.freeNames.erase y₁ → w ∉ P₂.freeNames.erase y₂ →
      AlphaEq (P₁.swap y₁ w) (P₂.swap y₂ w) := by
  cases h with
  | res hz₁ hz₂ hsub =>
      intro w hw₁ hw₂
      exact AlphaEq.change_witness hz₁ hz₂ hw₁ hw₂ hsub

end RawProc

/-- Simultaneous name substitution with finite support, modeled as an endofunction on channel
names moving only finitely many names. -/
@[ext]
structure Subst : Type where
  /-- Underlying endofunction on channel names. -/
  toFun : Name → Name
  /-- Finiteness of the support `{x | toFun x ≠ x}`. -/
  finite_support : {x : Name | toFun x ≠ x}.Finite

namespace Subst

/-- Coercion of a finite-support substitution to its underlying function on names. -/
instance : CoeFun Subst (fun _ ↦ Name → Name) := ⟨Subst.toFun⟩

@[simp]
lemma coe_mk (f : Name → Name) (hf : {x : Name | f x ≠ x}.Finite) (x : Name) :
    (⟨f, hf⟩ : Subst) x = f x := rfl

/-- The identity substitution (`Id`). -/
@[expose] def id : Subst where
  toFun := _root_.id
  finite_support := by simp

@[simp]
lemma id_apply (x : Name) : Subst.id x = x := rfl

/-- Default finite-support substitution (`Subst.id`). -/
instance : Inhabited Subst := ⟨Subst.id⟩

/-- Composition of substitutions `(τ.comp σ) x = τ (σ x)`, representing `σ` followed by `τ`
(`(P σ) τ = P (τ.comp σ)`). -/
@[expose] def comp (τ σ : Subst) : Subst where
  toFun x := τ (σ x)
  finite_support := by
    refine (τ.finite_support.union σ.finite_support).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    by_cases hσ : σ x = x
    · left; simpa [hσ] using hx
    · right; exact hσ

@[simp]
lemma comp_apply (τ σ : Subst) (x : Name) : (τ.comp σ) x = τ (σ x) := rfl

@[simp]
lemma comp_id (σ : Subst) : σ.comp Subst.id = σ := by
  ext x; rfl

@[simp]
lemma id_comp (σ : Subst) : Subst.id.comp σ = σ := by
  ext x; rfl

lemma comp_assoc (ρ τ σ : Subst) : (ρ.comp τ).comp σ = ρ.comp (τ.comp σ) := by
  ext x; rfl

/-- Pointwise update of a substitution `σ` at `z` to map to `y` (`Function.update σ z y`). -/
@[expose] def update (σ : Subst) (z y : Name) : Subst where
  toFun := Function.update σ z y
  finite_support := by
    refine (σ.finite_support.insert z).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff] at hx ⊢
    by_cases hxz : x = z
    · left; exact hxz
    · right; simpa [Function.update, hxz] using hx

@[simp]
lemma update_apply (σ : Subst) (z y x : Name) :
    σ.update z y x = if x = z then y else σ x := by
  simp [update, Function.update]

lemma update_self (σ : Subst) (z y : Name) : σ.update z y z = y := by
  simp

lemma update_of_ne (σ : Subst) {z y x : Name} (h : x ≠ z) : σ.update z y x = σ x := by
  simp [h]

/-- Single-name substitution `{y/z}`, mapping `z` to `y` and leaving all other names fixed. -/
@[expose] def single (z y : Name) : Subst :=
  Subst.id.update z y

lemma single_def (z y : Name) : Subst.single z y = Subst.id.update z y := rfl

@[simp]
lemma single_apply (z y x : Name) :
    Subst.single z y x = if x = z then y else x := by
  simp [single_def]

@[simp]
lemma single_self (z : Name) : Subst.single z z = Subst.id := by
  ext x
  simp only [single_apply, id_apply]
  split_ifs with h <;> simp [h]

/-- Finite support `Finset` of a substitution `σ`. -/
@[expose] noncomputable def support (σ : Subst) : Finset Name :=
  σ.finite_support.toFinset

lemma mem_support_iff (σ : Subst) (x : Name) : x ∈ σ.support ↔ σ x ≠ x := by
  simp [support]

/-- Finite-support substitutions are nontrivial (`Subst.id ≠ Subst.single 0 1`). -/
instance : Nontrivial Subst := ⟨⟨Subst.id, Subst.single 0 1, by
  intro h
  have := congrArg (fun σ ↦ σ 0) h
  simp at this⟩⟩

/-- Finite-support substitution swapping two names `a` and `b`. -/
@[expose] def ofSwap (a b : Name) : Subst where
  toFun := Equiv.swap a b
  finite_support := by
    refine (Finset.finite_toSet {a, b}).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    by_contra hnot
    push Not at hnot
    exact hx (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)

@[simp]
lemma ofSwap_apply (a b x : Name) : Subst.ofSwap a b x = Equiv.swap a b x := rfl

end Subst

end Papers.arxiv_2607_12652.PiCalculus
