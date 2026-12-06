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

public import Papers.arxiv_2607_12652.RawSubst

/-!
# $\pi$-Calculus Processes Modulo $\alpha$-Equivalence and Actions (`arXiv:2607.12652v1`)

This module constructs $\pi$-calculus processes modulo $\alpha$-equivalence
(`Proc := Quotient RawProc.alphaSetoid`), lifts constructors, free names, permutations,
capture-avoiding simultaneous substitutions, and nominal induction principles avoiding arbitrary
finite sets of names, and defines late-semantics action labels (`Action`).

## Main declarations

- `PiCalculus.Proc`, `PiCalculus.Proc.zero`, `PiCalculus.Proc.inp`, `PiCalculus.Proc.out`,
  `PiCalculus.Proc.par`, `PiCalculus.Proc.res`, `PiCalculus.Proc.rep`: quotiented $\pi$-calculus
  processes and constructors.
- `PiCalculus.Proc.freeNames`, `PiCalculus.Proc.perm`, `PiCalculus.Proc.swap`,
  `PiCalculus.Proc.inp_alpha`, `PiCalculus.Proc.res_alpha`, `PiCalculus.Proc.ind_avoiding`:
  free names, equivariant permutations, $\alpha$-renaming identities, constructor injectivity and
  disjointness, and nominal induction avoiding any finite set of names.
- `PiCalculus.Proc.subst`, `PiCalculus.Proc.subst_inp_fresh`, `PiCalculus.Proc.subst_res_fresh`,
  `PiCalculus.Proc.subst_id`, `PiCalculus.Proc.subst_subst`: capture-avoiding simultaneous
  substitution on `Proc`.
- `PiCalculus.Action`, `PiCalculus.Action.freeNames`, `PiCalculus.Action.boundNames`,
  `PiCalculus.Action.names`, `PiCalculus.Action.perm`, `PiCalculus.Action.swap`,
  `PiCalculus.Action.subst`: late-semantics actions (`x(y)`, `\bar{x}y`, `\bar{x}(y)`, `\tau`).

## Source correspondence

Corresponds to `sections/pi.tex` (Sections 2.1–2.2, `fig:proc`)
and `sections/context_lemma.tex` (Section 4):
- Process grammar `P, Q ::= 0 | x(y).P | \bar{x}y.P | (P | Q) | (\nu x) P | !P`:
  `PiCalculus.Proc`.
- Action labels `\alpha ::= x(y) | \bar{x}y | \bar{x}(y) | \tau` and `fn(\alpha)`,
  `bn(\alpha)`, `n(\alpha)`: `PiCalculus.Action`.
-/

public section

namespace Papers.arxiv_2607_12652.PiCalculus

/-- $\pi$-calculus processes quotiented by $\alpha$-equivalence (`RawProc.alphaSetoid`). -/
@[expose] def Proc : Type :=
  Quotient RawProc.alphaSetoid

namespace Proc

/-- Lift a raw process to a process modulo $\alpha$-equivalence. -/
@[expose] def mk (P : RawProc) : Proc :=
  Quotient.mk RawProc.alphaSetoid P

/-- Inactive process $\mathbf{0}$. -/
@[expose] def zero : Proc :=
  mk .zero

/-- Input-prefixed process $x(y).P$, binding $y$ in $P$. -/
@[expose] def inp (x y : Name) (P : Proc) : Proc :=
  Quotient.liftOn P (fun P₀ ↦ mk (.inp x y P₀)) fun P₁ P₂ h ↦ Quotient.sound <| by
    obtain ⟨z, hz⟩ := exists_freshName (P₁.freeNames ∪ P₂.freeNames ∪ {y})
    have hz₁ : z ∉ P₁.freeNames.erase y := fun hmem ↦ hz (by simp [Finset.mem_of_mem_erase hmem])
    have hz₂ : z ∉ P₂.freeNames.erase y := fun hmem ↦ hz (by simp [Finset.mem_of_mem_erase hmem])
    exact .inp hz₁ hz₂ (h.swap y z)

/-- Output-prefixed process $\bar{x}y.P$. -/
@[expose] def out (x y : Name) (P : Proc) : Proc :=
  Quotient.liftOn P (fun P₀ ↦ mk (.out x y P₀)) fun _ _ h ↦ Quotient.sound (.out h)

/-- Parallel composition $P \mid Q$. -/
@[expose] def par (P Q : Proc) : Proc :=
  Quotient.liftOn₂ P Q (fun P₀ Q₀ ↦ mk (.par P₀ Q₀))
    fun _ _ _ _ hP hQ ↦ Quotient.sound (.par hP hQ)

/-- Name restriction $(\nu x)P$, binding $x$ in $P$. -/
@[expose] def res (x : Name) (P : Proc) : Proc :=
  Quotient.liftOn P (fun P₀ ↦ mk (.res x P₀)) fun P₁ P₂ h ↦ Quotient.sound <| by
    obtain ⟨z, hz⟩ := exists_freshName (P₁.freeNames ∪ P₂.freeNames ∪ {x})
    have hz₁ : z ∉ P₁.freeNames.erase x := fun hmem ↦ hz (by simp [Finset.mem_of_mem_erase hmem])
    have hz₂ : z ∉ P₂.freeNames.erase x := fun hmem ↦ hz (by simp [Finset.mem_of_mem_erase hmem])
    exact .res hz₁ hz₂ (h.swap x z)

/-- Replication $!P$. -/
@[expose] def rep (P : Proc) : Proc :=
  Quotient.liftOn P (fun P₀ ↦ mk (.rep P₀)) fun _ _ h ↦ Quotient.sound (.rep h)

/-- Default process (`zero`). -/
instance : Inhabited Proc := ⟨zero⟩

@[simp]
lemma mk_zero : mk .zero = zero := rfl

@[simp]
lemma mk_inp (x y : Name) (P : RawProc) : mk (.inp x y P) = inp x y (mk P) := rfl

@[simp]
lemma mk_out (x y : Name) (P : RawProc) : mk (.out x y P) = out x y (mk P) := rfl

@[simp]
lemma mk_par (P Q : RawProc) : mk (.par P Q) = par (mk P) (mk Q) := rfl

@[simp]
lemma mk_res (x : Name) (P : RawProc) : mk (.res x P) = res x (mk P) := rfl

@[simp]
lemma mk_rep (P : RawProc) : mk (.rep P) = rep (mk P) := rfl

/-- Structural size of a process modulo $\alpha$-equivalence. -/
@[expose] def size (P : Proc) : ℕ :=
  Quotient.liftOn P RawProc.size fun _ _ h ↦ h.size_eq

@[simp]
lemma size_mk (P : RawProc) : (mk P).size = P.size := rfl

@[simp]
lemma size_zero : zero.size = 1 := rfl

@[simp]
lemma size_inp (x y : Name) (P : Proc) : (inp x y P).size = P.size + 1 :=
  Quotient.inductionOn P fun _ ↦ rfl

@[simp]
lemma size_out (x y : Name) (P : Proc) : (out x y P).size = P.size + 1 :=
  Quotient.inductionOn P fun _ ↦ rfl

@[simp]
lemma size_par (P Q : Proc) : (par P Q).size = P.size + Q.size + 1 :=
  Quotient.inductionOn₂ P Q fun _ _ ↦ rfl

@[simp]
lemma size_res (x : Name) (P : Proc) : (res x P).size = P.size + 1 :=
  Quotient.inductionOn P fun _ ↦ rfl

@[simp]
lemma size_rep (P : Proc) : (rep P).size = P.size + 1 :=
  Quotient.inductionOn P fun _ ↦ rfl

lemma size_pos (P : Proc) : 0 < P.size :=
  Quotient.inductionOn P RawProc.size_pos

/-- Quotiented processes contain distinct inhabitants (`zero` and `rep zero`). -/
instance : Nontrivial Proc := ⟨⟨zero, rep zero, by
  intro h
  have := congrArg size h
  simp at this⟩⟩

/-- Finite set of free names of a process (`fn(P)`). -/
@[expose] def freeNames (P : Proc) : Finset Name :=
  Quotient.liftOn P RawProc.freeNames fun _ _ h ↦ h.freeNames_eq

@[simp]
lemma freeNames_mk (P : RawProc) : (mk P).freeNames = P.freeNames := rfl

@[simp]
lemma freeNames_zero : zero.freeNames = ∅ := rfl

@[simp]
lemma freeNames_inp (x y : Name) (P : Proc) :
    (inp x y P).freeNames = insert x (P.freeNames.erase y) :=
  Quotient.inductionOn P fun _ ↦ rfl

@[simp]
lemma freeNames_out (x y : Name) (P : Proc) :
    (out x y P).freeNames = {x, y} ∪ P.freeNames :=
  Quotient.inductionOn P fun _ ↦ rfl

@[simp]
lemma freeNames_par (P Q : Proc) :
    (par P Q).freeNames = P.freeNames ∪ Q.freeNames :=
  Quotient.inductionOn₂ P Q fun _ _ ↦ rfl

@[simp]
lemma freeNames_res (x : Name) (P : Proc) :
    (res x P).freeNames = P.freeNames.erase x :=
  Quotient.inductionOn P fun _ ↦ rfl

@[simp]
lemma freeNames_rep (P : Proc) : (rep P).freeNames = P.freeNames :=
  Quotient.inductionOn P fun _ ↦ rfl

/-- Equivariant action of a name permutation `π : Equiv.Perm Name` on processes. -/
@[expose] def perm (π : Equiv.Perm Name) (P : Proc) : Proc :=
  Quotient.liftOn P (fun P₀ ↦ mk (P₀.perm π)) fun _ _ h ↦ Quotient.sound (h.perm π)

@[simp]
lemma perm_mk (π : Equiv.Perm Name) (P : RawProc) : (mk P).perm π = mk (P.perm π) := rfl

@[simp]
lemma perm_zero (π : Equiv.Perm Name) : zero.perm π = zero := rfl

@[simp]
lemma perm_inp (π : Equiv.Perm Name) (x y : Name) (P : Proc) :
    (inp x y P).perm π = inp (π x) (π y) (P.perm π) :=
  Quotient.inductionOn P fun _ ↦ rfl

@[simp]
lemma perm_out (π : Equiv.Perm Name) (x y : Name) (P : Proc) :
    (out x y P).perm π = out (π x) (π y) (P.perm π) :=
  Quotient.inductionOn P fun _ ↦ rfl

@[simp]
lemma perm_par (π : Equiv.Perm Name) (P Q : Proc) :
    (par P Q).perm π = par (P.perm π) (Q.perm π) :=
  Quotient.inductionOn₂ P Q fun _ _ ↦ rfl

@[simp]
lemma perm_res (π : Equiv.Perm Name) (x : Name) (P : Proc) :
    (res x P).perm π = res (π x) (P.perm π) :=
  Quotient.inductionOn P fun _ ↦ rfl

@[simp]
lemma perm_rep (π : Equiv.Perm Name) (P : Proc) :
    (rep P).perm π = rep (P.perm π) :=
  Quotient.inductionOn P fun _ ↦ rfl

@[simp]
lemma perm_one (P : Proc) : P.perm 1 = P :=
  Quotient.inductionOn P fun P₀ ↦
    show (mk P₀).perm 1 = mk P₀ by rw [perm_mk, RawProc.perm_one]

@[simp]
lemma perm_mul (π₁ π₂ : Equiv.Perm Name) (P : Proc) :
    P.perm (π₁ * π₂) = (P.perm π₂).perm π₁ :=
  Quotient.inductionOn P fun P₀ ↦
    show (mk P₀).perm (π₁ * π₂) = ((mk P₀).perm π₂).perm π₁ by
      rw [perm_mk, RawProc.perm_mul, perm_mk, perm_mk]

@[simp]
lemma size_perm (π : Equiv.Perm Name) (P : Proc) : (P.perm π).size = P.size :=
  Quotient.inductionOn P fun _ ↦ RawProc.size_perm _ _

lemma mem_freeNames_perm {π : Equiv.Perm Name} {P : Proc} {z : Name} :
    z ∈ (P.perm π).freeNames ↔ π⁻¹ z ∈ P.freeNames :=
  Quotient.inductionOn P fun _ ↦ RawProc.mem_freeNames_perm

/-- Swapping two names `a` and `b` everywhere in a process. -/
@[expose] def swap (a b : Name) (P : Proc) : Proc :=
  P.perm (Equiv.swap a b)

lemma swap_def (a b : Name) (P : Proc) : P.swap a b = P.perm (Equiv.swap a b) := rfl

@[simp]
lemma swap_mk (a b : Name) (P : RawProc) : (mk P).swap a b = mk (P.swap a b) := rfl

@[simp]
lemma swap_zero (a b : Name) : zero.swap a b = zero := rfl

@[simp]
lemma swap_inp (a b x y : Name) (P : Proc) :
    (inp x y P).swap a b = inp (Equiv.swap a b x) (Equiv.swap a b y) (P.swap a b) :=
  perm_inp _ x y P

@[simp]
lemma swap_out (a b x y : Name) (P : Proc) :
    (out x y P).swap a b = out (Equiv.swap a b x) (Equiv.swap a b y) (P.swap a b) :=
  perm_out _ x y P

@[simp]
lemma swap_par (a b : Name) (P Q : Proc) :
    (par P Q).swap a b = par (P.swap a b) (Q.swap a b) :=
  perm_par _ P Q

@[simp]
lemma swap_res (a b x : Name) (P : Proc) :
    (res x P).swap a b = res (Equiv.swap a b x) (P.swap a b) :=
  perm_res _ x P

@[simp]
lemma swap_rep (a b : Name) (P : Proc) : (rep P).swap a b = rep (P.swap a b) :=
  perm_rep _ P

@[simp]
lemma swap_self (a : Name) (P : Proc) : P.swap a a = P :=
  Quotient.inductionOn P fun P₀ ↦
    show (mk P₀).swap a a = mk P₀ by rw [swap_mk, RawProc.swap_self]

lemma swap_comm (a b : Name) (P : Proc) : P.swap a b = P.swap b a := by
  simp [swap_def, Equiv.swap_comm]

@[simp]
lemma swap_swap (a b : Name) (P : Proc) : (P.swap a b).swap a b = P :=
  Quotient.inductionOn P fun P₀ ↦
    show ((mk P₀).swap a b).swap a b = mk P₀ by rw [swap_mk, swap_mk, RawProc.swap_swap]

@[simp]
lemma size_swap (a b : Name) (P : Proc) : (P.swap a b).size = P.size :=
  size_perm _ P

@[simp]
lemma mem_freeNames_swap {a b : Name} {P : Proc} {z : Name} :
    z ∈ (P.swap a b).freeNames ↔ Equiv.swap a b z ∈ P.freeNames :=
  Quotient.inductionOn P fun _ ↦ RawProc.mem_freeNames_swap

lemma swap_fresh {P : Proc} {a b : Name} (ha : a ∉ P.freeNames) (hb : b ∉ P.freeNames) :
    P.swap a b = P :=
  Quotient.inductionOn P (fun _ ha hb ↦ Quotient.sound (RawProc.AlphaEq.swap_fresh ha hb)) ha hb

lemma inp_alpha {x y z : Name} {P : Proc} (hz : z ∉ P.freeNames.erase y) :
    inp x y P = inp x z (P.swap y z) :=
  Quotient.inductionOn P (fun _ hz ↦ Quotient.sound (RawProc.AlphaEq.inp_alpha hz)) hz

lemma res_alpha {y z : Name} {P : Proc} (hz : z ∉ P.freeNames.erase y) :
    res y P = res z (P.swap y z) :=
  Quotient.inductionOn P (fun _ hz ↦ Quotient.sound (RawProc.AlphaEq.res_alpha hz)) hz

lemma out_inj {x₁ y₁ x₂ y₂ : Name} {P₁ P₂ : Proc} :
    out x₁ y₁ P₁ = out x₂ y₂ P₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ P₁ = P₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  induction P₁ using Quotient.inductionOn with | h P₁ =>
  induction P₂ using Quotient.inductionOn with | h P₂ =>
  have hraw := Quotient.exact h
  cases hraw with
  | out hsub => exact ⟨rfl, rfl, Quotient.sound hsub⟩

lemma par_inj {P₁ Q₁ P₂ Q₂ : Proc} :
    par P₁ Q₁ = par P₂ Q₂ ↔ P₁ = P₂ ∧ Q₁ = Q₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  induction P₁ using Quotient.inductionOn with | h P₁ =>
  induction Q₁ using Quotient.inductionOn with | h Q₁ =>
  induction P₂ using Quotient.inductionOn with | h P₂ =>
  induction Q₂ using Quotient.inductionOn with | h Q₂ =>
  have hraw := Quotient.exact h
  cases hraw with
  | par hP hQ => exact ⟨Quotient.sound hP, Quotient.sound hQ⟩

lemma rep_inj {P₁ P₂ : Proc} : rep P₁ = rep P₂ ↔ P₁ = P₂ := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  induction P₁ using Quotient.inductionOn with | h P₁ =>
  induction P₂ using Quotient.inductionOn with | h P₂ =>
  have hraw := Quotient.exact h
  cases hraw with
  | rep hsub => exact Quotient.sound hsub

lemma inp_eq_iff {x₁ y₁ x₂ y₂ : Name} {P₁ P₂ : Proc} :
    inp x₁ y₁ P₁ = inp x₂ y₂ P₂ ↔
      x₁ = x₂ ∧ ∀ z, z ∉ P₁.freeNames.erase y₁ → z ∉ P₂.freeNames.erase y₂ →
        P₁.swap y₁ z = P₂.swap y₂ z := by
  induction P₁ using Quotient.inductionOn with | h P₁ =>
  induction P₂ using Quotient.inductionOn with | h P₂ =>
  constructor
  · intro h
    have hraw := Quotient.exact h
    cases hraw with
    | @inp _ _ _ _ _ w hw₁ hw₂ hsub =>
        refine ⟨rfl, fun z hz₁ hz₂ ↦ Quotient.sound ?_⟩
        exact RawProc.AlphaEq.change_witness hw₁ hw₂ hz₁ hz₂ hsub
  · rintro ⟨rfl, hz⟩
    obtain ⟨w, hw⟩ := exists_freshName (P₁.freeNames ∪ P₂.freeNames ∪ {y₁, y₂})
    have hw₁ : w ∉ P₁.freeNames.erase y₁ := fun h ↦ hw (by simp [Finset.mem_of_mem_erase h])
    have hw₂ : w ∉ P₂.freeNames.erase y₂ := fun h ↦ hw (by simp [Finset.mem_of_mem_erase h])
    exact Quotient.sound (.inp hw₁ hw₂ (Quotient.exact (hz w hw₁ hw₂)))

lemma res_eq_iff {y₁ y₂ : Name} {P₁ P₂ : Proc} :
    res y₁ P₁ = res y₂ P₂ ↔
      ∀ z, z ∉ P₁.freeNames.erase y₁ → z ∉ P₂.freeNames.erase y₂ →
        P₁.swap y₁ z = P₂.swap y₂ z := by
  induction P₁ using Quotient.inductionOn with | h P₁ =>
  induction P₂ using Quotient.inductionOn with | h P₂ =>
  constructor
  · intro h z hz₁ hz₂
    have hraw := Quotient.exact h
    cases hraw with
    | @res _ _ _ _ w hw₁ hw₂ hsub =>
        exact Quotient.sound (RawProc.AlphaEq.change_witness hw₁ hw₂ hz₁ hz₂ hsub)
  · intro hz
    obtain ⟨w, hw⟩ := exists_freshName (P₁.freeNames ∪ P₂.freeNames ∪ {y₁, y₂})
    have hw₁ : w ∉ P₁.freeNames.erase y₁ := fun h ↦ hw (by simp [Finset.mem_of_mem_erase h])
    have hw₂ : w ∉ P₂.freeNames.erase y₂ := fun h ↦ hw (by simp [Finset.mem_of_mem_erase h])
    exact Quotient.sound (.res hw₁ hw₂ (Quotient.exact (hz w hw₁ hw₂)))

lemma res_inj_same {y : Name} {P₁ P₂ : Proc} (h : res y P₁ = res y P₂) : P₁ = P₂ := by
  obtain ⟨z, hz⟩ := exists_freshName (P₁.freeNames ∪ P₂.freeNames ∪ {y})
  have hz₁ : z ∉ P₁.freeNames.erase y := fun hm ↦ hz (by simp [Finset.mem_of_mem_erase hm])
  have hz₂ : z ∉ P₂.freeNames.erase y := fun hm ↦ hz (by simp [Finset.mem_of_mem_erase hm])
  have hsw : P₁.swap y z = P₂.swap y z := (res_eq_iff.mp h) z hz₁ hz₂
  have := congrArg (fun R ↦ R.swap y z) hsw
  simpa using this

lemma inp_inj_same {x y : Name} {P₁ P₂ : Proc} (h : inp x y P₁ = inp x y P₂) : P₁ = P₂ := by
  obtain ⟨z, hz⟩ := exists_freshName (P₁.freeNames ∪ P₂.freeNames ∪ {y})
  have hz₁ : z ∉ P₁.freeNames.erase y := fun hm ↦ hz (by simp [Finset.mem_of_mem_erase hm])
  have hz₂ : z ∉ P₂.freeNames.erase y := fun hm ↦ hz (by simp [Finset.mem_of_mem_erase hm])
  have hsw : P₁.swap y z = P₂.swap y z := (inp_eq_iff.mp h).2 z hz₁ hz₂
  have := congrArg (fun R ↦ R.swap y z) hsw
  simpa using this

lemma res_eq_res_iff {y₁ y₂ : Name} {P₁ P₂ : Proc} :
    res y₁ P₁ = res y₂ P₂ ↔ (y₂ = y₁ ∨ y₂ ∉ P₁.freeNames) ∧ P₂ = P₁.swap y₁ y₂ := by
  constructor
  · intro h
    by_cases hy : y₂ = y₁
    · subst hy
      exact ⟨Or.inl rfl, by simpa using (res_inj_same h).symm⟩
    · have hfn : (res y₁ P₁).freeNames = (res y₂ P₂).freeNames := congrArg freeNames h
      have hy₂_not : y₂ ∉ P₁.freeNames := by
        intro hmem
        have : y₂ ∈ (res y₁ P₁).freeNames := by simp [hy, hmem]
        rw [hfn] at this
        simp at this
      have halph : res y₁ P₁ = res y₂ (P₁.swap y₁ y₂) :=
        res_alpha (fun hm ↦ hy₂_not (Finset.mem_of_mem_erase hm))
      exact ⟨Or.inr hy₂_not, (res_inj_same (halph.symm.trans h)).symm⟩
  · rintro ⟨hy, rfl⟩
    have hy' : y₂ ∉ P₁.freeNames.erase y₁ := by
      intro hm
      rcases Finset.mem_erase.mp hm with ⟨hne, hmem⟩
      rcases hy with rfl | hnot
      · exact hne rfl
      · exact hnot hmem
    exact res_alpha hy'

lemma inp_eq_inp_iff {x₁ y₁ x₂ y₂ : Name} {P₁ P₂ : Proc} :
    inp x₁ y₁ P₁ = inp x₂ y₂ P₂ ↔
      x₁ = x₂ ∧ (y₂ = y₁ ∨ y₂ ∉ P₁.freeNames) ∧ P₂ = P₁.swap y₁ y₂ := by
  constructor
  · intro h
    have hx : x₁ = x₂ := (inp_eq_iff.mp h).1
    subst hx
    by_cases hy : y₂ = y₁
    · subst hy
      exact ⟨rfl, Or.inl rfl, by simpa using (inp_inj_same h).symm⟩
    · have hres : res y₁ P₁ = res y₂ P₂ := res_eq_iff.mpr (inp_eq_iff.mp h).2
      exact ⟨rfl, res_eq_res_iff.mp hres⟩
  · rintro ⟨rfl, hy, rfl⟩
    have hy' : y₂ ∉ P₁.freeNames.erase y₁ := by
      intro hm
      rcases Finset.mem_erase.mp hm with ⟨hne, hmem⟩
      rcases hy with rfl | hnot
      · exact hne rfl
      · exact hnot hmem
    exact inp_alpha hy'

lemma zero_ne_inp (x y : Name) (P : Proc) : zero ≠ inp x y P := by
  induction P using Quotient.inductionOn with | h P =>
  intro h; cases Quotient.exact h

lemma zero_ne_out (x y : Name) (P : Proc) : zero ≠ out x y P := by
  induction P using Quotient.inductionOn with | h P =>
  intro h; cases Quotient.exact h

lemma zero_ne_par (P Q : Proc) : zero ≠ par P Q := by
  induction P using Quotient.inductionOn with | h P =>
  induction Q using Quotient.inductionOn with | h Q =>
  intro h; cases Quotient.exact h

lemma zero_ne_res (x : Name) (P : Proc) : zero ≠ res x P := by
  induction P using Quotient.inductionOn with | h P =>
  intro h; cases Quotient.exact h

lemma zero_ne_rep (P : Proc) : zero ≠ rep P := by
  induction P using Quotient.inductionOn with | h P =>
  intro h; cases Quotient.exact h

lemma inp_ne_out (x₁ y₁ x₂ y₂ : Name) (P₁ P₂ : Proc) : inp x₁ y₁ P₁ ≠ out x₂ y₂ P₂ := by
  induction P₁ using Quotient.inductionOn with | h P₁ =>
  induction P₂ using Quotient.inductionOn with | h P₂ =>
  intro h; cases Quotient.exact h

lemma inp_ne_par (x y : Name) (P Q₁ Q₂ : Proc) : inp x y P ≠ par Q₁ Q₂ := by
  induction P using Quotient.inductionOn with | h P =>
  induction Q₁ using Quotient.inductionOn with | h Q₁ =>
  induction Q₂ using Quotient.inductionOn with | h Q₂ =>
  intro h; cases Quotient.exact h

lemma inp_ne_res (x y z : Name) (P Q : Proc) : inp x y P ≠ res z Q := by
  induction P using Quotient.inductionOn with | h P =>
  induction Q using Quotient.inductionOn with | h Q =>
  intro h; cases Quotient.exact h

lemma inp_ne_rep (x y : Name) (P Q : Proc) : inp x y P ≠ rep Q := by
  induction P using Quotient.inductionOn with | h P =>
  induction Q using Quotient.inductionOn with | h Q =>
  intro h; cases Quotient.exact h

lemma out_ne_par (x y : Name) (P Q₁ Q₂ : Proc) : out x y P ≠ par Q₁ Q₂ := by
  induction P using Quotient.inductionOn with | h P =>
  induction Q₁ using Quotient.inductionOn with | h Q₁ =>
  induction Q₂ using Quotient.inductionOn with | h Q₂ =>
  intro h; cases Quotient.exact h

lemma out_ne_res (x y z : Name) (P Q : Proc) : out x y P ≠ res z Q := by
  induction P using Quotient.inductionOn with | h P =>
  induction Q using Quotient.inductionOn with | h Q =>
  intro h; cases Quotient.exact h

lemma out_ne_rep (x y : Name) (P Q : Proc) : out x y P ≠ rep Q := by
  induction P using Quotient.inductionOn with | h P =>
  induction Q using Quotient.inductionOn with | h Q =>
  intro h; cases Quotient.exact h

lemma par_ne_res (P₁ P₂ Q : Proc) (x : Name) : par P₁ P₂ ≠ res x Q := by
  induction P₁ using Quotient.inductionOn with | h P₁ =>
  induction P₂ using Quotient.inductionOn with | h P₂ =>
  induction Q using Quotient.inductionOn with | h Q =>
  intro h; cases Quotient.exact h

lemma par_ne_rep (P₁ P₂ Q : Proc) : par P₁ P₂ ≠ rep Q := by
  induction P₁ using Quotient.inductionOn with | h P₁ =>
  induction P₂ using Quotient.inductionOn with | h P₂ =>
  induction Q using Quotient.inductionOn with | h Q =>
  intro h; cases Quotient.exact h

lemma res_ne_rep (x : Name) (P Q : Proc) : res x P ≠ rep Q := by
  induction P using Quotient.inductionOn with | h P =>
  induction Q using Quotient.inductionOn with | h Q =>
  intro h; cases Quotient.exact h

/-- Capture-avoiding simultaneous substitution on $\pi$-calculus processes modulo
$\alpha$-equivalence. -/
@[expose] def subst (σ : Subst) (P : Proc) : Proc :=
  Quotient.liftOn P (fun P₀ ↦ mk (P₀.subst σ)) fun _ _ h ↦ Quotient.sound (h.subst σ)

@[simp]
lemma subst_mk (σ : Subst) (P : RawProc) : (mk P).subst σ = mk (P.subst σ) := rfl

@[simp]
lemma size_subst (σ : Subst) (P : Proc) : (P.subst σ).size = P.size :=
  Quotient.inductionOn P fun _ ↦ RawProc.size_subst σ _

@[simp]
lemma subst_zero (σ : Subst) : zero.subst σ = zero := rfl

@[simp]
lemma subst_out (σ : Subst) (x y : Name) (P : Proc) :
    (out x y P).subst σ = out (σ x) (σ y) (P.subst σ) :=
  Quotient.inductionOn P fun _ ↦ rfl

@[simp]
lemma subst_par (σ : Subst) (P Q : Proc) :
    (par P Q).subst σ = par (P.subst σ) (Q.subst σ) :=
  Quotient.inductionOn₂ P Q fun _ _ ↦ rfl

@[simp]
lemma subst_rep (σ : Subst) (P : Proc) : (rep P).subst σ = rep (P.subst σ) :=
  Quotient.inductionOn P fun _ ↦ rfl

lemma subst_inp_fresh {x y w : Name} {P : Proc} {σ : Subst}
    (hw : w ∉ (P.freeNames.erase y).image σ) :
    (inp x y P).subst σ = inp (σ x) w (P.subst (σ.update y w)) :=
  Quotient.inductionOn P (fun _ hw ↦ Quotient.sound (RawProc.AlphaEq.subst_inp_fresh hw)) hw

lemma subst_inp_of_notMem {x y : Name} {P : Proc} {σ : Subst}
    (hy : y ∉ (P.freeNames.erase y).image σ) (hσy : σ y = y) :
    (inp x y P).subst σ = inp (σ x) y (P.subst σ) := by
  rw [subst_inp_fresh hy]
  congr 1
  refine Quotient.inductionOn P (fun P₀ ↦ Quotient.sound (RawProc.AlphaEq.subst_congr ?_))
  intro u _
  by_cases huy : u = y
  · subst huy; simp [hσy]
  · simp [huy]

lemma subst_res_fresh {y w : Name} {P : Proc} {σ : Subst}
    (hw : w ∉ (P.freeNames.erase y).image σ) :
    (res y P).subst σ = res w (P.subst (σ.update y w)) :=
  Quotient.inductionOn P (fun _ hw ↦ Quotient.sound (RawProc.AlphaEq.subst_res_fresh hw)) hw

lemma subst_res_of_notMem {y : Name} {P : Proc} {σ : Subst}
    (hy : y ∉ (P.freeNames.erase y).image σ) (hσy : σ y = y) :
    (res y P).subst σ = res y (P.subst σ) := by
  rw [subst_res_fresh hy]
  congr 1
  refine Quotient.inductionOn P (fun P₀ ↦ Quotient.sound (RawProc.AlphaEq.subst_congr ?_))
  intro u _
  by_cases huy : u = y
  · subst huy; simp [hσy]
  · simp [huy]

@[simp]
lemma freeNames_subst (σ : Subst) (P : Proc) :
    (P.subst σ).freeNames = P.freeNames.image σ :=
  Quotient.inductionOn P fun _ ↦ RawProc.freeNames_subst σ _

lemma subst_congr {P : Proc} {σ₁ σ₂ : Subst} (h : ∀ x ∈ P.freeNames, σ₁ x = σ₂ x) :
    P.subst σ₁ = P.subst σ₂ :=
  Quotient.inductionOn P (fun _ h ↦ Quotient.sound (RawProc.AlphaEq.subst_congr h)) h

@[simp]
lemma subst_id (P : Proc) : P.subst Subst.id = P :=
  Quotient.inductionOn P fun P₀ ↦ Quotient.sound (RawProc.AlphaEq.subst_id P₀)

lemma subst_subst (P : Proc) (σ τ : Subst) :
    (P.subst σ).subst τ = P.subst (τ.comp σ) :=
  Quotient.inductionOn P fun P₀ ↦ Quotient.sound (RawProc.AlphaEq.subst_comp P₀ σ τ)

lemma subst_swap (P : Proc) (σ : Subst) (a b : Name) :
    (P.swap a b).subst σ = P.subst (σ.comp (Subst.ofSwap a b)) :=
  Quotient.inductionOn P fun _ ↦ Quotient.sound RawProc.AlphaEq.subst_swap

lemma swap_subst (P : Proc) (σ : Subst) (a b : Name) :
    (P.subst σ).swap a b = P.subst ((Subst.ofSwap a b).comp σ) :=
  Quotient.inductionOn P fun _ ↦ Quotient.sound RawProc.AlphaEq.swap_subst

lemma subst_single_eq_swap {P : Proc} {y z : Name} (hz : z ∉ P.freeNames) :
    P.subst (Subst.single y z) = P.swap y z := by
  have heq : P.subst (Subst.single y z) = P.subst (Subst.ofSwap y z) := by
    refine subst_congr ?_
    intro u hu
    simp only [Subst.single_apply, Subst.ofSwap_apply]
    by_cases huy : u = y
    · subst huy; simp
    · have huz : u ≠ z := fun h ↦ hz (by simpa [h] using hu)
      simp only [huy, ↓reduceIte]
      exact (Equiv.swap_apply_of_ne_of_ne huy huz).symm
  rw [heq, ← Subst.comp_id (Subst.ofSwap y z), ← swap_subst, subst_id]

lemma subst_single_of_notMem {P : Proc} {y z : Name} (hy : y ∉ P.freeNames) :
    P.subst (Subst.single y z) = P := by
  conv_rhs => rw [← subst_id P]
  refine subst_congr ?_
  intro u hu
  have huy : u ≠ y := fun h ↦ hy (by simpa [h] using hu)
  simp [huy]

/-- Induction principle on `Proc`, with bound names in `inp` and `res` avoiding any finite set
`s : Finset Name` (and allowing structural recursion on `size`). -/
lemma ind_avoiding (s : Finset Name) {motive : Proc → Prop}
    (hzero : motive zero)
    (hinp : ∀ x y P, y ∉ s → y ∉ P.freeNames.erase y → motive P → motive (inp x y P))
    (hout : ∀ x y P, motive P → motive (out x y P))
    (hpar : ∀ P Q, motive P → motive Q → motive (par P Q))
    (hres : ∀ x P, x ∉ s → x ∉ P.freeNames.erase x → motive P → motive (res x P))
    (hrep : ∀ P, motive P → motive (rep P)) :
    ∀ P : Proc, motive P := by
  have aux : ∀ n : ℕ, ∀ P : Proc, P.size ≤ n → motive P := by
    intro n
    induction n with
    | zero =>
        intro P hle
        have := P.size_pos
        omega
    | succ n ih =>
        intro P hle
        induction P using Quotient.inductionOn with | h P₀ =>
        change motive (mk P₀)
        cases P₀ with
        | zero => exact hzero
        | inp x y P₁ =>
            obtain ⟨z, hz⟩ := exists_freshName (s ∪ P₁.freeNames ∪ {y})
            have hzs : z ∉ s := fun h ↦ hz (by simp [h])
            have hzP : z ∉ P₁.freeNames.erase y := fun h ↦ hz (by simp [Finset.mem_of_mem_erase h])
            have hEq : mk (.inp x y P₁) = inp x z (mk (P₁.swap y z)) := by
              rw [mk_inp, inp_alpha (by simpa using hzP), swap_mk]
            rw [hEq]
            refine hinp x z (mk (P₁.swap y z)) hzs (by simp) ?_
            refine ih (mk (P₁.swap y z)) ?_
            simp only [size_mk, RawProc.size_swap]
            change P₁.size + 1 ≤ n + 1 at hle
            omega
        | out x y P₁ =>
            change motive (out x y (mk P₁))
            refine hout x y (mk P₁) (ih (mk P₁) ?_)
            change P₁.size ≤ n
            change P₁.size + 1 ≤ n + 1 at hle
            omega
        | par P₁ Q₁ =>
            change motive (par (mk P₁) (mk Q₁))
            refine hpar (mk P₁) (mk Q₁) (ih (mk P₁) ?_) (ih (mk Q₁) ?_)
            · change P₁.size ≤ n; change P₁.size + Q₁.size + 1 ≤ n + 1 at hle; omega
            · change Q₁.size ≤ n; change P₁.size + Q₁.size + 1 ≤ n + 1 at hle; omega
        | res y P₁ =>
            obtain ⟨z, hz⟩ := exists_freshName (s ∪ P₁.freeNames ∪ {y})
            have hzs : z ∉ s := fun h ↦ hz (by simp [h])
            have hzP : z ∉ P₁.freeNames.erase y := fun h ↦ hz (by simp [Finset.mem_of_mem_erase h])
            have hEq : mk (.res y P₁) = res z (mk (P₁.swap y z)) := by
              rw [mk_res, res_alpha (by simpa using hzP), swap_mk]
            rw [hEq]
            refine hres z (mk (P₁.swap y z)) hzs (by simp) ?_
            refine ih (mk (P₁.swap y z)) ?_
            simp only [size_mk, RawProc.size_swap]
            change P₁.size + 1 ≤ n + 1 at hle
            omega
        | rep P₁ =>
            change motive (rep (mk P₁))
            refine hrep (mk P₁) (ih (mk P₁) ?_)
            change P₁.size ≤ n
            change P₁.size + 1 ≤ n + 1 at hle
            omega
  intro P
  exact aux P.size P le_rfl

/-- Standard structural induction principle on `Proc`. -/
@[elab_as_elim]
lemma recOn_proc {motive : Proc → Prop}
    (hzero : motive zero)
    (hinp : ∀ x y P, motive P → motive (inp x y P))
    (hout : ∀ x y P, motive P → motive (out x y P))
    (hpar : ∀ P Q, motive P → motive Q → motive (par P Q))
    (hres : ∀ x P, motive P → motive (res x P))
    (hrep : ∀ P, motive P → motive (rep P))
    (P : Proc) : motive P :=
  ind_avoiding ∅ hzero (fun x y P _ _ hP ↦ hinp x y P hP) hout hpar
    (fun x P _ _ hP ↦ hres x P hP) hrep P

end Proc

/-- $\pi$-calculus labelled transition actions:
input `inp x y` ($x(y)$), free output `out x y` ($\bar{x}y$),
bound output `bout x y` ($\bar{x}(y)$), and internal communication `tau` ($\tau$). -/
inductive Action : Type where
  | inp : Name → Name → Action
  | out : Name → Name → Action
  | bout : Name → Name → Action
  | tau : Action
  deriving DecidableEq

namespace Action

/-- Default transition label (`tau`). -/
instance : Inhabited Action := ⟨.tau⟩

/-- Transition labels contain distinct inhabitants (`tau` and `inp 0 1`). -/
instance : Nontrivial Action := ⟨⟨.tau, .inp 0 1, by decide⟩⟩

/-- Free names of an action (`fn(α)`). -/
@[expose] def freeNames : Action → Finset Name
  | .inp x _ => {x}
  | .out x y => {x, y}
  | .bout x _ => {x}
  | .tau => ∅

@[simp]
lemma freeNames_inp (x y : Name) : (Action.inp x y).freeNames = {x} := rfl

@[simp]
lemma freeNames_out (x y : Name) : (Action.out x y).freeNames = {x, y} := rfl

@[simp]
lemma freeNames_bout (x y : Name) : (Action.bout x y).freeNames = {x} := rfl

@[simp]
lemma freeNames_tau : Action.tau.freeNames = ∅ := rfl

/-- Bound names of an action (`bn(α)`). -/
@[expose] def boundNames : Action → Finset Name
  | .inp _ y => {y}
  | .out _ _ => ∅
  | .bout _ y => {y}
  | .tau => ∅

@[simp]
lemma boundNames_inp (x y : Name) : (Action.inp x y).boundNames = {y} := rfl

@[simp]
lemma boundNames_out (x y : Name) : (Action.out x y).boundNames = ∅ := rfl

@[simp]
lemma boundNames_bout (x y : Name) : (Action.bout x y).boundNames = {y} := rfl

@[simp]
lemma boundNames_tau : Action.tau.boundNames = ∅ := rfl

/-- All names occurring in an action (`n(α) = fn(α) ∪ bn(α)`). -/
@[expose] def names (α : Action) : Finset Name :=
  α.freeNames ∪ α.boundNames

lemma names_def (α : Action) : α.names = α.freeNames ∪ α.boundNames := rfl

@[simp]
lemma names_inp (x y : Name) : (Action.inp x y).names = {x, y} := by
  ext z; simp [names]

@[simp]
lemma names_out (x y : Name) : (Action.out x y).names = {x, y} := by
  ext z; simp [names]

@[simp]
lemma names_bout (x y : Name) : (Action.bout x y).names = {x, y} := by
  ext z; simp [names]

@[simp]
lemma names_tau : Action.tau.names = ∅ := rfl

/-- Equivariant action of a name permutation `π : Equiv.Perm Name` on actions. -/
@[expose] def perm (π : Equiv.Perm Name) : Action → Action
  | .inp x y => .inp (π x) (π y)
  | .out x y => .out (π x) (π y)
  | .bout x y => .bout (π x) (π y)
  | .tau => .tau

@[simp]
lemma perm_inp (π : Equiv.Perm Name) (x y : Name) :
    (Action.inp x y).perm π = .inp (π x) (π y) := rfl

@[simp]
lemma perm_out (π : Equiv.Perm Name) (x y : Name) :
    (Action.out x y).perm π = .out (π x) (π y) := rfl

@[simp]
lemma perm_bout (π : Equiv.Perm Name) (x y : Name) :
    (Action.bout x y).perm π = .bout (π x) (π y) := rfl

@[simp]
lemma perm_tau (π : Equiv.Perm Name) : Action.tau.perm π = .tau := rfl

/-- Swapping two names `a` and `b` everywhere in an action. -/
@[expose] def swap (a b : Name) (α : Action) : Action :=
  α.perm (Equiv.swap a b)

lemma swap_def (a b : Name) (α : Action) : α.swap a b = α.perm (Equiv.swap a b) := rfl

@[simp]
lemma swap_inp (a b x y : Name) :
    (Action.inp x y).swap a b = .inp (Equiv.swap a b x) (Equiv.swap a b y) := rfl

@[simp]
lemma swap_out (a b x y : Name) :
    (Action.out x y).swap a b = .out (Equiv.swap a b x) (Equiv.swap a b y) := rfl

@[simp]
lemma swap_bout (a b x y : Name) :
    (Action.bout x y).swap a b = .bout (Equiv.swap a b x) (Equiv.swap a b y) := rfl

@[simp]
lemma swap_tau (a b : Name) : Action.tau.swap a b = .tau := rfl

@[simp]
lemma perm_one (α : Action) : α.perm 1 = α := by
  cases α <;> rfl

@[simp]
lemma perm_mul (π₁ π₂ : Equiv.Perm Name) (α : Action) :
    α.perm (π₁ * π₂) = (α.perm π₂).perm π₁ := by
  cases α <;> rfl

@[simp]
lemma swap_swap (a b : Name) (α : Action) : (α.swap a b).swap a b = α := by
  rw [swap_def, swap_def, ← perm_mul]
  simp only [Equiv.swap_mul_self]
  exact perm_one α

lemma mem_freeNames_perm {π : Equiv.Perm Name} {α : Action} {z : Name} :
    z ∈ (α.perm π).freeNames ↔ π⁻¹ z ∈ α.freeNames := by
  cases α with
  | inp x y => simp [Equiv.eq_symm_apply, eq_comm]
  | out x y => simp [Equiv.eq_symm_apply, eq_comm]
  | bout x y => simp [Equiv.eq_symm_apply, eq_comm]
  | tau => simp

lemma mem_boundNames_perm {π : Equiv.Perm Name} {α : Action} {z : Name} :
    z ∈ (α.perm π).boundNames ↔ π⁻¹ z ∈ α.boundNames := by
  cases α with
  | inp x y => simp [Equiv.eq_symm_apply, eq_comm]
  | out x y => simp
  | bout x y => simp [Equiv.eq_symm_apply, eq_comm]
  | tau => simp

lemma mem_names_perm {π : Equiv.Perm Name} {α : Action} {z : Name} :
    z ∈ (α.perm π).names ↔ π⁻¹ z ∈ α.names := by
  simp only [names_def, Finset.mem_union, mem_freeNames_perm, mem_boundNames_perm]

/-- Substitution on actions, replacing free names according to `σ` while preserving bound names. -/
@[expose] def subst (σ : Subst) : Action → Action
  | .inp x y => .inp (σ x) y
  | .out x y => .out (σ x) (σ y)
  | .bout x y => .bout (σ x) y
  | .tau => .tau

@[simp]
lemma subst_inp (σ : Subst) (x y : Name) :
    (Action.inp x y).subst σ = .inp (σ x) y := rfl

@[simp]
lemma subst_out (σ : Subst) (x y : Name) :
    (Action.out x y).subst σ = .out (σ x) (σ y) := rfl

@[simp]
lemma subst_bout (σ : Subst) (x y : Name) :
    (Action.bout x y).subst σ = .bout (σ x) y := rfl

@[simp]
lemma subst_tau (σ : Subst) : Action.tau.subst σ = .tau := rfl

@[simp]
lemma subst_id (α : Action) : α.subst Subst.id = α := by
  cases α <;> rfl

lemma subst_subst (α : Action) (σ τ : Subst) :
    (α.subst σ).subst τ = α.subst (τ.comp σ) := by
  cases α <;> rfl

lemma subst_eq_tau_iff (σ : Subst) (α : Action) : α.subst σ = .tau ↔ α = .tau := by
  cases α <;> simp

end Action

end Papers.arxiv_2607_12652.PiCalculus
