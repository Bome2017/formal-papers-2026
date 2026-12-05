module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Niederhauser, Aart Middeldorp,
   "Towards an HRS Category in TermCOMP", arXiv:2606.25448, https://arxiv.org/abs/2606.25448.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25448.Examples

/-! # Formalized Examples 2 and 4

This module formalizes the remaining two examples from Niederhauser and Middeldorp,
*Towards an HRS Category in TermCOMP* (`arXiv:2606.25448`):

* **Example 2** (`exa:eprs`, `main.tex:488-519`): the 3-rule disjoint-union `case`/`inl`/`inr`
  EPRS and well-behaved STMRS.
* **Example 4** (`main.tex:728-749`): all seven terms classifying well-behaved, strictly
  quasi-well-behaved, and non-quasi-well-behaved terms.
-/

public section

namespace Papers.arxiv_2606_25448

open Cslib.LambdaCalculus.LocallyNameless.Stlc

/-! ### Example 2 (`exa:eprs`, `main.tex:488-519`): Disjoint-Union `case` System -/

section Example2

/-- Sorts $\mathsf{a}, \mathsf{b}, \mathsf{u}$ of Example 2. -/
inductive Ex2Sort
  /-- Sort $\mathsf{a}$. -/
  | a
  /-- Sort $\mathsf{b}$. -/
  | b
  /-- Sort $\mathsf{u} = \mathsf{a} \uplus \mathsf{b}$. -/
  | u
  deriving DecidableEq

/-- Function symbols $\mathsf{inl}, \mathsf{inr}, \mathsf{case}$ of Example 2. -/
inductive Ex2Fun
  /-- $\mathsf{inl} : \mathsf{a} \to \mathsf{u}$. -/
  | inl
  /-- $\mathsf{inr} : \mathsf{b} \to \mathsf{u}$. -/
  | inr
  /-- $\mathsf{case} : \mathsf{u} \to (\mathsf{a} \to \mathsf{u}) \to (\mathsf{b} \to \mathsf{u})
  \to \mathsf{u}$. -/
  | case
  deriving DecidableEq

/-- Signature of Example 2 (`exa:eprs`). -/
@[expose] def ex2Sig : Signature Ex2Sort Ex2Fun (IndexedVar Ex2Sort) :=
  mkIndexedSignature .a fun
    | .inl => .base .a ⤳ .base .u
    | .inr => .base .b ⤳ .base .u
    | .case => .base .u ⤳ (.base .a ⤳ .base .u) ⤳ (.base .b ⤳ .base .u) ⤳ .base .u

/-- Terms over the Example 2 signature. -/
abbrev Ex2Term := TTerm Ex2Sort Ex2Fun (IndexedVar Ex2Sort)

/-- Variable $x : \mathsf{a}$ of Example 2. -/
@[expose] def ex2X : IndexedVar Ex2Sort := ⟨.base .a, 0⟩
/-- Variable $y : \mathsf{b}$ of Example 2. -/
@[expose] def ex2Y : IndexedVar Ex2Sort := ⟨.base .b, 0⟩
/-- Variable $z : \mathsf{u}$ of Example 2. -/
@[expose] def ex2Z : IndexedVar Ex2Sort := ⟨.base .u, 0⟩
/-- Variable $F : \mathsf{a} \to \mathsf{u}$ of Example 2. -/
@[expose] def ex2F : IndexedVar Ex2Sort := ⟨.base .a ⤳ .base .u, 0⟩
/-- Variable $G : \mathsf{b} \to \mathsf{u}$ of Example 2. -/
@[expose] def ex2G : IndexedVar Ex2Sort := ⟨.base .b ⤳ .base .u, 0⟩
/-- Variable $H : \mathsf{u} \to \mathsf{u}$ of Example 2. -/
@[expose] def ex2H : IndexedVar Ex2Sort := ⟨.base .u ⤳ .base .u, 0⟩

/-- Rule 1 of Example 2: $\mathsf{case}\,(\mathsf{inl}\,x)\,F\,G \to F\,x$. -/
@[expose] def ex2Rule1 : Rule Ex2Sort Ex2Fun (IndexedVar Ex2Sort) where
  lhs := (TTerm.fvar (.inl .case)).multiApp
    [(TTerm.fvar (.inl .inl)).app (.fvar (.inr ex2X)), .fvar (.inr ex2F), .fvar (.inr ex2G)]
  rhs := (TTerm.fvar (.inr ex2F)).app (.fvar (.inr ex2X))

/-- Rule 2 of Example 2: $\mathsf{case}\,(\mathsf{inr}\,y)\,F\,G \to G\,y$. -/
@[expose] def ex2Rule2 : Rule Ex2Sort Ex2Fun (IndexedVar Ex2Sort) where
  lhs := (TTerm.fvar (.inl .case)).multiApp
    [(TTerm.fvar (.inl .inr)).app (.fvar (.inr ex2Y)), .fvar (.inr ex2F), .fvar (.inr ex2G)]
  rhs := (TTerm.fvar (.inr ex2G)).app (.fvar (.inr ex2Y))

/-- Rule 3 of Example 2:
$\mathsf{case}\,z\,(\lambda w.\,H\,(\mathsf{inl}\,w))\,(\lambda w.\,H\,(\mathsf{inr}\,w)) \to
H\,z$. -/
@[expose] def ex2Rule3 : Rule Ex2Sort Ex2Fun (IndexedVar Ex2Sort) where
  lhs := (TTerm.fvar (.inl .case)).multiApp
    [.fvar (.inr ex2Z),
     .abs (.base .a) ((TTerm.fvar (.inr ex2H)).app ((TTerm.fvar (.inl .inl)).app (.bvar 0))),
     .abs (.base .b) ((TTerm.fvar (.inr ex2H)).app ((TTerm.fvar (.inl .inr)).app (.bvar 0)))]
  rhs := (TTerm.fvar (.inr ex2H)).app (.fvar (.inr ex2Z))

/-- The 3-rule EPRS / well-behaved STMRS $\mathcal{R}$ of Example 2 (`exa:eprs`). -/
@[expose] def ex2System : Set (Rule Ex2Sort Ex2Fun (IndexedVar Ex2Sort)) :=
  {ex2Rule1, ex2Rule2, ex2Rule3}

/-- Rule 1 of Example 2 is a well-behaved STMRS rule. -/
theorem example2_rule1_wb : IsWellBehavedSTMRSRule ex2Sig ex2Rule1 := by
  have hlty : HasType ex2Sig ex2Rule1.lhs (.base .u) :=
    HasType.app (HasType.app (HasType.app (HasType.fvar (sig := ex2Sig) (.inl .case))
      (HasType.app (HasType.fvar (sig := ex2Sig) (.inl .inl))
        (HasType.fvar (sig := ex2Sig) (.inr ex2X))))
      (HasType.fvar (sig := ex2Sig) (.inr ex2F))) (HasType.fvar (sig := ex2Sig) (.inr ex2G))
  have hrty : HasType ex2Sig ex2Rule1.rhs (.base .u) :=
    HasType.app (HasType.fvar (sig := ex2Sig) (.inr ex2F))
      (HasType.fvar (sig := ex2Sig) (.inr ex2X))
  have hlnf : IsBetaNF ex2Rule1.lhs := by
    dsimp only [ex2Rule1]
    rw [IsBetaNF.fvar_multiApp_iff]
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact (IsBetaNF.fvar_multiApp_iff (h := .inl Ex2Fun.inl) (args := [.fvar (.inr ex2X)])
          rfl).mpr (by simp [nf_fvar])
      · exact nf_fvar _
      · exact nf_fvar _
    · rfl
  have hrnf : IsBetaNF ex2Rule1.rhs :=
    (IsBetaNF.fvar_multiApp_iff (h := .inr ex2F) (args := [.fvar (.inr ex2X)])
      rfl).mpr (by simp [nf_fvar])
  have hfv_lhs : ex2Rule1.lhs.fvVars = {ex2X, ex2F, ex2G} := by
    ext v; simp [ex2Rule1]
  have hfv : ex2Rule1.rhs.fvVars ⊆ ex2Rule1.lhs.fvVars := by
    rw [hfv_lhs]; simp [ex2Rule1, Finset.subset_iff]
  have hlhs_sub : ∀ x ∈ ex2Rule1.lhs.fvVars, ∀ us,
      SubtermAvoiding ex2Sig ex2Rule1.lhs.fvVars ex2Rule1.lhs
        ((TTerm.fvar (.inr x)).multiApp us) →
      us = [] := by
    intro x _ us hsub
    rcases subtermAvoiding_fvar_inv hsub with ⟨hbad, _⟩ | ⟨a, ha, hsuba⟩
    · cases hbad
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rcases subtermAvoiding_fvar_inv (hd := .inl Ex2Fun.inl)
          (args := [.fvar (.inr ex2X)]) hsuba with ⟨hbad, _⟩ | ⟨b, hb, hsubb⟩
        · cases hbad
        · rw [List.mem_singleton] at hb; subst hb
          rcases subtermAvoiding_fvar_inv (args := []) hsubb with ⟨_, heq⟩ | ⟨_, hbad, _⟩
          · exact heq.symm
          · cases hbad
      · rcases subtermAvoiding_fvar_inv (args := []) hsuba with ⟨_, heq⟩ | ⟨_, hbad, _⟩
        · exact heq.symm
        · cases hbad
      · rcases subtermAvoiding_fvar_inv (args := []) hsuba with ⟨_, heq⟩ | ⟨_, hbad, _⟩
        · exact heq.symm
        · cases hbad
  have har : IsConsistentArity ex2Sig ex2Rule1 (fun _ ↦ 0) :=
    ⟨fun x hx us hsub ↦ by simp [hlhs_sub x hx us hsub], fun _ _ _ _ ↦ Nat.zero_le _⟩
  have hepat : IsEPAT ex2Sig ex2Rule1.lhs :=
    ⟨hlnf, fun x us hx hsub u hu ↦ by rw [hlhs_sub x hx us hsub] at hu; cases hu⟩
  refine ⟨⟨⟨.base .u, hlty, hrty⟩, hlnf, hrnf, hfv, ⟨.case, _, rfl⟩, hepat, ⟨_, har⟩⟩,
    ⟨.u, hlty, hrty⟩, ⟨fun _ ↦ 0, har, ?_, ?_⟩⟩
  · refine IsWellBehavedTerm.headApp (.inl Ex2Fun.case) _ Ex2Sort.u (fun _ h ↦ by cases h) hlty
      fun a ha ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · refine IsWellBehavedTerm.headApp (.inl Ex2Fun.inl) [.fvar (.inr ex2X)] Ex2Sort.u
        (fun _ h ↦ by cases h)
        (HasType.app (HasType.fvar (sig := ex2Sig) (.inl .inl))
          (HasType.fvar (sig := ex2Sig) (.inr ex2X))) fun b hb ↦ ?_
      rw [List.mem_singleton] at hb; subst hb
      exact IsWellBehavedTerm.varApp ex2X [] (.base .a) (by rw [hfv_lhs]; simp)
        (HasType.fvar (sig := ex2Sig) (.inr ex2X)) (by simp) (by simp) (by simp)
    · exact IsWellBehavedTerm.varApp ex2F [] _ (by rw [hfv_lhs]; simp)
        (HasType.fvar (sig := ex2Sig) (.inr ex2F)) (by simp) (by simp) (by simp)
    · exact IsWellBehavedTerm.varApp ex2G [] _ (by rw [hfv_lhs]; simp)
        (HasType.fvar (sig := ex2Sig) (.inr ex2G)) (by simp) (by simp) (by simp)
  · refine IsQuasiWellBehavedTerm.varAppAll ex2F [.fvar (.inr ex2X)] (.base .u)
      (by rw [hfv_lhs]; simp) hrty fun b hb ↦ ?_
    rw [List.mem_singleton] at hb; subst hb
    exact IsQuasiWellBehavedTerm.varAppAll ex2X [] (.base .a) (by rw [hfv_lhs]; simp)
      (HasType.fvar (sig := ex2Sig) (.inr ex2X)) (by simp)

/-- Rule 2 of Example 2 is a well-behaved STMRS rule. -/
theorem example2_rule2_wb : IsWellBehavedSTMRSRule ex2Sig ex2Rule2 := by
  have hlty : HasType ex2Sig ex2Rule2.lhs (.base .u) :=
    HasType.app (HasType.app (HasType.app (HasType.fvar (sig := ex2Sig) (.inl .case))
      (HasType.app (HasType.fvar (sig := ex2Sig) (.inl .inr))
        (HasType.fvar (sig := ex2Sig) (.inr ex2Y))))
      (HasType.fvar (sig := ex2Sig) (.inr ex2F))) (HasType.fvar (sig := ex2Sig) (.inr ex2G))
  have hrty : HasType ex2Sig ex2Rule2.rhs (.base .u) :=
    HasType.app (HasType.fvar (sig := ex2Sig) (.inr ex2G))
      (HasType.fvar (sig := ex2Sig) (.inr ex2Y))
  have hlnf : IsBetaNF ex2Rule2.lhs := by
    dsimp only [ex2Rule2]
    rw [IsBetaNF.fvar_multiApp_iff]
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact (IsBetaNF.fvar_multiApp_iff (h := .inl Ex2Fun.inr) (args := [.fvar (.inr ex2Y)])
          rfl).mpr (by simp [nf_fvar])
      · exact nf_fvar _
      · exact nf_fvar _
    · rfl
  have hrnf : IsBetaNF ex2Rule2.rhs :=
    (IsBetaNF.fvar_multiApp_iff (h := .inr ex2G) (args := [.fvar (.inr ex2Y)])
      rfl).mpr (by simp [nf_fvar])
  have hfv_lhs : ex2Rule2.lhs.fvVars = {ex2Y, ex2F, ex2G} := by
    ext v; simp [ex2Rule2]
  have hfv : ex2Rule2.rhs.fvVars ⊆ ex2Rule2.lhs.fvVars := by
    rw [hfv_lhs]; simp [ex2Rule2, Finset.subset_iff]
  have hlhs_sub : ∀ x ∈ ex2Rule2.lhs.fvVars, ∀ us,
      SubtermAvoiding ex2Sig ex2Rule2.lhs.fvVars ex2Rule2.lhs
        ((TTerm.fvar (.inr x)).multiApp us) →
      us = [] := by
    intro x _ us hsub
    rcases subtermAvoiding_fvar_inv hsub with ⟨hbad, _⟩ | ⟨a, ha, hsuba⟩
    · cases hbad
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rcases subtermAvoiding_fvar_inv (hd := .inl Ex2Fun.inr)
          (args := [.fvar (.inr ex2Y)]) hsuba with ⟨hbad, _⟩ | ⟨b, hb, hsubb⟩
        · cases hbad
        · rw [List.mem_singleton] at hb; subst hb
          rcases subtermAvoiding_fvar_inv (args := []) hsubb with ⟨_, heq⟩ | ⟨_, hbad, _⟩
          · exact heq.symm
          · cases hbad
      · rcases subtermAvoiding_fvar_inv (args := []) hsuba with ⟨_, heq⟩ | ⟨_, hbad, _⟩
        · exact heq.symm
        · cases hbad
      · rcases subtermAvoiding_fvar_inv (args := []) hsuba with ⟨_, heq⟩ | ⟨_, hbad, _⟩
        · exact heq.symm
        · cases hbad
  have har : IsConsistentArity ex2Sig ex2Rule2 (fun _ ↦ 0) :=
    ⟨fun x hx us hsub ↦ by simp [hlhs_sub x hx us hsub], fun _ _ _ _ ↦ Nat.zero_le _⟩
  have hepat : IsEPAT ex2Sig ex2Rule2.lhs :=
    ⟨hlnf, fun x us hx hsub u hu ↦ by rw [hlhs_sub x hx us hsub] at hu; cases hu⟩
  refine ⟨⟨⟨.base .u, hlty, hrty⟩, hlnf, hrnf, hfv, ⟨.case, _, rfl⟩, hepat, ⟨_, har⟩⟩,
    ⟨.u, hlty, hrty⟩, ⟨fun _ ↦ 0, har, ?_, ?_⟩⟩
  · refine IsWellBehavedTerm.headApp (.inl Ex2Fun.case) _ Ex2Sort.u (fun _ h ↦ by cases h) hlty
      fun a ha ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · refine IsWellBehavedTerm.headApp (.inl Ex2Fun.inr) [.fvar (.inr ex2Y)] Ex2Sort.u
        (fun _ h ↦ by cases h)
        (HasType.app (HasType.fvar (sig := ex2Sig) (.inl .inr))
          (HasType.fvar (sig := ex2Sig) (.inr ex2Y))) fun b hb ↦ ?_
      rw [List.mem_singleton] at hb; subst hb
      exact IsWellBehavedTerm.varApp ex2Y [] (.base .b) (by rw [hfv_lhs]; simp)
        (HasType.fvar (sig := ex2Sig) (.inr ex2Y)) (by simp) (by simp) (by simp)
    · exact IsWellBehavedTerm.varApp ex2F [] _ (by rw [hfv_lhs]; simp)
        (HasType.fvar (sig := ex2Sig) (.inr ex2F)) (by simp) (by simp) (by simp)
    · exact IsWellBehavedTerm.varApp ex2G [] _ (by rw [hfv_lhs]; simp)
        (HasType.fvar (sig := ex2Sig) (.inr ex2G)) (by simp) (by simp) (by simp)
  · refine IsQuasiWellBehavedTerm.varAppAll ex2G [.fvar (.inr ex2Y)] (.base .u)
      (by rw [hfv_lhs]; simp) hrty fun b hb ↦ ?_
    rw [List.mem_singleton] at hb; subst hb
    exact IsQuasiWellBehavedTerm.varAppAll ex2Y [] (.base .b) (by rw [hfv_lhs]; simp)
      (HasType.fvar (sig := ex2Sig) (.inr ex2Y)) (by simp)

/-- Rule 3 of Example 2 is a well-behaved STMRS rule (with $\mathrm{ar}(H) = 1$,
$\mathrm{ar}(z) = 0$). -/
theorem example2_rule3_wb : IsWellBehavedSTMRSRule ex2Sig ex2Rule3 := by
  have : Infinite (IndexedVar Ex2Sort) := ex2Sig.infinite_var
  let ar3 : IndexedVar Ex2Sort → ℕ := fun v ↦ if v = ex2H then 1 else 0
  have hbranchA_ty : HasType ex2Sig
      (.abs (.base .a) ((TTerm.fvar (.inr ex2H)).app ((TTerm.fvar (.inl .inl)).app (.bvar 0))))
      (.base .a ⤳ .base .u) := by
    refine HasType.abs_of_var (x := ex2X) rfl (by simp [ex2X, ex2H]) ?_
    exact HasType.app (HasType.fvar (sig := ex2Sig) (.inr ex2H))
      (HasType.app (HasType.fvar (sig := ex2Sig) (.inl .inl))
        (HasType.fvar (sig := ex2Sig) (.inr ex2X)))
  have hbranchB_ty : HasType ex2Sig
      (.abs (.base .b) ((TTerm.fvar (.inr ex2H)).app ((TTerm.fvar (.inl .inr)).app (.bvar 0))))
      (.base .b ⤳ .base .u) := by
    refine HasType.abs_of_var (x := ex2Y) rfl (by simp [ex2Y, ex2H]) ?_
    exact HasType.app (HasType.fvar (sig := ex2Sig) (.inr ex2H))
      (HasType.app (HasType.fvar (sig := ex2Sig) (.inl .inr))
        (HasType.fvar (sig := ex2Sig) (.inr ex2Y)))
  have hlty : HasType ex2Sig ex2Rule3.lhs (.base .u) :=
    HasType.app (HasType.app (HasType.app (HasType.fvar (sig := ex2Sig) (.inl .case))
      (HasType.fvar (sig := ex2Sig) (.inr ex2Z))) hbranchA_ty) hbranchB_ty
  have hrty : HasType ex2Sig ex2Rule3.rhs (.base .u) :=
    HasType.app (HasType.fvar (sig := ex2Sig) (.inr ex2H))
      (HasType.fvar (sig := ex2Sig) (.inr ex2Z))
  have hlnf : IsBetaNF ex2Rule3.lhs := by
    dsimp only [ex2Rule3]
    rw [IsBetaNF.fvar_multiApp_iff]
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact nf_fvar _
      · refine IsBetaNF.of_open_var (x := ex2X) ?_
        refine (IsBetaNF.fvar_multiApp_iff (h := .inr ex2H)
          (args := [(TTerm.fvar (.inl Ex2Fun.inl)).app (.fvar (.inr ex2X))]) rfl).mpr fun b hb ↦ ?_
        rw [List.mem_singleton] at hb; subst hb
        exact (IsBetaNF.fvar_multiApp_iff (h := .inl Ex2Fun.inl) (args := [.fvar (.inr ex2X)])
          rfl).mpr (by simp [nf_fvar])
      · refine IsBetaNF.of_open_var (x := ex2Y) ?_
        refine (IsBetaNF.fvar_multiApp_iff (h := .inr ex2H)
          (args := [(TTerm.fvar (.inl Ex2Fun.inr)).app (.fvar (.inr ex2Y))]) rfl).mpr fun b hb ↦ ?_
        rw [List.mem_singleton] at hb; subst hb
        exact (IsBetaNF.fvar_multiApp_iff (h := .inl Ex2Fun.inr) (args := [.fvar (.inr ex2Y)])
          rfl).mpr (by simp [nf_fvar])
    · rfl
  have hrnf : IsBetaNF ex2Rule3.rhs :=
    (IsBetaNF.fvar_multiApp_iff (h := .inr ex2H) (args := [.fvar (.inr ex2Z)])
      rfl).mpr (by simp [nf_fvar])
  have hfv_lhs : ex2Rule3.lhs.fvVars = {ex2Z, ex2H} := by
    simp [ex2Rule3]
  have hfv : ex2Rule3.rhs.fvVars ⊆ ex2Rule3.lhs.fvVars := by
    rw [hfv_lhs]; simp [ex2Rule3, Finset.subset_iff]
  have hlhs_sub : ∀ x ∈ ex2Rule3.lhs.fvVars, ∀ us,
      SubtermAvoiding ex2Sig ex2Rule3.lhs.fvVars ex2Rule3.lhs
        ((TTerm.fvar (.inr x)).multiApp us) →
      (x = ex2Z ∧ us = []) ∨
      (x = ex2H ∧ ∃ (c : Ex2Fun) (w : IndexedVar Ex2Sort),
        w ∉ ex2Rule3.lhs.fvVars ∧ us = [(TTerm.fvar (.inl c)).app (.fvar (.inr w))]) := by
    intro x hxW us hsub
    rcases subtermAvoiding_fvar_inv hsub with ⟨hbad, _⟩ | ⟨a, ha, hsuba⟩
    · cases hbad
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rcases subtermAvoiding_fvar_inv (args := []) hsuba with ⟨heq, hus⟩ | ⟨_, hbad, _⟩
        · exact Or.inl ⟨(Sum.inr.inj heq).symm, hus.symm⟩
        · cases hbad
      · obtain ⟨w, _, hwW, _, hsubw⟩ := subtermAvoiding_abs_inv hsuba
        have hopenw : ((TTerm.fvar (.inr ex2H) : Ex2Term).app
            ((TTerm.fvar (.inl Ex2Fun.inl)).app (.bvar 0))).open' (.fvar (.inr w)) =
            (TTerm.fvar (.inr ex2H) : Ex2Term).multiApp
              [(TTerm.fvar (.inl Ex2Fun.inl)).app (.fvar (.inr w))] := rfl
        rw [hopenw] at hsubw
        rcases subtermAvoiding_fvar_inv hsubw with ⟨heq, hus⟩ | ⟨b, hb, hsubb⟩
        · exact Or.inr ⟨(Sum.inr.inj heq).symm, .inl, w, hwW, hus.symm⟩
        · rw [List.mem_singleton] at hb; subst hb
          rcases subtermAvoiding_fvar_inv (hd := .inl Ex2Fun.inl)
            (args := [.fvar (.inr w)]) hsubb with ⟨hbad, _⟩ | ⟨c, hc, hsubc⟩
          · cases hbad
          · rw [List.mem_singleton] at hc; subst hc
            rcases subtermAvoiding_fvar_inv (args := []) hsubc with ⟨heq, _⟩ | ⟨_, hbad, _⟩
            · cases Sum.inr.inj heq; exact (hwW hxW).elim
            · cases hbad
      · obtain ⟨w, _, hwW, _, hsubw⟩ := subtermAvoiding_abs_inv hsuba
        have hopenw : ((TTerm.fvar (.inr ex2H) : Ex2Term).app
            ((TTerm.fvar (.inl Ex2Fun.inr)).app (.bvar 0))).open' (.fvar (.inr w)) =
            (TTerm.fvar (.inr ex2H) : Ex2Term).multiApp
              [(TTerm.fvar (.inl Ex2Fun.inr)).app (.fvar (.inr w))] := rfl
        rw [hopenw] at hsubw
        rcases subtermAvoiding_fvar_inv hsubw with ⟨heq, hus⟩ | ⟨b, hb, hsubb⟩
        · exact Or.inr ⟨(Sum.inr.inj heq).symm, .inr, w, hwW, hus.symm⟩
        · rw [List.mem_singleton] at hb; subst hb
          rcases subtermAvoiding_fvar_inv (hd := .inl Ex2Fun.inr)
            (args := [.fvar (.inr w)]) hsubb with ⟨hbad, _⟩ | ⟨c, hc, hsubc⟩
          · cases hbad
          · rw [List.mem_singleton] at hc; subst hc
            rcases subtermAvoiding_fvar_inv (args := []) hsubc with ⟨heq, _⟩ | ⟨_, hbad, _⟩
            · cases Sum.inr.inj heq; exact (hwW hxW).elim
            · cases hbad
  have har : IsConsistentArity ex2Sig ex2Rule3 ar3 := by
    refine ⟨fun x hxW us hsub ↦ ?_, fun x hxW us hsub ↦ ?_⟩
    · rcases hlhs_sub x hxW us hsub with ⟨rfl, rfl⟩ | ⟨rfl, _, _, _, rfl⟩
      · simp [ar3, ex2Z, ex2H]
      · simp [ar3]
    · rcases subtermAvoiding_fvar_inv (hd := .inr ex2H) (args := [.fvar (.inr ex2Z)]) hsub with
        ⟨heq, rfl⟩ | ⟨b, hb, hsubb⟩
      · cases Sum.inr.inj heq; simp [ar3]
      · rw [List.mem_singleton] at hb; subst hb
        rcases subtermAvoiding_fvar_inv (args := []) hsubb with ⟨heq, rfl⟩ | ⟨_, hbad, _⟩
        · cases Sum.inr.inj heq; simp [ar3, ex2Z, ex2H]
        · cases hbad
  have hepat : IsEPAT ex2Sig ex2Rule3.lhs := by
    refine ⟨hlnf, fun x us hxW hsub u hu ↦ ?_⟩
    rcases hlhs_sub x hxW us hsub with ⟨_, rfl⟩ | ⟨_, c, w, hwW, rfl⟩
    · cases hu
    · rw [List.mem_singleton] at hu; subst hu
      refine ⟨⟨(TTerm.fvar (.inl c)).app (.fvar (.inr w)), .refl _, by simp⟩, ?_⟩
      simp [Finset.disjoint_singleton_left, hwW]
  refine ⟨⟨⟨.base .u, hlty, hrty⟩, hlnf, hrnf, hfv, ⟨.case, _, rfl⟩, hepat, ⟨ar3, har⟩⟩,
    ⟨.u, hlty, hrty⟩, ⟨ar3, har, ?_, ?_⟩⟩
  · refine IsWellBehavedTerm.headApp (.inl Ex2Fun.case) _ Ex2Sort.u (fun _ h ↦ by cases h) hlty
      fun a ha ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact IsWellBehavedTerm.varApp ex2Z [] (.base .u) (by rw [hfv_lhs]; simp)
        (HasType.fvar (sig := ex2Sig) (.inr ex2Z)) (by simp) (by simp) (by simp)
    · refine IsWellBehavedTerm.abs_of_var (x := ex2X) rfl
        (by rw [hfv_lhs]; simp [ex2X, ex2Z, ex2H]) (by simp [ex2X, ex2H])
        (HasType.app (HasType.fvar (sig := ex2Sig) (.inr ex2H))
          (HasType.app (HasType.fvar (sig := ex2Sig) (.inl .inl))
            (HasType.fvar (sig := ex2Sig) (.inr ex2X)))) ?_
      exact IsWellBehavedTerm.varApp (W := ex2Rule3.lhs.fvVars) (ar := ar3) ex2H
        [(TTerm.fvar (.inl Ex2Fun.inl)).app (.fvar (.inr ex2X))]
        (.base .u) (by rw [hfv_lhs]; simp)
        (HasType.app (HasType.fvar (sig := ex2Sig) (.inr ex2H))
          (HasType.app (HasType.fvar (sig := ex2Sig) (.inl Ex2Fun.inl))
            (HasType.fvar (sig := ex2Sig) (.inr ex2X))))
        (fun i hi _ ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact ⟨.inl Ex2Fun.inl, rfl⟩)
        (fun i hi _ t ht ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simp only [List.getElem_cons_zero, TTerm.spineArgs_app, TTerm.spineArgs_fvar,
            List.nil_append, List.mem_singleton] at ht
          subst ht
          exact IsWellBehavedTerm.headApp (.inr ex2X) [] Ex2Sort.a
            (fun w hw ↦ by cases Sum.inr.inj hw; rw [hfv_lhs]; simp [ex2X, ex2Z, ex2H])
            (HasType.fvar (sig := ex2Sig) (.inr ex2X)) (by simp))
        (fun i hi hge ↦ by simp [ar3] at hi hge; omega)
    · refine IsWellBehavedTerm.abs_of_var (x := ex2Y) rfl
        (by rw [hfv_lhs]; simp [ex2Y, ex2Z, ex2H]) (by simp [ex2Y, ex2H])
        (HasType.app (HasType.fvar (sig := ex2Sig) (.inr ex2H))
          (HasType.app (HasType.fvar (sig := ex2Sig) (.inl .inr))
            (HasType.fvar (sig := ex2Sig) (.inr ex2Y)))) ?_
      exact IsWellBehavedTerm.varApp (W := ex2Rule3.lhs.fvVars) (ar := ar3) ex2H
        [(TTerm.fvar (.inl Ex2Fun.inr)).app (.fvar (.inr ex2Y))]
        (.base .u) (by rw [hfv_lhs]; simp)
        (HasType.app (HasType.fvar (sig := ex2Sig) (.inr ex2H))
          (HasType.app (HasType.fvar (sig := ex2Sig) (.inl Ex2Fun.inr))
            (HasType.fvar (sig := ex2Sig) (.inr ex2Y))))
        (fun i hi _ ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact ⟨.inl Ex2Fun.inr, rfl⟩)
        (fun i hi _ t ht ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          simp only [List.getElem_cons_zero, TTerm.spineArgs_app, TTerm.spineArgs_fvar,
            List.nil_append, List.mem_singleton] at ht
          subst ht
          exact IsWellBehavedTerm.headApp (.inr ex2Y) [] Ex2Sort.b
            (fun w hw ↦ by cases Sum.inr.inj hw; rw [hfv_lhs]; simp [ex2Y, ex2Z, ex2H])
            (HasType.fvar (sig := ex2Sig) (.inr ex2Y)) (by simp))
        (fun i hi hge ↦ by simp [ar3] at hi hge; omega)
  · refine IsQuasiWellBehavedTerm.varAppAll ex2H [.fvar (.inr ex2Z)] (.base .u)
      (by rw [hfv_lhs]; simp) hrty fun b hb ↦ ?_
    rw [List.mem_singleton] at hb; subst hb
    exact IsQuasiWellBehavedTerm.varAppAll ex2Z [] (.base .u) (by rw [hfv_lhs]; simp)
      (HasType.fvar (sig := ex2Sig) (.inr ex2Z)) (by simp)

/-- **Example 2** (`exa:eprs`, `main.tex:488-519`): the disjoint-union `case` system is a
well-behaved STMRS. -/
theorem example2_isWellBehavedSTMRS : IsWellBehavedSTMRS ex2Sig ex2System := by
  intro r hr
  rcases hr with rfl | rfl | rfl
  · exact example2_rule1_wb
  · exact example2_rule2_wb
  · exact example2_rule3_wb

/-- **Example 2** (`exa:eprs`): the disjoint-union `case` system is an EPRS. -/
theorem example2_isEPRS : IsEPRS ex2Sig ex2System :=
  example2_isWellBehavedSTMRS.toEPRS

end Example2

/-! ### Example 4 (`main.tex:728-749`): Well-Behaved vs. Quasi-Well-Behaved Terms -/

section Example4

/-- Function symbols $\mathsf{f} : (\mathsf{a} \to \mathsf{a}) \to \mathsf{a} \to \mathsf{a}$ and
$\mathsf{g} : \mathsf{a} \to \mathsf{a}$ of Example 4. -/
inductive Ex4Fun
  /-- $\mathsf{f} : (\mathsf{a} \to \mathsf{a}) \to \mathsf{a} \to \mathsf{a}$. -/
  | f
  /-- $\mathsf{g} : \mathsf{a} \to \mathsf{a}$. -/
  | g
  deriving DecidableEq

/-- Signature of Example 4 (`main.tex:729-733`). -/
@[expose] def ex4Sig : Signature Unit Ex4Fun (IndexedVar Unit) :=
  mkIndexedSignature () fun
    | .f => (.base () ⤳ .base ()) ⤳ .base () ⤳ .base ()
    | .g => .base () ⤳ .base ()

/-- Terms over the Example 4 signature. -/
abbrev Ex4Term := TTerm Unit Ex4Fun (IndexedVar Unit)

/-- Variable $x : \mathsf{a}$ of Example 4. -/
@[expose] def ex4X : IndexedVar Unit := ⟨.base (), 0⟩
/-- Variable $F : \mathsf{a} \to \mathsf{a}$ of Example 4. -/
@[expose] def ex4F : IndexedVar Unit := ⟨.base () ⤳ .base (), 0⟩
/-- Variable $G : (\mathsf{a} \to \mathsf{a}) \to \mathsf{a} \to \mathsf{a}$ of Example 4. -/
@[expose] def ex4G : IndexedVar Unit := ⟨(.base () ⤳ .base ()) ⤳ .base () ⤳ .base (), 0⟩
/-- Variable set $W = \{F, G\}$ of Example 4. -/
@[expose] def ex4W : Finset (IndexedVar Unit) := {ex4F, ex4G}
/-- Arity function of Example 4: $\mathrm{ar}(F) = 0$, $\mathrm{ar}(G) = 1$. -/
@[expose] def ex4Ar : IndexedVar Unit → ℕ := fun v ↦ if v = ex4G then 1 else 0

/-- Term $\mathsf{f}\,F\,x$ of Example 4 (well-behaved). -/
@[expose] def ex4WB1 : Ex4Term :=
  (TTerm.fvar (.inl .f)).multiApp [.fvar (.inr ex4F), .fvar (.inr ex4X)]
/-- Term $\mathsf{f}\,(\lambda z.\,F\,z)\,x$ of Example 4 (well-behaved). -/
@[expose] def ex4WB2 : Ex4Term :=
  (TTerm.fvar (.inl .f)).multiApp
    [.abs (.base ()) ((TTerm.fvar (.inr ex4F)).app (.bvar 0)), .fvar (.inr ex4X)]
/-- Term $\mathsf{f}\,(G\,\mathsf{g})\,x$ of Example 4 (well-behaved). -/
@[expose] def ex4WB3 : Ex4Term :=
  (TTerm.fvar (.inl .f)).multiApp
    [(TTerm.fvar (.inr ex4G)).app (.fvar (.inl .g)), .fvar (.inr ex4X)]
/-- Term $\mathsf{f}\,(\lambda z.\,G\,\mathsf{g}\,z)\,x$ of Example 4 (well-behaved). -/
@[expose] def ex4WB4 : Ex4Term :=
  (TTerm.fvar (.inl .f)).multiApp
    [.abs (.base ()) ((TTerm.fvar (.inr ex4G)).multiApp [.fvar (.inl .g), .bvar 0]),
     .fvar (.inr ex4X)]

/-- Term $\mathsf{f}\,(G\,(\lambda w.\,\mathsf{g}\,w))\,x$ of Example 4
(quasi-well-behaved, not well-behaved). -/
@[expose] def ex4QOnly1 : Ex4Term :=
  (TTerm.fvar (.inl .f)).multiApp
    [(TTerm.fvar (.inr ex4G)).app (.abs (.base ()) ((TTerm.fvar (.inl .g)).app (.bvar 0))),
     .fvar (.inr ex4X)]
/-- Term $\mathsf{f}\,(\lambda z.\,G\,(\lambda w.\,\mathsf{g}\,w)\,z)\,x$ of Example 4
(quasi-well-behaved, not well-behaved). -/
@[expose] def ex4QOnly2 : Ex4Term :=
  (TTerm.fvar (.inl .f)).multiApp
    [.abs (.base ()) ((TTerm.fvar (.inr ex4G)).multiApp
      [.abs (.base ()) ((TTerm.fvar (.inl .g)).app (.bvar 0)), .bvar 0]),
     .fvar (.inr ex4X)]

/-- Term $\mathsf{f}\,F$ of Example 4 (neither well-behaved nor quasi-well-behaved). -/
@[expose] def ex4Neither : Ex4Term := (TTerm.fvar (.inl .f)).app (.fvar (.inr ex4F))

private theorem ex4_wb_fvar_inv {h : Ex4Fun ⊕ IndexedVar Unit} {args : List Ex4Term}
    (hwb : IsWellBehavedTerm ex4Sig ex4W ex4Ar ((TTerm.fvar h).multiApp args)) :
    ((∀ x, h = .inr x → x ∉ ex4W) ∧
      (∃ ι, HasType ex4Sig ((TTerm.fvar h).multiApp args) (.base ι)) ∧
      ∀ a ∈ args, IsWellBehavedTerm ex4Sig ex4W ex4Ar a) ∨
    (∃ x ∈ ex4W, h = .inr x ∧
      ∀ (i : ℕ) (hi : i < args.length), i < ex4Ar x →
        ∃ hd : Ex4Fun ⊕ IndexedVar Unit, args[i].spineHead = .fvar hd) := by
  generalize heq : (TTerm.fvar h).multiApp args = t at hwb
  cases hwb with
  | abs _ _ _ _ _ _ =>
    have hh := congrArg TTerm.spineHead heq
    rw [TTerm.spineHead_multiApp] at hh; cases hh
  | headApp h' args' ι hnot ht hargs =>
    rw [TTerm.multiApp_eq_iff_of_isHeadTerm
      (show (TTerm.fvar h).IsHeadTerm from trivial)
      (show (TTerm.fvar h').IsHeadTerm from trivial)] at heq
    obtain ⟨h1, rfl⟩ := heq
    cases h1
    exact Or.inl ⟨hnot, ⟨ι, ht⟩, hargs⟩
  | varApp x args' _ hxW _ hheads _ _ =>
    rw [TTerm.multiApp_eq_iff_of_isHeadTerm
      (show (TTerm.fvar h).IsHeadTerm from trivial)
      (show (TTerm.fvar (.inr x)).IsHeadTerm from trivial)] at heq
    obtain ⟨h1, rfl⟩ := heq
    cases h1
    exact Or.inr ⟨x, hxW, rfl, hheads⟩

/-- **Example 4** (`main.tex:736-740`): the first four terms are well-behaved (and hence
quasi-well-behaved). -/
theorem example4_wellBehaved :
    IsWellBehavedTerm ex4Sig ex4W ex4Ar ex4WB1 ∧
    IsWellBehavedTerm ex4Sig ex4W ex4Ar ex4WB2 ∧
    IsWellBehavedTerm ex4Sig ex4W ex4Ar ex4WB3 ∧
    IsWellBehavedTerm ex4Sig ex4W ex4Ar ex4WB4 := by
  have hx_notW : ex4X ∉ ex4W := by simp [ex4W, ex4X, ex4F, ex4G]
  have hx_wb : IsWellBehavedTerm ex4Sig ex4W ex4Ar (.fvar (.inr ex4X)) :=
    IsWellBehavedTerm.headApp (.inr ex4X) [] ()
      (fun w hw ↦ by cases Sum.inr.inj hw; exact hx_notW)
      (HasType.fvar (sig := ex4Sig) (.inr ex4X)) (by simp)
  have h1 : IsWellBehavedTerm ex4Sig ex4W ex4Ar ex4WB1 := by
    refine IsWellBehavedTerm.headApp (.inl Ex4Fun.f) _ () (fun _ h ↦ by cases h)
      (HasType.app (HasType.app (HasType.fvar (sig := ex4Sig) (.inl .f))
        (HasType.fvar (sig := ex4Sig) (.inr ex4F)))
        (HasType.fvar (sig := ex4Sig) (.inr ex4X))) fun a ha ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact IsWellBehavedTerm.varApp ex4F [] _ (by simp [ex4W])
        (HasType.fvar (sig := ex4Sig) (.inr ex4F)) (by simp) (by simp) (by simp)
    · exact hx_wb
  have h2 : IsWellBehavedTerm ex4Sig ex4W ex4Ar ex4WB2 := by
    have habs_ty : HasType ex4Sig (.abs (.base ()) ((TTerm.fvar (.inr ex4F)).app (.bvar 0)))
        (.base () ⤳ .base ()) :=
      HasType.abs_of_var (x := ex4X) rfl (by simp [ex4X, ex4F])
        (HasType.app (HasType.fvar (sig := ex4Sig) (.inr ex4F))
          (HasType.fvar (sig := ex4Sig) (.inr ex4X)))
    refine IsWellBehavedTerm.headApp (.inl Ex4Fun.f) _ () (fun _ h ↦ by cases h)
      (HasType.app (HasType.app (HasType.fvar (sig := ex4Sig) (.inl .f)) habs_ty)
        (HasType.fvar (sig := ex4Sig) (.inr ex4X))) fun a ha ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine IsWellBehavedTerm.abs_of_var (x := ex4X) rfl hx_notW (by simp [ex4X, ex4F])
        (HasType.app (HasType.fvar (sig := ex4Sig) (.inr ex4F))
          (HasType.fvar (sig := ex4Sig) (.inr ex4X))) ?_
      exact IsWellBehavedTerm.varApp ex4F [.fvar (.inr ex4X)] (.base ()) (by simp [ex4W])
        (HasType.app (HasType.fvar (sig := ex4Sig) (.inr ex4F))
          (HasType.fvar (sig := ex4Sig) (.inr ex4X)))
        (fun i hi hlt ↦ by simp [ex4Ar, ex4F, ex4G] at hlt)
        (fun i hi hlt ↦ by simp [ex4Ar, ex4F, ex4G] at hlt)
        (fun i hi _ ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact hx_wb)
    · exact hx_wb
  have h3 : IsWellBehavedTerm ex4Sig ex4W ex4Ar ex4WB3 := by
    have hGg_ty : HasType ex4Sig ((TTerm.fvar (.inr ex4G)).app (.fvar (.inl .g)))
        (.base () ⤳ .base ()) :=
      HasType.app (HasType.fvar (sig := ex4Sig) (.inr ex4G))
        (HasType.fvar (sig := ex4Sig) (.inl .g))
    refine IsWellBehavedTerm.headApp (.inl Ex4Fun.f) _ () (fun _ h ↦ by cases h)
      (HasType.app (HasType.app (HasType.fvar (sig := ex4Sig) (.inl .f)) hGg_ty)
        (HasType.fvar (sig := ex4Sig) (.inr ex4X))) fun a ha ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact IsWellBehavedTerm.varApp (W := ex4W) (ar := ex4Ar) ex4G
        [.fvar (.inl Ex4Fun.g)] _ (by simp [ex4W]) hGg_ty
        (fun i hi _ ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact ⟨.inl Ex4Fun.g, rfl⟩)
        (fun i hi _ t ht ↦ by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; simp at ht)
        (fun i hi hge ↦ by simp [ex4Ar] at hi hge; omega)
    · exact hx_wb
  have h4 : IsWellBehavedTerm ex4Sig ex4W ex4Ar ex4WB4 := by
    have hbody_ty : HasType ex4Sig
        ((TTerm.fvar (.inr ex4G)).multiApp [.fvar (.inl .g), .fvar (.inr ex4X)]) (.base ()) :=
      HasType.app (HasType.app (HasType.fvar (sig := ex4Sig) (.inr ex4G))
        (HasType.fvar (sig := ex4Sig) (.inl .g))) (HasType.fvar (sig := ex4Sig) (.inr ex4X))
    have habs_ty : HasType ex4Sig
        (.abs (.base ()) ((TTerm.fvar (.inr ex4G)).multiApp [.fvar (.inl .g), .bvar 0]))
        (.base () ⤳ .base ()) :=
      HasType.abs_of_var (x := ex4X) rfl (by simp [ex4X, ex4G]) hbody_ty
    refine IsWellBehavedTerm.headApp (.inl Ex4Fun.f) _ () (fun _ h ↦ by cases h)
      (HasType.app (HasType.app (HasType.fvar (sig := ex4Sig) (.inl .f)) habs_ty)
        (HasType.fvar (sig := ex4Sig) (.inr ex4X))) fun a ha ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine IsWellBehavedTerm.abs_of_var (x := ex4X) rfl hx_notW
        (by simp [ex4X, ex4G]) hbody_ty ?_
      exact IsWellBehavedTerm.varApp (W := ex4W) (ar := ex4Ar) ex4G
        [.fvar (.inl Ex4Fun.g), .fvar (.inr ex4X)] (.base ()) (by simp [ex4W]) hbody_ty
        (fun i hi hlt ↦ by
          have hi0 : i = 0 := by simp [ex4Ar] at hlt; omega
          subst hi0; exact ⟨.inl Ex4Fun.g, rfl⟩)
        (fun i hi hlt t ht ↦ by
          have hi0 : i = 0 := by simp [ex4Ar] at hlt; omega
          subst hi0; simp at ht)
        (fun i hi hge ↦ by
          have hi1 : i = 1 := by simp [ex4Ar] at hi hge; omega
          subst hi1; exact hx_wb)
    · exact hx_wb
  exact ⟨h1, h2, h3, h4⟩

/-- **Example 4** (`main.tex:742-745`): the next two terms are quasi-well-behaved, but NOT
well-behaved. -/
theorem example4_quasiOnly :
    IsQuasiWellBehavedTerm ex4Sig ex4W ex4Ar ex4QOnly1 ∧
    ¬ IsWellBehavedTerm ex4Sig ex4W ex4Ar ex4QOnly1 ∧
    IsQuasiWellBehavedTerm ex4Sig ex4W ex4Ar ex4QOnly2 ∧
    ¬ IsWellBehavedTerm ex4Sig ex4W ex4Ar ex4QOnly2 := by
  have hx_notW : ex4X ∉ ex4W := by simp [ex4W, ex4X, ex4F, ex4G]
  have hx_q : IsQuasiWellBehavedTerm ex4Sig ex4W ex4Ar (.fvar (.inr ex4X)) :=
    IsQuasiWellBehavedTerm.headApp (.inr ex4X) [] ()
      (fun w hw ↦ by cases Sum.inr.inj hw; exact hx_notW)
      (HasType.fvar (sig := ex4Sig) (.inr ex4X)) (by simp)
  have hgw_ty : HasType ex4Sig (.abs (.base ()) ((TTerm.fvar (.inl .g)).app (.bvar 0)))
      (.base () ⤳ .base ()) :=
    HasType.abs_of_var (x := ex4X) rfl (by simp)
      (HasType.app (HasType.fvar (sig := ex4Sig) (.inl .g))
        (HasType.fvar (sig := ex4Sig) (.inr ex4X)))
  have hgw_q : IsQuasiWellBehavedTerm ex4Sig ex4W ex4Ar
      (.abs (.base ()) ((TTerm.fvar (.inl .g)).app (.bvar 0))) := by
    refine IsQuasiWellBehavedTerm.abs_of_var (x := ex4X) rfl hx_notW (by simp)
      (HasType.app (HasType.fvar (sig := ex4Sig) (.inl .g))
        (HasType.fvar (sig := ex4Sig) (.inr ex4X))) ?_
    refine IsQuasiWellBehavedTerm.headApp (.inl .g) [.fvar (.inr ex4X)] () (fun _ h ↦ by cases h)
      (HasType.app (HasType.fvar (sig := ex4Sig) (.inl .g))
        (HasType.fvar (sig := ex4Sig) (.inr ex4X))) fun b hb ↦ ?_
    rw [List.mem_singleton] at hb; subst hb; exact hx_q
  have hq1 : IsQuasiWellBehavedTerm ex4Sig ex4W ex4Ar ex4QOnly1 := by
    have hG_ty := HasType.app (HasType.fvar (sig := ex4Sig) (.inr ex4G)) hgw_ty
    refine IsQuasiWellBehavedTerm.headApp (.inl Ex4Fun.f) _ () (fun _ h ↦ by cases h)
      (HasType.app (HasType.app (HasType.fvar (sig := ex4Sig) (.inl .f)) hG_ty)
        (HasType.fvar (sig := ex4Sig) (.inr ex4X))) fun a ha ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine IsQuasiWellBehavedTerm.varAppAll (W := ex4W) (ar := ex4Ar) ex4G
        [.abs (.base ()) ((TTerm.fvar (.inl Ex4Fun.g)).app (.bvar 0))] _
        (by simp [ex4W]) hG_ty fun b hb ↦ ?_
      rw [List.mem_singleton] at hb; subst hb; exact hgw_q
    · exact hx_q
  have hnotwb1 : ¬ IsWellBehavedTerm ex4Sig ex4W ex4Ar ex4QOnly1 := by
    intro hwb
    rcases ex4_wb_fvar_inv hwb with ⟨_, _, hargs⟩ | ⟨_, _, hbad, _⟩
    · have hGwb := hargs _ List.mem_cons_self
      rcases ex4_wb_fvar_inv (h := .inr ex4G)
          (args := [.abs (.base ()) ((TTerm.fvar (.inl Ex4Fun.g)).app (.bvar 0))]) hGwb with
        ⟨hnot, _, _⟩ | ⟨x, _, heq, hheads⟩
      · exact hnot ex4G rfl (by simp [ex4W])
      · cases Sum.inr.inj heq
        obtain ⟨hd, hsh⟩ := hheads 0 (by simp) (by simp [ex4Ar])
        cases hsh
    · cases hbad
  have hq2 : IsQuasiWellBehavedTerm ex4Sig ex4W ex4Ar ex4QOnly2 := by
    have hbody_ty : HasType ex4Sig
        ((TTerm.fvar (.inr ex4G)).multiApp
          [.abs (.base ()) ((TTerm.fvar (.inl .g)).app (.bvar 0)), .fvar (.inr ex4X)])
        (.base ()) :=
      HasType.app (HasType.app (HasType.fvar (sig := ex4Sig) (.inr ex4G)) hgw_ty)
        (HasType.fvar (sig := ex4Sig) (.inr ex4X))
    have habs_ty : HasType ex4Sig
        (.abs (.base ()) ((TTerm.fvar (.inr ex4G)).multiApp
          [.abs (.base ()) ((TTerm.fvar (.inl .g)).app (.bvar 0)), .bvar 0]))
        (.base () ⤳ .base ()) :=
      HasType.abs_of_var (x := ex4X) rfl (by simp [ex4X, ex4G]) hbody_ty
    refine IsQuasiWellBehavedTerm.headApp (.inl Ex4Fun.f) _ () (fun _ h ↦ by cases h)
      (HasType.app (HasType.app (HasType.fvar (sig := ex4Sig) (.inl .f)) habs_ty)
        (HasType.fvar (sig := ex4Sig) (.inr ex4X))) fun a ha ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine IsQuasiWellBehavedTerm.abs_of_var (x := ex4X) rfl hx_notW
        (by simp [ex4X, ex4G]) hbody_ty ?_
      refine IsQuasiWellBehavedTerm.varAppAll ex4G _ (.base ()) (by simp [ex4W]) hbody_ty
        fun b hb ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hgw_q
      · exact hx_q
    · exact hx_q
  have hnotwb2 : ¬ IsWellBehavedTerm ex4Sig ex4W ex4Ar ex4QOnly2 := by
    intro hwb
    rcases ex4_wb_fvar_inv hwb with ⟨_, _, hargs⟩ | ⟨_, _, hbad, _⟩
    · have habs_wb := hargs _ List.mem_cons_self
      have hbody_wb := habs_wb.abs_inv (x := ex4X) rfl hx_notW
      rcases ex4_wb_fvar_inv (h := .inr ex4G)
          (args := [.abs (.base ()) ((TTerm.fvar (.inl Ex4Fun.g)).app (.bvar 0)),
            .fvar (.inr ex4X)]) hbody_wb with
        ⟨hnot, _, _⟩ | ⟨x, _, heq, hheads⟩
      · exact hnot ex4G rfl (by simp [ex4W])
      · cases Sum.inr.inj heq
        obtain ⟨hd, hsh⟩ := hheads 0 (by simp) (by simp [ex4Ar])
        cases hsh
    · cases hbad
  exact ⟨hq1, hnotwb1, hq2, hnotwb2⟩

/-- **Example 4** (`main.tex:747-748`): $\mathsf{f}\,F$ is neither well-behaved nor
quasi-well-behaved (since its type $\mathsf{a} \to \mathsf{a}$ is not a sort). -/
theorem example4_neither :
    ¬ IsWellBehavedTerm ex4Sig ex4W ex4Ar ex4Neither ∧
    ¬ IsQuasiWellBehavedTerm ex4Sig ex4W ex4Ar ex4Neither := by
  have hnotq : ¬ IsQuasiWellBehavedTerm ex4Sig ex4W ex4Ar ex4Neither := by
    intro hq
    have hty : HasType ex4Sig ex4Neither (.base () ⤳ .base ()) :=
      HasType.app (HasType.fvar (sig := ex4Sig) (.inl .f))
        (HasType.fvar (sig := ex4Sig) (.inr ex4F))
    generalize heq : ex4Neither = t at hq
    cases hq with
    | abs _ _ _ _ _ _ => cases heq
    | headApp h args ι _ ht _ =>
      rw [← heq] at ht
      cases hty.unique ht
    | varAppAll x args _ _ _ _ =>
      have hh := congrArg TTerm.spineHead heq
      simp only [ex4Neither, TTerm.spineHead_app, TTerm.spineHead_fvar,
        TTerm.spineHead_multiApp] at hh
      cases hh
    | varAppHead x args _ _ _ _ _ _ =>
      have hh := congrArg TTerm.spineHead heq
      simp only [ex4Neither, TTerm.spineHead_app, TTerm.spineHead_fvar,
        TTerm.spineHead_multiApp] at hh
      cases hh
  exact ⟨fun hwb ↦ hnotq hwb.toQuasi, hnotq⟩

end Example4

end Papers.arxiv_2606_25448
