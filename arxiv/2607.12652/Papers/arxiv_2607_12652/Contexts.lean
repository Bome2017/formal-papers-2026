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

public import Papers.arxiv_2607_12652.Syntax

/-!
# $\pi$-Calculus Process Contexts and Structural Congruence (`arXiv:2607.12652v1`)

This module formalizes $\pi$-calculus process contexts (`ProcCtx`), the contextual closure relation
`PCtx` capturing variable capture across binders, the compatibility rules and axioms defining
structural congruence (`StructCong`, `P ≡ Q`), the alternative contextual definition (`Cong`), and
their equivalence (`structCong_iff_cong`) from Section 2.3 of Trogni, Cecilia, and Momigliano
(`arXiv:2607.12652v1`, `sections/pi.tex`).

## Main declarations

- `PiCalculus.ProcCtx`, `PiCalculus.ProcCtx.fill`: explicit one-hole process contexts (`0`,
  prefixes, parallel composition, restriction, replication) supporting variable capture, together
  with hole-filling `C[P]`.
- `PiCalculus.PCtx`: quaternary contextual relation `((P, C_P), (Q, C_Q))` meaning there exists a
  context `C` such that `C[P] = C_P` and `C[Q] = C_Q`, together with symmetry
  (`PCtx.symm`), transitivity/hole-replacement (`PCtx.trans`), functionality (`PCtx.func`), and
  composition (`PCtx.comp`).
- `PiCalculus.Compatible`, `PiCalculus.StructCong`, `PiCalculus.Cong`: compatibility closure
  (`C-In`, `C-Out`, `C-Par`, `C-Res`, `C-Rep`), structural congruence (`≡`), and contextual
  structural congruence (`Cong`).
- `PiCalculus.structCong_iff_cong`: equivalence between compatibility-based structural congruence
  (`StructCong`) and context-closure-based structural congruence (`Cong`).

## Source correspondence

Corresponds to `sections/pi.tex` (Section 2.3, `fig:compcong`,
`fig:PCtx`, `fig:strcong`):
- Compatibility rules (`C-In`, `C-Out`, `C-Par`, `C-Res`, `C-Rep`) and axioms (`Par-Assoc`,
  `Par-Unit`, `Par-Comm`, `Sc-Ext-Zero`, `Sc-Ext-Par`, `Sc-Ext-Res`, `Rep-Unfold`)
  (`fig:compcong`): `PiCalculus.Compatible`, `PiCalculus.StructCong`.
- Process contexts `C[P]` and quaternary relation `PCtx` (`fig:PCtx`): `PiCalculus.ProcCtx`,
  `PiCalculus.PCtx`.
- Contextual definition of structural congruence `Cong` (`fig:strcong`): `PiCalculus.Cong`.
- Lemma "Properties of contexts" (`pi.tex` Section 2.4, items 1–4): `PiCalculus.PCtx.symm`,
  `PiCalculus.PCtx.trans`, `PiCalculus.PCtx.func`, `PiCalculus.PCtx.comp`.
- Unnumbered Lemma (`pi.tex` Section 2.4, line 417): `PiCalculus.structCong_iff_cong`.
-/

public section

namespace Papers.arxiv_2607_12652.PiCalculus

/-- One-hole $\pi$-calculus process contexts (`ProcCtx`) capable of capturing free names of the
plugged process. Contexts act syntactically on `Proc` by
placing a process at the hole without $\alpha$-renaming binders along the path from the root to
the hole. -/
inductive ProcCtx : Type where
  | hole : ProcCtx
  | inp : Name → Name → ProcCtx → ProcCtx
  | out : Name → Name → ProcCtx → ProcCtx
  | parL : ProcCtx → Proc → ProcCtx
  | parR : Proc → ProcCtx → ProcCtx
  | res : Name → ProcCtx → ProcCtx
  | rep : ProcCtx → ProcCtx

namespace ProcCtx

/-- Default one-hole process context (`hole`). -/
instance : Inhabited ProcCtx := ⟨.hole⟩

/-- Process contexts contain distinct inhabitants (`hole` and `rep hole`). -/
instance : Nontrivial ProcCtx := ⟨⟨.hole, .rep .hole, fun h ↦ by cases h⟩⟩

/-- Fill the hole in context `C` with process `P` (`C[P]`), capturing any free names of `P`
bound by enclosing `inp`/`res` constructors in `C`. -/
@[expose] def fill : ProcCtx → Proc → Proc
  | .hole, P => P
  | .inp x y C, P => .inp x y (C.fill P)
  | .out x y C, P => .out x y (C.fill P)
  | .parL C R, P => .par (C.fill P) R
  | .parR L C, P => .par L (C.fill P)
  | .res x C, P => .res x (C.fill P)
  | .rep C, P => .rep (C.fill P)

@[simp]
lemma fill_hole (P : Proc) : ProcCtx.hole.fill P = P := rfl

@[simp]
lemma fill_inp (x y : Name) (C : ProcCtx) (P : Proc) :
    (ProcCtx.inp x y C).fill P = .inp x y (C.fill P) := rfl

@[simp]
lemma fill_out (x y : Name) (C : ProcCtx) (P : Proc) :
    (ProcCtx.out x y C).fill P = .out x y (C.fill P) := rfl

@[simp]
lemma fill_parL (C : ProcCtx) (R P : Proc) :
    (ProcCtx.parL C R).fill P = .par (C.fill P) R := rfl

@[simp]
lemma fill_parR (L : Proc) (C : ProcCtx) (P : Proc) :
    (ProcCtx.parR L C).fill P = .par L (C.fill P) := rfl

@[simp]
lemma fill_res (x : Name) (C : ProcCtx) (P : Proc) :
    (ProcCtx.res x C).fill P = .res x (C.fill P) := rfl

@[simp]
lemma fill_rep (C : ProcCtx) (P : Proc) :
    (ProcCtx.rep C).fill P = .rep (C.fill P) := rfl

/-- Sequential composition of contexts `(C₁.comp C₂)[P] = C₁[C₂[P]]`. -/
@[expose, simp]
def comp : ProcCtx → ProcCtx → ProcCtx
  | .hole, C₂ => C₂
  | .inp x y C₁, C₂ => .inp x y (C₁.comp C₂)
  | .out x y C₁, C₂ => .out x y (C₁.comp C₂)
  | .parL C₁ R, C₂ => .parL (C₁.comp C₂) R
  | .parR L C₁, C₂ => .parR L (C₁.comp C₂)
  | .res x C₁, C₂ => .res x (C₁.comp C₂)
  | .rep C₁, C₂ => .rep (C₁.comp C₂)

@[simp]
lemma fill_comp (C₁ C₂ : ProcCtx) (P : Proc) : (C₁.comp C₂).fill P = C₁.fill (C₂.fill P) := by
  induction C₁ with
  | hole => rfl
  | inp x y C₁ ih => simp [ih]
  | out x y C₁ ih => simp [ih]
  | parL C₁ R ih => simp [ih]
  | parR L C₁ ih => simp [ih]
  | res x C₁ ih => simp [ih]
  | rep C₁ ih => simp [ih]

end ProcCtx

/-- Quaternary context relation `PCtx P C_P Q C_Q`:
there exists a one-hole process context `C : ProcCtx` such that `C_P = C[P]` and `C_Q = C[Q]`. -/
@[expose] def PCtx (P C_P Q C_Q : Proc) : Prop :=
  ∃ C : ProcCtx, C.fill P = C_P ∧ C.fill Q = C_Q

lemma pCtx_def (P C_P Q C_Q : Proc) :
    PCtx P C_P Q C_Q = ∃ C : ProcCtx, C.fill P = C_P ∧ C.fill Q = C_Q := rfl

lemma pCtx_iff (P C_P Q C_Q : Proc) :
    PCtx P C_P Q C_Q ↔ ∃ C : ProcCtx, C.fill P = C_P ∧ C.fill Q = C_Q := Iff.rfl

namespace PCtx

lemma hole (P Q : Proc) : PCtx P P Q Q :=
  ⟨.hole, rfl, rfl⟩

lemma inp {P C_P Q C_Q : Proc} (x y : Name) (h : PCtx P C_P Q C_Q) :
    PCtx P (.inp x y C_P) Q (.inp x y C_Q) := by
  rcases h with ⟨C, rfl, rfl⟩
  exact ⟨.inp x y C, rfl, rfl⟩

lemma out {P C_P Q C_Q : Proc} (x y : Name) (h : PCtx P C_P Q C_Q) :
    PCtx P (.out x y C_P) Q (.out x y C_Q) := by
  rcases h with ⟨C, rfl, rfl⟩
  exact ⟨.out x y C, rfl, rfl⟩

lemma parL {P C_P Q C_Q : Proc} (R : Proc) (h : PCtx P C_P Q C_Q) :
    PCtx P (.par C_P R) Q (.par C_Q R) := by
  rcases h with ⟨C, rfl, rfl⟩
  exact ⟨.parL C R, rfl, rfl⟩

lemma parR {P C_P Q C_Q : Proc} (L : Proc) (h : PCtx P C_P Q C_Q) :
    PCtx P (.par L C_P) Q (.par L C_Q) := by
  rcases h with ⟨C, rfl, rfl⟩
  exact ⟨.parR L C, rfl, rfl⟩

lemma res {P C_P Q C_Q : Proc} (x : Name) (h : PCtx P C_P Q C_Q) :
    PCtx P (.res x C_P) Q (.res x C_Q) := by
  rcases h with ⟨C, rfl, rfl⟩
  exact ⟨.res x C, rfl, rfl⟩

lemma rep {P C_P Q C_Q : Proc} (h : PCtx P C_P Q C_Q) :
    PCtx P (.rep C_P) Q (.rep C_Q) := by
  rcases h with ⟨C, rfl, rfl⟩
  exact ⟨.rep C, rfl, rfl⟩

/-- Symmetry of the context relation: if `PCtx P C_P Q C_Q`, then `PCtx Q C_Q P C_P`. -/
lemma symm {P C_P Q C_Q : Proc} (h : PCtx P C_P Q C_Q) : PCtx Q C_Q P C_P := by
  rcases h with ⟨C, hP, hQ⟩
  exact ⟨C, hQ, hP⟩

/-- Hole replacement (transitivity) for the context relation: if `PCtx P C_P R C_R`, then for
any process `Q` there exists `C_Q` with `PCtx P C_P Q C_Q` and `PCtx Q C_Q R C_R`. -/
lemma trans {P C_P R C_R : Proc} (h : PCtx P C_P R C_R) (Q : Proc) :
    ∃ C_Q : Proc, PCtx P C_P Q C_Q ∧ PCtx Q C_Q R C_R := by
  rcases h with ⟨C, hP, hR⟩
  exact ⟨C.fill Q, ⟨C, hP, rfl⟩, ⟨C, rfl, hR⟩⟩

/-- Functionality of the context relation: if `PCtx P C_P P C_P'`, then `C_P = C_P'`. -/
lemma func {P C_P C_P' : Proc} (h : PCtx P C_P P C_P') : C_P = C_P' := by
  rcases h with ⟨C, rfl, rfl⟩
  rfl

/-- Composition of contexts: if `PCtx P C_P Q C_Q` and `PCtx C_P C_CP C_Q C_CQ`, then
`PCtx P C_CP Q C_CQ`. -/
lemma comp {P C_P Q C_Q C_CP C_CQ : Proc}
    (h₁ : PCtx P C_P Q C_Q) (h₂ : PCtx C_P C_CP C_Q C_CQ) :
    PCtx P C_CP Q C_CQ := by
  rcases h₁ with ⟨C₁, rfl, rfl⟩
  rcases h₂ with ⟨C₂, hCP, hCQ⟩
  refine ⟨C₂.comp C₁, ?_, ?_⟩ <;> simp [hCP, hCQ]

end PCtx

/-- Compatibility closure of a binary relation `R` on processes under all process constructors. -/
@[expose] def Compatible (R : Proc → Proc → Prop) : Prop :=
  (∀ x y P Q, R P Q → R (.inp x y P) (.inp x y Q)) ∧
  (∀ x y P Q, R P Q → R (.out x y P) (.out x y Q)) ∧
  (∀ P P' Q Q', R P P' → R Q Q' → R (.par P Q) (.par P' Q')) ∧
  (∀ x P Q, R P Q → R (.res x P) (.res x Q)) ∧
  (∀ P Q, R P Q → R (.rep P) (.rep Q))

lemma compatible_def (R : Proc → Proc → Prop) :
    Compatible R =
      ((∀ x y P Q, R P Q → R (.inp x y P) (.inp x y Q)) ∧
      (∀ x y P Q, R P Q → R (.out x y P) (.out x y Q)) ∧
      (∀ P P' Q Q', R P P' → R Q Q' → R (.par P Q) (.par P' Q')) ∧
      (∀ x P Q, R P Q → R (.res x P) (.res x Q)) ∧
      (∀ P Q, R P Q → R (.rep P) (.rep Q))) := rfl

/-- A binary relation on processes is a *precongruence* if it is a
preorder (reflexive and transitive) preserved by arbitrary contexts `C[·]`. -/
@[expose] def IsPrecongruence (R : Proc → Proc → Prop) : Prop :=
  (∀ P, R P P) ∧ (∀ P Q S, R P Q → R Q S → R P S) ∧
    ∀ P Q C_P C_Q, R P Q → PCtx P C_P Q C_Q → R C_P C_Q

lemma isPrecongruence_def (R : Proc → Proc → Prop) :
    IsPrecongruence R =
      ((∀ P, R P P) ∧ (∀ P Q S, R P Q → R Q S → R P S) ∧
        ∀ P Q C_P C_Q, R P Q → PCtx P C_P Q C_Q → R C_P C_Q) := rfl

lemma compatible_of_isPrecongruence {R : Proc → Proc → Prop} (hR : IsPrecongruence R) :
    Compatible R := by
  rcases hR with ⟨hrefl, htrans, hctx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y P Q h
    exact hctx P Q (.inp x y P) (.inp x y Q) h (PCtx.inp x y (PCtx.hole P Q))
  · intro x y P Q h
    exact hctx P Q (.out x y P) (.out x y Q) h (PCtx.out x y (PCtx.hole P Q))
  · intro P P' Q Q' hP hQ
    have h₁ : R (.par P Q) (.par P' Q) :=
      hctx P P' (.par P Q) (.par P' Q) hP (PCtx.parL Q (PCtx.hole P P'))
    have h₂ : R (.par P' Q) (.par P' Q') :=
      hctx Q Q' (.par P' Q) (.par P' Q') hQ (PCtx.parR P' (PCtx.hole Q Q'))
    exact htrans _ _ _ h₁ h₂
  · intro x P Q h
    exact hctx P Q (.res x P) (.res x Q) h (PCtx.res x (PCtx.hole P Q))
  · intro P Q h
    exact hctx P Q (.rep P) (.rep Q) h (PCtx.rep (PCtx.hole P Q))

lemma isPrecongruence_of_compatible {R : Proc → Proc → Prop}
    (hrefl : ∀ P, R P P) (htrans : ∀ P Q S, R P Q → R Q S → R P S) (hcomp : Compatible R) :
    IsPrecongruence R := by
  rcases hcomp with ⟨hIn, hOut, hPar, hRes, hRep⟩
  refine ⟨hrefl, htrans, ?_⟩
  intro P Q C_P C_Q hPQ hC
  rcases hC with ⟨C, rfl, rfl⟩
  induction C with
  | hole => exact hPQ
  | inp x y C ih => exact hIn x y _ _ ih
  | out x y C ih => exact hOut x y _ _ ih
  | parL C S ih => exact hPar _ _ _ _ ih (hrefl S)
  | parR S C ih => exact hPar _ _ _ _ (hrefl S) ih
  | res x C ih => exact hRes x _ _ ih
  | rep C ih => exact hRep _ _ ih

/-- Structural congruence `P ≡ Q`, defined as the smallest equivalence
relation satisfying compatibility (`C-In`, `C-Out`, `C-Par`, `C-Res`, `C-Rep`) and the
structural axioms (`Par-Assoc`, `Par-Unit`, `Par-Comm`, `Sc-Ext-Zero`, `Sc-Ext-Par`,
`Sc-Ext-Res`, `Rep-Unfold`). -/
inductive StructCong : Proc → Proc → Prop where
  | refl (P : Proc) : StructCong P P
  | symm {P Q : Proc} (h : StructCong P Q) : StructCong Q P
  | trans {P Q R : Proc} (h₁ : StructCong P Q) (h₂ : StructCong Q R) : StructCong P R
  | inp (x y : Name) {P Q : Proc} (h : StructCong P Q) :
      StructCong (.inp x y P) (.inp x y Q)
  | out (x y : Name) {P Q : Proc} (h : StructCong P Q) :
      StructCong (.out x y P) (.out x y Q)
  | par {P P' Q Q' : Proc} (hP : StructCong P P') (hQ : StructCong Q Q') :
      StructCong (.par P Q) (.par P' Q')
  | res (x : Name) {P Q : Proc} (h : StructCong P Q) :
      StructCong (.res x P) (.res x Q)
  | rep {P Q : Proc} (h : StructCong P Q) :
      StructCong (.rep P) (.rep Q)
  | par_assoc (P Q R : Proc) :
      StructCong (.par P (.par Q R)) (.par (.par P Q) R)
  | par_unit (P : Proc) :
      StructCong (.par P .zero) P
  | par_comm (P Q : Proc) :
      StructCong (.par P Q) (.par Q P)
  | ext_zero (x : Name) :
      StructCong (.res x .zero) .zero
  | ext_par (x : Name) (P Q : Proc) (hx : x ∉ Q.freeNames) :
      StructCong (.par (.res x P) Q) (.res x (.par P Q))
  | ext_res (x y : Name) (P : Proc) :
      StructCong (.res x (.res y P)) (.res y (.res x P))
  | rep_unfold (P : Proc) :
      StructCong (.rep P) (.par P (.rep P))

namespace StructCong

lemma par_unit_left (P : Proc) : StructCong (.par .zero P) P :=
  (par_comm .zero P).trans (par_unit P)

lemma par_left {P P' : Proc} (Q : Proc) (h : StructCong P P') :
    StructCong (.par P Q) (.par P' Q) :=
  par h (refl Q)

lemma par_right (P : Proc) {Q Q' : Proc} (h : StructCong Q Q') :
    StructCong (.par P Q) (.par P Q') :=
  par (refl P) h

lemma equivalence : Equivalence StructCong where
  refl := refl
  symm := symm
  trans := trans

lemma isPrecongruence : IsPrecongruence StructCong :=
  isPrecongruence_of_compatible refl (@trans)
    ⟨fun x y _ _ h ↦ inp x y h, fun x y _ _ h ↦ out x y h,
      fun _ _ _ _ hP hQ ↦ par hP hQ, fun x _ _ h ↦ res x h, fun _ _ h ↦ rep h⟩

lemma ctx {P Q C_P C_Q : Proc} (h : StructCong P Q) (hC : PCtx P C_P Q C_Q) :
    StructCong C_P C_Q :=
  isPrecongruence.2.2 P Q C_P C_Q h hC

lemma freeNames_eq {P Q : Proc} (h : StructCong P Q) : P.freeNames = Q.freeNames := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | inp x y _ ih => simp [ih]
  | out x y _ ih => simp [ih]
  | par _ _ ihP ihQ => simp [ihP, ihQ]
  | res x _ ih => simp [ih]
  | rep _ ih => simp [ih]
  | par_assoc P Q R => simp [Finset.union_assoc]
  | par_unit P => simp
  | par_comm P Q => simp [Finset.union_comm]
  | ext_zero x => simp
  | ext_par x P Q hx =>
      ext u
      simp only [Proc.freeNames_par, Proc.freeNames_res, Finset.mem_union,
        Finset.mem_erase, ne_eq]
      constructor
      · rintro (⟨hne, hu⟩ | hu)
        · exact ⟨hne, Or.inl hu⟩
        · exact ⟨fun heq ↦ hx (heq ▸ hu), Or.inr hu⟩
      · rintro ⟨hne, hu | hu⟩
        · left; exact ⟨hne, hu⟩
        · right; exact hu
  | ext_res x y P =>
      ext u
      simp only [Proc.freeNames_res, Finset.mem_erase, ne_eq]
      tauto
  | rep_unfold P => simp

lemma perm {P Q : Proc} (π : Equiv.Perm Name) (h : StructCong P Q) :
    StructCong (P.perm π) (Q.perm π) := by
  induction h with
  | refl P => exact refl _
  | symm _ ih => exact symm ih
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂
  | inp x y _ ih => simp only [Proc.perm_inp]; exact inp _ _ ih
  | out x y _ ih => simp only [Proc.perm_out]; exact out _ _ ih
  | par _ _ ihP ihQ => simp only [Proc.perm_par]; exact par ihP ihQ
  | res x _ ih => simp only [Proc.perm_res]; exact res _ ih
  | rep _ ih => simp only [Proc.perm_rep]; exact rep ih
  | par_assoc P Q R => simp only [Proc.perm_par]; exact par_assoc _ _ _
  | par_unit P => simp only [Proc.perm_par, Proc.perm_zero]; exact par_unit _
  | par_comm P Q => simp only [Proc.perm_par]; exact par_comm _ _
  | ext_zero x => simp only [Proc.perm_res, Proc.perm_zero]; exact ext_zero _
  | ext_par x P Q hx =>
      simp only [Proc.perm_par, Proc.perm_res]
      refine ext_par (π x) (P.perm π) (Q.perm π) ?_
      rw [Proc.mem_freeNames_perm]
      simpa using hx
  | ext_res x y P => simp only [Proc.perm_res]; exact ext_res _ _ _
  | rep_unfold P => simp only [Proc.perm_rep, Proc.perm_par]; exact rep_unfold _

lemma swap {P Q : Proc} (a b : Name) (h : StructCong P Q) :
    StructCong (P.swap a b) (Q.swap a b) :=
  h.perm (Equiv.swap a b)

lemma subst {P Q : Proc} (σ : Subst) (h : StructCong P Q) :
    StructCong (P.subst σ) (Q.subst σ) := by
  induction h generalizing σ with
  | refl P => exact refl _
  | symm _ ih => exact symm (ih σ)
  | trans _ _ ih₁ ih₂ => exact trans (ih₁ σ) (ih₂ σ)
  | @inp x y P Q _ ih =>
      obtain ⟨w, hw⟩ := exists_freshName
        ((P.freeNames.erase y).image σ ∪ (Q.freeNames.erase y).image σ)
      have hwP : w ∉ (P.freeNames.erase y).image σ :=
        fun hmem ↦ hw (Finset.mem_union_left _ hmem)
      have hwQ : w ∉ (Q.freeNames.erase y).image σ :=
        fun hmem ↦ hw (Finset.mem_union_right _ hmem)
      rw [Proc.subst_inp_fresh hwP, Proc.subst_inp_fresh hwQ]
      exact inp (σ x) w (ih (σ.update y w))
  | out x y _ ih =>
      simp only [Proc.subst_out]
      exact out (σ x) (σ y) (ih σ)
  | par _ _ ihP ihQ =>
      simp only [Proc.subst_par]
      exact par (ihP σ) (ihQ σ)
  | @res x P Q _ ih =>
      obtain ⟨w, hw⟩ := exists_freshName
        ((P.freeNames.erase x).image σ ∪ (Q.freeNames.erase x).image σ)
      have hwP : w ∉ (P.freeNames.erase x).image σ :=
        fun hmem ↦ hw (Finset.mem_union_left _ hmem)
      have hwQ : w ∉ (Q.freeNames.erase x).image σ :=
        fun hmem ↦ hw (Finset.mem_union_right _ hmem)
      rw [Proc.subst_res_fresh hwP, Proc.subst_res_fresh hwQ]
      exact res w (ih (σ.update x w))
  | rep _ ih =>
      simp only [Proc.subst_rep]
      exact rep (ih σ)
  | par_assoc P Q R =>
      simp only [Proc.subst_par]
      exact par_assoc _ _ _
  | par_unit P =>
      simp only [Proc.subst_par, Proc.subst_zero]
      exact par_unit _
  | par_comm P Q =>
      simp only [Proc.subst_par]
      exact par_comm _ _
  | ext_zero x =>
      obtain ⟨w, hw⟩ := exists_freshName ((Proc.zero.freeNames.erase x).image σ)
      rw [Proc.subst_res_fresh hw, Proc.subst_zero]
      exact ext_zero w
  | ext_par x P Q hx =>
      obtain ⟨w, hw⟩ := exists_freshName
        ((P.freeNames.erase x).image σ ∪ ((Proc.par P Q).freeNames.erase x).image σ ∪
          Q.freeNames.image σ)
      have hwP : w ∉ (P.freeNames.erase x).image σ :=
        fun hmem ↦ hw (Finset.mem_union_left _ (Finset.mem_union_left _ hmem))
      have hwPQ : w ∉ ((Proc.par P Q).freeNames.erase x).image σ :=
        fun hmem ↦ hw (Finset.mem_union_left _ (Finset.mem_union_right _ hmem))
      have hwQ : w ∉ Q.freeNames.image σ :=
        fun hmem ↦ hw (Finset.mem_union_right _ hmem)
      simp only [Proc.subst_par]
      rw [Proc.subst_res_fresh hwP, Proc.subst_res_fresh hwPQ]
      have hQ : Q.subst (σ.update x w) = Q.subst σ := by
        refine Proc.subst_congr ?_
        intro u hu
        have hux : u ≠ x := fun heq ↦ hx (heq ▸ hu)
        simp [hux]
      have hwQ' : w ∉ (Q.subst σ).freeNames := by
        simpa [Proc.freeNames_subst] using hwQ
      simpa [Proc.subst_par, hQ] using ext_par w (P.subst (σ.update x w)) (Q.subst σ) hwQ'
  | ext_res x y P =>
      by_cases hxy : x = y
      · subst hxy; exact refl _
      · obtain ⟨u, hu⟩ := exists_freshName (P.freeNames ∪ P.freeNames.image σ ∪ {x, y})
        obtain ⟨v, hv⟩ := exists_freshName (P.freeNames ∪ P.freeNames.image σ ∪ {x, y, u})
        have huv : u ≠ v := fun h ↦ hv (by simp [h])
        have hux : u ∉ ((Proc.res y P).freeNames.erase x).image σ := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨a, ha, rfl⟩
          have haP : a ∈ P.freeNames :=
            Finset.mem_of_mem_erase (by simpa using Finset.mem_of_mem_erase ha)
          exact hu (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ haP)))
        have hvy : v ∉ ((Proc.res x P).freeNames.erase y).image σ := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨a, ha, rfl⟩
          have haP : a ∈ P.freeNames :=
            Finset.mem_of_mem_erase (by simpa using Finset.mem_of_mem_erase ha)
          exact hv (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ haP)))
        have hvy2 : v ∉ (P.freeNames.erase y).image (σ.update x u) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨a, ha, haeq⟩
          have hax : a ≠ x := by
            rintro rfl
            simp only [Subst.update_self] at haeq
            exact huv haeq
          rw [Subst.update_of_ne _ hax] at haeq
          exact hv (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨a, Finset.mem_of_mem_erase ha, haeq⟩)))
        have hux2 : u ∉ (P.freeNames.erase x).image (σ.update y v) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨a, ha, haeq⟩
          have hay : a ≠ y := by
            rintro rfl
            simp only [Subst.update_self] at haeq
            exact huv haeq.symm
          rw [Subst.update_of_ne _ hay] at haeq
          exact hu (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨a, Finset.mem_of_mem_erase ha, haeq⟩)))
        rw [Proc.subst_res_fresh hux, Proc.subst_res_fresh hvy]
        rw [Proc.subst_res_fresh hvy2, Proc.subst_res_fresh hux2]
        have hP : P.subst ((σ.update x u).update y v) = P.subst ((σ.update y v).update x u) := by
          refine Proc.subst_congr ?_
          intro a _
          by_cases hax : a = x <;> by_cases hay : a = y
          · subst hax; exfalso; exact hxy hay
          · subst hax; simp [hxy]
          · subst hay; simp [Ne.symm hxy]
          · simp [hax, hay]
        rw [hP]
        exact ext_res u v (P.subst ((σ.update y v).update x u))
  | rep_unfold P =>
      simp only [Proc.subst_rep, Proc.subst_par]
      exact rep_unfold _

end StructCong

/-- Contextual definition of structural congruence `Cong P Q` via `PCtx`. -/
inductive Cong : Proc → Proc → Prop where
  | refl (P : Proc) : Cong P P
  | symm {P Q : Proc} (h : Cong P Q) : Cong Q P
  | trans {P Q R : Proc} (h₁ : Cong P Q) (h₂ : Cong Q R) : Cong P R
  | ctx {P Q C_P C_Q : Proc} (h : Cong P Q) (hC : PCtx P C_P Q C_Q) : Cong C_P C_Q
  | par_assoc (P Q R : Proc) :
      Cong (.par P (.par Q R)) (.par (.par P Q) R)
  | par_unit (P : Proc) :
      Cong (.par P .zero) P
  | par_comm (P Q : Proc) :
      Cong (.par P Q) (.par Q P)
  | ext_zero (x : Name) :
      Cong (.res x .zero) .zero
  | ext_par (x : Name) (P Q : Proc) (hx : x ∉ Q.freeNames) :
      Cong (.par (.res x P) Q) (.res x (.par P Q))
  | ext_res (x y : Name) (P : Proc) :
      Cong (.res x (.res y P)) (.res y (.res x P))
  | rep_unfold (P : Proc) :
      Cong (.rep P) (.par P (.rep P))

/-- Compatibility-based structural congruence (`StructCong`) coincides with context-closure-based
structural congruence (`Cong`). -/
theorem structCong_iff_cong (P Q : Proc) : StructCong P Q ↔ Cong P Q := by
  constructor
  · intro h
    induction h with
    | refl P => exact .refl P
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | inp x y _ ih => exact .ctx ih (PCtx.inp x y (PCtx.hole _ _))
    | out x y _ ih => exact .ctx ih (PCtx.out x y (PCtx.hole _ _))
    | par _ _ ihP ihQ =>
        exact .trans (.ctx ihP (PCtx.parL _ (PCtx.hole _ _)))
          (.ctx ihQ (PCtx.parR _ (PCtx.hole _ _)))
    | res x _ ih => exact .ctx ih (PCtx.res x (PCtx.hole _ _))
    | rep _ ih => exact .ctx ih (PCtx.rep (PCtx.hole _ _))
    | par_assoc P Q R => exact .par_assoc P Q R
    | par_unit P => exact .par_unit P
    | par_comm P Q => exact .par_comm P Q
    | ext_zero x => exact .ext_zero x
    | ext_par x P Q hx => exact .ext_par x P Q hx
    | ext_res x y P => exact .ext_res x y P
    | rep_unfold P => exact .rep_unfold P
  · intro h
    induction h with
    | refl P => exact .refl P
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | ctx _ hC ih => exact StructCong.ctx ih hC
    | par_assoc P Q R => exact .par_assoc P Q R
    | par_unit P => exact .par_unit P
    | par_comm P Q => exact .par_comm P Q
    | ext_zero x => exact .ext_zero x
    | ext_par x P Q hx => exact .ext_par x P Q hx
    | ext_res x y P => exact .ext_res x y P
    | rep_unfold P => exact .rep_unfold P

end Papers.arxiv_2607_12652.PiCalculus
