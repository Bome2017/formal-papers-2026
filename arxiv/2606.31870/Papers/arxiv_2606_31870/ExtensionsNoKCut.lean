module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziano Dalmonte, Jim de Groot,
   "Intuitionistic Monotone Modal Logic: Proof Theory and Semantics", arXiv:2606.31870,
   https://arxiv.org/abs/2606.31870, DOI: https://doi.org/10.4204/EPTCS.447.16. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31870.ExtensionsNoK

/-!
# Structural Rules, Cut Elimination, and Completeness for $\mathsf{IM} \oplus \mathrm{Ax}$
($\mathrm{Ax} \subseteq \{\mathsf{N}, \mathsf{P}, \mathsf{D}, \mathsf{T}\}$)

Formalizes the remainder of Section 4.1 of Dalmonte and de Groot (`arXiv:2606.31870`):
height-preserving invertibility, contraction (`bctr`), and empty-block elimination (`elim`)
(Proposition 4.5), cut elimination (`cut`, `bsub`, `wsub`, Theorem 4.6 `\label{thm:cut-ext}`),
uniform substitution, and completeness of $\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$ with respect
to $\mathsf{IM} \oplus \mathrm{Ax}$ (Theorem 4.7).

## Main declarations
- `calcExtDerivLe_inv_bland`, `calcExtDerivLe_inv_blor_left`, `calcExtDerivLe_inv_blor_right`,
  `calcExtDerivLe_inv_blor`, `calcExtDerivLe_inv_bbox`, `calcExtDerivLe_inv_bimp_right`,
  `calcExtDerivLe_inv_wland_left`, `calcExtDerivLe_inv_wland_right`,
  `calcExtDerivLe_inv_wland`, `calcExtDerivLe_inv_wimp`, `calcExtDerivLe_inv_wdiam`.
- `calcExtDerivLe_bctr`, `calcExtDerivLe_bctr_inputs`, `cimExtDerivLe_elim`: Prop. 4.5.
- `ExtCutAdmissibleAt`, `ExtSubAdmissibleAt`, `extCutAdmissibleAt_zero_right`,
  `extSubAdmissibleAt_of_cut`, `extCutAdmissibleAt_step`, `extCutAdmissibleAt_complexity_zero`,
  `cimExtProves_cut`, `cimExtProves_bsub`, `cimExtProves_wsub`: Theorem 4.6.
- `calcExtProves_subst`, `imExtProves_complete_cimExt`, `imExtProves_iff_cimExtProves`:
  Theorem 4.7 (uniform substitution and completeness).

## Source correspondence
`calculus_IM_revision.tex` (Section 4.1, lines 2038--2094).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_31870

universe u v

/-! ### Context Replacement Infrastructure (Proposition 4.5 & Theorem 4.6) -/

section ExtReplaceHelpers
variable {P : Type u}

private theorem cCast {m Ax h} {Γ Δ : Sequent P} (d : CalcExtDeriv m Ax h Γ)
    (hi : Γ.inputs = Δ.inputs) (ho : Γ.output = Δ.output) : CalcExtDeriv m Ax h Δ :=
  Sequent.ext hi ho ▸ d
private theorem pCast {m Ax} {Γ Δ : Sequent P} (p : CalcExtProves m Ax Γ)
    (hi : Γ.inputs = Δ.inputs) (ho : Γ.output = Δ.output) : CalcExtProves m Ax Δ :=
  Sequent.ext hi ho ▸ p
private theorem rCast {R : ℕ → Sequent P → Prop} {k} {Γ Δ : Sequent P} (h : R k Γ)
    (hi : Γ.inputs = Δ.inputs) (ho : Γ.output = Δ.output) : R k Δ := Sequent.ext hi ho ▸ h
private theorem abCast {Γ Ω Ω' : Sequent P} {D : Block P} (h : AddBlock Γ D Ω)
    (hi : Ω.inputs = Ω'.inputs) (ho : Ω.output = Ω'.output) : AddBlock Γ D Ω' :=
  Sequent.ext hi ho ▸ h
private theorem inpFEq (φ : Formula P) (Γ : Sequent P) :
    Γ.addInpForm φ = ⟨{.form φ} + Γ.inputs, Γ.output⟩ :=
  Sequent.ext (Multiset.singleton_add _ _).symm rfl
private theorem inpBEq (B : InputBlock P) (Γ : Sequent P) :
    Γ.addInpBlock B = ⟨{.block B} + Γ.inputs, Γ.output⟩ :=
  Sequent.ext (Multiset.singleton_add _ _).symm rfl
private theorem abPrep {Γ Ω : Sequent P} {D : Block P} (h : AddBlock Γ D Ω)
    (Λ : InputContext P) : AddBlock (Γ.prependInputs Λ) D (Ω.prependInputs Λ) := by cases h with
  | inp Γ B => exact abCast (.inp (Γ.prependInputs Λ) B) (Multiset.add_cons _ _ _).symm rfl
  | out Ξ ψ => exact .out (Λ + Ξ) ψ
private theorem abInp {Γ Ω : Sequent P} {φ} (h : AddBlock Γ (.inp φ) Ω) :
    Ω = Γ.addInpBlock (.inp φ) := by
  generalize hD : (Block.inp φ : Block P) = D at h
  cases h with | inp _ B => cases B <;> cases hD; rfl | out => cases hD
private theorem abOut {Γ Ω : Sequent P} {φ} (h : AddBlock Γ (.out φ) Ω) :
    Γ.output = .none ∧ Ω = ⟨Γ.inputs, .block φ⟩ := by
  generalize hD : (Block.out φ : Block P) = D at h
  cases h with | inp _ B => cases B <;> cases hD | out => cases hD; exact ⟨rfl, rfl⟩
private theorem abMk {Γ Ω : Sequent P} {mf : MarkedFormula P}
    (h : AddBlock Γ (Block.ofMarked mf) Ω) :
    (∃ φ, mf = .mkInp φ ∧ Ω = Γ.addInpBlock (.inp φ)) ∨
    (∃ φ, mf = .mkOut φ ∧ Γ.output = .none ∧ Ω = ⟨Γ.inputs, .block φ⟩) := by
  rcases mf with ⟨φ, _ | _⟩
  · exact .inl ⟨φ, rfl, abInp h⟩
  · obtain ⟨ho, hΩ⟩ := abOut h; exact .inr ⟨φ, rfl, ho, hΩ⟩
private theorem rdElim {Γ Ω₁ Ω₂ S : Sequent P} {mf₁ mf₂ : MarkedFormula P}
    (h₁ : AddBlock Γ (Block.ofMarked mf₁) Ω₁) (h₂ : AddBlock Ω₁ (Block.ofMarked mf₂) Ω₂)
    (hp : AddMarkedPair mf₁ mf₂ S) :
    (∃ φ ψ, mf₁ = .mkInp φ ∧ mf₂ = .mkInp ψ ∧ S = ⟨{.form φ, .form ψ}, .none⟩ ∧
      Ω₂ = (Γ.addInpBlock (.inp φ)).addInpBlock (.inp ψ)) ∨
    (∃ φ ψ, S = ⟨{.form φ}, .form ψ⟩ ∧ Γ.output = .none ∧
      Ω₂ = ⟨(.block (.inp φ)) ::ₘ Γ.inputs, .block ψ⟩) := by cases hp with
  | inp_inp φ ψ => exact .inl ⟨φ, ψ, rfl, rfl, rfl, (abInp h₁) ▸ abInp h₂⟩
  | inp_out φ ψ => obtain ⟨a, b⟩ := abOut h₂; rw [abInp h₁] at a b; exact .inr ⟨φ, ψ, rfl, a, b⟩
  | out_inp φ ψ =>
    obtain ⟨a, b⟩ := abOut h₁; have c := abInp h₂; rw [b] at c; exact .inr ⟨ψ, φ, rfl, a, c⟩
private theorem rpI {m Ax h} (hP : HasRuleP Ax) (Γ : Sequent P) (φ)
    (d : CalcExtDeriv m Ax h ⟨{.form φ}, .none⟩) :
    CalcExtDeriv m Ax (h + 1) (Γ.addInpBlock (.inp φ)) := .rulep hP (.mkInp φ) (.inp Γ (.inp φ)) d
private theorem rpO {m Ax h} (hP : HasRuleP Ax) (Λ : InputContext P) (φ)
    (d : CalcExtDeriv m Ax h ⟨0, .form φ⟩) : CalcExtDeriv m Ax (h + 1) ⟨Λ, .block φ⟩ :=
  .rulep hP (.mkOut φ) (.out Λ φ) d
private theorem rdII {m Ax h} (hD : .D ∈ Ax) (Γ : Sequent P) (φ ψ)
    (d : CalcExtDeriv m Ax h ⟨{.form φ, .form ψ}, .none⟩) :
    CalcExtDeriv m Ax (h + 1) ((Γ.addInpBlock (.inp φ)).addInpBlock (.inp ψ)) :=
  .ruled hD (.mkInp φ) (.mkInp ψ) (.inp Γ (.inp φ)) (.inp _ (.inp ψ)) (.inp_inp φ ψ) d
private theorem rdIO {m Ax h} (hD : .D ∈ Ax) (Λ : InputContext P) (φ ψ)
    (d : CalcExtDeriv m Ax h ⟨{.form φ}, .form ψ⟩) :
    CalcExtDeriv m Ax (h + 1) ⟨(.block (.inp φ)) ::ₘ Λ, .block ψ⟩ :=
  .ruled hD (.mkInp φ) (.mkOut ψ) (.inp ⟨Λ, .none⟩ (.inp φ)) (.out _ ψ) (.inp_out φ ψ) d

private theorem ems_swap2 {α : Type*} (x a b : α) (s : Multiset α) :
    x ::ₘ a ::ₘ b ::ₘ s = a ::ₘ b ::ₘ x ::ₘ s := by simp only [← Multiset.singleton_add]; ac_rfl
private theorem msCancel {α : Type*} (a : α) {s t : Multiset α} (h : a ::ₘ s = a ::ₘ t) : s = t :=
  (Multiset.cons_inj_right a).mp h
private theorem msSing {α : Type*} {a : α} {u v : Multiset α} (h : {a} + u = a ::ₘ v) : u = v :=
  msCancel a (by simpa only [Multiset.singleton_add] using h)
private theorem msPair {α : Type*} {a : α} {u v : Multiset α} (h : {a, a} + u = a ::ₘ v) :
    a ::ₘ u = v := msCancel a <| by
  simpa only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add] using h
private theorem msNeAdd {α : Type*} {R u w : Multiset α} {e : α} (he : e ∉ R)
    (h : R + u = e ::ₘ w) : ∃ v, u = e ::ₘ v ∧ w = R + v := by
  obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem <|
    (Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self e w)).resolve_left he
  exact ⟨v, rfl, (msCancel e (by simpa only [Multiset.add_cons] using h)).symm⟩
private theorem msPairEq {α : Type*} (a b : α) (s : Multiset α) :
    (a ::ₘ b ::ₘ s) = {a, b} + s := by
  simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
private theorem ctxOpAdd (m : CalcMode) (Λ Ξ : InputContext P) (out : OutputPart P) :
    ((⟨Λ + Ξ, out⟩ : Sequent P).ctxOp m).inputs = Λ + ((⟨Ξ, out⟩ : Sequent P).ctxOp m).inputs := by
  cases m <;> rcases out with _ | χ | χ <;> simp only [Sequent.ctxOp_cim, Sequent.ctxOp_cwm,
    Sequent.prune_mk_none, Sequent.prune_mk_form, Sequent.prune_mk_block, Sequent.thin_inputs,
    Multiset.add_cons]
private theorem prepFormL (φ : Formula P) (Γ₀ Δ : Sequent P) :
    (Δ.prependInputs (Γ₀.addInpForm φ).inputs).inputs = (.form φ) ::ₘ (Γ₀.inputs + Δ.inputs) := by
  simp only [Sequent.prependInputs_inputs, Sequent.addInpForm_inputs, Multiset.cons_add]
private theorem hbCons {θ : Formula P} {Λ : InputContext P} {out : OutputPart P}
    (h : (⟨(.form θ) ::ₘ Λ, out⟩ : Sequent P).HasBlock) (y : InputContext P) :
    (⟨y + Λ, out⟩ : Sequent P).HasBlock := by
  rw [Sequent.hasBlock_iff] at h ⊢; rcases h with ⟨B, hB⟩ | ⟨χ, ho⟩
  · exact .inl ⟨B, Multiset.mem_add.mpr (.inr <| (Multiset.mem_cons.mp hB).elim nofun id)⟩
  · exact .inr ⟨χ, ho⟩
private theorem ecdBot {m Ax} {Γ : Sequent P} (h : InputElem.form .bot ∈ Γ.inputs) :
    CalcExtDeriv m Ax 0 Γ :=
  let ⟨Λ', hEq⟩ := Multiset.exists_cons_of_mem h; cCast (.bbot ⟨Λ', Γ.output⟩) hEq.symm rfl
private theorem ecdVar {m Ax} {Γ : Sequent P} (p : P) (hi : InputElem.form (.var p) ∈ Γ.inputs)
    (ho : Γ.output = .form (.var p)) : CalcExtDeriv m Ax 0 Γ :=
  let ⟨Λ', hEq⟩ := Multiset.exists_cons_of_mem hi; cCast (.id Λ' p) hEq.symm ho.symm
private def blkPref : Block P → InputContext P
  | .empty => {.block .empty} | .inp φ => {.block (.inp φ)} | .out _ => 0
private def blkOut : Block P → OutputPart P | .empty | .inp _ => .none | .out φ => .block φ
private def blkAdd (D : Block P) (Λ : InputContext P) : Sequent P := ⟨blkPref D + Λ, blkOut D⟩
private theorem abNoneIff {Ξ : InputContext P} {D : Block P} {Ω : Sequent P} :
    AddBlock ⟨Ξ, .none⟩ D Ω ↔ Ω = blkAdd D Ξ :=
  ⟨(by rintro ⟨⟩; case inp B => cases B <;> ext1 <;> simp [blkAdd, blkPref, blkOut]
       case out => simp [blkAdd, blkPref, blkOut]),
   (by rintro rfl; cases D with
       | empty => exact abCast (.inp _ .empty) (Multiset.singleton_add _ _).symm rfl
       | inp φ => exact abCast (.inp _ (.inp φ)) (Multiset.singleton_add _ _).symm rfl
       | out φ => exact abCast (.out Ξ φ) (Multiset.zero_add _).symm rfl)⟩

private structure ExtReplCtx (m : CalcMode) (Ax : Set ExtAxiom) (R : ℕ → Sequent P → Prop) :
    Prop where
  ofDeriv : ∀ {k Γ}, CalcExtDeriv m Ax k Γ → R k Γ
  mono : ∀ {k₁ k₂ Γ}, k₁ ≤ k₂ → R k₁ Γ → R k₂ Γ
  bland : ∀ {k u out} {φ ψ : Formula P},
    R k ⟨(.form ψ) ::ₘ (.form φ) ::ₘ u, out⟩ → R (k + 1) ⟨(.form (φ.and ψ)) ::ₘ u, out⟩
  wland : ∀ {k₁ k₂ Λ} {φ ψ : Formula P},
    R k₁ ⟨Λ, .form φ⟩ → R k₂ ⟨Λ, .form ψ⟩ → R (max k₁ k₂ + 1) ⟨Λ, .form (φ.and ψ)⟩
  blor : ∀ {k₁ k₂ u out} {φ ψ : Formula P}, R k₁ ⟨(.form φ) ::ₘ u, out⟩ →
    R k₂ ⟨(.form ψ) ::ₘ u, out⟩ → R (max k₁ k₂ + 1) ⟨(.form (φ.or ψ)) ::ₘ u, out⟩
  wlorL : ∀ {k Λ} {φ ψ : Formula P}, R k ⟨Λ, .form φ⟩ → R (k + 1) ⟨Λ, .form (φ.or ψ)⟩
  wlorR : ∀ {k Λ} {φ ψ : Formula P}, R k ⟨Λ, .form ψ⟩ → R (k + 1) ⟨Λ, .form (φ.or ψ)⟩
  bimp : ∀ {k₁ k₂ u out} {φ ψ : Formula P},
    R k₁ ⟨(.form (φ.imp ψ)) ::ₘ ((⟨u, out⟩ : Sequent P).ctxOp m).inputs, .form φ⟩ →
    R k₂ ⟨(.form ψ) ::ₘ u, out⟩ → R (max k₁ k₂ + 1) ⟨(.form (φ.imp ψ)) ::ₘ u, out⟩
  wimp : ∀ {k Λ} {φ ψ : Formula P}, R k ⟨(.form φ) ::ₘ Λ, .form ψ⟩ → R (k + 1) ⟨Λ, .form (φ.imp ψ)⟩
  bbox : ∀ {k u out} {φ : Formula P},
    R k ⟨(.block (.inp φ)) ::ₘ u, out⟩ → R (k + 1) ⟨(.form φ.box) ::ₘ u, out⟩
  wdiam : ∀ {k Λ} {φ : Formula P}, R k ⟨Λ, .block φ⟩ → R (k + 1) ⟨Λ, .form φ.diam⟩
  rulen : .N ∈ Ax → ∀ {k u out}, R k ⟨(.block .empty) ::ₘ u, out⟩ → R (k + 1) ⟨u, out⟩
  rulet_inp : .T ∈ Ax → ∀ {k u out} {φ : Formula P},
    R k ⟨(.form φ) ::ₘ (.block (.inp φ)) ::ₘ u, out⟩ → R (k + 1) ⟨(.block (.inp φ)) ::ₘ u, out⟩
  rulet_out : .T ∈ Ax → ∀ {k u} {φ : Formula P},
    R k ⟨(.block .empty) ::ₘ u, .form φ⟩ → R (k + 1) ⟨u, .block φ⟩

private theorem dlMk {m Ax h k} {Γ : Sequent P} (hk : k ≤ h) (d : CalcExtDeriv m Ax k Γ) :
    CalcExtDerivLe m Ax h Γ := (calcExtDerivLe_def m Ax h Γ).mpr ⟨k, hk, d⟩
private theorem dlUn {m Ax h} {Γ : Sequent P} (hd : CalcExtDerivLe m Ax h Γ) :
    ∃ h' ≤ h, CalcExtDeriv m Ax h' Γ := (calcExtDerivLe_def m Ax h Γ).mp hd
private theorem cpMk {m Ax k} {Γ : Sequent P} (d : CalcExtDeriv m Ax k Γ) :
    CalcExtProves m Ax Γ := (calcExtProves_def m Ax Γ).mpr ⟨k, d⟩
private theorem cpUn {m Ax} {Γ : Sequent P} (hp : CalcExtProves m Ax Γ) :
    ∃ h : ℕ, CalcExtDeriv m Ax h Γ := (calcExtProves_def m Ax Γ).mp hp

private theorem extReplCtx_dl (m : CalcMode) (Ax : Set ExtAxiom) :
    ExtReplCtx m Ax (CalcExtDerivLe (P := P) m Ax) where
  ofDeriv d := dlMk le_rfl d; mono h d := d.mono h
  bland d := let ⟨_, _, d⟩ := dlUn d; dlMk (by omega) (.bland (Γ := ⟨_, _⟩) d)
  wland a b := let ⟨_, _, a⟩ := dlUn a; let ⟨_, _, b⟩ := dlUn b; dlMk (by omega) (.wland a b)
  blor a b := let ⟨_, _, a⟩ := dlUn a; let ⟨_, _, b⟩ := dlUn b
    dlMk (by omega) (.blor (Γ := ⟨_, _⟩) a b)
  wlorL d := let ⟨_, _, d⟩ := dlUn d; dlMk (by omega) (.wlorL d)
  wlorR d := let ⟨_, _, d⟩ := dlUn d; dlMk (by omega) (.wlorR d)
  bimp a b := let ⟨_, _, a⟩ := dlUn a; let ⟨_, _, b⟩ := dlUn b
    dlMk (by omega) (.bimp (Γ := ⟨_, _⟩) a b)
  wimp d := let ⟨_, _, d⟩ := dlUn d; dlMk (by omega) (.wimp d)
  wdiam d := let ⟨_, _, d⟩ := dlUn d; dlMk (by omega) (.wdiam d)
  bbox d := let ⟨_, _, d⟩ := dlUn d; dlMk (by omega) (.bbox (Γ := ⟨_, _⟩) d)
  rulen := fun hN {_ _ _} d ↦ let ⟨_, _, d⟩ := dlUn d; dlMk (by omega) (.rulen hN (Γ := ⟨_, _⟩) d)
  rulet_inp := fun hT {_ _ _ _} d ↦ let ⟨_, _, d⟩ := dlUn d
    dlMk (by omega) (.rulet_inp hT ⟨_, _⟩ _ d)
  rulet_out := fun hT {_ _ _} d ↦ let ⟨_, _, d⟩ := dlUn d; dlMk (by omega) (.rulet_out hT _ _ d)

private theorem extReplCtx_cp (m : CalcMode) (Ax : Set ExtAxiom) :
    ExtReplCtx m Ax (fun (_ : ℕ) (Γ : Sequent P) ↦ CalcExtProves m Ax Γ) where
  ofDeriv d := cpMk d; mono _ d := d
  bland d := let ⟨_, d⟩ := cpUn d; cpMk (.bland (Γ := ⟨_, _⟩) d)
  wland a b := let ⟨_, a⟩ := cpUn a; let ⟨_, b⟩ := cpUn b; cpMk (.wland a b)
  blor a b := let ⟨_, a⟩ := cpUn a; let ⟨_, b⟩ := cpUn b; cpMk (.blor (Γ := ⟨_, _⟩) a b)
  wlorL d := let ⟨_, d⟩ := cpUn d; cpMk (.wlorL d)
  wlorR d := let ⟨_, d⟩ := cpUn d; cpMk (.wlorR d)
  bimp a b := let ⟨_, a⟩ := cpUn a; let ⟨_, b⟩ := cpUn b; cpMk (.bimp (Γ := ⟨_, _⟩) a b)
  wimp d := let ⟨_, d⟩ := cpUn d; cpMk (.wimp d)
  bbox d := let ⟨_, d⟩ := cpUn d; cpMk (.bbox (Γ := ⟨_, _⟩) d)
  wdiam d := let ⟨_, d⟩ := cpUn d; cpMk (.wdiam d)
  rulen := fun hN {_ _ _} d ↦ let ⟨_, d⟩ := cpUn d; cpMk (.rulen hN (Γ := ⟨_, _⟩) d)
  rulet_inp := fun hT {_ _ _ _} d ↦ let ⟨_, d⟩ := cpUn d; cpMk (.rulet_inp hT ⟨_, _⟩ _ d)
  rulet_out := fun hT {_ _ _} d ↦ let ⟨_, d⟩ := cpUn d; cpMk (.rulet_out hT _ _ d)

private structure ExtHasQProp (m : CalcMode) (Q : Sequent P → Prop) : Prop where
  bland : ∀ {v out φ ψ}, Q ⟨(.form (φ.and ψ)) ::ₘ v, out⟩ → Q ⟨(.form ψ) ::ₘ (.form φ) ::ₘ v, out⟩
  wland : ∀ {u φ ψ}, Q ⟨u, .form (φ.and ψ)⟩ → Q ⟨u, .form φ⟩ ∧ Q ⟨u, .form ψ⟩
  blor : ∀ {v out φ ψ},
    Q ⟨(.form (φ.or ψ)) ::ₘ v, out⟩ → Q ⟨(.form φ) ::ₘ v, out⟩ ∧ Q ⟨(.form ψ) ::ₘ v, out⟩
  wlor : ∀ {u φ ψ}, Q ⟨u, .form (φ.or ψ)⟩ → Q ⟨u, .form φ⟩ ∧ Q ⟨u, .form ψ⟩
  bimp : ∀ {v out φ ψ}, Q ⟨(.form (φ.imp ψ)) ::ₘ v, out⟩ → Q ⟨(.form (φ.imp ψ)) ::ₘ
    ((⟨v, out⟩ : Sequent P).ctxOp m).inputs, .form φ⟩ ∧ Q ⟨(.form ψ) ::ₘ v, out⟩
  wimp : ∀ {u φ ψ}, Q ⟨u, .form (φ.imp ψ)⟩ → Q ⟨(.form φ) ::ₘ u, .form ψ⟩
  bbox : ∀ {v out φ}, Q ⟨(.block (.inp φ)) ::ₘ v, out⟩
  wdiam : ∀ {u φ}, Q ⟨u, .block φ⟩
  rulen : ∀ {v out}, Q ⟨v, out⟩ → Q ⟨(.block .empty) ::ₘ v, out⟩
  rulet_inp : ∀ {v out φ},
    Q ⟨(.block (.inp φ)) ::ₘ v, out⟩ → Q ⟨(.form φ) ::ₘ (.block (.inp φ)) ::ₘ v, out⟩
  rulet_out : ∀ {v φ}, Q ⟨v, .block φ⟩ → Q ⟨(.block .empty) ::ₘ v, .form φ⟩

private theorem extHasQProp_true (m : CalcMode) : ExtHasQProp (P := P) m (fun _ ↦ True) where
  bland _ := trivial; wland _ := ⟨trivial, trivial⟩; blor _ := ⟨trivial, trivial⟩
  wlor _ := ⟨trivial, trivial⟩; bimp _ := ⟨trivial, trivial⟩; wimp _ := trivial
  bbox := trivial; wdiam := trivial; rulen _ := trivial
  rulet_inp _ := trivial; rulet_out _ := trivial

private structure ExtInpHnd {P : Type u} (m : CalcMode) (Ax : Set ExtAxiom) (h : ℕ)
    (R A u : InputContext P) (out : OutputPart P) (Res : ℕ → Sequent P → Prop) : Prop where
  bot : .form .bot ∈ R → Res h ⟨A + u, out⟩ := by simp
  var : ∀ p, .form (.var p) ∈ R → out = .form (.var p) → Res h ⟨A + u, out⟩ := by simp
  and : ∀ {k} {Γ₀ : Sequent P} {φ ψ}, k + 1 ≤ h → .form (φ.and ψ) ∈ R → R + u = (.form (φ.and ψ))
    ::ₘ Γ₀.inputs → out = Γ₀.output → CalcExtDeriv m Ax k ((Γ₀.addInpForm φ).addInpForm ψ) →
    Res h ⟨A + u, out⟩ := by simp
  or : ∀ {k₁ k₂} {Γ₀ : Sequent P} {φ ψ}, max k₁ k₂ + 1 ≤ h → .form (φ.or ψ) ∈ R → R + u =
    (.form (φ.or ψ)) ::ₘ Γ₀.inputs → out = Γ₀.output → CalcExtDeriv m Ax k₁ (Γ₀.addInpForm φ) →
    CalcExtDeriv m Ax k₂ (Γ₀.addInpForm ψ) → Res h ⟨A + u, out⟩ := by simp
  imp : ∀ {k₁ k₂} {Γ₀ : Sequent P} {φ ψ}, max k₁ k₂ + 1 ≤ h → .form (φ.imp ψ) ∈ R →
    R + u = (.form (φ.imp ψ)) ::ₘ Γ₀.inputs → out = Γ₀.output →
    CalcExtDeriv m Ax k₁ ⟨(.form (φ.imp ψ)) ::ₘ (Γ₀.ctxOp m).inputs, .form φ⟩ →
    CalcExtDeriv m Ax k₂ (Γ₀.addInpForm ψ) → Res h ⟨A + u, out⟩ := by simp
  box : ∀ {k} {Γ₀ : Sequent P} {φ}, k + 1 ≤ h → .form φ.box ∈ R → R + u = (.form φ.box) ::ₘ
    Γ₀.inputs → out = Γ₀.output → CalcExtDeriv m Ax k (Γ₀.addInpBlock (.inp φ)) →
    Res h ⟨A + u, out⟩ := by simp
  wbox : ∀ {k Λ₀} {B : InputBlock P} {φ}, k + 1 ≤ h → .block B ∈ R → R + u = (.block B) ::ₘ Λ₀ →
    out = .form φ.box → CalcExtDeriv m Ax k ⟨B.toInputs, .form φ⟩ → Res h ⟨A + u, out⟩ := by simp
  diam : ∀ {k} {Γ₀ Ω : Sequent P} {φ} {D : Block P}, k + 1 ≤ h → .form φ.diam ∈ R → R + u =
    (.form φ.diam) ::ₘ Ω.inputs → out = Ω.output → AddBlock Γ₀ D Ω →
    CalcExtDeriv m Ax k (D.innerSequent.addInpForm φ) → Res h ⟨A + u, out⟩ := by simp
  diamBlk : ∀ {k} {Γ₀ : Sequent P} {B : InputBlock P} {φ v}, k + 1 ≤ h → .form φ.diam ∉ R →
    u = (.form φ.diam) ::ₘ v → .block B ∈ R → R + v = (.block B) ::ₘ Γ₀.inputs → out = Γ₀.output →
    CalcExtDeriv m Ax k (B.toBlock.innerSequent.addInpForm φ) → Res h ⟨A + u, out⟩ := by simp
  rulep : ∀ {k} {Γ₀ : Sequent P} {φ}, k + 1 ≤ h → HasRuleP Ax → .block (.inp φ) ∈ R → R + u =
    (.block (.inp φ)) ::ₘ Γ₀.inputs → out = Γ₀.output → CalcExtDeriv m Ax k ⟨{.form φ}, .none⟩ →
    Res h ⟨A + u, out⟩ := by simp
  ruledInp : ∀ {k} {Γ₀ : Sequent P} {φ₁ φ₂}, k + 1 ≤ h → .D ∈ Ax → (.block (.inp φ₁) ∈ R ∨
    .block (.inp φ₂) ∈ R) → R + u = (.block (.inp φ₂)) ::ₘ (.block (.inp φ₁)) ::ₘ Γ₀.inputs →
    out = Γ₀.output → CalcExtDeriv m Ax k ⟨{.form φ₁, .form φ₂}, .none⟩ →
    Res h ⟨A + u, out⟩ := by simp
  ruledOut : ∀ {k Λ₀} {φ ψ}, k + 1 ≤ h → .D ∈ Ax → .block (.inp φ) ∈ R → R + u =
    (.block (.inp φ)) ::ₘ Λ₀ → out = .block ψ → CalcExtDeriv m Ax k ⟨{.form φ}, .form ψ⟩ →
    Res h ⟨A + u, out⟩ := by simp
  ruletInp : ∀ {k} {Γ₀ : Sequent P} {φ}, k + 1 ≤ h → .T ∈ Ax → .block (.inp φ) ∈ R → R + u =
    (.block (.inp φ)) ::ₘ Γ₀.inputs → out = Γ₀.output →
    CalcExtDeriv m Ax k ((Γ₀.addInpBlock (.inp φ)).addInpForm φ) → Res h ⟨A + u, out⟩ := by simp

private theorem extInputReplaceStep {m Ax h h'} {Res : ℕ → Sequent P → Prop}
    (rc : ExtReplCtx m Ax Res) {Q : Sequent P → Prop} (hQp : ExtHasQProp m Q)
    (R A u : InputContext P) (out : OutputPart P) (hh' : h' ≤ h) (hQ : Q ⟨u, out⟩)
    (ih : ∀ k < h', ∀ {v out'}, Q ⟨v, out'⟩ → CalcExtDeriv m Ax k ⟨R + v, out'⟩ →
      Res k ⟨A + v, out'⟩)
    (d : CalcExtDeriv m Ax h' ⟨R + u, out⟩) (hnd : ExtInpHnd m Ax h R A u out Res) :
    Res h ⟨A + u, out⟩ := by
  classical
  generalize hS : (⟨R + u, out⟩ : Sequent P) = S at d
  obtain ⟨hin, hout⟩ := Sequent.ext_iff.mp hS
  let qOf {o : OutputPart P} (ho : out = o) : Q ⟨u, o⟩ := ho ▸ hQ
  let retU {k e v} (hk : k ≤ h) (hu : u = e ::ₘ v) (r : Res k ⟨e ::ₘ (A + v), out⟩) :
      Res h ⟨A + u, out⟩ := rc.mono hk (rCast r (by rw [hu, Multiset.add_cons]) rfl)
  let retO {k} (hk : k ≤ h) {o} (ho : out = o) (r : Res k ⟨A + u, o⟩) : Res h ⟨A + u, out⟩ :=
    rc.mono hk (rCast r rfl ho.symm)
  let retD {k} (hk : k ≤ h) {Γ₀ : Sequent P} (d₀ : CalcExtDeriv m Ax k Γ₀)
      (hi : Γ₀.inputs = A + u) (ho : Γ₀.output = out) : Res h ⟨A + u, out⟩ :=
    rc.mono hk (rc.ofDeriv (cCast d₀ hi ho))
  let ihS {k o'} (hk : k < h') (hq : Q ⟨u, o'⟩) (hp : CalcExtDeriv m Ax k ⟨S.inputs, o'⟩) :
      Res k ⟨A + u, o'⟩ := ih k hk hq (cCast hp hin.symm rfl)
  let rsub {k} (hk : k < h') {x v} {S' : Sequent P} (hq : Q ⟨x ::ₘ v, out⟩)
      (hp : CalcExtDeriv m Ax k S') (hi : S'.inputs = x ::ₘ (R + v)) (ho : S'.output = out) :
      Res k ⟨x ::ₘ (A + v), out⟩ :=
    rCast (ih k hk hq (cCast hp (by rw [hi, Multiset.add_cons]) ho)) (Multiset.add_cons _ _ _) rfl
  let rsub2 {k} (hk : k < h') {x y v} {S' : Sequent P} (hq : Q ⟨x ::ₘ y ::ₘ v, out⟩)
      (hp : CalcExtDeriv m Ax k S') (hi : S'.inputs = x ::ₘ y ::ₘ (R + v))
      (ho : S'.output = out) : Res k ⟨x ::ₘ y ::ₘ (A + v), out⟩ :=
    rCast (ih k hk hq (cCast hp (by rw [hi, Multiset.add_cons, Multiset.add_cons]) ho))
      (by rw [Multiset.add_cons, Multiset.add_cons]) rfl
  cases d with
  | bbot _ => if hm : .form .bot ∈ R then exact hnd.bot hm else
    let ⟨v, hu, _⟩ := msNeAdd hm hin
    exact retD (Nat.zero_le h) (ecdBot (Γ := ⟨A + u, out⟩) (by simp [hu])) rfl rfl
  | id _ p => if hm : .form (.var p) ∈ R then exact hnd.var p hm hout else
    let ⟨v, hu, _⟩ := msNeAdd hm hin
    exact retD (Nat.zero_le h) (ecdVar p (Γ := ⟨A + u, out⟩) (by simp [hu]) hout) rfl rfl
  | @bland k Γ₀ φ ψ hp =>
    if hm : .form (φ.and ψ) ∈ R then exact hnd.and hh' hm hin hout hp else
    let ⟨v, hu, hΓ₀⟩ := msNeAdd hm hin; exact retU hh' hu (rc.bland (rsub2 (by omega)
      (hQp.bland (hu ▸ hQ)) hp (by simp [hΓ₀]) hout.symm))
  | @wland k₁ k₂ _ φ ψ hp₁ hp₂ =>
    let ⟨q₁, q₂⟩ := @hQp.wland u φ ψ (qOf hout)
    exact retO hh' hout (rc.wland (ihS (by omega) q₁ hp₁) (ihS (by omega) q₂ hp₂))
  | @blor k₁ k₂ Γ₀ φ ψ hp₁ hp₂ =>
    if hm : .form (φ.or ψ) ∈ R then exact hnd.or hh' hm hin hout hp₁ hp₂ else
    let ⟨v, hu, hΓ₀⟩ := msNeAdd hm hin; let ⟨q₁, q₂⟩ := hQp.blor (hu ▸ hQ)
    exact retU hh' hu (rc.blor (rsub (by omega) q₁ hp₁ (by simp [hΓ₀]) hout.symm)
      (rsub (by omega) q₂ hp₂ (by simp [hΓ₀]) hout.symm))
  | @wlorL k _ φ ψ hp =>
    exact retO hh' hout (rc.wlorL (ihS (by omega) (@hQp.wlor u φ ψ (qOf hout)).1 hp))
  | @wlorR k _ φ ψ hp =>
    exact retO hh' hout (rc.wlorR (ihS (by omega) (@hQp.wlor u φ ψ (qOf hout)).2 hp))
  | @bimp k₁ k₂ Γ₀ φ ψ hp₁ hp₂ =>
    if hm : .form (φ.imp ψ) ∈ R then exact hnd.imp hh' hm hin hout hp₁ hp₂ else
    let ⟨v, hu, hΓ₀⟩ := msNeAdd hm hin; let ⟨q₁, q₂⟩ := hQp.bimp (hu ▸ hQ)
    exact retU hh' hu (rc.bimp (rCast (ih k₁ (by omega) q₁ (cCast hp₁ (by
      rw [show Γ₀ = ⟨R + v, out⟩ from Sequent.ext hΓ₀ hout.symm, ctxOpAdd,
        Multiset.add_cons]) rfl)) (by rw [Multiset.add_cons, ctxOpAdd]) rfl)
      (rsub (by omega) q₂ hp₂ (by simp [hΓ₀]) hout.symm))
  | @wimp k _ φ ψ hp => exact retO hh' hout (rc.wimp (rCast (ih k (by omega)
      (@hQp.wimp u φ ψ (qOf hout)) (cCast hp (by dsimp only at hin; rw [← hin, Multiset.add_cons])
        rfl)) (Multiset.add_cons _ _ _) rfl))
  | @bbox k Γ₀ φ hp =>
    if hm : .form φ.box ∈ R then exact hnd.box hh' hm hin hout hp else
    let ⟨v, hu, hΓ₀⟩ := msNeAdd hm hin; exact retU hh' hu (rc.bbox (rsub (by omega)
      (hQp.bbox (v := v) (φ := φ)) hp (by simp [hΓ₀]) hout.symm))
  | @wbox k _ B φ hp =>
    if hm : .block B ∈ R then exact hnd.wbox hh' hm hin hout hp else
    let ⟨v, hu, _⟩ := msNeAdd hm hin
    exact retU hh' hu (rc.ofDeriv (cCast (.wbox (A + v) B hp) rfl hout.symm))
  | @bdiam k _ _ φ _ hAdd hp =>
    if hm : .form φ.diam ∈ R then exact hnd.diam hh' hm hin hout hAdd hp else
    obtain ⟨v, hu, hΩ⟩ := msNeAdd hm hin; cases hAdd with
    | inp _ B =>
      rw [Sequent.addInpBlock_inputs] at hΩ
      if hB : .block B ∈ R then exact hnd.diamBlk hh' hm hu hB hΩ.symm hout hp else
      let ⟨w, hv, _⟩ := msNeAdd hB hΩ.symm
      exact retD hh' (.bdiam (.inp ⟨A + w, out⟩ B) hp)
        (by rw [hu, hv, Multiset.add_cons, Multiset.add_cons]; rfl) rfl
    | out _ θ => exact retU hh' hu (rc.ofDeriv (cCast (.bdiam (.out (A + v) θ) hp) rfl hout.symm))
  | @wdiam k _ φ hp => exact retO hh' hout (rc.wdiam (ihS (by omega) (o' := .block φ) hQp.wdiam hp))
  | @rulen hN k Γ₀ hp => exact rc.mono hh' (rc.rulen hN (rCast (ih k (by omega) (hQp.rulen hQ)
      (cCast hp (by simp [← hin, Multiset.add_cons]) hout.symm)) (Multiset.add_cons _ _ _) rfl))
  | @rulep hP k Γ₀ _ mf hAdd hp =>
    rcases abMk hAdd with ⟨φ, rfl, hΩ⟩ | ⟨φ, rfl, _, hΩ⟩ <;> subst hΩ
    · if hm : .block (.inp φ) ∈ R then exact hnd.rulep hh' hP hm hin hout hp else
      let ⟨v, hu, _⟩ := msNeAdd hm hin
      exact retU hh' hu (rc.ofDeriv (cCast (rpI hP ⟨A + v, out⟩ φ hp) (by simp) rfl))
    · exact retD hh' (rpO hP (A + u) φ hp) rfl hout.symm
  | @ruled hD k Γ₀ Ω₁ _ mf₁ mf₂ _ h₁ h₂ hPair hp =>
    rcases rdElim h₁ h₂ hPair with ⟨φ₁, φ₂, rfl, rfl, rfl, hΩ⟩ | ⟨φ, ψ, rfl, _, hΩ⟩ <;> subst hΩ
    · if hor : .block (.inp φ₁) ∈ R ∨ .block (.inp φ₂) ∈ R then
        exact hnd.ruledInp hh' hD hor hin hout hp
      else push Not at hor; obtain ⟨v, hu, h1⟩ := msNeAdd hor.2 hin
           obtain ⟨w, hv, _⟩ := msNeAdd hor.1 h1.symm
           exact retD hh' (rdII hD ⟨A + w, out⟩ φ₁ φ₂ hp) (by simp [hu, hv, Multiset.add_cons]) rfl
    · if hm : .block (.inp φ) ∈ R then exact hnd.ruledOut hh' hD hm hin hout hp else
      let ⟨v, hu, _⟩ := msNeAdd hm hin
      exact retU hh' hu (rc.ofDeriv (cCast (rdIO hD (A + v) φ ψ hp) rfl hout.symm))
  | @rulet_inp hT k Γ₀ φ hp =>
    if hm : .block (.inp φ) ∈ R then exact hnd.ruletInp hh' hT hm hin hout hp else
    let ⟨v, hu, hΓ₀⟩ := msNeAdd hm hin; exact retU hh' hu (rc.rulet_inp hT (rsub2 (by omega)
      (hQp.rulet_inp (hu ▸ hQ)) hp (by simp [hΓ₀]) hout.symm))
  | @rulet_out hT k Λ₀ φ hp => exact retO hh' hout (rc.rulet_out hT (rCast (ih k (by omega)
      (@hQp.rulet_out u φ (qOf hout))
      (cCast hp (by dsimp only at hin; rw [← hin, Multiset.add_cons]) rfl))
      (Multiset.add_cons _ _ _) rfl))

private structure ExtOutHnd {P : Type u} (m : CalcMode) (Ax : Set ExtAxiom) (h : ℕ)
    (out₀ out₁ : OutputPart P) (A Λ : InputContext P) (Res : ℕ → Sequent P → Prop) : Prop where
  bimp : ∀ {k₁} {Γ₀ : Sequent P} {φ ψ}, Γ₀.output = out₀ → CalcExtDeriv m Ax k₁ ⟨(.form (φ.imp ψ))
    ::ₘ (Γ₀.ctxOp m).inputs, .form φ⟩ → Res k₁ ⟨(.form (φ.imp ψ)) ::ₘ
      ((⟨A + Γ₀.inputs, out₁⟩ : Sequent P).ctxOp m).inputs, .form φ⟩
  nv : ∀ p : P, out₀ ≠ .form (.var p) := by simp
  no : ∀ ψ χ : Formula P, out₀ ≠ .form (ψ.or χ) := by simp
  nb : ∀ ψ : Formula P, out₀ ≠ .form ψ.box := by simp
  wland : ∀ {k₁ k₂ Λ₀ φ ψ}, max k₁ k₂ + 1 ≤ h → Λ = Λ₀ → out₀ = .form (φ.and ψ) →
    CalcExtDeriv m Ax k₁ ⟨Λ₀, .form φ⟩ → CalcExtDeriv m Ax k₂ ⟨Λ₀, .form ψ⟩ →
    Res h ⟨A + Λ, out₁⟩ := by simp
  wimp : ∀ {k Λ₀ φ ψ}, k + 1 ≤ h → Λ = Λ₀ → out₀ = .form (φ.imp ψ) →
    CalcExtDeriv m Ax k ⟨(.form φ) ::ₘ Λ₀, .form ψ⟩ → Res h ⟨A + Λ, out₁⟩ := by simp
  wdiam : ∀ {k Λ₀ φ}, k + 1 ≤ h → Λ = Λ₀ → out₀ = .form φ.diam →
    CalcExtDeriv m Ax k ⟨Λ₀, .block φ⟩ → Res h ⟨A + Λ, out₁⟩ := by simp
  diamOut : ∀ {k Λ₁ φ θ}, k + 1 ≤ h → Λ = (.form φ.diam) ::ₘ Λ₁ → out₀ = .block θ →
    CalcExtDeriv m Ax k ((Block.out θ).innerSequent.addInpForm φ) → Res h ⟨A + Λ, out₁⟩ := by simp
  rulepOut : ∀ {k Λ₀ φ}, k + 1 ≤ h → HasRuleP Ax → Λ = Λ₀ → out₀ = .block φ →
    CalcExtDeriv m Ax k ⟨0, .form φ⟩ → Res h ⟨A + Λ, out₁⟩ := by simp
  ruledOut : ∀ {k Λ₀ φ ψ}, k + 1 ≤ h → .D ∈ Ax → Λ = (.block (.inp φ)) ::ₘ Λ₀ → out₀ = .block ψ →
    CalcExtDeriv m Ax k ⟨{.form φ}, .form ψ⟩ → Res h ⟨A + Λ, out₁⟩ := by simp
  ruletOut : ∀ {k Λ₀ φ}, k + 1 ≤ h → .T ∈ Ax → Λ = Λ₀ → out₀ = .block φ →
    CalcExtDeriv m Ax k ⟨(.block .empty) ::ₘ Λ₀, .form φ⟩ → Res h ⟨A + Λ, out₁⟩ := by simp

private theorem extOutputReplaceStep {m Ax h h'} {Res : ℕ → Sequent P → Prop}
    (rc : ExtReplCtx m Ax Res) (out₀ out₁ : OutputPart P) (A Λ : InputContext P) {S : Sequent P}
    (hh' : h' ≤ h) (hin : Λ = S.inputs) (hout : out₀ = S.output)
    (ih : ∀ k < h', ∀ {Ξ : InputContext P}, CalcExtDeriv m Ax k ⟨Ξ, out₀⟩ → Res k ⟨A + Ξ, out₁⟩)
    (d : CalcExtDeriv m Ax h' S) (hnd : ExtOutHnd m Ax h out₀ out₁ A Λ Res) :
    Res h ⟨A + Λ, out₁⟩ := by
  let rec1 {k φ} {Γ₀ : Sequent P} (hk : k < h') (ho : Γ₀.output = out₀)
      (hp : CalcExtDeriv m Ax k (Γ₀.addInpForm φ)) : Res k ⟨(.form φ) ::ₘ (A + Γ₀.inputs), out₁⟩ :=
    rCast (ih k hk (cCast hp rfl ho)) (Multiset.add_cons _ _ _) rfl
  let fin {k} (hk : k ≤ h) {e} {Γ₀ : Sequent P} (hs : S.inputs = e ::ₘ Γ₀.inputs)
      (r : Res k ⟨e ::ₘ (A + Γ₀.inputs), out₁⟩) : Res h ⟨A + Λ, out₁⟩ :=
    rc.mono hk (rCast r (by rw [hin, hs, Multiset.add_cons]) rfl)
  cases d with
  | bbot _ => exact rc.mono (Nat.zero_le h) (rc.ofDeriv (ecdBot (by simp [hin])))
  | id _ p => exact absurd hout (hnd.nv p) | wlorL _ | wlorR _ => exact absurd hout (hnd.no _ _)
  | wbox _ _ _ => exact absurd hout (hnd.nb _)
  | @wland k₁ k₂ _ φ ψ hp₁ hp₂ => exact hnd.wland hh' hin hout hp₁ hp₂
  | @wimp k _ φ ψ hp => exact hnd.wimp hh' hin hout hp
  | @wdiam k _ φ hp => exact hnd.wdiam hh' hin hout hp
  | @rulet_out hT k Λ₀ φ hp => exact hnd.ruletOut hh' hT hin hout hp
  | @bland k Γ₀ φ ψ hp => exact fin hh' rfl (rc.bland (u := A + Γ₀.inputs) (rCast (ih k (by omega)
      (cCast hp rfl hout.symm)) (by simp [Multiset.add_cons]) rfl))
  | @blor k₁ k₂ Γ₀ φ ψ hp₁ hp₂ => exact fin hh' rfl (rc.blor (u := A + Γ₀.inputs)
      (rec1 (by omega) hout.symm hp₁) (rec1 (by omega) hout.symm hp₂))
  | @bimp k₁ k₂ Γ₀ φ ψ hp₁ hp₂ => exact fin hh' rfl (rc.bimp (u := A + Γ₀.inputs)
      (hnd.bimp hout.symm hp₁) (rec1 (by omega) hout.symm hp₂))
  | @bbox k Γ₀ φ hp => exact fin hh' rfl (rc.bbox (u := A + Γ₀.inputs) (rCast (ih k (by omega)
      (cCast hp rfl hout.symm)) (Multiset.add_cons _ _ _) rfl))
  | @bdiam k Γ₁ _ φ _ hAdd hp => cases hAdd with
    | inp _ B => exact fin hh' rfl (rc.ofDeriv (cCast (.bdiam (.inp ⟨A + Γ₁.inputs, out₁⟩ B) hp)
        (by simp [Multiset.add_cons]) rfl))
    | out _ _ => exact hnd.diamOut hh' (by simpa using hin) hout hp
  | @rulen hN k _ hp => exact rc.mono hh' (rCast (rc.rulen hN (u := A + Λ) (rCast (ih k (by omega)
      (cCast hp (by rw [hin]; rfl) hout.symm)) (Multiset.add_cons _ _ _) rfl)) rfl rfl)
  | @rulep hP k Γ₀ _ mf hAdd hp =>
    rcases abMk hAdd with ⟨φ, rfl, hΩ⟩ | ⟨φ, rfl, _, hΩ⟩ <;> subst hΩ
    · exact fin hh' rfl (rc.ofDeriv (rpI hP ⟨A + Γ₀.inputs, out₁⟩ φ hp))
    · exact hnd.rulepOut hh' hP hin hout hp
  | @ruled hD k Γ₀ Ω₁ _ mf₁ mf₂ S₀ h₁ h₂ hPair hp =>
    rcases rdElim h₁ h₂ hPair with ⟨φ₁, φ₂, rfl, rfl, rfl, hΩ⟩ | ⟨φ, ψ, rfl, _, hΩ⟩ <;> subst hΩ
    · exact fin hh' rfl (rc.ofDeriv (cCast (rdII hD ⟨A + Γ₀.inputs, out₁⟩ φ₁ φ₂ hp)
        (by simp [Multiset.add_cons]) rfl))
    · exact hnd.ruledOut hh' hD hin hout hp
  | @rulet_inp hT k Γ₀ φ hp => exact fin hh' rfl (rc.rulet_inp hT (u := A + Γ₀.inputs) (rCast
      (ih k (by omega) (Ξ := (.form φ) ::ₘ (.block (.inp φ)) ::ₘ Γ₀.inputs) (cCast hp
        (by simp [Sequent.addInpForm_inputs, Sequent.addInpBlock_inputs]) hout.symm))
      (by rw [Multiset.add_cons, Multiset.add_cons]) rfl))

end ExtReplaceHelpers

/-! ### Height-Preserving Invertibility (Proposition 4.5) -/

section ExtInvertibility
variable {P : Type u}

private theorem inpSingEq {θ φ : Formula P}
    (hm : InputElem.form φ ∈ ({.form θ} : InputContext P)) : φ = θ :=
  InputElem.form.inj (Multiset.mem_singleton.mp hm)

private theorem einv_inpForm_aux (m : CalcMode) (Ax : Set ExtAxiom) (θ : Formula P)
    (A : InputContext P) {h : ℕ} {Γ : Sequent P} (hd : CalcExtDerivLe m Ax h (Γ.addInpForm θ))
    (hnd : ∀ {h' u out}, ExtInpHnd m Ax h' {.form θ} A u out (CalcExtDerivLe m Ax)) :
    CalcExtDerivLe m Ax h ⟨A + Γ.inputs, Γ.output⟩ := by
  induction h using Nat.strong_induction_on generalizing Γ with | ind h ih =>
    obtain ⟨_, hh', d⟩ := dlUn hd
    exact extInputReplaceStep (extReplCtx_dl m Ax) (extHasQProp_true m)
      {.form θ} A Γ.inputs Γ.output hh' trivial (fun k _ {v out'} _ d' ↦ ih k (by omega)
        (Γ := ⟨v, out'⟩) (dlMk le_rfl ((inpFEq θ ⟨v, out'⟩).symm ▸ d'))) (inpFEq θ Γ ▸ d) hnd

/-- Height-preserving invertibility of $\land^\bullet$. -/
theorem calcExtDerivLe_inv_bland (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Γ : Sequent P}
    {φ ψ : Formula P} (hd : CalcExtDerivLe m Ax h (Γ.addInpForm (φ.and ψ))) :
    CalcExtDerivLe m Ax h ((Γ.addInpForm φ).addInpForm ψ) :=
  rCast (einv_inpForm_aux m Ax (φ.and ψ) {.form ψ, .form φ} hd {
    and := fun {_ _ φ' ψ'} _ hm hin ho hp ↦ by
      obtain ⟨rfl, rfl⟩ := Formula.and.inj (inpSingEq hm)
      exact dlMk (by omega) (cCast hp (by rw [Sequent.addInpForm_inputs, Sequent.addInpForm_inputs,
        ← msSing hin, msPairEq]) ho.symm) }) (msPairEq _ _ _).symm rfl

private theorem einv_blor_aux (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Γ : Sequent P}
    {φ ψ χ : Formula P} (hp : ∀ {k₁ k₂ : ℕ} {Γ₀ : Sequent P}, CalcExtDeriv m Ax k₁
      (Γ₀.addInpForm φ) → CalcExtDeriv m Ax k₂ (Γ₀.addInpForm ψ) → CalcExtDerivLe m Ax (max k₁ k₂)
        (Γ₀.addInpForm χ)) (hd : CalcExtDerivLe m Ax h (Γ.addInpForm (φ.or ψ))) :
    CalcExtDerivLe m Ax h (Γ.addInpForm χ) :=
  (inpFEq χ Γ).symm ▸ einv_inpForm_aux m Ax (φ.or ψ) {.form χ} hd {
    or := fun {_ _ _ φ' ψ'} _ hm hin ho hp₁ hp₂ ↦ by
      obtain ⟨rfl, rfl⟩ := Formula.or.inj (inpSingEq hm)
      exact rCast ((hp hp₁ hp₂).mono (by omega)) (by simp [msSing hin]) ho.symm }

/-- Height-preserving invertibility of $\lor^\bullet$ (left premise). -/
theorem calcExtDerivLe_inv_blor_left (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Γ : Sequent P}
    {φ ψ : Formula P} (hd : CalcExtDerivLe m Ax h (Γ.addInpForm (φ.or ψ))) :
    CalcExtDerivLe m Ax h (Γ.addInpForm φ) :=
  einv_blor_aux m Ax (fun {k₁ k₂ _} hp₁ _ ↦ dlMk (Nat.le_max_left k₁ k₂) hp₁) hd
/-- Height-preserving invertibility of $\lor^\bullet$ (right premise). -/
theorem calcExtDerivLe_inv_blor_right (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Γ : Sequent P}
    {φ ψ : Formula P} (hd : CalcExtDerivLe m Ax h (Γ.addInpForm (φ.or ψ))) :
    CalcExtDerivLe m Ax h (Γ.addInpForm ψ) :=
  einv_blor_aux m Ax (fun {k₁ k₂ _} _ hp₂ ↦ dlMk (Nat.le_max_right k₁ k₂) hp₂) hd
/-- Height-preserving invertibility of $\lor^\bullet$ (both premises). -/
theorem calcExtDerivLe_inv_blor (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Γ : Sequent P}
    {φ ψ : Formula P} (hd : CalcExtDerivLe m Ax h (Γ.addInpForm (φ.or ψ))) :
    CalcExtDerivLe m Ax h (Γ.addInpForm φ) ∧ CalcExtDerivLe m Ax h (Γ.addInpForm ψ) :=
  ⟨calcExtDerivLe_inv_blor_left m Ax hd, calcExtDerivLe_inv_blor_right m Ax hd⟩

/-- Height-preserving invertibility of $\Box^\bullet$. -/
theorem calcExtDerivLe_inv_bbox (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Γ : Sequent P}
    {φ : Formula P} (hd : CalcExtDerivLe m Ax h (Γ.addInpForm φ.box)) :
    CalcExtDerivLe m Ax h (Γ.addInpBlock (.inp φ)) :=
  (inpBEq (.inp φ) Γ).symm ▸ einv_inpForm_aux m Ax φ.box {.block (.inp φ)} hd {
    box := fun {_ _ φ'} _ hm hin ho hp ↦ by
      cases Formula.box.inj (inpSingEq hm)
      exact dlMk (by omega) (cCast hp (by simp [msSing hin]) ho.symm) }

/-- Height-preserving invertibility of $\to^\bullet$ with respect to its right premise. -/
theorem calcExtDerivLe_inv_bimp_right (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Γ : Sequent P}
    {φ ψ : Formula P} (hd : CalcExtDerivLe m Ax h (Γ.addInpForm (φ.imp ψ))) :
    CalcExtDerivLe m Ax h (Γ.addInpForm ψ) :=
  (inpFEq ψ Γ).symm ▸ einv_inpForm_aux m Ax (φ.imp ψ) {.form ψ} hd {
    imp := fun {_ _ _ φ' ψ'} _ hm hin ho _ hp₂ ↦ by
      obtain ⟨rfl, rfl⟩ := Formula.imp.inj (inpSingEq hm)
      exact dlMk (by omega) (cCast hp₂ (by simp [msSing hin]) ho.symm) }

private theorem einv_outForm_aux (m : CalcMode) (Ax : Set ExtAxiom) (θ : Formula P)
    (A : InputContext P) (out₁ : OutputPart P) {h : ℕ} {Λ : InputContext P}
    (hd : CalcExtDerivLe m Ax h ⟨Λ, .form θ⟩)
    (hBimp : ∀ Λ₀ k₁ (φ₀ ψ₀ : Formula P), CalcExtDeriv m Ax k₁ ⟨(.form (φ₀.imp ψ₀)) ::ₘ Λ₀,
      .form φ₀⟩ → CalcExtDerivLe m Ax k₁ ⟨(.form (φ₀.imp ψ₀)) ::ₘ
        ((⟨A + Λ₀, out₁⟩ : Sequent P).ctxOp m).inputs, .form φ₀⟩)
    (hnd : ∀ {h' Λ'}, (∀ {k₁} {Γ₀ : Sequent P} {φ ψ}, Γ₀.output = .form θ →
      CalcExtDeriv m Ax k₁ ⟨(.form (φ.imp ψ)) ::ₘ (Γ₀.ctxOp m).inputs, .form φ⟩ →
      CalcExtDerivLe m Ax k₁ ⟨(.form (φ.imp ψ)) ::ₘ
        ((⟨A + Γ₀.inputs, out₁⟩ : Sequent P).ctxOp m).inputs, .form φ⟩) →
      ExtOutHnd m Ax h' (.form θ) out₁ A Λ' (CalcExtDerivLe m Ax)) :
    CalcExtDerivLe m Ax h ⟨A + Λ, out₁⟩ := by
  induction h using Nat.strong_induction_on generalizing Λ with | ind h ih =>
    obtain ⟨_, hh', d⟩ := dlUn hd
    exact extOutputReplaceStep (extReplCtx_dl m Ax) (.form θ) out₁ A Λ
      hh' rfl rfl (fun k _ {Ξ} d' ↦ ih k (by omega) (dlMk le_rfl d')) d (hnd fun {k₁ Γ₀ φ ψ} hΓ₀
        hp₁ ↦ hBimp _ k₁ φ ψ (cCast hp₁ (congrArg (Multiset.cons (InputElem.form (φ.imp ψ))) (by
          rcases Γ₀ with ⟨Ξ, _ | χ | χ⟩ <;> [cases m <;> rfl; cases m <;> rfl; cases hΓ₀])) rfl))

private theorem einv_wland_aux (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Λ : InputContext P}
    {φ ψ χ : Formula P} (hp : ∀ {k₁ k₂ : ℕ} {Λ₀ : InputContext P},
      CalcExtDeriv m Ax k₁ ⟨Λ₀, .form φ⟩ → CalcExtDeriv m Ax k₂ ⟨Λ₀, .form ψ⟩ →
      CalcExtDerivLe m Ax (max k₁ k₂) ⟨Λ₀, .form χ⟩)
    (hd : CalcExtDerivLe m Ax h ⟨Λ, .form (φ.and ψ)⟩) : CalcExtDerivLe m Ax h ⟨Λ, .form χ⟩ :=
  rCast (einv_outForm_aux m Ax (φ.and ψ) 0 (.form χ) hd (fun _ _ _ _ d ↦ dlMk le_rfl (cCast d
    (by cases m <;> simp) rfl)) (fun hb ↦ {
    bimp := hb
    wland := fun {_ _ _ φ' ψ'} _ hin ho a b ↦ by
      obtain ⟨rfl, rfl⟩ := Formula.and.inj (OutputPart.form.inj ho)
      exact rCast ((hp a b).mono (by omega)) (by rw [hin, Multiset.zero_add]) rfl }))
    (Multiset.zero_add _) rfl

/-- Height-preserving invertibility of $\land^\circ$ (left premise). -/
theorem calcExtDerivLe_inv_wland_left (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ}
    {Λ : InputContext P} {φ ψ : Formula P} (hd : CalcExtDerivLe m Ax h ⟨Λ, .form (φ.and ψ)⟩) :
    CalcExtDerivLe m Ax h ⟨Λ, .form φ⟩ :=
  einv_wland_aux m Ax (fun {k₁ k₂ _} hp₁ _ ↦ dlMk (Nat.le_max_left k₁ k₂) hp₁) hd
/-- Height-preserving invertibility of $\land^\circ$ (right premise). -/
theorem calcExtDerivLe_inv_wland_right (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ}
    {Λ : InputContext P} {φ ψ : Formula P} (hd : CalcExtDerivLe m Ax h ⟨Λ, .form (φ.and ψ)⟩) :
    CalcExtDerivLe m Ax h ⟨Λ, .form ψ⟩ :=
  einv_wland_aux m Ax (fun {k₁ k₂ _} _ hp₂ ↦ dlMk (Nat.le_max_right k₁ k₂) hp₂) hd
/-- Height-preserving invertibility of $\land^\circ$ (both premises). -/
theorem calcExtDerivLe_inv_wland (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Λ : InputContext P}
    {φ ψ : Formula P} (hd : CalcExtDerivLe m Ax h ⟨Λ, .form (φ.and ψ)⟩) :
    CalcExtDerivLe m Ax h ⟨Λ, .form φ⟩ ∧ CalcExtDerivLe m Ax h ⟨Λ, .form ψ⟩ :=
  ⟨calcExtDerivLe_inv_wland_left m Ax hd, calcExtDerivLe_inv_wland_right m Ax hd⟩

/-- Height-preserving invertibility of $\to^\circ$. -/
theorem calcExtDerivLe_inv_wimp (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Λ : InputContext P}
    {φ ψ : Formula P} (hd : CalcExtDerivLe m Ax h ⟨Λ, .form (φ.imp ψ)⟩) :
    CalcExtDerivLe m Ax h ⟨(.form φ) ::ₘ Λ, .form ψ⟩ :=
  rCast (einv_outForm_aux m Ax (φ.imp ψ) {.form φ} (.form ψ) hd (fun Λ₀ _ _ _ d ↦ dlMk le_rfl
    (cCast (calcExtDeriv_bwk m Ax (.form φ) d) (by rw [show ((⟨{.form φ} + Λ₀, .form ψ⟩ :
      Sequent P).ctxOp m).inputs = (.form φ) ::ₘ Λ₀ by cases m <;> simp [Multiset.singleton_add],
        Sequent.addInput_inputs, Multiset.cons_swap]) rfl)) (fun hb ↦ {
    bimp := hb
    wimp := fun {_ _ φ' ψ'} _ hin ho hp ↦ by
      obtain ⟨rfl, rfl⟩ := Formula.imp.inj (OutputPart.form.inj ho)
      exact dlMk (by omega) (cCast hp (by rw [hin, Multiset.singleton_add]) rfl) }))
    (Multiset.singleton_add _ _) rfl

/-- Height-preserving invertibility of $\Diamond^\circ$. -/
theorem calcExtDerivLe_inv_wdiam (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ} {Λ : InputContext P}
    {φ : Formula P} (hd : CalcExtDerivLe m Ax h ⟨Λ, .form φ.diam⟩) :
    CalcExtDerivLe m Ax h ⟨Λ, .block φ⟩ :=
  rCast (einv_outForm_aux m Ax φ.diam 0 (.block φ) hd (fun _ _ _ _ d ↦ by cases m with
    | cwm => exact dlMk le_rfl (cCast d (by simp) rfl)
    | cim => exact dlMk le_rfl (cCast (calcExtDeriv_bwk .cim Ax (.block .empty) d)
        (by simp [Multiset.cons_swap]) rfl)) (fun hb ↦ {
    bimp := hb
    wdiam := fun {_ _ φ'} _ hin ho hp ↦ by
      cases Formula.diam.inj (OutputPart.form.inj ho)
      exact dlMk (by omega) (cCast hp (by rw [hin, Multiset.zero_add]) rfl) }))
    (Multiset.zero_add _) rfl

end ExtInvertibility

/-! ### Contraction (`bctr`) and Empty-Block Elimination (`elim`, Proposition 4.5) -/

section ExtContractionAndElim
variable {P : Type u}

private theorem memOther {α : Type*} {x y : α} {s t : Multiset α} (hne : x ≠ y)
    (h : x ::ₘ s = y ::ₘ t) : ∃ u, s = y ::ₘ u :=
  Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self y t)).resolve_left
    hne.symm)

/-- Proposition 4.5: height-preserving admissibility of input contraction `bctr` in
`CalcExtDerivLe`. -/
theorem calcExtDerivLe_bctr (m : CalcMode) (Ax : Set ExtAxiom) :
    ∀ {h : ℕ} {Γ : Sequent P} (x : InputElem P),
      CalcExtDerivLe m Ax h ((Γ.addInput x).addInput x) → CalcExtDerivLe m Ax h (Γ.addInput x) := by
  intro h; induction h using Nat.strong_induction_on with | ind h ih =>
    intro Γ x hd; obtain ⟨_, hh', d⟩ := dlUn hd
    have h1 : {x} + Γ.inputs = (Γ.addInput x).inputs := Multiset.singleton_add _ _
    have hm2 {y : InputElem P} (hm : y ∈ ({x, x} : InputContext P)) : x = y :=
      (Multiset.mem_cons.mp hm).elim Eq.symm fun h ↦ (Multiset.mem_singleton.mp h).symm
    let dl := extReplCtx_dl (P := P) m Ax
    let fin {k} (hk : k ≤ h) (r : CalcExtDerivLe m Ax k ⟨x ::ₘ Γ.inputs, Γ.output⟩) :
        CalcExtDerivLe m Ax h (Γ.addInput x) := rCast (dl.mono hk r) h1.symm rfl
    let swD {k} {Γ₀ : Sequent P} (e : InputElem P) (hΓ₀ : x ::ₘ Γ.inputs = Γ₀.inputs)
        (ho : Γ.output = Γ₀.output) (hp : CalcExtDeriv m Ax k (Γ₀.addInput e)) :
        CalcExtDerivLe m Ax k ((Γ.addInput e).addInput x) :=
      dlMk le_rfl (cCast hp (by simp [← hΓ₀, Multiset.cons_swap]) ho.symm)
    refine rCast (extInputReplaceStep dl (extHasQProp_true m) {x, x} {x} Γ.inputs Γ.output hh'
      trivial (fun k _ {v out'} _ d' ↦ rCast (ih k (by omega) x (Γ := ⟨v, out'⟩)
        (dlMk le_rfl (cCast d' (msPairEq x x v).symm rfl))) (Multiset.singleton_add _ _) rfl)
      (cCast d (msPairEq x x Γ.inputs) rfl) {
        bot := fun hm ↦ (hm2 hm).symm ▸ dlMk (Nat.zero_le h) (ecdBot (by simp))
        var := fun p hm ho ↦ (hm2 hm).symm ▸ dlMk (Nat.zero_le h) (ecdVar p (by simp) ho)
        and := fun {k _ φ ψ} _ hm hin ho hp ↦ by
          obtain rfl := hm2 hm; have hΓ₀ := msPair hin
          have hc1 := ih k (by omega) (.form φ) (Γ := (Γ.addInpForm ψ).addInpForm ψ) (rCast
            (calcExtDerivLe_inv_bland m Ax (φ := φ) (ψ := ψ) (Γ := (Γ.addInpForm φ).addInpForm ψ)
              (dlMk le_rfl (cCast hp (by simp only [Sequent.addInpForm_inputs, ← hΓ₀]; exact
                (ems_swap2 _ _ _ _).symm) ho.symm)))
            ((Multiset.cons_swap _ _ _).trans (congrArg _ (ems_swap2 _ _ _ _).symm)) rfl)
          exact fin (by omega) (dl.bland (ih k (by omega) (.form ψ) (Γ := Γ.addInpForm φ)
            (rCast hc1 (ems_swap2 _ _ _ _) rfl)))
        or := fun {k₁ k₂ _ φ ψ} _ hm hin ho hp₁ hp₂ ↦ by
          obtain rfl := hm2 hm; have hΓ₀ := msPair hin
          exact fin (by omega) (dl.blor
            (ih k₁ (by omega) (.form φ) (calcExtDerivLe_inv_blor_left m Ax (swD _ hΓ₀ ho hp₁)))
            (ih k₂ (by omega) (.form ψ) (calcExtDerivLe_inv_blor_right m Ax (swD _ hΓ₀ ho hp₂))))
        imp := fun {k₁ k₂ Γ₀ φ ψ} _ hm hin ho hp₁ hp₂ ↦ by
          obtain rfl := hm2 hm; have hΓ₀ := msPair hin
          have hΓe : Γ₀ = Γ.addInpForm (φ.imp ψ) := Sequent.ext hΓ₀.symm ho.symm
          have hctx : (Γ₀.ctxOp m).inputs = (.form (φ.imp ψ)) ::ₘ (Γ.ctxOp m).inputs :=
            hΓe ▸ (congrArg Sequent.inputs (Sequent.ctxOp_addInput m (.form (φ.imp ψ)) Γ)).trans
              (Sequent.addInput_inputs _ _)
          have hr₁ := ih k₁ (by omega) (.form (φ.imp ψ)) (Γ := ⟨(Γ.ctxOp m).inputs, .form φ⟩)
            (dlMk le_rfl (cCast hp₁ (by
              rw [Sequent.addInput_inputs, Sequent.addInput_inputs]
              exact congrArg (Multiset.cons (.form (φ.imp ψ))) hctx) rfl))
          exact fin (by omega) (dl.bimp hr₁
            (ih k₂ (by omega) (.form ψ) (calcExtDerivLe_inv_bimp_right m Ax (swD _ hΓ₀ ho hp₂))))
        box := fun {k _ φ} _ hm hin ho hp ↦ by
          obtain rfl := hm2 hm; have hΓ₀ := msPair hin
          exact fin (by omega) (dl.bbox
            (ih k (by omega) (.block (.inp φ)) (calcExtDerivLe_inv_bbox m Ax (swD _ hΓ₀ ho hp))))
        wbox := fun hle hm _ ho hp ↦ (hm2 hm).symm ▸ dlMk hle (cCast (.wbox Γ.inputs _ hp)
          (Multiset.singleton_add _ _).symm ho.symm)
        diam := fun {k _ _ φ D} hle hm hin ho hAdd hp ↦ by
          obtain rfl := hm2 hm; have hΩ := (msPair hin).symm; cases hAdd with
          | inp _ B =>
            rw [Sequent.addInpBlock_inputs] at hΩ
            obtain ⟨u, _, hΓ⟩ := msNeAdd (by simp : (.form φ.diam : InputElem P) ∉ {.block B})
              (by simpa [Multiset.singleton_add] using hΩ)
            exact dlMk hle (cCast (.bdiam (.inp ⟨u, Γ.output⟩ B) hp)
              (by simp [hΓ, Multiset.singleton_add, Multiset.cons_swap]) rfl)
          | out _ θ => exact dlMk hle (cCast (.bdiam (.out Γ.inputs θ) hp)
              (Multiset.singleton_add _ _).symm ho.symm)
        diamBlk := fun {_ _ B φ v} hle _ hu hB _ _ hp ↦ (hm2 hB).symm ▸ dlMk hle (cCast (.bdiam
          (.inp ⟨v, Γ.output⟩ _) hp) (by simp [hu, Multiset.singleton_add, Multiset.cons_swap]) rfl)
        rulep := fun hle hP hm _ _ hp ↦ (hm2 hm).symm ▸ dlMk hle (cCast (rpI hP Γ _ hp)
          (Multiset.singleton_add _ _).symm rfl)
        ruledInp := fun {k Γ₀ φ₁ φ₂} hle hD hor hin _ hp ↦ by
          by_cases heq : φ₁ = φ₂
          · subst heq; obtain rfl := hor.elim hm2 hm2
            obtain ⟨_, _, dp⟩ := dlUn (ih k (by omega) (.form φ₁) (Γ := ⟨0, .none⟩)
              (dlMk le_rfl (cCast hp (by simp) rfl)))
            exact dlMk (by omega) (cCast (rpI (Or.inr hD) Γ φ₁ (cCast dp (by simp) rfl))
              (Multiset.singleton_add _ _).symm rfl)
          · have hne : (.block (.inp φ₁) : InputElem P) ≠ .block (.inp φ₂) :=
              fun h ↦ heq (InputBlock.inp.inj (InputElem.block.inj h))
            obtain ⟨Γ', hΓ'⟩ :
                ∃ Γ', x ::ₘ Γ.inputs = (.block (.inp φ₂)) ::ₘ (.block (.inp φ₁)) ::ₘ Γ' := by
              rcases hor with hm | hm <;> obtain rfl := hm2 hm
              · obtain ⟨Γ', hΓ'⟩ := memOther hne (msPair (hin.trans (Multiset.cons_swap _ _ _)))
                exact ⟨Γ', by rw [hΓ', Multiset.cons_swap]⟩
              · obtain ⟨Γ', hΓ'⟩ := memOther hne.symm (msPair hin); exact ⟨Γ', by rw [hΓ']⟩
            exact dlMk hle (cCast (rdII hD ⟨Γ', Γ.output⟩ φ₁ φ₂ hp) (by simp [hΓ']) rfl)
        ruledOut := fun hle hD hm _ ho hp ↦ (hm2 hm).symm ▸ dlMk hle (cCast
          (rdIO hD Γ.inputs _ _ hp) (Multiset.singleton_add _ _).symm ho.symm)
        ruletInp := fun {k _ φ} _ hT hm hin ho hp ↦ by
          obtain rfl := hm2 hm; have hΓ₀ := msPair hin
          have hSw : CalcExtDerivLe m Ax k
              (((Γ.addInpForm φ).addInput (.block (.inp φ))).addInput (.block (.inp φ))) :=
            dlMk le_rfl (cCast hp (by simp only [Sequent.addInpForm_inputs,
              Sequent.addInpBlock_inputs, Sequent.addInput_inputs, ← hΓ₀]; exact ems_swap2 _ _ _ _)
              ho.symm)
          obtain ⟨_, _, d'⟩ := dlUn (ih k (by omega) (.block (.inp φ)) hSw)
          exact dlMk (by omega) (cCast (.rulet_inp hT Γ φ (cCast d' (by simp [Multiset.cons_swap])
            rfl)) (Multiset.singleton_add _ _).symm rfl) }) h1 rfl

/-- Height-preserving admissibility of contracting a duplicated input context `Λ`. -/
theorem calcExtDerivLe_bctr_inputs (m : CalcMode) (Ax : Set ExtAxiom) {h : ℕ}
    (Λ : InputContext P) : ∀ (Γ : Sequent P), CalcExtDerivLe m Ax h
      ((Γ.prependInputs Λ).prependInputs Λ) → CalcExtDerivLe m Ax h (Γ.prependInputs Λ) := by
  intro Γ hd; induction Λ using Multiset.induction_on generalizing Γ with
  | empty => simpa only [Sequent.prependInputs_zero] using hd
  | cons x Λ ih =>
    have hc := calcExtDerivLe_bctr m Ax x (Γ := ⟨Λ + (Λ + Γ.inputs), Γ.output⟩)
      (rCast hd (by simp [Multiset.add_cons, Multiset.cons_add]) rfl)
    exact rCast (ih (Γ.addInput x) (rCast hc (by simp [Multiset.add_cons]) rfl))
      (by simp [Multiset.add_cons, Multiset.cons_add]) rfl

private theorem hbForm {Λ : InputContext P} {φ ψ : Formula P}
    (h : (⟨Λ, .form φ⟩ : Sequent P).HasBlock) : (⟨Λ, .form ψ⟩ : Sequent P).HasBlock := by
  rw [Sequent.hasBlock_iff] at h ⊢
  rcases h with ⟨B, hB⟩ | ⟨_, ho⟩ <;> [exact .inl ⟨B, hB⟩; cases ho]
private theorem ehasQProp_hasBlock : ExtHasQProp (P := P) .cim Sequent.HasBlock where
  bland h := by simpa [Multiset.singleton_add] using hbCons h {.form _, .form _}
  wland h := ⟨hbForm h, hbForm h⟩
  blor h := ⟨by simpa [Multiset.singleton_add] using hbCons h {.form _},
    by simpa [Multiset.singleton_add] using hbCons h {.form _}⟩
  wlor h := ⟨hbForm h, hbForm h⟩
  bimp {v out _ _} h := by
    refine ⟨?_, by simpa [Multiset.singleton_add] using hbCons h {.form _}⟩
    rw [Sequent.hasBlock_iff] at h ⊢; rcases h with ⟨B, hB⟩ | ⟨_, ho⟩
    · exact .inl ⟨B, Multiset.mem_cons_of_mem <| (Multiset.mem_cons.mp hB).elim nofun
        fun hm ↦ by rcases out with _ | θ | θ <;> simp [hm]⟩
    · exact .inl ⟨.empty, Multiset.mem_cons_of_mem (by subst ho; simp)⟩
  wimp h := by rw [Sequent.hasBlock_iff] at h ⊢; rcases h with ⟨B, hB⟩ | ⟨_, ho⟩ <;>
    [exact .inl ⟨B, Multiset.mem_cons_of_mem hB⟩; cases ho]
  bbox := (Sequent.hasBlock_iff _).mpr (.inl ⟨_, Multiset.mem_cons_self _ _⟩)
  wdiam := (Sequent.hasBlock_iff _).mpr (.inr ⟨_, rfl⟩)
  rulen _ := (Sequent.hasBlock_iff _).mpr (.inl ⟨.empty, Multiset.mem_cons_self _ _⟩)
  rulet_inp {_ _ φ} _ := (Sequent.hasBlock_iff _).mpr (.inl ⟨.inp φ, by simp⟩)
  rulet_out _ := (Sequent.hasBlock_iff _).mpr (.inl ⟨.empty, Multiset.mem_cons_self _ _⟩)

/-- Proposition 4.5: height-preserving admissibility of empty-block elimination `elim` in
$\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$ whenever `Γ` contains a block (`Γ.HasBlock`). -/
theorem cimExtDerivLe_elim (Ax : Set ExtAxiom) :
    ∀ {h : ℕ} {Γ : Sequent P}, Γ.HasBlock →
      CIMExtDerivLe Ax h (Γ.addInpBlock .empty) → CIMExtDerivLe Ax h Γ := by
  intro h; induction h using Nat.strong_induction_on with | ind h ih =>
    intro Γ hBlk hd; obtain ⟨_, hh', d⟩ := dlUn hd
    refine rCast (extInputReplaceStep (extReplCtx_dl .cim Ax) ehasQProp_hasBlock {.block .empty} 0
      Γ.inputs Γ.output hh' hBlk (fun k _ {v out'} hQv d' ↦ rCast (ih k (by omega) hQv
        (dlMk le_rfl ((inpBEq .empty ⟨v, out'⟩).symm ▸ d'))) (Multiset.zero_add _).symm rfl)
      (inpBEq .empty Γ ▸ d) {
        wbox := fun {k _ B φ} _ hm _ ho hp ↦ by
          obtain rfl : B = .empty := InputElem.block.inj (Multiset.mem_singleton.mp hm)
          rcases (Sequent.hasBlock_iff _).mp hBlk with ⟨B₀, hB₀⟩ | ⟨_, hOut⟩
          · obtain ⟨Ξ, hΞ⟩ := Multiset.exists_cons_of_mem hB₀
            have d' : CIMExtDeriv Ax k ⟨B₀.toInputs, .form φ⟩ := by
              cases B₀ <;> [exact hp; exact calcExtDeriv_bwk .cim Ax (.form _) hp]
            exact dlMk (by omega) (cCast (.wbox Ξ B₀ d')
              (by rw [Multiset.zero_add, ← hΞ]) ho.symm)
          · cases ho.symm.trans hOut
        diamBlk := fun {k _ B φ v} _ _ hu hB _ _ hp ↦ by
          obtain rfl : B = .empty := InputElem.block.inj (Multiset.mem_singleton.mp hB)
          have hBlk' : (⟨v, Γ.output⟩ : Sequent P).HasBlock := by
            have h0 : (⟨Γ.inputs, Γ.output⟩ : Sequent P).HasBlock := hBlk
            rw [hu] at h0; simpa using hbCons h0 0
          rcases (Sequent.hasBlock_iff _).mp hBlk' with ⟨B₀, hB₀⟩ | ⟨χ, hOut⟩
          · obtain ⟨Ξ, hΞ⟩ := Multiset.exists_cons_of_mem hB₀
            dsimp only at hΞ
            have d' : CIMExtDeriv Ax k (B₀.toBlock.innerSequent.addInpForm φ) := by
              cases B₀ with
              | empty => exact hp
              | inp ψ =>
                exact cCast (calcExtDeriv_bwk .cim Ax (.form ψ) hp) (by
                  simp only [Sequent.addInput_inputs, Sequent.addInpForm_inputs,
                    InputBlock.toBlock_inp, Block.innerSequent_inp]
                  exact Multiset.cons_swap _ _ 0) rfl
            exact dlMk (by omega) (cCast (.bdiam (.inp ⟨Ξ, Γ.output⟩ B₀) d') (by
              simp only [Multiset.zero_add, hu, Sequent.addInpForm_inputs,
                Sequent.addInpBlock_inputs, hΞ, Multiset.cons_swap]) rfl)
          · obtain ⟨_, _, d'⟩ := dlUn (calcExtDerivLe_wwk .cim Ax (.form χ) (dlMk le_rfl hp))
            exact dlMk (by omega) (cCast (.bdiam (.out v χ) d') (by simp [hu]) hOut.symm) })
      (Multiset.zero_add _) rfl

end ExtContractionAndElim

/-! ### Cut Elimination (Theorem 4.6) -/

section ExtCutElimination
variable {P : Type u}

/-- Admissibility of `cut` in $\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$ at complexity `c`
and height `h`. -/
def ExtCutAdmissibleAt (Ax : Set ExtAxiom) (c h : ℕ) : Prop :=
  ∀ {P : Type u} (φ : Formula P) (Λ : InputContext P) (Δ : Sequent P) (h₁ h₂ : ℕ),
    φ.complexity = c → h₁ + h₂ = h → CIMExtDeriv Ax h₁ ⟨Λ, .form φ⟩ →
    CIMExtDeriv Ax h₂ (Δ.addInpForm φ) → CIMExtProves Ax (Δ.prependInputs Λ)
/-- Definitional expansion of `ExtCutAdmissibleAt`. -/
theorem extCutAdmissibleAt_def (Ax : Set ExtAxiom) (c h : ℕ) : ExtCutAdmissibleAt.{u} Ax c h ↔
    ∀ {P : Type u} (φ : Formula P) (Λ : InputContext P) (Δ : Sequent P) (h₁ h₂ : ℕ),
      φ.complexity = c → h₁ + h₂ = h → CIMExtDeriv Ax h₁ ⟨Λ, .form φ⟩ →
      CIMExtDeriv Ax h₂ (Δ.addInpForm φ) → CIMExtProves Ax (Δ.prependInputs Λ) := by rfl

/-- Admissibility of `bsub` and `wsub` in $\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$ at
complexity `c`. -/
def ExtSubAdmissibleAt (Ax : Set ExtAxiom) (c : ℕ) : Prop :=
  (∀ {P : Type u} (φ : Formula P) (B : InputBlock P) (Δ : Sequent P), φ.complexity = c →
    CIMExtProves Ax ⟨B.toInputs, .form φ⟩ → CIMExtProves Ax (Δ.addInpBlock (.inp φ)) →
    CIMExtProves Ax (Δ.addInpBlock B)) ∧
  (∀ {P : Type u} (φ : Formula P) (Λ : InputContext P) (D : Block P) (Ω : Sequent P),
    φ.complexity = c → AddBlock ⟨Λ, .none⟩ D Ω → CIMExtProves Ax ⟨Λ, .block φ⟩ →
    CIMExtProves Ax (D.innerSequent.addInpForm φ) → CIMExtProves Ax Ω)
/-- Definitional expansion of `ExtSubAdmissibleAt`. -/
theorem extSubAdmissibleAt_def (Ax : Set ExtAxiom) (c : ℕ) : ExtSubAdmissibleAt.{u} Ax c ↔
    (∀ {P : Type u} (φ : Formula P) (B : InputBlock P) (Δ : Sequent P), φ.complexity = c →
      CIMExtProves Ax ⟨B.toInputs, .form φ⟩ → CIMExtProves Ax (Δ.addInpBlock (.inp φ)) →
      CIMExtProves Ax (Δ.addInpBlock B)) ∧
    (∀ {P : Type u} (φ : Formula P) (Λ : InputContext P) (D : Block P) (Ω : Sequent P),
      φ.complexity = c → AddBlock ⟨Λ, .none⟩ D Ω → CIMExtProves Ax ⟨Λ, .block φ⟩ →
      CIMExtProves Ax (D.innerSequent.addInpForm φ) → CIMExtProves Ax Ω) := by rfl

/-- Base case of `cut` admissibility at cut height `0`. -/
theorem extCutAdmissibleAt_zero_right (Ax : Set ExtAxiom) (c : ℕ) :
    ExtCutAdmissibleAt.{u} Ax c 0 := by
  intro P φ Λ Δ h₁ h₂ _ hsum d₁ d₂; obtain ⟨rfl, rfl⟩ : h₁ = 0 ∧ h₂ = 0 := by omega
  generalize hS₁ : (⟨Λ, .form φ⟩ : Sequent P) = S₁ at d₁
  generalize hS₂ : Δ.addInpForm φ = S₂ at d₂
  obtain ⟨hi₁, ho₁⟩ := Sequent.ext_iff.mp hS₁; obtain ⟨hi₂, ho₂⟩ := Sequent.ext_iff.mp hS₂
  dsimp only at hi₁ ho₁ hi₂ ho₂
  have hoΔ : Δ.output = S₂.output := (Sequent.addInpForm_output φ Δ).symm.trans ho₂
  have hm {x : InputElem P} {Ξ} (hne : x ≠ .form φ) (h : (.form φ) ::ₘ Δ.inputs = x ::ₘ Ξ) :
      x ∈ (Δ.prependInputs Λ).inputs := Multiset.mem_add.mpr <| .inr <|
    (Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self x Ξ)).resolve_left hne
  cases d₂ with
  | bbot _ =>
    by_cases hφ : φ = .bot
    · subst hφ; cases d₁ <;> [exact cpMk (ecdBot (by simp [hi₁])); cases ho₁]
    · exact cpMk (ecdBot (hm (fun he ↦ hφ (InputElem.form.inj he).symm) hi₂))
  | id _ p =>
    by_cases hφ : φ = .var p
    · subst hφ; cases d₁ with
      | bbot _ => exact cpMk (ecdBot (by simp [hi₁]))
      | id _ _ =>
        cases Formula.var.inj (OutputPart.form.inj ho₁)
        exact cpMk (ecdVar p (by simp [hi₁]) hoΔ)
    · exact cpMk (ecdVar p (hm (fun he ↦ hφ (InputElem.form.inj he).symm) hi₂) hoΔ)

private inductive ExtLeftPrincipalForm {P : Type u} (Ax : Set ExtAxiom) (h₁ : ℕ) :
    Formula P → InputContext P → Prop where
  | var (p : P) Ξ : h₁ = 0 → ExtLeftPrincipalForm Ax h₁ (.var p) ((.form (.var p)) ::ₘ Ξ)
  | and {k₁ k₂} (ψ χ : Formula P) (Λ) : h₁ = max k₁ k₂ + 1 → CIMExtDeriv Ax k₁ ⟨Λ, .form ψ⟩ →
      CIMExtDeriv Ax k₂ ⟨Λ, .form χ⟩ → ExtLeftPrincipalForm Ax h₁ (ψ.and χ) Λ
  | or {k} (ψ χ : Formula P) (Λ) : h₁ = k + 1 → (CIMExtDeriv Ax k ⟨Λ, .form ψ⟩ ∨
      CIMExtDeriv Ax k ⟨Λ, .form χ⟩) → ExtLeftPrincipalForm Ax h₁ (ψ.or χ) Λ
  | imp {k} (ψ χ : Formula P) (Λ) : h₁ = k + 1 →
      CIMExtDeriv Ax k ⟨(.form ψ) ::ₘ Λ, .form χ⟩ → ExtLeftPrincipalForm Ax h₁ (ψ.imp χ) Λ
  | box {k} (ψ : Formula P) (B : InputBlock P) (Ξ) : h₁ = k + 1 →
      CIMExtDeriv Ax k ⟨B.toInputs, .form ψ⟩ → ExtLeftPrincipalForm Ax h₁ ψ.box ((.block B) ::ₘ Ξ)
  | diam {k} (ψ : Formula P) (Λ) : h₁ = k + 1 →
      CIMExtDeriv Ax k ⟨Λ, .block ψ⟩ → ExtLeftPrincipalForm Ax h₁ ψ.diam Λ

private theorem ecut_step_left {Ax : Set ExtAxiom} {φ : Formula P} {Λ : InputContext P}
    {Δ : Sequent P} {h₁ h₂ : ℕ}
    (hcut : ∀ {k₁ k₂ : ℕ} {Λ' : InputContext P} {Δ' : Sequent P}, k₁ + k₂ < h₁ + h₂ →
      CIMExtDeriv Ax k₁ ⟨Λ', .form φ⟩ → CIMExtDeriv Ax k₂ (Δ'.addInpForm φ) →
      CIMExtProves Ax (Δ'.prependInputs Λ'))
    (d₁ : CIMExtDeriv Ax h₁ ⟨Λ, .form φ⟩) (d₂ : CIMExtDeriv Ax h₂ (Δ.addInpForm φ)) :
    CIMExtProves Ax (Δ.prependInputs Λ) ∨ ExtLeftPrincipalForm Ax h₁ φ Λ := by
  generalize hS₁ : (⟨Λ, .form φ⟩ : Sequent P) = S₁ at d₁
  obtain ⟨hi₁, ho₁⟩ := Sequent.ext_iff.mp hS₁; dsimp only at hi₁ ho₁
  let rc := extReplCtx_cp (P := P) .cim Ax
  let cL {k o} (hp : CIMExtDeriv Ax k ⟨S₁.inputs, o⟩) : CIMExtDeriv Ax k ⟨Λ, o⟩ :=
    cCast hp hi₁.symm rfl
  let cutL {k} (hk : k < h₁) {Γ' : Sequent P} (hp : CIMExtDeriv Ax k Γ')
      (ho : Γ'.output = .form φ) : CIMExtProves Ax (Δ.prependInputs Γ'.inputs) :=
    hcut (Nat.add_lt_add_right hk h₂) (cCast hp rfl ho) d₂
  let cutI {k} (hk : k < h₁) {x} {Γ₀ : Sequent P} (hp : CIMExtDeriv Ax k (Γ₀.addInpForm x))
      (ho : Γ₀.output = .form φ) : CIMExtProves Ax ⟨(.form x) ::ₘ (Γ₀.inputs + Δ.inputs),
        Δ.output⟩ := pCast (cutL hk hp ho) (prepFormL x Γ₀ Δ) rfl
  let ret {u} (p : CIMExtProves Ax ⟨u, Δ.output⟩) (h : u = (Δ.prependInputs Λ).inputs) :
      CIMExtProves Ax (Δ.prependInputs Λ) ∨ ExtLeftPrincipalForm Ax h₁ φ Λ := .inl (pCast p h rfl)
  let outP {φ'} (he : OutputPart.form φ = .form φ') (p : ExtLeftPrincipalForm Ax h₁ φ' Λ) :
      CIMExtProves Ax (Δ.prependInputs Λ) ∨ ExtLeftPrincipalForm Ax h₁ φ Λ :=
    .inr (OutputPart.form.inj he ▸ p)
  cases d₁ with
  | bbot _ => exact .inl (cpMk (ecdBot (by simp [hi₁])))
  | id Λ₀ p => exact outP ho₁ (hi₁ ▸ .var p Λ₀ rfl)
  | @bland _ Γ₀ ψ χ hp =>
    exact ret (rc.bland (k := 0) (u := Γ₀.inputs + Δ.inputs) (φ := ψ) (ψ := χ) (pCast
      (cutL (by omega) hp ho₁.symm) (by simp [Multiset.cons_add]) rfl)) (by rw [hi₁, prepFormL])
  | @wland _ _ _ ψ χ a b => exact outP ho₁ (.and ψ χ Λ rfl (cL a) (cL b))
  | @blor _ _ Γ₀ ψ χ a b =>
    exact ret (rc.blor (k₁ := 0) (k₂ := 0) (u := Γ₀.inputs + Δ.inputs)
      (cutI (by omega) a ho₁.symm) (cutI (by omega) b ho₁.symm)) (by rw [hi₁, prepFormL])
  | @wlorL _ _ ψ χ a => exact outP ho₁ (.or ψ χ Λ rfl (.inl (cL a)))
  | @wlorR _ _ ψ χ a => exact outP ho₁ (.or ψ χ Λ rfl (.inr (cL a)))
  | @bimp _ _ Γ₀ ψ χ a b =>
    have hc : (Γ₀.ctxOp .cim).inputs = Γ₀.inputs := by
      rcases Γ₀ with ⟨Ξ, _ | θ | θ⟩ <;> [rfl; rfl; cases ho₁]
    exact ret (rc.bimp (k₁ := 0) (k₂ := 0) (u := Γ₀.inputs + Δ.inputs) (out := Δ.output)
      (cpMk (cCast (calcExtDeriv_prependInputs .cim Ax (Δ.ctxOp .cim).inputs (cCast a (by rw [hc])
        rfl)) (by rw [Sequent.prependInputs_inputs, ctxOpAdd, hc, Multiset.add_cons,
          Multiset.add_comm]) rfl)) (cutI (by omega) b ho₁.symm)) (by rw [hi₁, prepFormL])
  | @wimp _ _ ψ χ hp => exact outP ho₁ (.imp ψ χ Λ rfl (cCast hp (by rw [hi₁]) rfl))
  | @bbox _ Γ₀ ψ hp =>
    exact ret (rc.bbox (k := 0) (u := Γ₀.inputs + Δ.inputs) (φ := ψ)
      (pCast (cutL (by omega) hp ho₁.symm) (by simp [Multiset.cons_add]) rfl))
      (by rw [hi₁, prepFormL])
  | @wbox _ Λ₀ B ψ hp => exact outP ho₁ (hi₁ ▸ .box ψ B Λ₀ rfl hp)
  | @bdiam _ Γ₀ _ _ _ hAdd hp => cases hAdd with
    | inp _ B => exact .inl (cpMk (cCast (.bdiam (abPrep (.inp ⟨Γ₀.inputs, Δ.output⟩ B) Δ.inputs)
        hp) (by rw [hi₁, prepFormL]; simp only [Sequent.addInpForm_inputs,
          Sequent.addInpBlock_inputs, Sequent.prependInputs_inputs]; ac_rfl) rfl))
    | out _ _ => cases ho₁
  | @wdiam _ _ ψ a => exact outP ho₁ (.diam ψ Λ rfl (cL a))
  | @rulen hN _ _ hp =>
    let ⟨_, d⟩ := cpUn (cutL (by omega) hp ho₁.symm)
    exact .inl (cpMk (.rulen hN (cCast d (by simp [hi₁]) rfl)))
  | @rulep hP _ Γ₀ _ mf hAdd hp =>
    rcases abMk hAdd with ⟨ψ, rfl, rfl⟩ | ⟨_, rfl, _, rfl⟩
    · exact .inl (cpMk (cCast (rpI hP (Δ.prependInputs Γ₀.inputs) ψ hp)
        (by simp [hi₁, Multiset.cons_add]) rfl))
    · cases ho₁
  | @ruled hD _ Γ₀ Ω₁ _ mf₁ mf₂ _ h₁ h₂ hPair hp =>
    rcases rdElim h₁ h₂ hPair with ⟨ψ₁, ψ₂, rfl, rfl, rfl, rfl⟩ | ⟨_, _, rfl, _, rfl⟩
    · exact .inl (cpMk (cCast (rdII hD (Δ.prependInputs Γ₀.inputs) ψ₁ ψ₂ hp)
        (by simp [hi₁, Multiset.cons_add]) rfl))
    · cases ho₁
  | @rulet_inp hT _ Γ₀ ψ hp =>
    let ⟨_, d⟩ := cpUn (cutL (by omega) hp ho₁.symm)
    exact .inl (cpMk (cCast (.rulet_inp hT (Δ.prependInputs Γ₀.inputs) ψ (cCast d (by
      simp [Multiset.cons_add]) rfl)) (by simp [hi₁, Multiset.cons_add]) rfl))
  | rulet_out _ _ _ _ => cases ho₁

private theorem econtra_imp_bot {Ax : Set ExtAxiom} {φ : Formula P}
    (h₁ : CIMExtProves Ax ⟨0, .form φ⟩) (h₂ : CIMExtProves Ax ⟨{.form φ}, .none⟩) : False := by
  have a₁ := (imExtProves_def Ax φ).mp (cimExtProves_ofOutForm_sound Ax h₁)
  have a₂ := (imExtProves_def Ax _).mp (cimExtProves_sound Ax h₂)
  rw [Sequent.fint_def, Sequent.inputsFint_def, Multiset.map_singleton, InputElem.fint_form,
    Formula.multisetBigAnd_singleton, OutputPart.fint_none] at a₂
  exact not_imExtProves_bot Ax ((imExtProves_def Ax .bot).mpr (((HilbertProv.and_intro_imp
    (HilbertProv.imp_refl φ) (HilbertProv.imp_top φ)).imp_trans a₂).mp a₁))

private theorem ebsub_ruled_inp {Ax : Set ExtAxiom} (hD : .D ∈ Ax) {k₁ k : ℕ}
    {φ θ : Formula P} {B : InputBlock P} {Λ : InputContext P} {out : OutputPart P}
    (hCut : ∀ h : ℕ, ExtCutAdmissibleAt.{u} Ax φ.complexity h)
    (d₁ : CIMExtDeriv Ax k₁ ⟨B.toInputs, .form φ⟩)
    (hp : CIMExtDeriv Ax k ⟨{.form φ, .form θ}, .none⟩) :
    CIMExtProves Ax ⟨(.block B) ::ₘ (.block (.inp θ)) ::ₘ Λ, out⟩ := by
  obtain ⟨_, dk⟩ := cpUn (hCut (k₁ + k) φ B.toInputs ⟨{.form θ}, .none⟩ k₁ k rfl rfl d₁
    (cCast hp (Multiset.insert_eq_cons _ _) rfl))
  cases B with
  | empty => exact cpMk (calcExtDeriv_bwk .cim Ax (.block .empty)
      (rpI (Or.inr hD) ⟨Λ, out⟩ θ (cCast dk (by simp) rfl)))
  | inp ψ => exact cpMk (cCast (rdII hD ⟨Λ, out⟩ ψ θ
      (cCast dk (by simp [Multiset.singleton_add]) rfl)) (by simp [Multiset.cons_swap]) rfl)

private theorem ebsub_of_cut {Ax : Set ExtAxiom} {c : ℕ}
    (hCut : ∀ h : ℕ, ExtCutAdmissibleAt.{u} Ax c h) :
    ∀ {P : Type u} (φ : Formula P) (B : InputBlock P) (Δ : Sequent P), φ.complexity = c →
      CIMExtProves Ax ⟨B.toInputs, .form φ⟩ → CIMExtProves Ax (Δ.addInpBlock (.inp φ)) →
      CIMExtProves Ax (Δ.addInpBlock B) := by
  intro P φ B Δ hc h₁ h₂; obtain ⟨k₁, d₁⟩ := cpUn h₁; obtain ⟨h₂', d₂⟩ := cpUn h₂; clear h₂
  induction h₂' using Nat.strong_induction_on generalizing Δ with | ind h₂' ih =>
    have hb {B₀ : InputBlock P} (hm : (.block B₀ : InputElem P) ∈
        ({.block (.inp φ)} : InputContext P)) : B₀ = .inp φ :=
      InputElem.block.inj (Multiset.mem_singleton.mp hm)
    let cutB {k} (Δ' : Sequent P) (hp : CIMExtDeriv Ax k (Δ'.addInpForm φ)) :
        CIMExtProves Ax (Δ'.prependInputs B.toInputs) :=
      hCut (k₁ + k) φ B.toInputs Δ' k₁ k hc rfl d₁ hp
    refine (inpBEq B Δ).symm ▸ extInputReplaceStep (h := h₂') (h' := h₂')
      (Res := fun _ Γ ↦ CIMExtProves Ax Γ) (extReplCtx_cp .cim Ax) (extHasQProp_true .cim)
      {.block (.inp φ)} {.block B} Δ.inputs Δ.output le_rfl trivial
      (fun k _ {v out'} _ d' ↦ inpBEq B ⟨v, out'⟩ ▸ ih k (by omega) ⟨v, out'⟩
        ((inpBEq (.inp φ) ⟨v, out'⟩).symm ▸ d'))
      (inpBEq (.inp φ) Δ ▸ d₂) {
      wbox := fun _ hm _ ho hp ↦ by
        obtain rfl := hb hm; obtain ⟨_, dk⟩ := cpUn (cutB ⟨0, .form _⟩ (cCast hp (by simp) rfl))
        exact cpMk (cCast (.wbox Δ.inputs B (cCast dk (by simp) rfl))
          (Multiset.singleton_add _ _).symm ho.symm)
      diamBlk := fun {k _ _ ψ v} _ _ hu hBm _ _ hp ↦ by
        obtain rfl := hb hBm
        obtain ⟨_, dk⟩ := cpUn (cutB ⟨{.form ψ}, .none⟩ (cCast hp (by
          simp only [Sequent.addInpForm_inputs, Block.innerSequent_toBlock, InputBlock.toInputs_inp]
          exact Multiset.pair_comm _ _) rfl))
        exact cpMk (cCast (.bdiam (φ := ψ) (.inp ⟨v, Δ.output⟩ B) (cCast dk (by
          rw [Sequent.prependInputs_inputs, Block.innerSequent_toBlock, Sequent.addInpForm_inputs,
            Multiset.add_comm, Multiset.singleton_add]) (by simp)))
          (by simp [hu, Multiset.singleton_add, Multiset.cons_swap]) rfl)
      rulep := fun {k Γ₀ _} _ hP hm hin ho hp ↦ by
        obtain rfl := InputBlock.inp.inj (hb hm); have hu := msSing hin; cases B with
        | empty => exact False.elim (econtra_imp_bot (cpMk d₁) (cpMk hp))
        | inp χ =>
          obtain ⟨_, dk⟩ := cpUn (cutB ⟨0, .none⟩ hp)
          exact cpMk (cCast (rpI hP Γ₀ χ (cCast dk (by simp) rfl))
            (by simp [hu, Multiset.singleton_add]) ho.symm)
      ruledInp := fun {k _ φ₁ φ₂} _ hD hor hin ho hp ↦ by
        rcases hor with hm | hm <;> obtain rfl := InputBlock.inp.inj (hb hm)
        · have hu := msCancel (.block (.inp φ₁) : InputElem P)
            (by simpa [Multiset.singleton_add, Multiset.cons_swap] using hin)
          exact pCast (ebsub_ruled_inp hD (hc ▸ hCut) d₁ hp)
            (by rw [hu, Multiset.singleton_add]) ho.symm
        · exact pCast (ebsub_ruled_inp hD (hc ▸ hCut) d₁ (θ := φ₁)
            (cCast hp (Multiset.pair_comm _ _) rfl))
            (by rw [msSing hin, Multiset.singleton_add]) ho.symm
      ruledOut := fun {k Λ₀ _ χ} _ hD hm hin ho hp ↦ by
        obtain rfl := InputBlock.inp.inj (hb hm)
        have hu := msSing hin; obtain ⟨_, dk⟩ := cpUn (cutB ⟨0, .form χ⟩ hp); cases B with
        | empty =>
          exact cpMk (cCast (calcExtDeriv_bwk .cim Ax (.block .empty) (rpO (Or.inr hD) Λ₀ χ
            (cCast dk (by simp) rfl))) (by simp [hu, Multiset.singleton_add]) ho.symm)
        | inp θ => exact cpMk (cCast (rdIO hD Λ₀ θ χ (cCast dk (by simp) rfl))
            (by simp [hu, Multiset.singleton_add]) ho.symm)
      ruletInp := fun {k Γ₀ ψ} _ hT hm hin ho hp ↦ by
        have hψ : ψ = φ := InputBlock.inp.inj (hb hm); subst ψ; have hu := msSing hin
        obtain ⟨k', dr⟩ := cpUn (ih k (by omega) (Γ₀.addInpForm φ)
          (cCast hp (by simp [Multiset.cons_swap]) rfl))
        obtain ⟨_, dk⟩ := cpUn (cutB (Γ₀.addInpBlock B)
          (cCast dr (by simp [Multiset.cons_swap]) rfl))
        cases B with
        | empty => exact cpMk (cCast dk (by simp [hu, Multiset.singleton_add]) ho.symm)
        | inp χ => exact cpMk (cCast (.rulet_inp hT Γ₀ χ (cCast dk (by
            simp [Multiset.singleton_add, Multiset.cons_swap]) rfl))
            (by simp [hu, Multiset.singleton_add]) ho.symm) }

private theorem ewsub_step_bimp {Ax : Set ExtAxiom} {φ ψ χ : Formula P} {D : Block P}
    {Γ₀ : Sequent P} {k₁' : ℕ} (hout : OutputPart.block φ = Γ₀.output)
    (hp₁ : CIMExtDeriv Ax k₁' ⟨(.form (ψ.imp χ)) ::ₘ (Γ₀.ctxOp .cim).inputs, .form ψ⟩) :
    CIMExtProves Ax ⟨(.form (ψ.imp χ)) ::ₘ ((blkAdd D Γ₀.inputs).ctxOp .cim).inputs, .form ψ⟩ := by
  have hctx : (Γ₀.ctxOp .cim).inputs = (.block .empty) ::ₘ Γ₀.inputs := by
    rcases Γ₀ with ⟨Ξ, _ | θ | θ⟩ <;> [cases hout; cases hout; rfl]
  cases D with
  | empty | out _ => exact cpMk (cCast hp₁ (by
      rw [hctx]; simp [blkAdd, blkPref, blkOut, Multiset.singleton_add]) rfl)
  | inp α => exact (cimExtDerivLe_elim Ax (Γ := ⟨(.form (ψ.imp χ)) ::ₘ (.block (.inp α)) ::ₘ
      Γ₀.inputs, .form ψ⟩) ((Sequent.hasBlock_iff _).mpr (.inl ⟨.inp α, by simp⟩)) (dlMk le_rfl
      (cCast (calcExtDeriv_bwk .cim Ax (.block (.inp α)) hp₁) (by
        simp only [Sequent.addInpBlock_inputs, Sequent.addInput_inputs, hctx,
          ← Multiset.singleton_add]; ac_rfl) rfl))).toProves

private theorem ewsub_of_cut {Ax : Set ExtAxiom} {c : ℕ}
    (hCut : ∀ h : ℕ, ExtCutAdmissibleAt.{u} Ax c h) :
    ∀ {P : Type u} (φ : Formula P) (Λ : InputContext P) (D : Block P) (Ω : Sequent P),
      φ.complexity = c → AddBlock ⟨Λ, .none⟩ D Ω → CIMExtProves Ax ⟨Λ, .block φ⟩ →
      CIMExtProves Ax (D.innerSequent.addInpForm φ) → CIMExtProves Ax Ω := by
  intro P φ Λ D Ω hc hAdd h₁ h₂; obtain ⟨h₁', d₁⟩ := cpUn h₁; obtain ⟨k₂, d₂⟩ := cpUn h₂; clear h₁
  induction h₁' using Nat.strong_induction_on generalizing Λ Ω with | ind h₁' ih =>
    obtain rfl := abNoneIff.mp hAdd
    let cutW {k} {Λ'} (hp : CIMExtDeriv Ax k ⟨Λ', .form φ⟩) :
        CIMExtProves Ax (D.innerSequent.prependInputs Λ') :=
      hCut (k + k₂) φ Λ' D.innerSequent k k₂ hc rfl hp d₂
    refine extOutputReplaceStep (h := h₁') (h' := h₁') (Res := fun _ Γ ↦ CIMExtProves Ax Γ)
      (extReplCtx_cp .cim Ax) (.block φ) (blkOut D) (blkPref D) Λ le_rfl rfl rfl
      (fun k _ {Ξ} d' ↦ pCast (ih k (by omega) Ξ (blkAdd D Ξ) (abNoneIff.mpr rfl) d')
        rfl rfl) d₁ {
      bimp := fun hΓ₀ hp₁ ↦ by simpa [blkAdd] using ewsub_step_bimp (D := D) hΓ₀.symm hp₁
      diamOut := fun {k Λ₁ ψ θ} _ hin ho hp ↦ by
        obtain rfl : θ = φ := OutputPart.block.inj ho.symm
        obtain ⟨_, dk⟩ := cpUn (cutW (cCast hp (by simp) rfl))
        exact cpMk (cCast (.bdiam (abNoneIff.mpr rfl)
          (cCast dk (Multiset.singleton_add _ _).symm rfl))
          (by dsimp only [blkAdd]; rw [hin]; exact (Multiset.add_cons _ _ _).symm) rfl)
      rulepOut := fun {k Λ₀ _} _ hP hin ho hp ↦ by
        obtain rfl := OutputPart.block.inj ho; cases D with
        | empty => exact False.elim (econtra_imp_bot (cpMk hp) (cpMk d₂))
        | inp χ => obtain ⟨_, dk⟩ := cpUn (cutW hp); exact cpMk (cCast (rpI hP ⟨Λ₀, .none⟩ χ
            (cCast dk (by simp) rfl)) (by simp [blkPref, hin, Multiset.singleton_add]) rfl)
        | out χ => obtain ⟨_, dk⟩ := cpUn (cutW hp); exact cpMk (cCast (rpO hP Λ₀ χ
            (cCast dk (by simp) rfl)) (by simp [blkPref, hin]) rfl)
      ruledOut := fun {k Λ₀ ψ _} _ hD hin ho hp ↦ by
        obtain rfl := OutputPart.block.inj ho; obtain ⟨_, dk⟩ := cpUn (cutW hp); cases D with
        | empty => exact cpMk (cCast (calcExtDeriv_bwk .cim Ax (.block .empty) (rpI (Or.inr hD)
            ⟨Λ₀, .none⟩ ψ (cCast dk (by simp) rfl)))
            (by simp [blkPref, hin, Multiset.singleton_add, Multiset.cons_swap]) rfl)
        | inp θ => exact cpMk (cCast (rdII hD ⟨Λ₀, .none⟩ θ ψ (cCast dk (by
            simp only [Sequent.prependInputs_inputs, Block.innerSequent_inp, Multiset.singleton_add]
            exact Multiset.pair_comm _ _) rfl))
            (by simp [blkPref, hin, Multiset.singleton_add]) rfl)
        | out θ => exact cpMk (cCast (rdIO hD Λ₀ ψ θ (cCast dk (by simp) rfl))
            (by simp [blkPref, hin]) rfl)
      ruletOut := fun {k Λ₀ _} _ hT hin ho hp ↦ by
        obtain rfl := OutputPart.block.inj ho; obtain ⟨_, dk⟩ := cpUn (cutW hp); cases D with
        | empty => exact cpMk (cCast dk (by simp [blkPref, hin, Multiset.singleton_add]) rfl)
        | inp θ =>
          obtain ⟨_, _, de⟩ := dlUn (cimExtDerivLe_elim Ax (Γ := ⟨(.form θ) ::ₘ
            (.block (.inp θ)) ::ₘ Λ₀, .none⟩) ((Sequent.hasBlock_iff _).mpr (.inl ⟨.inp θ,
              by simp⟩)) (dlMk le_rfl (cCast (calcExtDeriv_bwk .cim Ax (.block (.inp θ)) dk) (by
                simp only [Sequent.prependInputs_inputs, Block.innerSequent_inp,
                  Sequent.addInput_inputs, Sequent.addInpBlock_inputs, ← Multiset.singleton_add]
                ac_rfl) rfl)))
          exact cpMk (cCast (.rulet_inp hT ⟨Λ₀, .none⟩ θ de)
            (by simp [blkPref, hin, Multiset.singleton_add]) rfl)
        | out θ => exact cpMk (cCast (.rulet_out hT Λ₀ θ (cCast dk (by simp) rfl))
            (by simp [blkPref, hin]) rfl) }

/-- Cut admissibility at complexity `c` implies `ExtSubAdmissibleAt Ax c`. -/
theorem extSubAdmissibleAt_of_cut (Ax : Set ExtAxiom) {c : ℕ}
    (hCut : ∀ h : ℕ, ExtCutAdmissibleAt.{u} Ax c h) : ExtSubAdmissibleAt.{u} Ax c :=
  ⟨ebsub_of_cut hCut, ewsub_of_cut hCut⟩

private theorem ectxOp_elim_double (Ax : Set ExtAxiom) {k : ℕ} (Λ : InputContext P)
    (Δ : Sequent P) (d : CIMExtDeriv Ax k ⟨(Λ + (Δ.ctxOp .cim).inputs) + Λ + Δ.inputs, Δ.output⟩) :
    CIMExtDerivLe Ax k ⟨(Λ + Λ) + (Δ.inputs + Δ.inputs), Δ.output⟩ := by
  rcases Δ with ⟨Ξ, _ | θ | θ⟩
  · exact dlMk le_rfl (cCast d
      (by simp only [Sequent.ctxOp_cim, Sequent.prune_mk_none]; ac_rfl) rfl)
  · exact dlMk le_rfl (cCast d
      (by simp only [Sequent.ctxOp_cim, Sequent.prune_mk_form]; ac_rfl) rfl)
  · exact cimExtDerivLe_elim Ax (Γ := ⟨(Λ + Λ) + (Ξ + Ξ), .block θ⟩)
      ((Sequent.hasBlock_iff _).mpr (.inr ⟨θ, rfl⟩)) (dlMk le_rfl (cCast d (by
        simp only [Sequent.addInpBlock_inputs, Sequent.ctxOp_cim, Sequent.prune_mk_block,
          ← Multiset.singleton_add]; ac_rfl) rfl))

private theorem ecut_step_imp_principal {Ax : Set ExtAxiom} {c h : ℕ}
    (hCut_lt : ∀ c' < c, ∀ h' : ℕ, ExtCutAdmissibleAt.{u} Ax c' h')
    (hCut_h : ∀ h'' < h, ExtCutAdmissibleAt.{u} Ax c h'')
    {φ : Formula P} {Λ : InputContext P} {Δ : Sequent P} {h₁ h₂ k₀ k₁ k₂ : ℕ}
    (hc : φ.complexity = c) (hsum : h₁ + h₂ = h) {ψ χ : Formula P} (hφ : φ = ψ.imp χ)
    (hk1 : k₁ < h₂) (d₁ : CIMExtDeriv Ax h₁ ⟨Λ, .form φ⟩)
    (hp₀ : CIMExtDeriv Ax k₀ ⟨(.form ψ) ::ₘ Λ, .form χ⟩) (hp₂ : CIMExtDeriv Ax k₂ (Δ.addInpForm χ))
    (hp₁ : CIMExtDeriv Ax k₁ ⟨(.form (ψ.imp χ)) ::ₘ (Δ.ctxOp .cim).inputs, .form ψ⟩) :
    CIMExtProves Ax (Δ.prependInputs Λ) := by
  subst hφ
  obtain ⟨_, da⟩ := cpUn (hCut_h (h₁ + k₁) (by omega)
    (ψ.imp χ) Λ ⟨(Δ.ctxOp .cim).inputs, .form ψ⟩ _ _ hc rfl d₁ hp₁)
  obtain ⟨_, db⟩ := cpUn (hCut_lt ψ.complexity (by simp [← hc]; omega) _ ψ
    (Λ + (Δ.ctxOp .cim).inputs) ⟨Λ, .form χ⟩ _ _ rfl rfl (cCast da (by simp) rfl) hp₀)
  obtain ⟨_, dc⟩ := cpUn (hCut_lt χ.complexity (by simp [← hc]; omega) _ χ
    ((Λ + (Δ.ctxOp .cim).inputs) + Λ) Δ _ _ rfl rfl
    (cCast db (by simp [Multiset.add_assoc]) rfl) hp₂)
  have hcΔ := calcExtDerivLe_bctr_inputs .cim Ax Δ.inputs ⟨Λ + Λ, Δ.output⟩
    (rCast (ectxOp_elim_double Ax Λ Δ (cCast dc (Sequent.prependInputs_inputs _ Δ) rfl))
      (by simp only [Sequent.prependInputs_inputs]; ac_rfl) rfl)
  exact (calcExtDerivLe_bctr_inputs .cim Ax Λ Δ
    (rCast hcΔ (by simp only [Sequent.prependInputs_inputs]; ac_rfl) rfl)).toProves

/-- Inductive step on `(c, h)` for cut admissibility in
$\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$. -/
theorem extCutAdmissibleAt_step (Ax : Set ExtAxiom) {c h : ℕ}
    (hSub_lt : ∀ c' < c, ExtSubAdmissibleAt.{u} Ax c')
    (hCut_lt : ∀ c' < c, ∀ h' : ℕ, ExtCutAdmissibleAt.{u} Ax c' h')
    (hCut_h : ∀ h'' < h, ExtCutAdmissibleAt.{u} Ax c h'') : ExtCutAdmissibleAt.{u} Ax c h := by
  intro P φ Λ Δ h₁ h₂ hc hsum d₁ d₂
  rcases ecut_step_left (fun hlt d₁' d₂' ↦ hCut_h _ (hsum ▸ hlt) _ _ _ _ _ hc rfl d₁' d₂')
      d₁ d₂ with hRes | hOutP
  · exact hRes
  · have hf {θ : Formula P} (hm : .form θ ∈ ({.form φ} : InputContext P)) : φ = θ :=
      InputElem.form.inj (Multiset.mem_singleton.mp hm).symm
    have hS {θ : Formula P} {Γ₀ : Sequent P} (hm : .form θ ∈ ({.form φ} : InputContext P))
        (hin : {.form φ} + Δ.inputs = (.form θ) ::ₘ Γ₀.inputs) (ho : Δ.output = Γ₀.output) :
        φ = θ ∧ Δ = Γ₀ := ⟨hf hm, Sequent.ext (msSing (hf hm ▸ hin)) ho⟩
    refine pCast (extInputReplaceStep (h := h₂) (h' := h₂) (Res := fun _ Γ ↦ CIMExtProves Ax Γ)
      (extReplCtx_cp .cim Ax) (extHasQProp_true .cim) {.form φ} Λ Δ.inputs Δ.output le_rfl trivial
      (fun k _ {v out'} _ d' ↦ pCast (hCut_h (h₁ + k) (by omega) φ Λ ⟨v, out'⟩ h₁ k hc rfl d₁
        ((inpFEq φ ⟨v, out'⟩).symm ▸ d')) (Sequent.prependInputs_inputs Λ ⟨v, out'⟩) rfl)
      (inpFEq φ Δ ▸ d₂) {
      bot := fun hm ↦ by obtain rfl := hf hm; cases hOutP
      var := fun p hm ho ↦ by
        obtain rfl := hf hm; cases hOutP with | var => exact cpMk (ecdVar p (by simp) ho)
      and := fun {k _ ψ χ} _ hm hin ho hp ↦ by
        obtain ⟨rfl, rfl⟩ := hS hm hin ho; cases hOutP with | and _ _ _ _ hp₁ hp₂ =>
          obtain ⟨_, da⟩ := cpUn (hCut_lt ψ.complexity (by simp [← hc]; omega) _ ψ Λ
            (Δ.addInpForm χ) _ _ rfl rfl hp₁ (cCast hp (by simp [Multiset.cons_swap]) rfl))
          obtain ⟨_, db⟩ := cpUn (hCut_lt χ.complexity (by simp [← hc]; omega) _ χ Λ
            (Δ.prependInputs Λ) _ _ rfl rfl hp₂ (cCast da (by simp only [
              Sequent.prependInputs_inputs, Sequent.addInpForm_inputs, Multiset.add_cons]) rfl))
          exact (calcExtDerivLe_bctr_inputs .cim Ax Λ Δ (dlMk le_rfl db)).toProves
      or := fun {k₁ k₂ _ ψ χ} _ hm hin ho hp₁ hp₂ ↦ by
        obtain ⟨rfl, rfl⟩ := hS hm hin ho; cases hOutP with | or _ _ _ _ hdir =>
          rcases hdir with hp₀ | hp₀
          · exact hCut_lt ψ.complexity (by simp [← hc]; omega) _ ψ Λ Δ _ _ rfl rfl hp₀ hp₁
          · exact hCut_lt χ.complexity (by simp [← hc]; omega) _ χ Λ Δ _ _ rfl rfl hp₀ hp₂
      imp := fun {k₁ k₂ _ ψ χ} hk12 hm hin ho hp₁ hp₂ ↦ by
        obtain ⟨rfl, rfl⟩ := hS hm hin ho; cases hOutP with | imp _ _ _ _ hp₀ =>
          exact ecut_step_imp_principal hCut_lt hCut_h hc hsum rfl (by omega) d₁ hp₀ hp₂ hp₁
      box := fun {k _ ψ} _ hm hin ho hp ↦ by
        obtain ⟨rfl, rfl⟩ := hS hm hin ho; cases hOutP with | box _ B Ξ _ hp₀ =>
          obtain ⟨_, dsub⟩ := cpUn ((hSub_lt ψ.complexity (by simp [← hc])).1 ψ B Δ rfl
            (cpMk hp₀) (cpMk hp))
          exact pCast (cpMk (calcExtDeriv_prependInputs .cim Ax Ξ dsub)) (by simp) rfl
      diam := fun {k Γ₀ Ω ψ D} _ hm hin ho hAdd hp ↦ by
        obtain ⟨rfl, rfl⟩ := hS hm hin ho; cases hOutP with | diam _ _ _ hp₀ =>
          have hs {D' : Block P} {Ω' : Sequent P} (ha : AddBlock ⟨Λ, .none⟩ D' Ω')
              (hd : CIMExtDeriv Ax k (D'.innerSequent.addInpForm ψ)) :=
            (hSub_lt ψ.complexity (by simp [← hc])).2 ψ Λ D' Ω' rfl ha (cpMk hp₀) (cpMk hd)
          cases hAdd with
          | inp _ B => obtain ⟨_, dsub⟩ := cpUn (hs (.inp ⟨Λ, .none⟩ B) (cCast hp (by simp) rfl))
                       exact pCast (calcExtDerivLe_prependInputs .cim Ax Γ₀.inputs
                         (calcExtDerivLe_wwk .cim Ax Γ₀.output (dlMk le_rfl dsub))).toProves
                         (by simp [Multiset.add_comm]) rfl
          | out Λ₁ θ => obtain ⟨_, dsub⟩ := cpUn (hs (.out Λ θ) (cCast hp (by simp) rfl))
                        exact cpMk (cCast (calcExtDeriv_prependInputs .cim Ax Λ₁ dsub)
                          (by simp [Multiset.add_comm]) rfl) }) (by simp) rfl

/-- Base case of `cut` admissibility at complexity `0` for all heights `h`. -/
theorem extCutAdmissibleAt_complexity_zero (Ax : Set ExtAxiom) :
    ∀ h : ℕ, ExtCutAdmissibleAt.{u} Ax 0 h := fun h ↦ by
  induction h using Nat.strong_induction_on with | ind h ih =>
    exact extCutAdmissibleAt_step Ax (fun _ hc ↦ absurd hc (Nat.not_lt_zero _))
      (fun _ hc ↦ absurd hc (Nat.not_lt_zero _)) ih

private theorem ecut_and_sub_all (Ax : Set ExtAxiom) :
    ∀ c : ℕ, ExtSubAdmissibleAt.{u} Ax c ∧ ∀ h : ℕ, ExtCutAdmissibleAt.{u} Ax c h := fun c ↦ by
  induction c using Nat.strong_induction_on with | ind c ihc =>
    have hCut : ∀ k : ℕ, ExtCutAdmissibleAt.{u} Ax c k := fun k ↦ by
      induction k using Nat.strong_induction_on with | ind k ihk =>
        exact extCutAdmissibleAt_step Ax
          (fun c' hc' ↦ (ihc c' hc').1) (fun c' hc' ↦ (ihc c' hc').2) ihk
    exact ⟨extSubAdmissibleAt_of_cut Ax hCut, hCut⟩

/-- Theorem 4.6: admissibility of `cut` in
$\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$. -/
theorem cimExtProves_cut {Ax : Set ExtAxiom} {φ : Formula P} {Λ : InputContext P} {Δ : Sequent P}
    (h₁ : CIMExtProves Ax ⟨Λ, .form φ⟩) (h₂ : CIMExtProves Ax (Δ.addInpForm φ)) :
    CIMExtProves Ax (Δ.prependInputs Λ) :=
  let ⟨k₁, d₁⟩ := cpUn h₁; let ⟨k₂, d₂⟩ := cpUn h₂
  (ecut_and_sub_all Ax φ.complexity).2 (k₁ + k₂) φ Λ Δ k₁ k₂ rfl rfl d₁ d₂

/-- Theorem 4.6: admissibility of `bsub` in
$\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$. -/
theorem cimExtProves_bsub {Ax : Set ExtAxiom} {φ : Formula P} {B : InputBlock P} {Δ : Sequent P}
    (h₁ : CIMExtProves Ax ⟨B.toInputs, .form φ⟩) (h₂ : CIMExtProves Ax (Δ.addInpBlock (.inp φ))) :
    CIMExtProves Ax (Δ.addInpBlock B) := (ecut_and_sub_all Ax φ.complexity).1.1 φ B Δ rfl h₁ h₂

/-- Theorem 4.6: admissibility of `wsub` in
$\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$. -/
theorem cimExtProves_wsub {Ax : Set ExtAxiom} {φ : Formula P} {Λ : InputContext P} {D : Block P}
    {Ω : Sequent P} (hAdd : AddBlock ⟨Λ, .none⟩ D Ω) (h₁ : CIMExtProves Ax ⟨Λ, .block φ⟩)
    (h₂ : CIMExtProves Ax (D.innerSequent.addInpForm φ)) : CIMExtProves Ax Ω :=
  (ecut_and_sub_all Ax φ.complexity).1.2 φ Λ D Ω rfl hAdd h₁ h₂

end ExtCutElimination

/-! ### Substitution and Completeness (Theorem 4.7) -/

section ExtCompleteness
variable {P : Type u} {Q : Type v}

private theorem abSub (σ : P → Formula Q) {Γ Ω : Sequent P} {D : Block P} (h : AddBlock Γ D Ω) :
    AddBlock (Γ.subst σ) (D.subst σ) (Ω.subst σ) := by cases h with
  | inp Γ B => exact (InputBlock.toBlock_subst σ B) ▸
      (Sequent.subst_addInpBlock σ B Γ).symm ▸ .inp (Γ.subst σ) (B.subst σ)
  | out Λ ψ => exact .out (Λ.map (InputElem.subst σ)) (ψ.subst σ)

/-- Uniform substitution preserves derivability in `CalcExtProves m Ax`. -/
theorem calcExtProves_subst {m : CalcMode} {Ax : Set ExtAxiom} {h : ℕ} {Γ : Sequent P}
    (σ : P → Formula Q) (hd : CalcExtDeriv m Ax h Γ) : CalcExtProves m Ax (Γ.subst σ) := by
  let rc := extReplCtx_cp (P := Q) m Ax
  induction hd with
  | bbot _ => rw [Sequent.subst_addInpForm, Formula.subst_bot]; exact cpMk (.bbot _)
  | id Λ p =>
    simp only [Sequent.subst_mk, Multiset.map_cons, InputElem.subst_form, OutputPart.subst_form,
      Formula.subst_var]
    exact (calcProves_gen_ax m (σ p) (Λ.map (InputElem.subst σ))).toCalcExtProves Ax
  | @bland _ Γ φ ψ _ ih =>
    rw [Sequent.subst_addInpForm, Sequent.subst_addInpForm] at ih
    rw [Sequent.subst_addInpForm, Formula.subst_and]; exact rc.bland (k := 0) ih
  | wland _ _ a b =>
    simp only [Sequent.subst_mk, OutputPart.subst_form, Formula.subst_and] at a b ⊢
    exact rc.wland (k₁ := 0) (k₂ := 0) a b
  | @blor _ _ Γ φ ψ _ _ a b =>
    rw [Sequent.subst_addInpForm] at a b ⊢; rw [Formula.subst_or]
    exact rc.blor (k₁ := 0) (k₂ := 0) (u := (Γ.subst σ).inputs) (out := (Γ.subst σ).output) a b
  | wlorL _ ih =>
    simp only [Sequent.subst_mk, OutputPart.subst_form, Formula.subst_or] at ih ⊢
    exact rc.wlorL (k := 0) ih
  | wlorR _ ih =>
    simp only [Sequent.subst_mk, OutputPart.subst_form, Formula.subst_or] at ih ⊢
    exact rc.wlorR (k := 0) ih
  | @bimp _ _ Γ φ ψ _ _ ih₁ ih₂ =>
    simp only [Sequent.subst_mk, Multiset.map_cons, InputElem.subst_form, OutputPart.subst_form,
      Formula.subst_imp] at ih₁
    rw [Sequent.subst_addInpForm] at ih₂; rw [Sequent.subst_addInpForm, Formula.subst_imp]
    exact rc.bimp (k₁ := 0) (k₂ := 0) (pCast ih₁ (congrArg (Multiset.cons
      (.form ((φ.subst σ).imp (ψ.subst σ)))) (Sequent.subst_ctxOp_inputs m σ Γ)) rfl) ih₂
  | @wimp _ Λ φ ψ _ ih =>
    simp only [Sequent.subst_mk, Multiset.map_cons, InputElem.subst_form,
      OutputPart.subst_form] at ih ⊢
    rw [Formula.subst_imp]; exact rc.wimp (k := 0) ih
  | @bbox _ Γ φ _ ih =>
    rw [Sequent.subst_addInpBlock] at ih; rw [Sequent.subst_addInpForm, Formula.subst_box]
    exact rc.bbox (k := 0) (u := (Γ.subst σ).inputs) (out := (Γ.subst σ).output) ih
  | @wbox _ _ B _ _ ih =>
    obtain ⟨_, d⟩ := cpUn ih
    simp only [Sequent.subst_mk, Multiset.map_cons, InputElem.subst_block, OutputPart.subst_form,
      Formula.subst_box, ← InputBlock.toInputs_subst] at d ⊢
    exact cpMk (.wbox _ (B.subst σ) d)
  | @bdiam _ _ _ _ _ hAdd _ ih =>
    obtain ⟨_, d⟩ := cpUn ih
    rw [Sequent.subst_addInpForm, ← Block.innerSequent_subst] at d
    rw [Sequent.subst_addInpForm, Formula.subst_diam]; exact cpMk (.bdiam (abSub σ hAdd) d)
  | wdiam _ ih =>
    simp only [Sequent.subst_mk, OutputPart.subst_block, OutputPart.subst_form,
      Formula.subst_diam] at ih ⊢
    exact rc.wdiam (k := 0) ih
  | rulen hN _ ih =>
    rw [Sequent.subst_addInpBlock, InputBlock.subst_empty] at ih; exact rc.rulen hN (k := 0) ih
  | rulep hP mf hAdd _ ih =>
    obtain ⟨_, d⟩ := cpUn ih; rcases abMk hAdd with ⟨φ, rfl, rfl⟩ | ⟨φ, rfl, _, rfl⟩
    · simp only [Sequent.ofMarked_inp, Sequent.subst_mk, Multiset.map_singleton,
        InputElem.subst_form, OutputPart.subst_none] at d
      rw [Sequent.subst_addInpBlock, InputBlock.subst_inp]; exact cpMk (rpI hP _ _ d)
    · simp only [Sequent.ofMarked_out, Sequent.subst_mk, Multiset.map_zero,
        OutputPart.subst_form, OutputPart.subst_block] at d ⊢
      exact cpMk (rpO hP _ (φ.subst σ) d)
  | ruled hD mf₁ mf₂ h₁ h₂ hPair _ ih =>
    obtain ⟨_, d⟩ := cpUn ih
    rcases rdElim h₁ h₂ hPair with ⟨φ₁, φ₂, rfl, rfl, rfl, rfl⟩ | ⟨φ, ψ, rfl, _, rfl⟩
    · simp only [Sequent.subst_mk, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, InputElem.subst_form, OutputPart.subst_none] at d
      rw [Sequent.subst_addInpBlock, Sequent.subst_addInpBlock, InputBlock.subst_inp,
        InputBlock.subst_inp]
      exact cpMk (rdII hD _ (φ₁.subst σ) (φ₂.subst σ) d)
    · simp only [Sequent.subst_mk, Multiset.map_cons, Multiset.map_singleton, InputElem.subst_form,
        InputElem.subst_block, InputBlock.subst_inp, OutputPart.subst_form,
        OutputPart.subst_block] at d ⊢
      exact cpMk (rdIO hD _ (φ.subst σ) (ψ.subst σ) d)
  | rulet_inp hT _ φ _ ih =>
    obtain ⟨_, d⟩ := cpUn ih
    rw [Sequent.subst_addInpForm, Sequent.subst_addInpBlock, InputBlock.subst_inp] at d
    rw [Sequent.subst_addInpBlock, InputBlock.subst_inp]
    exact cpMk (.rulet_inp hT _ (φ.subst σ) d)
  | rulet_out hT _ φ _ ih =>
    obtain ⟨_, d⟩ := cpUn ih
    simp only [Sequent.subst_mk, Multiset.map_cons, InputElem.subst_block, InputBlock.subst_empty,
      OutputPart.subst_form, OutputPart.subst_block] at d ⊢
    exact cpMk (.rulet_out hT _ (φ.subst σ) d)

private theorem mpSeq {Ax : Set ExtAxiom} {φ ψ : Formula P}
    (h : CIMExtProves Ax (Sequent.ofOutForm (φ.imp ψ))) : CIMExtProves Ax ⟨{.form φ}, .form ψ⟩ :=
  let d1 : CIMExtProves Ax ⟨(.form (φ.imp ψ)) ::ₘ {.form φ}, .form φ⟩ :=
    pCast ((cimProves_gen_ax {.form (φ.imp ψ)} φ).toCalcExtProves Ax) (Multiset.cons_swap _ _ 0) rfl
  let d2 := (cimProves_gen_ax {.form φ} ψ).toCalcExtProves Ax
  pCast (cimExtProves_cut h (pCast ((extReplCtx_cp .cim Ax).bimp (k₁ := 0) (k₂ := 0) d1 d2)
    (by simp) rfl : CIMExtProves Ax ((⟨{.form φ}, .form ψ⟩ : Sequent P).addInpForm (φ.imp ψ))))
    (by simp) rfl

/-- Theorem 4.7: completeness of $\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$ with respect to
$\mathsf{IM} \oplus \mathrm{Ax}$ for
$\mathrm{Ax} \subseteq \{\mathsf{N}, \mathsf{P}, \mathsf{D}, \mathsf{T}\}$. -/
theorem imExtProves_complete_cimExt {Ax : Set ExtAxiom}
    (hAx : Ax ⊆ ({.N, .P, .D, .T} : Set ExtAxiom)) {φ : Formula P} (h : IMExtProves Ax φ) :
    CIMExtProves Ax (Sequent.ofOutForm φ) := by
  have hi : ∀ {ψ : Formula P}, HilbertProv imAxioms ψ → CIMExtProves Ax (Sequent.ofOutForm ψ) :=
    fun hp ↦ (imProves_complete_cim ((imProves_def _).mpr hp)).toCalcExtProves Ax
  have hHilb : HilbertProv (imExtAxioms Ax) φ := (imExtProves_def Ax φ).mp h; clear h
  induction hHilb with
  | axK_ipl ψ χ => exact hi (.axK_ipl ψ χ) | axS_ipl ψ χ θ => exact hi (.axS_ipl ψ χ θ)
  | axAndIntro ψ χ => exact hi (.axAndIntro ψ χ) | axAndElimL ψ χ => exact hi (.axAndElimL ψ χ)
  | axAndElimR ψ χ => exact hi (.axAndElimR ψ χ) | axOrIntroL ψ χ => exact hi (.axOrIntroL ψ χ)
  | axOrIntroR ψ χ => exact hi (.axOrIntroR ψ χ) | axOrElim ψ χ θ => exact hi (.axOrElim ψ χ θ)
  | axEfq ψ => exact hi (.axEfq ψ)
  | ax hmem =>
    rw [imExtAxioms_def] at hmem; rcases hmem with hIM | hExt
    · exact hi (.ax hIM)
    · rcases mem_extAxiomSet_iff.mp hExt with ⟨a, ha, hm⟩; have ha' := hAx ha; cases a with
      | N => rw [extAxiomInstances_N, Set.mem_singleton_iff] at hm; exact hm ▸ cimExtProves_axN ha
      | P => rw [extAxiomInstances_P, Set.mem_singleton_iff] at hm; exact hm ▸ cimExtProves_axP ha
      | D => rw [extAxiomInstances_D] at hm; rcases hm with ⟨ψ, rfl⟩; exact cimExtProves_axD ha ψ
      | T => rw [extAxiomInstances_T] at hm; rcases hm with ⟨ψ, rfl⟩; exact cimExtProves_axT ha ψ
      | K => simp at ha'
  | mp _ _ ih₁ ih₂ => exact pCast (cimExtProves_cut ih₂ (pCast (mpSeq ih₁) (by simp) rfl :
      CIMExtProves Ax ((Sequent.ofOutForm _).addInpForm _))) (by simp) rfl
  | subst _ σ ih => obtain ⟨_, d⟩ := cpUn ih; exact calcExtProves_subst σ d
  | @monBox ψ _ _ ih =>
    let ⟨_, d⟩ := cpUn (mpSeq ih); exact cpMk (.wimp (.bbox (Γ := ⟨0, _⟩) (.wbox 0 (.inp ψ) d)))
  | @monDiam _ χ _ ih =>
    let ⟨_, d⟩ := cpUn (mpSeq ih); exact cpMk (.wimp (.wdiam (.bdiam (.out 0 χ) d)))

/-- Soundness and completeness of $\mathcal{C}_{\mathsf{IM}\oplus\mathrm{Ax}}$ for
$\mathrm{Ax} \subseteq \{\mathsf{N}, \mathsf{P}, \mathsf{D}, \mathsf{T}\}$ (Theorems 4.4 and
4.7). -/
theorem imExtProves_iff_cimExtProves {Ax : Set ExtAxiom}
    (hAx : Ax ⊆ ({.N, .P, .D, .T} : Set ExtAxiom)) (φ : Formula P) :
    IMExtProves Ax φ ↔ CIMExtProves Ax (Sequent.ofOutForm φ) :=
  ⟨fun h ↦ imExtProves_complete_cimExt hAx h, cimExtProves_ofOutForm_sound Ax⟩

end ExtCompleteness

end Papers.arxiv_2606_31870

end
