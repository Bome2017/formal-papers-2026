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

public import Papers.arxiv_2606_31870.SequentDefs
public import Papers.arxiv_2606_31870.Semantics

/-!
# Structural Rules, Height-Preserving Invertibility, Cut Elimination, and Completeness

This module formalizes Section 3.2 and the cut-elimination and completeness parts of Section 3.3
of Dalmonte and de Groot (`arXiv:2606.31870`): height-preserving admissibility of weakening
(`bwk`, `wwk`), contraction (`bctr`), and empty-block elimination (`elim` in
$\mathcal{C}_{\mathsf{IM}}$, Proposition 3.11), height-preserving invertibility (Proposition 3.10)
with an explicit counterexample for $\lor^\circ$, cut elimination (`cut`, `bsub`, `wsub`,
Theorem 3.12), uniform substitution, and completeness of $\mathcal{C}_{\mathsf{IM}}$ and
$\mathcal{C}_{\mathsf{WM}}$ (Theorem 3.13 and Section 3.3).

## Main declarations

- Weakening: `calcDeriv_bwk`, `calcDerivLe_bwk`, `calcDeriv_prependInputs`,
  `calcDerivLe_prependInputs`, `calcDeriv_wwk`, `calcDerivLe_wwk`.
- Invertibility (Proposition 3.10 and erratum counterexample): `calcDerivLe_inv_bland`,
  `calcDerivLe_inv_blor_left`, `calcDerivLe_inv_blor_right`, `calcDerivLe_inv_blor`,
  `calcDerivLe_inv_bbox`, `calcDerivLe_inv_bimp_right`, `calcDerivLe_inv_wland_left`,
  `calcDerivLe_inv_wland_right`, `calcDerivLe_inv_wland`, `calcDerivLe_inv_wimp`,
  `calcDerivLe_inv_wdiam`, `cimProves_wlor_counterexample`.
- Contraction and elimination: `calcDerivLe_bctr`, `calcDerivLe_bctr_inputs`, `cimDerivLe_elim`.
- Cut elimination (Theorem 3.12): `CutAdmissibleAt`, `cutAdmissibleAt_def`, `SubAdmissibleAt`,
  `subAdmissibleAt_def`, `cutAdmissibleAt_zero_right`, `cutAdmissibleAt_complexity_zero`,
  `subAdmissibleAt_of_cut`, `cutAdmissibleAt_step`, `calcProves_cut`, `calcProves_bsub`,
  `calcProves_wsub`, `cimProves_cut`, `cimProves_bsub`, `cimProves_wsub`, `cwmProves_cut`,
  `cwmProves_bsub`, `cwmProves_wsub`.
- Substitution and completeness (Theorem 3.13, Section 3.3): `InputBlock.subst`, `Block.subst`,
  `InputElem.subst`, `OutputPart.subst`, `Sequent.subst`, `calcProves_subst`,
  `imProves_complete_cim`, `imProves_iff_cimProves`, `wmProves_complete_cwm`,
  `wmProves_iff_cwmProves`.

## Source correspondence

- `calculus_IM_revision.tex` (`\label{prop:hp-inv-rules}`, Theorem 3.13, and Section 3.3
  `\label{sec:CWM}`):
  all declarations listed above.

## Formalization Notes

- Proposition 3.10 (`\label{prop:hp-inv-rules}`, lines 1196--1199): the rule $\lor^\circ$ is listed
  among the height-preserving invertible rules of $\mathcal{C}_{\mathsf{IM}}$, which fails for the
  single-succedent calculus; `cimProves_wlor_counterexample` proves this for
  $(\Box\top \lor \Diamond\top)^\bullet, (\Box\top \lor \Diamond\top)^\circ$. All remaining rules
  listed in Proposition 3.10 are height-preserving invertible in both $\mathcal{C}_{\mathsf{IM}}$
  and $\mathcal{C}_{\mathsf{WM}}$.
-/

public section

namespace Papers.arxiv_2606_31870

universe u v

section StructuralHelpers
variable {P : Type u}

private theorem ms_cancel {α : Type*} (a : α) {s t : Multiset α}
    (h : a ::ₘ s = a ::ₘ t) : s = t := (Multiset.cons_inj_right a).mp h
private theorem ms_eq_of_singleton_add {α : Type*} {a : α} {u v : Multiset α}
    (h : {a} + u = a ::ₘ v) : u = v := ms_cancel a (by simpa [Multiset.singleton_add] using h)
private theorem ms_eq_of_pair_add {α : Type*} {a : α} {u v : Multiset α}
    (h : {a, a} + u = a ::ₘ v) : a ::ₘ u = v := ms_cancel a <| by
  simpa [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add] using h
private theorem ms_ne_add {α : Type*} {R u w : Multiset α} {e : α}
    (he : e ∉ R) (h : R + u = e ::ₘ w) : ∃ v, u = e ::ₘ v ∧ w = R + v := by
  obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem <|
    (Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self e w)).resolve_left he
  exact ⟨v, rfl, (ms_cancel e (by simpa [Multiset.add_cons] using h)).symm⟩
private theorem ms_swap2 {α : Type*} (x a b : α) (s : Multiset α) :
    x ::ₘ a ::ₘ b ::ₘ s = a ::ₘ b ::ₘ x ::ₘ s := by simp only [← Multiset.singleton_add]; ac_rfl
private theorem cd_cast {m : CalcMode} {h : ℕ} {Γ Δ : Sequent P} (d : CalcDeriv m h Γ)
    (hi : Γ.inputs = Δ.inputs) (ho : Γ.output = Δ.output) : CalcDeriv m h Δ :=
  Sequent.ext hi ho ▸ d
private theorem res_cast {Res : ℕ → Sequent P → Prop} {k : ℕ} {Γ Δ : Sequent P}
    (h : Res k Γ) (hi : Γ.inputs = Δ.inputs) (ho : Γ.output = Δ.output) : Res k Δ :=
  Sequent.ext hi ho ▸ h
private theorem dl_mk {m : CalcMode} {h k : ℕ} {Γ : Sequent P} (hk : k ≤ h)
    (hd : CalcDeriv m k Γ) : CalcDerivLe m h Γ := (calcDerivLe_def m h Γ).mpr ⟨k, hk, hd⟩
private theorem dl_un {m : CalcMode} {h : ℕ} {Γ : Sequent P} (hd : CalcDerivLe m h Γ) :
    ∃ h' ≤ h, CalcDeriv m h' Γ := (calcDerivLe_def m h Γ).mp hd
private theorem cp_mk {m : CalcMode} {k : ℕ} {Γ : Sequent P} (d : CalcDeriv m k Γ) :
    CalcProves m Γ := (calcProves_def m Γ).mpr ⟨k, d⟩
private theorem cp_un {m : CalcMode} {Γ : Sequent P} (hp : CalcProves m Γ) :
    ∃ h : ℕ, CalcDeriv m h Γ := (calcProves_def m Γ).mp hp
private theorem cp_cast {m : CalcMode} {Γ Δ : Sequent P} (hp : CalcProves m Γ)
    (hi : Γ.inputs = Δ.inputs) (ho : Γ.output = Δ.output) : CalcProves m Δ :=
  Sequent.ext hi ho ▸ hp
private theorem ab_cast {Γ Ω Ω' : Sequent P} {D : Block P} (h : AddBlock Γ D Ω)
    (hi : Ω.inputs = Ω'.inputs) (ho : Ω.output = Ω'.output) : AddBlock Γ D Ω' :=
  Sequent.ext hi ho ▸ h
private theorem AddBlock.addInput {Γ Ω : Sequent P} {D : Block P} (h : AddBlock Γ D Ω)
    (x : InputElem P) : AddBlock (Γ.addInput x) D (Ω.addInput x) := by cases h with
  | inp Γ B => exact ab_cast (.inp (Γ.addInput x) B) (Multiset.cons_swap _ _ _) rfl
  | out Λ ψ => exact .out (x ::ₘ Λ) ψ
private theorem AddBlock.prependInputs {Γ Ω : Sequent P} {D : Block P} (h : AddBlock Γ D Ω)
    (Λ : InputContext P) : AddBlock (Γ.prependInputs Λ) D (Ω.prependInputs Λ) := by cases h with
  | inp Γ B =>
    exact ab_cast (.inp (Γ.prependInputs Λ) B)
      (by simp [Sequent.addInpBlock_inputs, Multiset.add_cons]) rfl
  | out Ξ ψ => exact .out (Λ + Ξ) ψ
private def Block.addPrefix : Block P → InputContext P
  | .empty => {.block .empty} | .inp φ => {.block (.inp φ)} | .out _ => 0
private def Block.addOut : Block P → OutputPart P
  | .empty | .inp _ => .none | .out φ => .block φ
private def Block.addToInputs (D : Block P) (Λ : InputContext P) : Sequent P :=
  ⟨D.addPrefix + Λ, D.addOut⟩
private theorem addBlock_none_iff {Ξ : InputContext P} {D : Block P} {Ω : Sequent P} :
    AddBlock ⟨Ξ, .none⟩ D Ω ↔ Ω = D.addToInputs Ξ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases h with
    | inp _ B => cases B <;> ext1 <;> simp [Block.addToInputs, Block.addPrefix, Block.addOut]
    | out _ _ => simp [Block.addToInputs, Block.addPrefix, Block.addOut]
  · subst h; cases D with
    | empty => exact ab_cast (.inp _ .empty) (Multiset.singleton_add _ _).symm rfl
    | inp φ => exact ab_cast (.inp _ (.inp φ)) (Multiset.singleton_add _ _).symm rfl
    | out φ => exact ab_cast (.out Ξ φ) (Multiset.zero_add _).symm rfl
private theorem Block.addToInputs_inputs (D : Block P) (Λ : InputContext P) :
    AddBlock ⟨Λ, .none⟩ D (D.addToInputs Λ) := addBlock_none_iff.mpr rfl
private theorem ctxOp_add_inputs (m : CalcMode) (Λ Ξ : InputContext P) (out : OutputPart P) :
    ((⟨Λ + Ξ, out⟩ : Sequent P).ctxOp m).inputs = Λ + ((⟨Ξ, out⟩ : Sequent P).ctxOp m).inputs := by
  cases m <;> rcases out with _ | χ | χ <;> simp [Multiset.add_cons]
private theorem prep_form_left (φ : Formula P) (Γ₀ Δ : Sequent P) :
    (Δ.prependInputs (Γ₀.addInpForm φ).inputs).inputs = (.form φ) ::ₘ (Γ₀.inputs + Δ.inputs) := by
  simp only [Sequent.prependInputs_inputs, Sequent.addInpForm_inputs, Multiset.cons_add]
private theorem hasBlock_cons_form {θ : Formula P} {Λ : InputContext P} {out : OutputPart P}
    (h : (⟨(.form θ) ::ₘ Λ, out⟩ : Sequent P).HasBlock) (y : InputContext P) :
    (⟨y + Λ, out⟩ : Sequent P).HasBlock := by
  rw [Sequent.hasBlock_iff] at h ⊢; rcases h with ⟨B, hB⟩ | ⟨χ, ho⟩
  · exact Or.inl ⟨B, Multiset.mem_add.mpr (Or.inr <| (Multiset.mem_cons.mp hB).elim nofun id)⟩
  · exact Or.inr ⟨χ, ho⟩
private theorem cd_bot {m : CalcMode} {Γ : Sequent P} (h : InputElem.form .bot ∈ Γ.inputs) :
    CalcDeriv m 0 Γ :=
  let ⟨Λ', hEq⟩ := Multiset.exists_cons_of_mem h; cd_cast (.bbot ⟨Λ', Γ.output⟩) hEq.symm rfl
private theorem cd_var {m : CalcMode} {Γ : Sequent P} (p : P)
    (hi : InputElem.form (.var p) ∈ Γ.inputs) (ho : Γ.output = .form (.var p)) :
    CalcDeriv m 0 Γ :=
  let ⟨Λ', hEq⟩ := Multiset.exists_cons_of_mem hi; cd_cast (.id Λ' p) hEq.symm ho.symm

private theorem cp_bland {m : CalcMode} {u : InputContext P} {out : OutputPart P} {φ ψ : Formula P}
    (h : CalcProves m ⟨(.form ψ) ::ₘ (.form φ) ::ₘ u, out⟩) :
    CalcProves m ⟨(.form (φ.and ψ)) ::ₘ u, out⟩ :=
  let ⟨_, d⟩ := cp_un h; cp_mk (.bland (Γ := ⟨u, out⟩) d)
private theorem cp_wland {m : CalcMode} {Λ : InputContext P} {φ ψ : Formula P}
    (h₁ : CalcProves m ⟨Λ, .form φ⟩) (h₂ : CalcProves m ⟨Λ, .form ψ⟩) :
    CalcProves m ⟨Λ, .form (φ.and ψ)⟩ :=
  let ⟨_, d₁⟩ := cp_un h₁; let ⟨_, d₂⟩ := cp_un h₂; cp_mk (.wland d₁ d₂)
private theorem cp_blor {m : CalcMode} {u : InputContext P} {out : OutputPart P} {φ ψ : Formula P}
    (h₁ : CalcProves m ⟨(.form φ) ::ₘ u, out⟩) (h₂ : CalcProves m ⟨(.form ψ) ::ₘ u, out⟩) :
    CalcProves m ⟨(.form (φ.or ψ)) ::ₘ u, out⟩ :=
  let ⟨_, d₁⟩ := cp_un h₁; let ⟨_, d₂⟩ := cp_un h₂; cp_mk (.blor (Γ := ⟨u, out⟩) d₁ d₂)
private theorem cp_wlorL {m : CalcMode} {Λ : InputContext P} {φ ψ : Formula P}
    (h : CalcProves m ⟨Λ, .form φ⟩) : CalcProves m ⟨Λ, .form (φ.or ψ)⟩ :=
  let ⟨_, d⟩ := cp_un h; cp_mk (.wlorL d)
private theorem cp_wlorR {m : CalcMode} {Λ : InputContext P} {φ ψ : Formula P}
    (h : CalcProves m ⟨Λ, .form ψ⟩) : CalcProves m ⟨Λ, .form (φ.or ψ)⟩ :=
  let ⟨_, d⟩ := cp_un h; cp_mk (.wlorR d)
private theorem cp_bimp {m : CalcMode} {u : InputContext P} {out : OutputPart P} {φ ψ : Formula P}
    (h₁ : CalcProves m ⟨(.form (φ.imp ψ)) ::ₘ ((⟨u, out⟩ : Sequent P).ctxOp m).inputs, .form φ⟩)
    (h₂ : CalcProves m ⟨(.form ψ) ::ₘ u, out⟩) : CalcProves m ⟨(.form (φ.imp ψ)) ::ₘ u, out⟩ :=
  let ⟨_, d₁⟩ := cp_un h₁; let ⟨_, d₂⟩ := cp_un h₂; cp_mk (.bimp (Γ := ⟨u, out⟩) d₁ d₂)
private theorem cp_wimp {m : CalcMode} {Λ : InputContext P} {φ ψ : Formula P}
    (h : CalcProves m ⟨(.form φ) ::ₘ Λ, .form ψ⟩) : CalcProves m ⟨Λ, .form (φ.imp ψ)⟩ :=
  let ⟨_, d⟩ := cp_un h; cp_mk (.wimp d)
private theorem cp_bbox {m : CalcMode} {u : InputContext P} {out : OutputPart P} {φ : Formula P}
    (h : CalcProves m ⟨(.block (.inp φ)) ::ₘ u, out⟩) : CalcProves m ⟨(.form φ.box) ::ₘ u, out⟩ :=
  let ⟨_, d⟩ := cp_un h; cp_mk (.bbox (Γ := ⟨u, out⟩) d)
private theorem cp_wdiam {m : CalcMode} {Λ : InputContext P} {φ : Formula P}
    (h : CalcProves m ⟨Λ, .block φ⟩) : CalcProves m ⟨Λ, .form φ.diam⟩ :=
  let ⟨_, d⟩ := cp_un h; cp_mk (.wdiam d)

private structure ReplCtx (m : CalcMode) (Res : ℕ → Sequent P → Prop) : Prop where
  ofDeriv : ∀ {k : ℕ} {Γ : Sequent P}, CalcDeriv m k Γ → Res k Γ
  mono : ∀ {k₁ k₂ : ℕ} {Γ : Sequent P}, k₁ ≤ k₂ → Res k₁ Γ → Res k₂ Γ
  bland : ∀ {k} {u : InputContext P} {out : OutputPart P} {φ ψ : Formula P},
    Res k ⟨(.form ψ) ::ₘ (.form φ) ::ₘ u, out⟩ → Res (k + 1) ⟨(.form (φ.and ψ)) ::ₘ u, out⟩
  wland : ∀ {k₁ k₂} {Λ : InputContext P} {φ ψ : Formula P},
    Res k₁ ⟨Λ, .form φ⟩ → Res k₂ ⟨Λ, .form ψ⟩ → Res (max k₁ k₂ + 1) ⟨Λ, .form (φ.and ψ)⟩
  blor : ∀ {k₁ k₂} {u : InputContext P} {out : OutputPart P} {φ ψ : Formula P},
    Res k₁ ⟨(.form φ) ::ₘ u, out⟩ → Res k₂ ⟨(.form ψ) ::ₘ u, out⟩ →
    Res (max k₁ k₂ + 1) ⟨(.form (φ.or ψ)) ::ₘ u, out⟩
  wlorL : ∀ {k} {Λ : InputContext P} {φ ψ : Formula P},
    Res k ⟨Λ, .form φ⟩ → Res (k + 1) ⟨Λ, .form (φ.or ψ)⟩
  wlorR : ∀ {k} {Λ : InputContext P} {φ ψ : Formula P},
    Res k ⟨Λ, .form ψ⟩ → Res (k + 1) ⟨Λ, .form (φ.or ψ)⟩
  bimp : ∀ {k₁ k₂} {u : InputContext P} {out : OutputPart P} {φ ψ : Formula P},
    Res k₁ ⟨(.form (φ.imp ψ)) ::ₘ ((⟨u, out⟩ : Sequent P).ctxOp m).inputs, .form φ⟩ →
    Res k₂ ⟨(.form ψ) ::ₘ u, out⟩ → Res (max k₁ k₂ + 1) ⟨(.form (φ.imp ψ)) ::ₘ u, out⟩
  wimp : ∀ {k} {Λ : InputContext P} {φ ψ : Formula P},
    Res k ⟨(.form φ) ::ₘ Λ, .form ψ⟩ → Res (k + 1) ⟨Λ, .form (φ.imp ψ)⟩
  bbox : ∀ {k} {u : InputContext P} {out : OutputPart P} {φ : Formula P},
    Res k ⟨(.block (.inp φ)) ::ₘ u, out⟩ → Res (k + 1) ⟨(.form φ.box) ::ₘ u, out⟩
  wdiam : ∀ {k} {Λ : InputContext P} {φ : Formula P},
    Res k ⟨Λ, .block φ⟩ → Res (k + 1) ⟨Λ, .form φ.diam⟩
private theorem replCtx_dl (m : CalcMode) : ReplCtx m (CalcDerivLe (P := P) m) where
  ofDeriv d := dl_mk le_rfl d; mono hle d := d.mono hle
  bland d := let ⟨_, _, d⟩ := dl_un d; dl_mk (by omega) (.bland (Γ := ⟨_, _⟩) d)
  wland a b := let ⟨_, _, a⟩ := dl_un a; let ⟨_, _, b⟩ := dl_un b; dl_mk (by omega) (.wland a b)
  blor d₁ d₂ := let ⟨_, _, d₁⟩ := dl_un d₁; let ⟨_, _, d₂⟩ := dl_un d₂
    dl_mk (by omega) (.blor (Γ := ⟨_, _⟩) d₁ d₂)
  wlorL d := let ⟨_, _, d⟩ := dl_un d; dl_mk (by omega) (.wlorL d)
  wlorR d := let ⟨_, _, d⟩ := dl_un d; dl_mk (by omega) (.wlorR d)
  bimp d₁ d₂ := let ⟨_, _, d₁⟩ := dl_un d₁; let ⟨_, _, d₂⟩ := dl_un d₂
    dl_mk (by omega) (.bimp (Γ := ⟨_, _⟩) d₁ d₂)
  wimp d := let ⟨_, _, d⟩ := dl_un d; dl_mk (by omega) (.wimp d)
  bbox d := let ⟨_, _, d⟩ := dl_un d; dl_mk (by omega) (.bbox (Γ := ⟨_, _⟩) d)
  wdiam d := let ⟨_, _, d⟩ := dl_un d; dl_mk (by omega) (.wdiam d)
private theorem replCtx_cp (m : CalcMode) :
    ReplCtx m (fun (_ : ℕ) (Γ : Sequent P) ↦ CalcProves m Γ) where
  ofDeriv d := cp_mk d; mono _ d := d; bland := cp_bland; wland := cp_wland
  blor := cp_blor; wlorL := cp_wlorL; wlorR := cp_wlorR; bimp := cp_bimp
  wimp := cp_wimp; bbox := cp_bbox; wdiam := cp_wdiam
private structure HasQProp (m : CalcMode) (Q : Sequent P → Prop) : Prop where
  bland : ∀ {v out φ ψ},
    Q ⟨(.form (φ.and ψ)) ::ₘ v, out⟩ → Q ⟨(.form ψ) ::ₘ (.form φ) ::ₘ v, out⟩
  wland : ∀ {u φ ψ}, Q ⟨u, .form (φ.and ψ)⟩ → Q ⟨u, .form φ⟩ ∧ Q ⟨u, .form ψ⟩
  blor : ∀ {v out φ ψ},
    Q ⟨(.form (φ.or ψ)) ::ₘ v, out⟩ → Q ⟨(.form φ) ::ₘ v, out⟩ ∧ Q ⟨(.form ψ) ::ₘ v, out⟩
  wlor : ∀ {u φ ψ}, Q ⟨u, .form (φ.or ψ)⟩ → Q ⟨u, .form φ⟩ ∧ Q ⟨u, .form ψ⟩
  bimp : ∀ {v out φ ψ}, Q ⟨(.form (φ.imp ψ)) ::ₘ v, out⟩ →
    Q ⟨(.form (φ.imp ψ)) ::ₘ ((⟨v, out⟩ : Sequent P).ctxOp m).inputs, .form φ⟩ ∧
    Q ⟨(.form ψ) ::ₘ v, out⟩
  wimp : ∀ {u φ ψ}, Q ⟨u, .form (φ.imp ψ)⟩ → Q ⟨(.form φ) ::ₘ u, .form ψ⟩
  bbox : ∀ {v out φ}, Q ⟨(.block (.inp φ)) ::ₘ v, out⟩
  wdiam : ∀ {u φ}, Q ⟨u, .block φ⟩
private theorem hasQProp_true (m : CalcMode) : HasQProp (P := P) m (fun _ ↦ True) where
  bland _ := trivial; wland _ := ⟨trivial, trivial⟩; blor _ := ⟨trivial, trivial⟩
  wlor _ := ⟨trivial, trivial⟩; bimp _ := ⟨trivial, trivial⟩; wimp _ := trivial
  bbox := trivial; wdiam := trivial
private theorem inputReplaceStep {m : CalcMode} {h h' : ℕ} {Res : ℕ → Sequent P → Prop}
    (rc : ReplCtx m Res) {Q : Sequent P → Prop} (hQp : HasQProp m Q) (R A u : InputContext P)
    (out : OutputPart P) (hh' : h' ≤ h) (hQ : Q ⟨u, out⟩)
    (ih : ∀ k < h', ∀ {v : InputContext P} {out' : OutputPart P},
      Q ⟨v, out'⟩ → CalcDeriv m k ⟨R + v, out'⟩ → Res k ⟨A + v, out'⟩)
    (hBot : .form .bot ∈ R → Res h ⟨A + u, out⟩)
    (hVar : ∀ p, .form (.var p) ∈ R → out = .form (.var p) → Res h ⟨A + u, out⟩)
    (hAnd : ∀ {k} {Γ₀ : Sequent P} {φ ψ}, k + 1 ≤ h → .form (φ.and ψ) ∈ R →
      R + u = (.form (φ.and ψ)) ::ₘ Γ₀.inputs → out = Γ₀.output →
      CalcDeriv m k ((Γ₀.addInpForm φ).addInpForm ψ) → Res h ⟨A + u, out⟩)
    (hOr : ∀ {k₁ k₂} {Γ₀ : Sequent P} {φ ψ}, max k₁ k₂ + 1 ≤ h → .form (φ.or ψ) ∈ R →
      R + u = (.form (φ.or ψ)) ::ₘ Γ₀.inputs → out = Γ₀.output →
      CalcDeriv m k₁ (Γ₀.addInpForm φ) → CalcDeriv m k₂ (Γ₀.addInpForm ψ) → Res h ⟨A + u, out⟩)
    (hImp : ∀ {k₁ k₂} {Γ₀ : Sequent P} {φ ψ}, max k₁ k₂ + 1 ≤ h → .form (φ.imp ψ) ∈ R →
      R + u = (.form (φ.imp ψ)) ::ₘ Γ₀.inputs → out = Γ₀.output →
      CalcDeriv m k₁ ⟨(.form (φ.imp ψ)) ::ₘ (Γ₀.ctxOp m).inputs, .form φ⟩ →
      CalcDeriv m k₂ (Γ₀.addInpForm ψ) → Res h ⟨A + u, out⟩)
    (hBox : ∀ {k} {Γ₀ : Sequent P} {φ}, k + 1 ≤ h → .form φ.box ∈ R →
      R + u = (.form φ.box) ::ₘ Γ₀.inputs → out = Γ₀.output →
      CalcDeriv m k (Γ₀.addInpBlock (.inp φ)) → Res h ⟨A + u, out⟩)
    (hWbox : ∀ {k Λ₀} {B : InputBlock P} {φ}, k + 1 ≤ h → .block B ∈ R →
      R + u = (.block B) ::ₘ Λ₀ → out = .form φ.box →
      CalcDeriv m k ⟨B.toInputs, .form φ⟩ → Res h ⟨A + u, out⟩)
    (hDiam : ∀ {k} {Γ₀ Ω : Sequent P} {φ} {D : Block P}, k + 1 ≤ h → .form φ.diam ∈ R →
      R + u = (.form φ.diam) ::ₘ Ω.inputs → out = Ω.output → AddBlock Γ₀ D Ω →
      CalcDeriv m k (D.innerSequent.addInpForm φ) → Res h ⟨A + u, out⟩)
    (hDiamBlk : ∀ {k} {Γ₀ : Sequent P} {B : InputBlock P} {φ v}, k + 1 ≤ h →
      .form φ.diam ∉ R → u = (.form φ.diam) ::ₘ v → .block B ∈ R →
      R + v = (.block B) ::ₘ Γ₀.inputs → out = Γ₀.output →
      CalcDeriv m k (B.toBlock.innerSequent.addInpForm φ) → Res h ⟨A + u, out⟩)
    (d : CalcDeriv m h' ⟨R + u, out⟩) : Res h ⟨A + u, out⟩ := by
  generalize hS : (⟨R + u, out⟩ : Sequent P) = S at d
  rcases Sequent.ext_iff.mp hS with ⟨hin, hout⟩; dsimp only at hin hout
  cases d with
  | bbot _ =>
    by_cases hm : .form .bot ∈ R
    · exact hBot hm
    · obtain ⟨v, hu, _⟩ := ms_ne_add hm hin
      exact rc.mono (Nat.zero_le h) (rc.ofDeriv (cd_bot (by simp [hu])))
  | id _ p =>
    by_cases hm : .form (.var p) ∈ R
    · exact hVar p hm hout
    · obtain ⟨v, hu, _⟩ := ms_ne_add hm hin
      exact rc.mono (Nat.zero_le h) (rc.ofDeriv (cd_var p (by simp [hu]) hout))
  | @bland k Γ₀ φ ψ hp =>
    by_cases hm : .form (φ.and ψ) ∈ R
    · exact hAnd hh' hm hin hout hp
    · obtain ⟨v, hu, hΓ₀⟩ := ms_ne_add hm hin
      let hr := ih k (by omega) (hQp.bland (hu ▸ hQ)) (cd_cast hp
        (by simp only [Sequent.addInpForm_inputs, hΓ₀, Multiset.add_cons]) hout.symm)
      exact rc.mono hh' (res_cast (rc.bland (u := A + v) (res_cast hr
        (by rw [Multiset.add_cons, Multiset.add_cons]) rfl)) (by rw [hu, Multiset.add_cons]) rfl)
  | @wland k₁ k₂ _ φ ψ hp₁ hp₂ =>
    let ⟨hq₁, hq₂⟩ := hQp.wland (hout ▸ hQ)
    exact rc.mono hh' (res_cast (rc.wland (ih k₁ (by omega) hq₁ (cd_cast hp₁ hin.symm rfl))
      (ih k₂ (by omega) hq₂ (cd_cast hp₂ hin.symm rfl))) rfl hout.symm)
  | @blor k₁ k₂ Γ₀ φ ψ hp₁ hp₂ =>
    by_cases hm : .form (φ.or ψ) ∈ R
    · exact hOr hh' hm hin hout hp₁ hp₂
    · obtain ⟨v, hu, hΓ₀⟩ := ms_ne_add hm hin; obtain ⟨hq₁, hq₂⟩ := hQp.blor (hu ▸ hQ)
      exact rc.mono hh' (res_cast (rc.blor (u := A + v)
        (res_cast (ih k₁ (by omega) hq₁ (cd_cast hp₁ (by simp [hΓ₀, Multiset.add_cons]) hout.symm))
          (Multiset.add_cons _ _ _) rfl)
        (res_cast (ih k₂ (by omega) hq₂ (cd_cast hp₂ (by simp [hΓ₀, Multiset.add_cons]) hout.symm))
          (Multiset.add_cons _ _ _) rfl)) (by rw [hu, Multiset.add_cons]) rfl)
  | @wlorL k _ φ ψ hp =>
    exact rc.mono hh' (res_cast (rc.wlorL (ih k (by omega)
      (hQp.wlor (hout ▸ hQ)).1 (cd_cast hp hin.symm rfl))) rfl hout.symm)
  | @wlorR k _ φ ψ hp =>
    exact rc.mono hh' (res_cast (rc.wlorR (ih k (by omega)
      (hQp.wlor (hout ▸ hQ)).2 (cd_cast hp hin.symm rfl))) rfl hout.symm)
  | @bimp k₁ k₂ Γ₀ φ ψ hp₁ hp₂ =>
    by_cases hm : .form (φ.imp ψ) ∈ R
    · exact hImp hh' hm hin hout hp₁ hp₂
    · obtain ⟨v, hu, hΓ₀⟩ := ms_ne_add hm hin; obtain ⟨hq₁, hq₂⟩ := hQp.bimp (hu ▸ hQ)
      let hr₁ := ih k₁ (by omega) hq₁ (cd_cast hp₁ (by
        rw [show Γ₀ = ⟨R + v, out⟩ from Sequent.ext hΓ₀ hout.symm, ctxOp_add_inputs,
          Multiset.add_cons]) rfl)
      let hr₂ := ih k₂ (by omega) hq₂ (cd_cast hp₂ (by simp [hΓ₀, Multiset.add_cons]) hout.symm)
      exact rc.mono hh' (res_cast (rc.bimp (u := A + v) (res_cast hr₁
        (by rw [Multiset.add_cons, ctxOp_add_inputs]) rfl)
        (res_cast hr₂ (Multiset.add_cons _ _ _) rfl)) (by rw [hu, Multiset.add_cons]) rfl)
  | @wimp k _ φ ψ hp =>
    let hr := ih k (by omega) (hQp.wimp (hout ▸ hQ))
      (cd_cast hp (by dsimp only at hin ⊢; rw [← hin, Multiset.add_cons]) rfl)
    exact rc.mono hh' (res_cast (rc.wimp (res_cast hr (Multiset.add_cons _ _ _) rfl)) rfl hout.symm)
  | @bbox k Γ₀ φ hp =>
    by_cases hm : .form φ.box ∈ R
    · exact hBox hh' hm hin hout hp
    · obtain ⟨v, hu, hΓ₀⟩ := ms_ne_add hm hin
      let hr := ih k (by omega) (v := (.block (.inp φ)) ::ₘ v) (out' := out) hQp.bbox
        (cd_cast hp (by simp only [Sequent.addInpBlock_inputs, hΓ₀, Multiset.add_cons]) hout.symm)
      exact rc.mono hh' (res_cast (rc.bbox (u := A + v) (res_cast hr (Multiset.add_cons _ _ _) rfl))
        (by rw [hu, Multiset.add_cons]) rfl)
  | @wbox k _ B φ hp =>
    by_cases hm : .block B ∈ R
    · exact hWbox hh' hm hin hout hp
    · obtain ⟨v, hu, _⟩ := ms_ne_add hm hin
      exact rc.mono hh' (rc.ofDeriv (cd_cast (.wbox (A + v) B hp)
        (by rw [hu, Multiset.add_cons]) hout.symm))
  | @bdiam k _ _ φ _ hAdd hp =>
    by_cases hm : .form φ.diam ∈ R
    · exact hDiam hh' hm hin hout hAdd hp
    · obtain ⟨v, hu, hΩ⟩ := ms_ne_add hm hin; cases hAdd with
      | inp _ B =>
        rw [Sequent.addInpBlock_inputs] at hΩ
        by_cases hB : .block B ∈ R
        · exact hDiamBlk hh' hm hu hB hΩ.symm hout hp
        · obtain ⟨w, hv, _⟩ := ms_ne_add hB hΩ.symm
          exact rc.mono hh' (rc.ofDeriv (cd_cast (.bdiam (.inp ⟨A + w, out⟩ B) hp)
            (by rw [hu, hv, Multiset.add_cons, Multiset.add_cons]; rfl) rfl))
      | out _ θ =>
        exact rc.mono hh' (rc.ofDeriv (cd_cast (.bdiam (.out (A + v) θ) hp)
          (by rw [hu, Multiset.add_cons]; rfl) hout.symm))
  | @wdiam k _ φ hp =>
    exact rc.mono hh' (res_cast (rc.wdiam (ih k (by omega) (v := u)
      (out' := .block φ) hQp.wdiam (cd_cast hp hin.symm rfl))) rfl hout.symm)
private theorem inputReplaceStep_blk {m : CalcMode} {h h' : ℕ} {Res : ℕ → Sequent P → Prop}
    (rc : ReplCtx m Res) {Q : Sequent P → Prop} (hQp : HasQProp m Q) (B₀ : InputBlock P)
    (A u : InputContext P) (out : OutputPart P) (hh' : h' ≤ h) (hQ : Q ⟨u, out⟩)
    (ih : ∀ k < h', ∀ {v : InputContext P} {out' : OutputPart P},
      Q ⟨v, out'⟩ → CalcDeriv m k ⟨{.block B₀} + v, out'⟩ → Res k ⟨A + v, out'⟩)
    (hWbox : ∀ {k φ}, k + 1 ≤ h → out = .form φ.box →
      CalcDeriv m k ⟨B₀.toInputs, .form φ⟩ → Res h ⟨A + u, out⟩)
    (hDiamBlk : ∀ {k φ v}, k + 1 ≤ h → u = (.form φ.diam) ::ₘ v →
      CalcDeriv m k (B₀.toBlock.innerSequent.addInpForm φ) → Res h ⟨A + u, out⟩)
    (d : CalcDeriv m h' ⟨{.block B₀} + u, out⟩) : Res h ⟨A + u, out⟩ :=
  inputReplaceStep rc hQp {.block B₀} A u out hh' hQ ih (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
    (fun hle hm _ ho hp ↦ hWbox hle ho (InputElem.block.inj (Multiset.mem_singleton.mp hm) ▸ hp))
    (by simp) (fun hle _ hu hB _ _ hp ↦
      hDiamBlk hle hu (InputElem.block.inj (Multiset.mem_singleton.mp hB) ▸ hp)) d
private theorem outputReplaceStep {m : CalcMode} {h h' : ℕ} {Res : ℕ → Sequent P → Prop}
    (rc : ReplCtx m Res) (out₀ out₁ : OutputPart P) (A Λ : InputContext P) {S : Sequent P}
    (hh' : h' ≤ h) (hin : Λ = S.inputs) (hout : out₀ = S.output)
    (ih : ∀ k < h', ∀ {Ξ : InputContext P}, CalcDeriv m k ⟨Ξ, out₀⟩ → Res k ⟨A + Ξ, out₁⟩)
    (hNV : ∀ p : P, out₀ ≠ .form (.var p)) (hNO : ∀ ψ χ : Formula P, out₀ ≠ .form (ψ.or χ))
    (hNB : ∀ ψ : Formula P, out₀ ≠ .form ψ.box)
    (hWland : ∀ {k₁ k₂ Λ₀ φ ψ}, max k₁ k₂ + 1 ≤ h → Λ = Λ₀ → out₀ = .form (φ.and ψ) →
      CalcDeriv m k₁ ⟨Λ₀, .form φ⟩ → CalcDeriv m k₂ ⟨Λ₀, .form ψ⟩ → Res h ⟨A + Λ, out₁⟩)
    (hBimp : ∀ {k₁} {Γ₀ : Sequent P} {φ ψ}, Γ₀.output = out₀ →
      CalcDeriv m k₁ ⟨(.form (φ.imp ψ)) ::ₘ (Γ₀.ctxOp m).inputs, .form φ⟩ →
      Res k₁ ⟨(.form (φ.imp ψ)) ::ₘ ((⟨A + Γ₀.inputs, out₁⟩ : Sequent P).ctxOp m).inputs, .form φ⟩)
    (hWimp : ∀ {k Λ₀ φ ψ}, k + 1 ≤ h → Λ = Λ₀ → out₀ = .form (φ.imp ψ) →
      CalcDeriv m k ⟨(.form φ) ::ₘ Λ₀, .form ψ⟩ → Res h ⟨A + Λ, out₁⟩)
    (hWdiam : ∀ {k Λ₀ φ}, k + 1 ≤ h → Λ = Λ₀ → out₀ = .form φ.diam →
      CalcDeriv m k ⟨Λ₀, .block φ⟩ → Res h ⟨A + Λ, out₁⟩)
    (hDiamOut : ∀ {k Λ₁ φ θ}, k + 1 ≤ h → Λ = (.form φ.diam) ::ₘ Λ₁ → out₀ = .block θ →
      CalcDeriv m k ((Block.out θ).innerSequent.addInpForm φ) → Res h ⟨A + Λ, out₁⟩)
    (d : CalcDeriv m h' S) : Res h ⟨A + Λ, out₁⟩ := by
  let rec1 {k} {φ} {Γ₀ : Sequent P} (hk : k < h') (ho : Γ₀.output = out₀)
      (hp : CalcDeriv m k (Γ₀.addInpForm φ)) : Res k ⟨(.form φ) ::ₘ (A + Γ₀.inputs), out₁⟩ :=
    res_cast (ih k hk (cd_cast hp rfl ho)) (Multiset.add_cons _ _ _) rfl
  let fin {k} (hk : k ≤ h) {e : InputElem P} {Γ₀ : Sequent P} (hs : S.inputs = e ::ₘ Γ₀.inputs)
      (r : Res k ⟨e ::ₘ (A + Γ₀.inputs), out₁⟩) : Res h ⟨A + Λ, out₁⟩ :=
    rc.mono hk (res_cast r (by rw [hin, hs, Multiset.add_cons]) rfl)
  cases d with
  | bbot _ => exact rc.mono (Nat.zero_le h) (rc.ofDeriv (cd_bot (by simp [hin])))
  | id _ p => exact absurd hout (hNV p)
  | @bland k Γ₀ φ ψ hp =>
    exact fin hh' rfl (rc.bland (u := A + Γ₀.inputs) (res_cast
      (ih k (by omega) (cd_cast hp rfl hout.symm)) (by simp [Multiset.add_cons]) rfl))
  | @wland k₁ k₂ _ φ ψ hp₁ hp₂ => exact hWland hh' hin hout hp₁ hp₂
  | @blor k₁ k₂ Γ₀ φ ψ hp₁ hp₂ =>
    exact fin hh' rfl (rc.blor (u := A + Γ₀.inputs)
      (rec1 (by omega) hout.symm hp₁) (rec1 (by omega) hout.symm hp₂))
  | wlorL _ | wlorR _ => exact absurd hout (hNO _ _)
  | @bimp k₁ k₂ Γ₀ φ ψ hp₁ hp₂ =>
    exact fin hh' rfl (rc.bimp (u := A + Γ₀.inputs)
      (hBimp hout.symm hp₁) (rec1 (by omega) hout.symm hp₂))
  | @wimp k _ φ ψ hp => exact hWimp hh' hin hout hp
  | @bbox k Γ₀ φ hp =>
    exact fin hh' rfl (rc.bbox (u := A + Γ₀.inputs) (res_cast
      (ih k (by omega) (cd_cast hp rfl hout.symm)) (Multiset.add_cons _ _ _) rfl))
  | wbox _ _ _ => exact absurd hout (hNB _)
  | @bdiam k Γ₁ _ φ _ hAdd hp => cases hAdd with
    | inp _ B =>
      exact fin hh' rfl (rc.ofDeriv (cd_cast (.bdiam (.inp ⟨A + Γ₁.inputs, out₁⟩ B) hp)
        (by simp [Sequent.addInpBlock_inputs, Multiset.add_cons]) rfl))
    | out _ _ => exact hDiamOut hh' (by simpa using hin) hout hp
  | @wdiam k _ φ hp => exact hWdiam hh' hin hout hp

end StructuralHelpers

/-! ### Weakening (`bwk`, `wwk` — Proposition 3.11, part 1) -/

section Weakening
variable {P : Type u}

/-- Exact-height admissibility of input weakening `bwk`. -/
theorem calcDeriv_bwk (m : CalcMode) {h : ℕ} {Γ : Sequent P} (x : InputElem P)
    (hd : CalcDeriv m h Γ) : CalcDeriv m h (Γ.addInput x) := by
  induction hd with
  | bbot Γ => exact cd_cast (.bbot (Γ.addInput x)) (Multiset.cons_swap _ _ _) rfl
  | id Λ p => exact cd_cast (.id (x ::ₘ Λ) p) (Multiset.cons_swap _ _ _) rfl
  | @bland _ Γ φ ψ _ ih =>
    exact cd_cast (.bland (Γ := Γ.addInput x)
      (cd_cast ih (ms_swap2 _ _ _ _) rfl)) (Multiset.cons_swap _ _ _) rfl
  | wland _ _ ih₁ ih₂ => exact .wland ih₁ ih₂
  | @blor _ _ Γ φ ψ _ _ ih₁ ih₂ =>
    exact cd_cast (.blor (Γ := Γ.addInput x)
      (cd_cast ih₁ (Multiset.cons_swap _ _ _) rfl) (cd_cast ih₂ (Multiset.cons_swap _ _ _) rfl))
      (Multiset.cons_swap _ _ _) rfl
  | wlorL _ ih => exact .wlorL ih
  | wlorR _ ih => exact .wlorR ih
  | @bimp _ _ Γ φ ψ _ _ ih₁ ih₂ =>
    exact cd_cast (.bimp (Γ := Γ.addInput x)
      (cd_cast ih₁ (by rw [Sequent.addInput_inputs, Sequent.ctxOp_addInput,
        Sequent.addInput_inputs, Multiset.cons_swap]) rfl)
      (cd_cast ih₂ (Multiset.cons_swap _ _ _) rfl)) (Multiset.cons_swap _ _ _) rfl
  | @wimp _ Λ φ ψ _ ih => exact .wimp (cd_cast ih (Multiset.cons_swap x (.form φ) Λ) rfl)
  | @bbox _ Γ φ _ ih =>
    exact cd_cast (.bbox (Γ := Γ.addInput x)
      (cd_cast ih (Multiset.cons_swap _ _ _) rfl)) (Multiset.cons_swap _ _ _) rfl
  | @wbox _ Λ B φ hp => exact cd_cast (.wbox (x ::ₘ Λ) B hp) (Multiset.cons_swap (.block B) x Λ) rfl
  | bdiam hAdd hp => exact cd_cast (.bdiam (hAdd.addInput x) hp) (Multiset.cons_swap _ _ _) rfl
  | wdiam _ ih => exact .wdiam ih
/-- Height-preserving admissibility of input weakening `bwk`. -/
theorem calcDerivLe_bwk (m : CalcMode) {h : ℕ} {Γ : Sequent P} (x : InputElem P)
    (hd : CalcDerivLe m h Γ) : CalcDerivLe m h (Γ.addInput x) :=
  let ⟨_, hh', d⟩ := dl_un hd; dl_mk hh' (calcDeriv_bwk m x d)

/-- Exact-height admissibility of prepending an arbitrary input context `Λ`. -/
theorem calcDeriv_prependInputs (m : CalcMode) {h : ℕ} {Δ : Sequent P} (Λ : InputContext P)
    (hd : CalcDeriv m h Δ) : CalcDeriv m h (Δ.prependInputs Λ) := by
  induction Λ using Multiset.induction_on with
  | empty => simpa using hd
  | cons x Λ ih => exact cd_cast (calcDeriv_bwk m x ih) (Multiset.cons_add x Λ Δ.inputs).symm rfl
/-- Height-preserving admissibility of prepending an input context `Λ`. -/
theorem calcDerivLe_prependInputs (m : CalcMode) {h : ℕ} {Δ : Sequent P} (Λ : InputContext P)
    (hd : CalcDerivLe m h Δ) : CalcDerivLe m h (Δ.prependInputs Λ) :=
  let ⟨_, hh', d⟩ := dl_un hd; dl_mk hh' (calcDeriv_prependInputs m Λ d)

/-- Exact-height admissibility of output weakening `wwk`. -/
theorem calcDeriv_wwk (m : CalcMode) {h : ℕ} {Λ : InputContext P} (out : OutputPart P)
    (hd : CalcDeriv m h ⟨Λ, .none⟩) : CalcDeriv m h ⟨Λ, out⟩ := by
  generalize hS : (⟨Λ, .none⟩ : Sequent P) = S at hd
  induction hd generalizing Λ with
  | bbot Γ => exact cd_cast (.bbot ⟨Γ.inputs, out⟩) (congrArg Sequent.inputs hS).symm rfl
  | id _ _ | wland _ _ | wlorL _ | wlorR _ | wimp _ | wbox _ _ _ | wdiam _ =>
    cases congrArg Sequent.output hS
  | @bland _ Γ _ _ _ ih =>
    rcases Γ with ⟨Λ', _⟩; cases congrArg Sequent.output hS
    exact cd_cast (.bland (Γ := ⟨Λ', out⟩) (ih rfl)) (congrArg Sequent.inputs hS).symm rfl
  | @blor _ _ Γ _ _ _ _ ih₁ ih₂ =>
    rcases Γ with ⟨Λ', _⟩; cases congrArg Sequent.output hS
    exact cd_cast (.blor (Γ := ⟨Λ', out⟩) (ih₁ rfl) (ih₂ rfl)) (congrArg Sequent.inputs hS).symm rfl
  | @bimp h₁ _ Γ φ ψ hp₁ _ _ ih₂ =>
    rcases Γ with ⟨Λ', _⟩; cases congrArg Sequent.output hS
    have hp₁' : CalcDeriv m h₁
        ⟨(.form (φ.imp ψ)) ::ₘ ((⟨Λ', out⟩ : Sequent P).ctxOp m).inputs, .form φ⟩ := by
      cases m with
      | cwm => simpa using hp₁
      | cim => cases out with
        | none | form _ => simpa using hp₁
        | block _ =>
          exact cd_cast (calcDeriv_bwk .cim (.block .empty) hp₁) (Multiset.cons_swap _ _ _) rfl
    exact cd_cast (.bimp (Γ := ⟨Λ', out⟩) hp₁' (ih₂ rfl)) (congrArg Sequent.inputs hS).symm rfl
  | @bbox _ Γ _ _ ih =>
    rcases Γ with ⟨Λ', _⟩; cases congrArg Sequent.output hS
    exact cd_cast (.bbox (Γ := ⟨Λ', out⟩) (ih rfl)) (congrArg Sequent.inputs hS).symm rfl
  | @bdiam _ Γ₀ Ω _ _ hAdd hp _ => cases hAdd with
    | inp _ B =>
      exact cd_cast (.bdiam (.inp ⟨Γ₀.inputs, out⟩ B) hp)
        (by simpa [Sequent.addInpBlock_inputs] using (congrArg Sequent.inputs hS).symm) rfl
    | out _ _ => cases (congrArg Sequent.output hS).symm
/-- Height-preserving admissibility of output weakening `wwk`. -/
theorem calcDerivLe_wwk (m : CalcMode) {h : ℕ} {Λ : InputContext P} (out : OutputPart P)
    (hd : CalcDerivLe m h ⟨Λ, .none⟩) : CalcDerivLe m h ⟨Λ, out⟩ :=
  let ⟨_, hh', d⟩ := dl_un hd; dl_mk hh' (calcDeriv_wwk m out d)

end Weakening

/-! ### Height-Preserving Invertibility (Proposition 3.10) and Erratum 1 Counterexample -/

section Invertibility
variable {P : Type u}

private theorem inv_inpForm_aux (m : CalcMode) (θ : Formula P) (A : InputContext P)
    {h : ℕ} {Γ : Sequent P} (hd : CalcDerivLe m h (Γ.addInpForm θ))
    (hNB : θ ≠ .bot := by simp) (hNV : ∀ p : P, θ ≠ .var p := by simp)
    (hND : ∀ φ : Formula P, θ ≠ φ.diam := by simp)
    (hAnd : ∀ (Γ₀ : Sequent P) (φ ψ : Formula P) k, θ = φ.and ψ →
      CalcDeriv m k ((Γ₀.addInpForm φ).addInpForm ψ) →
      CalcDerivLe m k ⟨A + Γ₀.inputs, Γ₀.output⟩ := by intro _ _ _ _ h _; cases h)
    (hOr : ∀ (Γ₀ : Sequent P) (φ ψ : Formula P) k₁ k₂, θ = φ.or ψ →
      CalcDeriv m k₁ (Γ₀.addInpForm φ) → CalcDeriv m k₂ (Γ₀.addInpForm ψ) →
      CalcDerivLe m (max k₁ k₂) ⟨A + Γ₀.inputs, Γ₀.output⟩ := by intro _ _ _ _ _ h _ _; cases h)
    (hImp : ∀ (Γ₀ : Sequent P) (φ ψ : Formula P) k₁ k₂, θ = φ.imp ψ →
      CalcDeriv m k₁ ⟨(.form (φ.imp ψ)) ::ₘ (Γ₀.ctxOp m).inputs, .form φ⟩ →
      CalcDeriv m k₂ (Γ₀.addInpForm ψ) →
      CalcDerivLe m (max k₁ k₂ + 1) ⟨A + Γ₀.inputs, Γ₀.output⟩ := by intro _ _ _ _ _ h _ _; cases h)
    (hBox : ∀ (Γ₀ : Sequent P) (φ : Formula P) k, θ = φ.box →
      CalcDeriv m k (Γ₀.addInpBlock (.inp φ)) →
      CalcDerivLe m k ⟨A + Γ₀.inputs, Γ₀.output⟩ := by intro _ _ _ h _; cases h) :
    CalcDerivLe m h ⟨A + Γ.inputs, Γ.output⟩ := by
  induction h using Nat.strong_induction_on generalizing Γ with
  | ind h ih =>
    obtain ⟨_, hh', d⟩ := dl_un hd
    have hc : ∀ {φ : Formula P}, .form φ ∈ ({.form θ} : InputContext P) → θ = φ :=
      fun hm ↦ InputElem.form.inj (Multiset.mem_singleton.mp hm).symm
    have hr : ∀ {Γ₀ : Sequent P}, {.form θ} + Γ.inputs = (.form θ) ::ₘ Γ₀.inputs →
        Γ.output = Γ₀.output → CalcDerivLe m h ⟨A + Γ₀.inputs, Γ₀.output⟩ →
        CalcDerivLe m h ⟨A + Γ.inputs, Γ.output⟩ :=
      fun hin ho r ↦ res_cast r (by rw [ms_eq_of_singleton_add hin]) ho.symm
    refine inputReplaceStep (replCtx_dl m) (hasQProp_true m) {.form θ} A Γ.inputs Γ.output hh'
      trivial (fun k hk {v out'} _ d' ↦ ih k (by omega) (Γ := ⟨v, out'⟩)
        (dl_mk le_rfl (cd_cast d' (Multiset.singleton_add (.form θ) v) rfl)))
      (fun hm ↦ absurd (hc hm) hNB) (fun p hm _ ↦ absurd (hc hm) (hNV p))
      (fun {k Γ₀ φ ψ} _ hm hin ho hp ↦
        hr (hc hm ▸ hin) ho ((hAnd Γ₀ φ ψ k (hc hm) hp).mono (by omega)))
      (fun {k₁ k₂ Γ₀ φ ψ} _ hm hin ho hp₁ hp₂ ↦
        hr (hc hm ▸ hin) ho ((hOr Γ₀ φ ψ k₁ k₂ (hc hm) hp₁ hp₂).mono (by omega)))
      (fun {k₁ k₂ Γ₀ φ ψ} hle hm hin ho hp₁ hp₂ ↦
        hr (hc hm ▸ hin) ho ((hImp Γ₀ φ ψ k₁ k₂ (hc hm) hp₁ hp₂).mono hle))
      (fun {k Γ₀ φ} _ hm hin ho hp ↦
        hr (hc hm ▸ hin) ho ((hBox Γ₀ φ k (hc hm) hp).mono (by omega)))
      (by simp) (fun _ hm _ _ _ _ ↦ absurd (hc hm) (hND _)) (by simp)
      (cd_cast d (by simp [Multiset.singleton_add]) rfl)

/-- Height-preserving invertibility of $\land^\bullet$. -/
theorem calcDerivLe_inv_bland (m : CalcMode) {h : ℕ} {Γ : Sequent P} {φ ψ : Formula P}
    (hd : CalcDerivLe m h (Γ.addInpForm (φ.and ψ))) :
    CalcDerivLe m h ((Γ.addInpForm φ).addInpForm ψ) :=
  res_cast (inv_inpForm_aux m (φ.and ψ) {.form ψ, .form φ} hd
    (hAnd := fun _ _ _ _ hθ hp ↦ match Formula.and.inj hθ with
      | ⟨rfl, rfl⟩ => dl_mk le_rfl (cd_cast hp (by
          simp [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]) rfl)))
    (by simp [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]) rfl

private theorem inv_blor_aux (m : CalcMode) {h : ℕ} {Γ : Sequent P} {φ ψ χ : Formula P}
    (hpick : ∀ {k₁ k₂ : ℕ} {Γ₀ : Sequent P}, CalcDeriv m k₁ (Γ₀.addInpForm φ) →
      CalcDeriv m k₂ (Γ₀.addInpForm ψ) → CalcDerivLe m (max k₁ k₂) (Γ₀.addInpForm χ))
    (hd : CalcDerivLe m h (Γ.addInpForm (φ.or ψ))) : CalcDerivLe m h (Γ.addInpForm χ) :=
  res_cast (inv_inpForm_aux m (φ.or ψ) {.form χ} hd (hOr := fun _ _ _ _ _ hθ hp₁ hp₂ ↦
    match Formula.or.inj hθ with
    | ⟨rfl, rfl⟩ => res_cast (hpick hp₁ hp₂) (by simp [Multiset.singleton_add]) rfl))
    (by simp [Multiset.singleton_add]) rfl

/-- Height-preserving invertibility of $\lor^\bullet$ (left premise). -/
theorem calcDerivLe_inv_blor_left (m : CalcMode) {h : ℕ} {Γ : Sequent P} {φ ψ : Formula P}
    (hd : CalcDerivLe m h (Γ.addInpForm (φ.or ψ))) : CalcDerivLe m h (Γ.addInpForm φ) :=
  inv_blor_aux m (fun {k₁ k₂ _} hp₁ _ ↦ dl_mk (Nat.le_max_left k₁ k₂) hp₁) hd
/-- Height-preserving invertibility of $\lor^\bullet$ (right premise). -/
theorem calcDerivLe_inv_blor_right (m : CalcMode) {h : ℕ} {Γ : Sequent P} {φ ψ : Formula P}
    (hd : CalcDerivLe m h (Γ.addInpForm (φ.or ψ))) : CalcDerivLe m h (Γ.addInpForm ψ) :=
  inv_blor_aux m (fun {k₁ k₂ _} _ hp₂ ↦ dl_mk (Nat.le_max_right k₁ k₂) hp₂) hd
/-- Height-preserving invertibility of $\lor^\bullet$ (both premises). -/
theorem calcDerivLe_inv_blor (m : CalcMode) {h : ℕ} {Γ : Sequent P} {φ ψ : Formula P}
    (hd : CalcDerivLe m h (Γ.addInpForm (φ.or ψ))) :
    CalcDerivLe m h (Γ.addInpForm φ) ∧ CalcDerivLe m h (Γ.addInpForm ψ) :=
  ⟨calcDerivLe_inv_blor_left m hd, calcDerivLe_inv_blor_right m hd⟩

/-- Height-preserving invertibility of $\Box^\bullet$. -/
theorem calcDerivLe_inv_bbox (m : CalcMode) {h : ℕ} {Γ : Sequent P} {φ : Formula P}
    (hd : CalcDerivLe m h (Γ.addInpForm φ.box)) : CalcDerivLe m h (Γ.addInpBlock (.inp φ)) :=
  res_cast (inv_inpForm_aux m φ.box {.block (.inp φ)} hd (hBox := fun _ _ _ hθ hp ↦
    Formula.box.inj hθ ▸ dl_mk le_rfl (cd_cast hp (by simp [Multiset.singleton_add]) rfl)))
    (by simp [Multiset.singleton_add]) rfl

/-- Height-preserving invertibility of $\to^\bullet$ with respect to its right premise. -/
theorem calcDerivLe_inv_bimp_right (m : CalcMode) {h : ℕ} {Γ : Sequent P} {φ ψ : Formula P}
    (hd : CalcDerivLe m h (Γ.addInpForm (φ.imp ψ))) : CalcDerivLe m h (Γ.addInpForm ψ) :=
  res_cast (inv_inpForm_aux m (φ.imp ψ) {.form ψ} hd (hImp := fun _ _ _ h₁ h₂ hθ _ hp₂ ↦
    match Formula.imp.inj hθ with
    | ⟨rfl, rfl⟩ => dl_mk ((Nat.le_max_right h₁ h₂).trans (Nat.le_succ _))
        (cd_cast hp₂ (by simp [Multiset.singleton_add]) rfl)))
    (by simp [Multiset.singleton_add]) rfl

private theorem inv_outForm_aux (m : CalcMode) (θ : Formula P) (A : InputContext P)
    (out₁ : OutputPart P) {h : ℕ} {Λ : InputContext P} (hd : CalcDerivLe m h ⟨Λ, .form θ⟩)
    (hBimpCtx : ∀ (Λ₀ : InputContext P) k₁ (φ₀ ψ₀ : Formula P),
      CalcDeriv m k₁ ⟨(.form (φ₀.imp ψ₀)) ::ₘ Λ₀, .form φ₀⟩ → CalcDerivLe m k₁
        ⟨(.form (φ₀.imp ψ₀)) ::ₘ ((⟨A + Λ₀, out₁⟩ : Sequent P).ctxOp m).inputs, .form φ₀⟩)
    (hNV : ∀ p : P, θ ≠ .var p := by simp) (hNO : ∀ φ₀ ψ₀ : Formula P, θ ≠ φ₀.or ψ₀ := by simp)
    (hNB : ∀ φ₀ : Formula P, θ ≠ φ₀.box := by simp)
    (hWland : ∀ (Λ₀ : InputContext P) (φ₀ ψ₀ : Formula P) k₁ k₂, θ = φ₀.and ψ₀ →
      CalcDeriv m k₁ ⟨Λ₀, .form φ₀⟩ → CalcDeriv m k₂ ⟨Λ₀, .form ψ₀⟩ →
      CalcDerivLe m (max k₁ k₂) ⟨A + Λ₀, out₁⟩ := by intro _ _ _ _ _ h _ _; cases h)
    (hWimp : ∀ (Λ₀ : InputContext P) (φ₀ ψ₀ : Formula P) k, θ = φ₀.imp ψ₀ →
      CalcDeriv m k ⟨(.form φ₀) ::ₘ Λ₀, .form ψ₀⟩ →
      CalcDerivLe m k ⟨A + Λ₀, out₁⟩ := by intro _ _ _ _ h _; cases h)
    (hWdiam : ∀ (Λ₀ : InputContext P) (φ₀ : Formula P) k, θ = φ₀.diam →
      CalcDeriv m k ⟨Λ₀, .block φ₀⟩ →
      CalcDerivLe m k ⟨A + Λ₀, out₁⟩ := by intro _ _ _ h _; cases h) :
    CalcDerivLe m h ⟨A + Λ, out₁⟩ := by
  induction h using Nat.strong_induction_on generalizing Λ with
  | ind h ih =>
    obtain ⟨_, hh', d⟩ := dl_un hd
    refine outputReplaceStep (replCtx_dl m) (.form θ) out₁ A Λ hh' rfl rfl
      (fun k hk {Ξ} d' ↦ ih k (by omega) (dl_mk le_rfl d'))
      (fun p h ↦ hNV p (OutputPart.form.inj h)) (fun ψ χ h ↦ hNO ψ χ (OutputPart.form.inj h))
      (fun ψ h ↦ hNB ψ (OutputPart.form.inj h))
      (fun {k₁ k₂ Λ₀ φ ψ} _ hin ho hp₁ hp₂ ↦
        (hin ▸ hWland Λ₀ φ ψ k₁ k₂ (OutputPart.form.inj ho) hp₁ hp₂).mono (by omega))
      (fun {k₁ Γ₀ φ ψ} hΓ₀ hp₁ ↦ hBimpCtx Γ₀.inputs k₁ φ ψ (cd_cast hp₁ (congrArg
        (Multiset.cons (InputElem.form (φ.imp ψ))) (by
          rcases Γ₀ with ⟨Ξ, _ | χ | χ⟩ <;> [cases m <;> rfl; cases m <;> rfl; cases hΓ₀])) rfl))
      (fun {k Λ₀ φ ψ} _ hin ho hp ↦
        (hin ▸ hWimp Λ₀ φ ψ k (OutputPart.form.inj ho) hp).mono (by omega))
      (fun {k Λ₀ φ} _ hin ho hp ↦ (hin ▸ hWdiam Λ₀ φ k (OutputPart.form.inj ho) hp).mono (by omega))
      (by simp) d
private theorem inv_wland_aux (m : CalcMode) {h : ℕ} {Λ : InputContext P} {φ ψ χ : Formula P}
    (hpick : ∀ {k₁ k₂ : ℕ} {Λ₀ : InputContext P}, CalcDeriv m k₁ ⟨Λ₀, .form φ⟩ →
      CalcDeriv m k₂ ⟨Λ₀, .form ψ⟩ → CalcDerivLe m (max k₁ k₂) ⟨Λ₀, .form χ⟩)
    (hd : CalcDerivLe m h ⟨Λ, .form (φ.and ψ)⟩) : CalcDerivLe m h ⟨Λ, .form χ⟩ :=
  res_cast (inv_outForm_aux m (φ.and ψ) 0 (.form χ) hd
    (fun _ _ _ _ d ↦ dl_mk le_rfl (cd_cast d (by cases m <;> simp) rfl))
    (hWland := fun _ _ _ _ _ hθ hp₁ hp₂ ↦ match Formula.and.inj hθ with
      | ⟨rfl, rfl⟩ => res_cast (hpick hp₁ hp₂) (Multiset.zero_add _).symm rfl)) (by simp) rfl

/-- Height-preserving invertibility of $\land^\circ$ (left premise). -/
theorem calcDerivLe_inv_wland_left (m : CalcMode) {h : ℕ} {Λ : InputContext P} {φ ψ : Formula P}
    (hd : CalcDerivLe m h ⟨Λ, .form (φ.and ψ)⟩) : CalcDerivLe m h ⟨Λ, .form φ⟩ :=
  inv_wland_aux m (fun {k₁ k₂ _} hp₁ _ ↦ dl_mk (Nat.le_max_left k₁ k₂) hp₁) hd
/-- Height-preserving invertibility of $\land^\circ$ (right premise). -/
theorem calcDerivLe_inv_wland_right (m : CalcMode) {h : ℕ} {Λ : InputContext P}
    {φ ψ : Formula P} (hd : CalcDerivLe m h ⟨Λ, .form (φ.and ψ)⟩) :
    CalcDerivLe m h ⟨Λ, .form ψ⟩ :=
  inv_wland_aux m (fun {k₁ k₂ _} _ hp₂ ↦ dl_mk (Nat.le_max_right k₁ k₂) hp₂) hd
/-- Height-preserving invertibility of $\land^\circ$ (both premises). -/
theorem calcDerivLe_inv_wland (m : CalcMode) {h : ℕ} {Λ : InputContext P} {φ ψ : Formula P}
    (hd : CalcDerivLe m h ⟨Λ, .form (φ.and ψ)⟩) :
    CalcDerivLe m h ⟨Λ, .form φ⟩ ∧ CalcDerivLe m h ⟨Λ, .form ψ⟩ :=
  ⟨calcDerivLe_inv_wland_left m hd, calcDerivLe_inv_wland_right m hd⟩

/-- Height-preserving invertibility of $\to^\circ$. -/
theorem calcDerivLe_inv_wimp (m : CalcMode) {h : ℕ} {Λ : InputContext P} {φ ψ : Formula P}
    (hd : CalcDerivLe m h ⟨Λ, .form (φ.imp ψ)⟩) : CalcDerivLe m h ⟨(.form φ) ::ₘ Λ, .form ψ⟩ :=
  res_cast (inv_outForm_aux m (φ.imp ψ) {.form φ} (.form ψ) hd (fun Λ₀ k₁ _ _ d ↦ dl_mk le_rfl
    (cd_cast (calcDeriv_bwk m (.form φ) d) (by
      rw [show ((⟨{.form φ} + Λ₀, .form ψ⟩ : Sequent P).ctxOp m).inputs = (.form φ) ::ₘ Λ₀ by
        cases m <;> simp [Multiset.singleton_add], Sequent.addInput_inputs, Multiset.cons_swap])
      rfl)) (hWimp := fun _ _ _ _ hθ hp ↦ match Formula.imp.inj hθ with
    | ⟨rfl, rfl⟩ => dl_mk le_rfl (cd_cast hp (by simp [Multiset.singleton_add]) rfl)))
    (by simp [Multiset.singleton_add]) rfl

/-- Height-preserving invertibility of $\Diamond^\circ$. -/
theorem calcDerivLe_inv_wdiam (m : CalcMode) {h : ℕ} {Λ : InputContext P} {φ : Formula P}
    (hd : CalcDerivLe m h ⟨Λ, .form φ.diam⟩) : CalcDerivLe m h ⟨Λ, .block φ⟩ :=
  res_cast (inv_outForm_aux m φ.diam 0 (.block φ) hd (fun _ _ _ _ d ↦ by cases m with
    | cwm => exact dl_mk le_rfl (cd_cast d (by simp) rfl)
    | cim => exact dl_mk le_rfl (cd_cast (calcDeriv_bwk .cim (.block .empty) d)
        (by simp [Multiset.cons_swap]) rfl))
    (hWdiam := fun _ _ _ hθ hp ↦ Formula.diam.inj hθ ▸ dl_mk le_rfl (cd_cast hp (by simp) rfl)))
    (by simp) rfl

/-- Rule $\lor^\circ$ is not invertible in $\mathcal{C}_{\mathsf{IM}}$ on
$\theta^\bullet, \theta^\circ$ for $\theta = \Box\top \lor \Diamond\top$. -/
theorem cimProves_wlor_counterexample :
    let θ : Formula P := Formula.top.box.or Formula.top.diam
    CIMProves ⟨{.form θ}, .form θ⟩ ∧
      ¬ CIMProves ⟨{.form θ}, .form Formula.top.box⟩ ∧
      ¬ CIMProves ⟨{.form θ}, .form Formula.top.diam⟩ := by
  dsimp only
  have hsound : ∀ {ψ : Formula P} (M : ConstructiveNbhModel P Unit), M.frame.IsContinual →
      CIMProves ⟨{.form (Formula.top.box.or Formula.top.diam)}, .form ψ⟩ →
        Forces M () ((Formula.top.box.or Formula.top.diam).imp ψ) := fun M hC h ↦ by
    have hs := cimProves_sound h
    rw [Sequent.fint_def, Sequent.inputsFint_def, Multiset.map_singleton, InputElem.fint_form,
      Formula.multisetBigAnd_singleton, OutputPart.fint_form] at hs
    have hi := (imProves_def _).mpr (HilbertProv.imp_trans
      (HilbertProv.and_intro_imp (HilbertProv.imp_refl _) (HilbertProv.imp_top _))
      ((imProves_def _).mp hs))
    exact (frameValidates_iff M.frame _).mp (imExtProves_sound_of_frameConds
      ⟨hC, False.elim, False.elim, False.elim, False.elim, False.elim⟩
      ((imExtProves_empty_iff _).mpr hi)) M.val ()
  refine ⟨cimProves_gen_ax 0 _, fun hBox ↦ ?_, fun hDiam ↦ ?_⟩
  · let M : ConstructiveNbhModel P Unit := ⟨⟨fun _ ↦ ∅⟩, fun _ ↦ ⊥⟩
    have hval := hsound M ((isContinual_iff _).mpr fun _ _ ⟨_, h⟩ _ ↦ False.elim h) hBox
    obtain ⟨_, ha, _⟩ := (forces_box M () _).mp ((forces_imp M () _ _).mp hval le_rfl
      ((forces_or M () _ _).mpr (Or.inr ((forces_diam M () _).mpr fun _ _ _ ha ↦ False.elim ha))))
      le_rfl
    exact ha
  · let M : ConstructiveNbhModel P Unit := ⟨⟨fun _ ↦ {∅}⟩, fun _ ↦ ⊥⟩
    have hval := hsound M ((isContinual_iff _).mpr fun _ _ _ _ ↦ ⟨∅, rfl⟩) hDiam
    obtain ⟨_, hu, _⟩ := (forces_diam M () _).mp ((forces_imp M () _ _).mp hval le_rfl
      ((forces_or M () _ _).mpr (Or.inl ((forces_box M () _).mpr
        fun _ _ ↦ ⟨∅, rfl, fun _ h ↦ False.elim h⟩)))) le_rfl ∅ rfl
    exact hu

end Invertibility

/-! ### Contraction (`bctr`) and Empty-Block Elimination (`elim`, Proposition 3.11) -/

section ContractionAndElim
variable {P : Type u}

private theorem ms_pair_eq {α : Type*} (a b : α) (s : Multiset α) :
    (a ::ₘ b ::ₘ s) = {a, b} + s := by
  simp [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

/-- Height-preserving admissibility of input contraction `bctr`. -/
theorem calcDerivLe_bctr (m : CalcMode) :
    ∀ {h : ℕ} {Γ : Sequent P} (x : InputElem P),
      CalcDerivLe m h ((Γ.addInput x).addInput x) → CalcDerivLe m h (Γ.addInput x) := by
  intro h; induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro Γ x hd; obtain ⟨_, hh', d⟩ := dl_un hd
    have h1 : {x} + Γ.inputs = (Γ.addInput x).inputs := Multiset.singleton_add _ _
    have hm2 : ∀ {y : InputElem P}, y ∈ ({x, x} : InputContext P) → x = y := fun hm ↦
      (Multiset.mem_cons.mp hm).elim Eq.symm fun h ↦ (Multiset.mem_singleton.mp h).symm
    refine res_cast (inputReplaceStep (replCtx_dl m) (hasQProp_true m) {x, x} {x} Γ.inputs
      Γ.output hh' trivial
      (fun k hk {v out'} _ d' ↦ res_cast (ih k (by omega) x (Γ := ⟨v, out'⟩) (dl_mk le_rfl
        (cd_cast d' (ms_pair_eq x x v).symm rfl))) (Multiset.singleton_add _ _) rfl)
      (fun hm ↦ (hm2 hm).symm ▸ dl_mk (Nat.zero_le h) (cd_bot (by simp)))
      (fun p hm ho ↦ (hm2 hm).symm ▸ dl_mk (Nat.zero_le h) (cd_var p (by simp) ho))
      (fun {k Γ₀ φ ψ} _ hm hin hout hp ↦ by
        obtain rfl := hm2 hm; have hΓ₀ := ms_eq_of_pair_add hin
        have hinv := calcDerivLe_inv_bland m (φ := φ) (ψ := ψ)
          (Γ := (Γ.addInpForm φ).addInpForm ψ) (dl_mk le_rfl (cd_cast hp (by
            simp only [Sequent.addInpForm_inputs, ← hΓ₀]; exact (ms_swap2 _ _ _ _).symm)
            hout.symm))
        have hc1 := ih k (by omega) (.form φ) (Γ := (Γ.addInpForm ψ).addInpForm ψ) (res_cast hinv
          ((Multiset.cons_swap _ _ _).trans (congrArg _ (ms_swap2 _ _ _ _).symm)) rfl)
        have hc2 := ih k (by omega) (.form ψ) (Γ := Γ.addInpForm φ)
          (res_cast hc1 (ms_swap2 _ _ _ _) rfl)
        exact res_cast ((replCtx_dl m).mono (by omega) ((replCtx_dl m).bland (u := Γ.inputs) hc2))
          h1.symm rfl)
      (fun {k₁ k₂ Γ₀ φ ψ} _ hm hin hout hp₁ hp₂ ↦ by
        obtain rfl := hm2 hm; have hΓ₀ := ms_eq_of_pair_add hin
        have hr₁ := ih k₁ (by omega) (.form φ) (Γ := Γ) (calcDerivLe_inv_blor_left m (φ := φ)
          (ψ := ψ) (dl_mk le_rfl (cd_cast hp₁ (by simp [← hΓ₀, Multiset.cons_swap]) hout.symm)))
        have hr₂ := ih k₂ (by omega) (.form ψ) (Γ := Γ) (calcDerivLe_inv_blor_right m (φ := φ)
          (ψ := ψ) (dl_mk le_rfl (cd_cast hp₂ (by simp [← hΓ₀, Multiset.cons_swap]) hout.symm)))
        exact res_cast ((replCtx_dl m).mono (by omega) ((replCtx_dl m).blor hr₁ hr₂)) h1.symm rfl)
      (fun {k₁ k₂ Γ₀ φ ψ} _ hm hin hout hp₁ hp₂ ↦ by
        obtain rfl := hm2 hm
        have hΓ₀ : Γ₀ = Γ.addInpForm (φ.imp ψ) := Sequent.ext (ms_eq_of_pair_add hin).symm hout.symm
        have hr₁ := ih k₁ (by omega) (.form (φ.imp ψ)) (Γ := ⟨(Γ.ctxOp m).inputs, .form φ⟩)
          (dl_mk le_rfl (cd_cast hp₁ (by
            rw [hΓ₀]; exact congrArg (Multiset.cons _) ((congrArg Sequent.inputs
              (Sequent.ctxOp_addInput m _ Γ)).trans (Sequent.addInput_inputs _ _))) rfl))
        have hr₂ := ih k₂ (by omega) (.form ψ) (Γ := Γ) (calcDerivLe_inv_bimp_right m (φ := φ)
          (ψ := ψ) (dl_mk le_rfl (cd_cast hp₂ (by simp [hΓ₀, Multiset.cons_swap]) hout.symm)))
        exact res_cast ((replCtx_dl m).mono (by omega) ((replCtx_dl m).bimp hr₁ hr₂)) h1.symm rfl)
      (fun {k Γ₀ φ} _ hm hin hout hp ↦ by
        obtain rfl := hm2 hm; have hΓ₀ := ms_eq_of_pair_add hin
        have hr := ih k (by omega) (.block (.inp φ)) (Γ := Γ) (calcDerivLe_inv_bbox m (φ := φ)
          (dl_mk le_rfl (cd_cast hp (by simp [← hΓ₀, Multiset.cons_swap]) hout.symm)))
        exact res_cast ((replCtx_dl m).mono (by omega) ((replCtx_dl m).bbox hr)) h1.symm rfl)
      (fun {k _ B _} hle hm _ hout hp ↦ (hm2 hm).symm ▸ dl_mk hle
        (cd_cast (.wbox Γ.inputs B hp) (Multiset.singleton_add _ _).symm hout.symm))
      (fun {k _ _ φ D} hle hm hin hout hAdd hp ↦ by
        obtain rfl := hm2 hm; have hΩ := (ms_eq_of_pair_add hin).symm; cases hAdd with
        | inp _ B =>
          rw [Sequent.addInpBlock_inputs] at hΩ
          obtain ⟨u, _, hΓ⟩ := ms_ne_add (by simp : (.form φ.diam : InputElem P) ∉ {.block B})
            (by simpa [Multiset.singleton_add] using hΩ)
          exact dl_mk hle (cd_cast (.bdiam (.inp ⟨u, Γ.output⟩ B) hp) (by
            simp only [Sequent.addInpForm_inputs, Sequent.addInpBlock_inputs, hΓ,
              Multiset.singleton_add]) rfl)
        | out _ θ => exact dl_mk hle (cd_cast (.bdiam (.out Γ.inputs θ) hp)
            (by simp [Multiset.singleton_add]) hout.symm))
      (fun {k _ B _ v} hle _ hu hB _ _ hp ↦ by
        obtain rfl := hm2 hB
        exact dl_mk hle (cd_cast (.bdiam (.inp ⟨v, Γ.output⟩ B) hp) (by
          simp only [Sequent.addInpForm_inputs, Sequent.addInpBlock_inputs, hu,
            Multiset.singleton_add]; exact Multiset.cons_swap _ _ _) rfl))
      (cd_cast d (by simp only [Sequent.addInput_inputs]; exact ms_pair_eq x x Γ.inputs)
        rfl)) h1 rfl

/-- Height-preserving admissibility of contracting a duplicated input context `Λ`. -/
theorem calcDerivLe_bctr_inputs (m : CalcMode) {h : ℕ} (Λ : InputContext P) :
    ∀ (Γ : Sequent P), CalcDerivLe m h ((Γ.prependInputs Λ).prependInputs Λ) →
      CalcDerivLe m h (Γ.prependInputs Λ) := by
  intro Γ hd; induction Λ using Multiset.induction_on generalizing Γ with
  | empty => simpa using hd
  | cons x Λ ih =>
    have hc := calcDerivLe_bctr m x (Γ := ⟨Λ + (Λ + Γ.inputs), Γ.output⟩)
      (res_cast hd (by simp [Multiset.add_cons, Multiset.cons_add]) rfl)
    exact res_cast (ih (Γ.addInput x) (res_cast hc (by simp [Multiset.add_cons]) rfl))
      (by simp [Multiset.add_cons, Multiset.cons_add]) rfl

private theorem hasBlock_of_form_out {Λ : InputContext P} {φ ψ : Formula P}
    (h : (⟨Λ, .form φ⟩ : Sequent P).HasBlock) : (⟨Λ, .form ψ⟩ : Sequent P).HasBlock := by
  rw [Sequent.hasBlock_iff] at h ⊢
  rcases h with ⟨B, hB⟩ | ⟨_, ho⟩ <;> [exact Or.inl ⟨B, hB⟩; cases ho]
private theorem hasQProp_hasBlock : HasQProp (P := P) .cim Sequent.HasBlock where
  bland h := by simpa [Multiset.singleton_add] using hasBlock_cons_form h {.form _, .form _}
  wland h := ⟨hasBlock_of_form_out h, hasBlock_of_form_out h⟩
  blor h := ⟨by simpa [Multiset.singleton_add] using hasBlock_cons_form h {.form _},
    by simpa [Multiset.singleton_add] using hasBlock_cons_form h {.form _}⟩
  wlor h := ⟨hasBlock_of_form_out h, hasBlock_of_form_out h⟩
  bimp {v out _ _} h := by
    refine ⟨?_, by simpa [Multiset.singleton_add] using hasBlock_cons_form h {.form _}⟩
    rw [Sequent.hasBlock_iff] at h ⊢; rcases h with ⟨B, hB⟩ | ⟨_, ho⟩
    · exact Or.inl ⟨B, Multiset.mem_cons_of_mem <| (Multiset.mem_cons.mp hB).elim nofun
        fun hm ↦ by rcases out with _ | θ | θ <;> simp [hm]⟩
    · exact Or.inl ⟨.empty, Multiset.mem_cons_of_mem (by subst ho; simp)⟩
  wimp h := by rw [Sequent.hasBlock_iff] at h ⊢; rcases h with ⟨B, hB⟩ | ⟨_, ho⟩ <;>
    [exact Or.inl ⟨B, Multiset.mem_cons_of_mem hB⟩; cases ho]
  bbox := (Sequent.hasBlock_iff _).mpr (Or.inl ⟨_, Multiset.mem_cons_self _ _⟩)
  wdiam := (Sequent.hasBlock_iff _).mpr (Or.inr ⟨_, rfl⟩)

/-- Height-preserving admissibility of empty-block elimination `elim` in $\mathcal{C}_{\mathsf{IM}}$
whenever `Γ` already contains a block (`Γ.HasBlock`). -/
theorem cimDerivLe_elim :
    ∀ {h : ℕ} {Γ : Sequent P}, Γ.HasBlock →
      CIMDerivLe h (Γ.addInpBlock .empty) → CIMDerivLe h Γ := by
  intro h; induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro Γ hBlk hd; obtain ⟨_, hh', d⟩ := dl_un hd
    refine res_cast (inputReplaceStep_blk (replCtx_dl .cim) hasQProp_hasBlock .empty 0
      Γ.inputs Γ.output hh' hBlk
      (fun k hk {v out'} hQv d' ↦ res_cast (ih k (by omega) hQv
        (dl_mk le_rfl (cd_cast d' (Multiset.singleton_add _ _) rfl)))
        (Multiset.zero_add _).symm rfl)
      (fun {k φ} _ hout hp ↦ by
        rcases (Sequent.hasBlock_iff _).mp hBlk with ⟨B₀, hB₀⟩ | ⟨_, hOut⟩
        · obtain ⟨Ξ, hΞ⟩ := Multiset.exists_cons_of_mem hB₀
          have d' : CIMDeriv k ⟨B₀.toInputs, .form φ⟩ := by
            cases B₀ with | empty => exact hp | inp ψ => exact calcDeriv_bwk .cim (.form ψ) hp
          exact dl_mk (by omega) (cd_cast (.wbox Ξ B₀ d')
            (by rw [Multiset.zero_add, ← hΞ]) hout.symm)
        · cases hout.symm.trans hOut)
      (fun {k φ v} _ hu hp ↦ by
        have hBlk' : (⟨v, Γ.output⟩ : Sequent P).HasBlock := by
          rcases Γ with ⟨Λ, out⟩; subst hu; simpa using hasBlock_cons_form hBlk 0
        rcases (Sequent.hasBlock_iff _).mp hBlk' with ⟨B₀, hB₀⟩ | ⟨χ, hOut⟩
        · obtain ⟨Ξ, hΞ⟩ := Multiset.exists_cons_of_mem hB₀
          have d' : CIMDeriv k (B₀.toBlock.innerSequent.addInpForm φ) := by cases B₀ with
            | empty => exact hp
            | inp ψ => exact cd_cast (calcDeriv_bwk .cim (.form ψ) hp) (by
                simp only [Block.innerSequent_inp, Sequent.addInpForm_inputs,
                  Sequent.addInput_inputs, InputBlock.toBlock_inp]
                exact Multiset.cons_swap _ _ _) rfl
          exact dl_mk (by omega) (cd_cast (.bdiam (.inp ⟨Ξ, Γ.output⟩ B₀) d') (by
            dsimp only at hΞ ⊢; rw [Multiset.zero_add, hu, Sequent.addInpForm_inputs,
              Sequent.addInpBlock_inputs, hΞ, Multiset.cons_swap]) rfl)
        · obtain ⟨_, _, d'⟩ := dl_un (calcDerivLe_wwk .cim (.form χ) (dl_mk le_rfl hp))
          exact dl_mk (by omega) (cd_cast (.bdiam (.out v χ) d') (by simp [hu]) hOut.symm))
      (cd_cast d (by simp [Multiset.singleton_add]) rfl)) (Multiset.zero_add _) rfl

end ContractionAndElim

/-! ### Cut Elimination (Theorem 3.12) -/

section CutElimination
variable {P : Type u}

/-- Admissibility of `cut` at cut-formula complexity `c` and cut height `h`. -/
def CutAdmissibleAt (m : CalcMode) (c h : ℕ) : Prop :=
  ∀ {P : Type u} (φ : Formula P) (Λ : InputContext P) (Δ : Sequent P) (h₁ h₂ : ℕ),
    φ.complexity = c → h₁ + h₂ = h →
      CalcDeriv m h₁ ⟨Λ, .form φ⟩ → CalcDeriv m h₂ (Δ.addInpForm φ) →
        CalcProves m (Δ.prependInputs Λ)
/-- Definitional expansion of `CutAdmissibleAt`. -/
theorem cutAdmissibleAt_def (m : CalcMode) (c h : ℕ) :
    CutAdmissibleAt.{u} m c h ↔
      ∀ {P : Type u} (φ : Formula P) (Λ : InputContext P) (Δ : Sequent P) (h₁ h₂ : ℕ),
        φ.complexity = c → h₁ + h₂ = h → CalcDeriv m h₁ ⟨Λ, .form φ⟩ →
          CalcDeriv m h₂ (Δ.addInpForm φ) → CalcProves m (Δ.prependInputs Λ) := by rfl

/-- Admissibility of block substitutions `bsub` and `wsub` at subs-formula complexity `c`. -/
def SubAdmissibleAt (m : CalcMode) (c : ℕ) : Prop :=
  (∀ {P : Type u} (φ : Formula P) (B : InputBlock P) (Δ : Sequent P),
    φ.complexity = c → CalcProves m ⟨B.toInputs, .form φ⟩ →
      CalcProves m (Δ.addInpBlock (.inp φ)) → CalcProves m (Δ.addInpBlock B)) ∧
  (∀ {P : Type u} (φ : Formula P) (Λ : InputContext P) (D : Block P) (Ω : Sequent P),
    φ.complexity = c → AddBlock ⟨Λ, .none⟩ D Ω →
      CalcProves m ⟨Λ, .block φ⟩ → CalcProves m (D.innerSequent.addInpForm φ) → CalcProves m Ω)
/-- Definitional expansion of `SubAdmissibleAt`. -/
theorem subAdmissibleAt_def (m : CalcMode) (c : ℕ) :
    SubAdmissibleAt.{u} m c ↔
      (∀ {P : Type u} (φ : Formula P) (B : InputBlock P) (Δ : Sequent P),
        φ.complexity = c → CalcProves m ⟨B.toInputs, .form φ⟩ →
          CalcProves m (Δ.addInpBlock (.inp φ)) → CalcProves m (Δ.addInpBlock B)) ∧
      (∀ {P : Type u} (φ : Formula P) (Λ : InputContext P) (D : Block P) (Ω : Sequent P),
        φ.complexity = c → AddBlock ⟨Λ, .none⟩ D Ω → CalcProves m ⟨Λ, .block φ⟩ →
          CalcProves m (D.innerSequent.addInpForm φ) → CalcProves m Ω) := by rfl

/-- Base case of `cut` admissibility at cut height `0`. -/
theorem cutAdmissibleAt_zero_right (m : CalcMode) (c : ℕ) : CutAdmissibleAt.{u} m c 0 := by
  intro P φ Λ Δ h₁ h₂ _ hsum d₁ d₂
  obtain ⟨rfl, rfl⟩ : h₁ = 0 ∧ h₂ = 0 := by omega
  generalize hS₁ : (⟨Λ, .form φ⟩ : Sequent P) = S₁ at d₁
  generalize hS₂ : Δ.addInpForm φ = S₂ at d₂
  rcases Sequent.ext_iff.mp hS₁ with ⟨hin₁, hout₁⟩
  rcases Sequent.ext_iff.mp hS₂ with ⟨hin₂, hout₂⟩; dsimp only at hin₁ hout₁ hin₂ hout₂
  have houtΔ : Δ.output = S₂.output := (Sequent.addInpForm_output φ Δ).symm.trans hout₂
  have hmem {x : InputElem P} {Ξ} (hne : x ≠ .form φ) (h : (.form φ) ::ₘ Δ.inputs = x ::ₘ Ξ) :
      x ∈ (Δ.prependInputs Λ).inputs := Multiset.mem_add.mpr <| Or.inr <|
    (Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self x Ξ)).resolve_left hne
  cases d₂ with
  | bbot _ =>
    by_cases hφ : φ = .bot
    · subst hφ; cases d₁ <;> [exact cp_mk (cd_bot (by simp [hin₁])); cases hout₁]
    · exact cp_mk (cd_bot (hmem (fun he ↦ hφ (InputElem.form.inj he).symm) hin₂))
  | id _ p =>
    by_cases hφ : φ = .var p
    · subst hφ; cases d₁ with
      | bbot _ => exact cp_mk (cd_bot (by simp [hin₁]))
      | id _ _ =>
        cases Formula.var.inj (OutputPart.form.inj hout₁)
        exact cp_mk (cd_var p (by simp [hin₁]) houtΔ)
    · exact cp_mk (cd_var p (hmem (fun he ↦ hφ (InputElem.form.inj he).symm) hin₂) houtΔ)

private inductive LeftPrincipalForm {P : Type u} (m : CalcMode) (h₁ : ℕ) :
    Formula P → InputContext P → Prop where
  | var (p : P) Ξ : h₁ = 0 → LeftPrincipalForm m h₁ (.var p) ((.form (.var p)) ::ₘ Ξ)
  | and {k₁ k₂ : ℕ} (ψ χ : Formula P) (Λ : InputContext P) : h₁ = max k₁ k₂ + 1 →
      CalcDeriv m k₁ ⟨Λ, .form ψ⟩ → CalcDeriv m k₂ ⟨Λ, .form χ⟩ → LeftPrincipalForm m h₁ (ψ.and χ) Λ
  | or {k : ℕ} (ψ χ : Formula P) (Λ : InputContext P) : h₁ = k + 1 →
      (CalcDeriv m k ⟨Λ, .form ψ⟩ ∨ CalcDeriv m k ⟨Λ, .form χ⟩) → LeftPrincipalForm m h₁ (ψ.or χ) Λ
  | imp {k : ℕ} (ψ χ : Formula P) (Λ : InputContext P) : h₁ = k + 1 →
      CalcDeriv m k ⟨(.form ψ) ::ₘ Λ, .form χ⟩ → LeftPrincipalForm m h₁ (ψ.imp χ) Λ
  | box {k : ℕ} (ψ : Formula P) (B : InputBlock P) (Ξ : InputContext P) : h₁ = k + 1 →
      CalcDeriv m k ⟨B.toInputs, .form ψ⟩ → LeftPrincipalForm m h₁ ψ.box ((.block B) ::ₘ Ξ)
  | diam {k : ℕ} (ψ : Formula P) (Λ : InputContext P) : h₁ = k + 1 →
      CalcDeriv m k ⟨Λ, .block ψ⟩ → LeftPrincipalForm m h₁ ψ.diam Λ
private theorem cut_step_left {m : CalcMode} {φ : Formula P} {Λ : InputContext P}
    {Δ : Sequent P} {h₁ h₂ : ℕ}
    (hcut_lt : ∀ {k₁ k₂ : ℕ} {Λ' : InputContext P} {Δ' : Sequent P},
      k₁ + k₂ < h₁ + h₂ → CalcDeriv m k₁ ⟨Λ', .form φ⟩ → CalcDeriv m k₂ (Δ'.addInpForm φ) →
        CalcProves m (Δ'.prependInputs Λ'))
    (d₁ : CalcDeriv m h₁ ⟨Λ, .form φ⟩) (d₂ : CalcDeriv m h₂ (Δ.addInpForm φ)) :
    CalcProves m (Δ.prependInputs Λ) ∨ LeftPrincipalForm m h₁ φ Λ := by
  generalize hS₁ : (⟨Λ, .form φ⟩ : Sequent P) = S₁ at d₁
  rcases Sequent.ext_iff.mp hS₁ with ⟨hin₁, hout₁⟩; dsimp only at hin₁ hout₁
  cases d₁ with
  | bbot _ => exact Or.inl (cp_mk (cd_bot (by simp [Sequent.prependInputs_inputs, hin₁])))
  | id Λ₀ p => exact (OutputPart.form.inj hout₁).symm ▸ Or.inr (hin₁ ▸ .var p Λ₀ rfl)
  | @bland _ Γ₀ ψ χ hp =>
    exact Or.inl <| cp_cast (cp_bland (u := Γ₀.inputs + Δ.inputs) (φ := ψ) (ψ := χ)
      (cp_cast (hcut_lt (by omega) (cd_cast hp rfl hout₁.symm) d₂)
        (by simp only [Sequent.prependInputs_inputs, Sequent.addInpForm_inputs, Multiset.cons_add])
        rfl)) (by rw [hin₁, prep_form_left]) rfl
  | @wland _ _ _ ψ χ hp₁ hp₂ =>
    exact (OutputPart.form.inj hout₁).symm ▸
      Or.inr (.and ψ χ Λ rfl (cd_cast hp₁ hin₁.symm rfl) (cd_cast hp₂ hin₁.symm rfl))
  | @blor k₁ k₂ Γ₀ ψ χ hp₁ hp₂ =>
    exact Or.inl <| cp_cast (cp_blor (u := Γ₀.inputs + Δ.inputs)
      (cp_cast (hcut_lt (k₁ := k₁) (by omega) (cd_cast hp₁ rfl hout₁.symm) d₂)
        (prep_form_left ψ Γ₀ Δ) rfl) (cp_cast (hcut_lt (k₁ := k₂) (by omega)
        (cd_cast hp₂ rfl hout₁.symm) d₂) (prep_form_left χ Γ₀ Δ) rfl))
      (by rw [hin₁, prep_form_left]) rfl
  | @wlorL _ _ ψ χ hp =>
    exact (OutputPart.form.inj hout₁).symm ▸
      Or.inr (.or ψ χ Λ rfl (Or.inl (cd_cast hp hin₁.symm rfl)))
  | @wlorR _ _ ψ χ hp =>
    exact (OutputPart.form.inj hout₁).symm ▸
      Or.inr (.or ψ χ Λ rfl (Or.inr (cd_cast hp hin₁.symm rfl)))
  | @bimp _ k₂ Γ₀ ψ χ hp₁ hp₂ =>
    have hctx : (Γ₀.ctxOp m).inputs = Γ₀.inputs := by
      cases m <;> rcases Γ₀ with ⟨Ξ, _ | θ | θ⟩ <;> [rfl; rfl; cases hout₁; rfl; rfl; cases hout₁]
    exact Or.inl (cp_cast (cp_bimp (u := Γ₀.inputs + Δ.inputs) (out := Δ.output) (φ := ψ) (ψ := χ)
      (cp_mk (cd_cast (calcDeriv_prependInputs m (Δ.ctxOp m).inputs (cd_cast hp₁ (by rw [hctx])
        rfl)) (by rw [Sequent.prependInputs_inputs, ctxOp_add_inputs, hctx, Multiset.add_cons,
        Multiset.add_comm]) rfl)) (cp_cast (hcut_lt (k₁ := k₂) (by omega)
        (cd_cast hp₂ rfl hout₁.symm) d₂) (prep_form_left χ Γ₀ Δ) rfl))
      (by rw [hin₁, prep_form_left]) rfl)
  | @wimp _ _ ψ χ hp =>
    exact (OutputPart.form.inj hout₁).symm ▸ Or.inr (.imp ψ χ Λ rfl (cd_cast hp (by rw [hin₁]) rfl))
  | @bbox k Γ₀ ψ hp =>
    exact Or.inl <| cp_cast (cp_bbox (u := Γ₀.inputs + Δ.inputs) (φ := ψ)
      (cp_cast (hcut_lt (k₁ := k) (by omega) (cd_cast hp rfl hout₁.symm) d₂)
        (by simp only [Sequent.prependInputs_inputs, Sequent.addInpBlock_inputs, Multiset.cons_add])
        rfl)) (by rw [hin₁, prep_form_left]) rfl
  | @wbox _ Λ₀ B ψ hp => exact (OutputPart.form.inj hout₁).symm ▸ Or.inr (hin₁ ▸ .box ψ B Λ₀ rfl hp)
  | @bdiam _ Γ₀ _ _ _ hAdd hp => cases hAdd with
    | inp _ B =>
      exact Or.inl <| cp_mk <| cd_cast
        (.bdiam ((AddBlock.inp ⟨Γ₀.inputs, Δ.output⟩ B).prependInputs Δ.inputs) hp)
        (by rw [hin₁, prep_form_left]; simp only [Sequent.addInpForm_inputs,
          Sequent.addInpBlock_inputs, Sequent.prependInputs_inputs]; ac_rfl) rfl
    | out _ _ => cases hout₁
  | @wdiam _ _ ψ hp =>
    exact (OutputPart.form.inj hout₁).symm ▸ Or.inr (.diam ψ Λ rfl (cd_cast hp hin₁.symm rfl))

/-- Base case of `cut` admissibility at cut-formula complexity `0` for all heights `h`. -/
theorem cutAdmissibleAt_complexity_zero (m : CalcMode) :
    ∀ h : ℕ, CutAdmissibleAt.{u} m 0 h := by
  intro h; induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro P φ Λ Δ h₁ h₂ hc hsum d₁ d₂
    rcases cut_step_left (fun hlt d₁' d₂' ↦ ih _ (hsum ▸ hlt) _ _ _ _ _ hc rfl d₁' d₂') d₁ d₂
      with hRes | hOutP
    · exact hRes
    · have hf : ∀ {θ : Formula P}, .form θ ∈ ({.form φ} : InputContext P) → φ = θ :=
        fun hm ↦ InputElem.form.inj (Multiset.mem_singleton.mp hm).symm
      refine cp_cast (inputReplaceStep (h := h₂) (h' := h₂) (Res := fun _ Γ ↦ CalcProves m Γ)
          (replCtx_cp m) (hasQProp_true m) {.form φ} Λ Δ.inputs Δ.output le_rfl trivial
        (fun k hk {v out'} _ d' ↦ cp_cast (ih (h₁ + k) (by omega) φ Λ ⟨v, out'⟩ h₁ k hc rfl d₁
          (cd_cast d' (Multiset.singleton_add (.form φ) v) rfl))
          (Sequent.prependInputs_inputs Λ ⟨v, out'⟩) rfl)
        (fun hm ↦ by obtain rfl := hf hm; cases hOutP)
        (fun p hm ho ↦ by
          obtain rfl := hf hm; cases hOutP with | var => exact cp_mk (cd_var p (by simp) ho))
        (fun _ hm ↦ by obtain rfl := hf hm; simp at hc)
        (fun _ hm ↦ by obtain rfl := hf hm; simp at hc)
        (fun _ hm ↦ by obtain rfl := hf hm; simp at hc)
        (fun _ hm ↦ by obtain rfl := hf hm; simp at hc)
        (by simp) (fun _ hm ↦ by obtain rfl := hf hm; simp at hc)
        (by simp) (cd_cast d₂ (by simp [Multiset.singleton_add]) rfl)) (by simp) rfl

private theorem bsub_of_cut (m : CalcMode) {c : ℕ} (hCut : ∀ h : ℕ, CutAdmissibleAt.{u} m c h) :
    ∀ {P : Type u} (φ : Formula P) (B : InputBlock P) (Δ : Sequent P),
      φ.complexity = c → CalcProves m ⟨B.toInputs, .form φ⟩ →
        CalcProves m (Δ.addInpBlock (.inp φ)) → CalcProves m (Δ.addInpBlock B) := by
  intro P φ B Δ hc h₁ h₂
  obtain ⟨k₁, d₁⟩ := cp_un h₁; obtain ⟨h₂', d₂⟩ := cp_un h₂; clear h₂
  induction h₂' using Nat.strong_induction_on generalizing Δ with
  | ind h₂' ih =>
    have hB : {.block B} + Δ.inputs = (Δ.addInpBlock B).inputs := Multiset.singleton_add _ _
    refine cp_cast (inputReplaceStep_blk (h := h₂') (h' := h₂')
        (Res := fun _ Γ ↦ CalcProves m Γ) (replCtx_cp m) (hasQProp_true m) (.inp φ) {.block B}
        Δ.inputs Δ.output le_rfl trivial
      (fun k hk {v out'} _ d' ↦ cp_cast (ih k (by omega) ⟨v, out'⟩ (cd_cast d'
        (Multiset.singleton_add (.block (.inp φ)) v) rfl)) (by simp [Multiset.singleton_add]) rfl)
      (fun {k ψ} _ hout hp ↦ let ⟨_, dk⟩ := cp_un (hCut (k₁ + k) φ B.toInputs ⟨0, .form ψ⟩
          k₁ k hc rfl d₁ (cd_cast hp (by simp) rfl))
        cp_mk (cd_cast (.wbox Δ.inputs B (cd_cast dk (by simp) rfl)) hB.symm hout.symm))
      (fun {k ψ v} _ hu hp ↦ let ⟨_, dk⟩ := cp_un (hCut (k₁ + k) φ B.toInputs
          ⟨{.form ψ}, .none⟩ k₁ k hc rfl d₁ (cd_cast hp (by
            simp only [InputBlock.toBlock_inp, Block.innerSequent_inp, Sequent.addInpForm_inputs]
            exact Multiset.cons_swap _ _ _) rfl))
        cp_mk (cd_cast (.bdiam (φ := ψ) (.inp ⟨v, Δ.output⟩ B) (cd_cast dk (by
          simp only [Sequent.prependInputs_inputs, Block.innerSequent_toBlock,
            Sequent.addInpForm_inputs, ← Multiset.singleton_add]; ac_rfl) (by simp))) (by
            rw [Sequent.addInpForm_inputs, Sequent.addInpBlock_inputs, hu, Multiset.singleton_add]
            exact Multiset.cons_swap _ _ _) rfl))
      (cd_cast d₂ (by simp [Multiset.singleton_add]) rfl)) hB rfl
private theorem wsub_step_bimp {m : CalcMode} {φ ψ χ : Formula P} {D : Block P} {Γ₀ : Sequent P}
    {k₁' : ℕ} (hout : OutputPart.block φ = Γ₀.output)
    (hp₁ : CalcDeriv m k₁' ⟨(.form (ψ.imp χ)) ::ₘ (Γ₀.ctxOp m).inputs, .form ψ⟩) :
    CalcProves m ⟨(.form (ψ.imp χ)) ::ₘ ((D.addToInputs Γ₀.inputs).ctxOp m).inputs, .form ψ⟩ := by
  have hctx_cim : (Γ₀.ctxOp .cim).inputs = (.block .empty) ::ₘ Γ₀.inputs := by
    rcases Γ₀ with ⟨Ξ, _ | θ | θ⟩ <;> [cases hout; cases hout; rfl]
  cases m with
  | cwm => exact cp_mk (cd_cast (calcDeriv_prependInputs .cwm D.addPrefix hp₁) (by
      simp only [Sequent.prependInputs_inputs, Block.addToInputs, Sequent.ctxOp_cwm,
        Sequent.thin_inputs, ← Multiset.singleton_add]; ac_rfl) rfl)
  | cim => cases D with
    | empty | out _ => exact cp_mk (cd_cast hp₁ (by rw [hctx_cim]; simp
        [Block.addToInputs, Block.addPrefix, Block.addOut, Multiset.singleton_add]) rfl)
    | inp α => exact (cimDerivLe_elim
        (Γ := ⟨(.form (ψ.imp χ)) ::ₘ (.block (.inp α)) ::ₘ Γ₀.inputs, .form ψ⟩)
        ((Sequent.hasBlock_iff _).mpr (Or.inl ⟨.inp α, by simp⟩))
        (dl_mk le_rfl (cd_cast (calcDeriv_bwk .cim (.block (.inp α)) hp₁) (by
          simp only [Sequent.addInpBlock_inputs, Sequent.addInput_inputs, hctx_cim,
            ← Multiset.singleton_add]; ac_rfl) rfl))).toProves
private theorem wsub_of_cut (m : CalcMode) {c : ℕ} (hCut : ∀ h : ℕ, CutAdmissibleAt.{u} m c h) :
    ∀ {P : Type u} (φ : Formula P) (Λ : InputContext P) (D : Block P) (Ω : Sequent P),
      φ.complexity = c → AddBlock ⟨Λ, .none⟩ D Ω → CalcProves m ⟨Λ, .block φ⟩ →
        CalcProves m (D.innerSequent.addInpForm φ) → CalcProves m Ω := by
  intro P φ Λ D Ω hc hAdd h₁ h₂
  obtain ⟨h₁', d₁⟩ := cp_un h₁; obtain ⟨k₂, d₂⟩ := cp_un h₂; clear h₁
  induction h₁' using Nat.strong_induction_on generalizing Λ Ω with
  | ind h₁' ih =>
    obtain rfl := addBlock_none_iff.mp hAdd
    refine outputReplaceStep (h := h₁') (h' := h₁') (Res := fun _ Γ ↦ CalcProves m Γ)
      (replCtx_cp m) (.block φ) D.addOut D.addPrefix Λ le_rfl rfl rfl
      (fun k hk {Ξ} d' ↦ cp_cast (ih k (by omega) Ξ (D.addToInputs Ξ) (D.addToInputs_inputs Ξ) d')
        rfl rfl) (by simp) (by simp) (by simp) (by simp)
      (fun hΓ₀ hp₁ ↦ by simpa [Block.addToInputs] using wsub_step_bimp (D := D) hΓ₀.symm hp₁)
      (by simp) (by simp)
      (fun {k Λ₁ ψ θ} _ hin ho hp ↦ by
        obtain rfl : θ = φ := OutputPart.block.inj ho.symm
        obtain ⟨_, dk⟩ := cp_un (hCut (k + k₂) θ {.form ψ} D.innerSequent k k₂ hc rfl
          (cd_cast hp (by simp) rfl) d₂)
        exact cp_mk (cd_cast (.bdiam (D.addToInputs_inputs Λ₁) (cd_cast dk (by
          simp [Multiset.singleton_add]) rfl))
          (by simp [Block.addToInputs, hin, Multiset.add_cons]) rfl)) d₁

/-- Cut admissibility at complexity `c` implies `SubAdmissibleAt m c`. -/
theorem subAdmissibleAt_of_cut (m : CalcMode) {c : ℕ}
    (hCut : ∀ h : ℕ, CutAdmissibleAt.{u} m c h) : SubAdmissibleAt.{u} m c :=
  ⟨bsub_of_cut m hCut, wsub_of_cut m hCut⟩

private theorem ctxOp_elim_double (m : CalcMode) {k : ℕ} (Λ : InputContext P) (Δ : Sequent P)
    (d : CalcDeriv m k ⟨(Λ + (Δ.ctxOp m).inputs) + Λ + Δ.inputs, Δ.output⟩) :
    CalcDerivLe m k ⟨(Λ + Λ) + (Δ.inputs + Δ.inputs), Δ.output⟩ := by
  have hcast : ∀ {Ξ : InputContext P}, (Δ.ctxOp m).inputs = Ξ → Δ.inputs = Ξ →
      CalcDerivLe m k ⟨(Λ + Λ) + (Ξ + Ξ), Δ.output⟩ :=
    fun hc hd ↦ dl_mk le_rfl (cd_cast d (by rw [hc, hd]; ac_rfl) rfl)
  cases m with
  | cwm => exact hcast (by simp [Sequent.thin_inputs]) rfl
  | cim =>
    rcases Δ with ⟨Ξ, _ | θ | θ⟩
    · exact hcast rfl rfl
    · exact hcast rfl rfl
    · exact cimDerivLe_elim (Γ := ⟨(Λ + Λ) + (Ξ + Ξ), .block θ⟩)
        ((Sequent.hasBlock_iff _).mpr (Or.inr ⟨θ, rfl⟩)) (dl_mk le_rfl (cd_cast d (by
          simp only [Sequent.addInpBlock_inputs, Sequent.ctxOp_cim, Sequent.prune_mk_block,
            ← Multiset.singleton_add]; ac_rfl) rfl))
private theorem cut_step_imp_principal {m : CalcMode} {c h : ℕ}
    (hCut_lt : ∀ c' < c, ∀ h' : ℕ, CutAdmissibleAt.{u} m c' h')
    (hCut_h : ∀ h'' < h, CutAdmissibleAt.{u} m c h'')
    {φ : Formula P} {Λ : InputContext P} {Δ : Sequent P} {h₁ h₂ k₀ k₁ k₂ : ℕ}
    (hc : φ.complexity = c) (hsum : h₁ + h₂ = h) {ψ χ : Formula P} (hφ : φ = ψ.imp χ)
    (hk1 : k₁ < h₂) (d₁ : CalcDeriv m h₁ ⟨Λ, .form φ⟩)
    (hp₀ : CalcDeriv m k₀ ⟨(.form ψ) ::ₘ Λ, .form χ⟩) (hp₂ : CalcDeriv m k₂ (Δ.addInpForm χ))
    (hp₁ : CalcDeriv m k₁ ⟨(.form (ψ.imp χ)) ::ₘ (Δ.ctxOp m).inputs, .form ψ⟩) :
    CalcProves m (Δ.prependInputs Λ) := by
  subst hφ
  obtain ⟨_, da⟩ := cp_un (hCut_h (h₁ + k₁) (by omega)
    (ψ.imp χ) Λ ⟨(Δ.ctxOp m).inputs, .form ψ⟩ _ _ hc rfl d₁ hp₁)
  obtain ⟨_, db⟩ := cp_un (hCut_lt ψ.complexity (by simp [← hc]; omega) _ ψ
    (Λ + (Δ.ctxOp m).inputs) ⟨Λ, .form χ⟩ _ _ rfl rfl (cd_cast da (by simp) rfl) hp₀)
  obtain ⟨_, dc⟩ := cp_un (hCut_lt χ.complexity (by simp [← hc]; omega) _ χ
    ((Λ + (Δ.ctxOp m).inputs) + Λ) Δ _ _ rfl rfl (cd_cast db (by simp [Multiset.add_assoc]) rfl)
    hp₂)
  have hcΔ := calcDerivLe_bctr_inputs m Δ.inputs ⟨Λ + Λ, Δ.output⟩
    (res_cast (ctxOp_elim_double m Λ Δ (cd_cast dc (Sequent.prependInputs_inputs _ Δ) rfl))
      (by simp only [Sequent.prependInputs_inputs]; ac_rfl) rfl)
  exact (calcDerivLe_bctr_inputs m Λ Δ (res_cast hcΔ (by
    simp only [Sequent.prependInputs_inputs]; ac_rfl) rfl)).toProves

/-- Inductive step on `(c, h)` for cut admissibility. -/
theorem cutAdmissibleAt_step (m : CalcMode) {c h : ℕ}
    (hSub_lt : ∀ c' < c, SubAdmissibleAt.{u} m c')
    (hCut_lt : ∀ c' < c, ∀ h' : ℕ, CutAdmissibleAt.{u} m c' h')
    (hCut_h : ∀ h'' < h, CutAdmissibleAt.{u} m c h'') : CutAdmissibleAt.{u} m c h := by
  intro P φ Λ Δ h₁ h₂ hc hsum d₁ d₂
  by_cases hc0 : c = 0
  · subst hc0; exact cutAdmissibleAt_complexity_zero m h φ Λ Δ h₁ h₂ hc hsum d₁ d₂
  · rcases cut_step_left (fun hlt d₁' d₂' ↦ hCut_h _ (hsum ▸ hlt) _ _ _ _ _ hc rfl d₁' d₂')
        d₁ d₂ with hRes | hOutP
    · exact hRes
    · have hf : ∀ {θ : Formula P}, .form θ ∈ ({.form φ} : InputContext P) → φ = θ :=
        fun hm ↦ InputElem.form.inj (Multiset.mem_singleton.mp hm).symm
      have hS : ∀ {θ : Formula P} {Γ₀ : Sequent P}, .form θ ∈ ({.form φ} : InputContext P) →
          {.form φ} + Δ.inputs = (.form θ) ::ₘ Γ₀.inputs → Δ.output = Γ₀.output →
          φ = θ ∧ Δ = Γ₀ :=
        fun hm hin ho ↦ ⟨hf hm, Sequent.ext (ms_eq_of_singleton_add (hf hm ▸ hin)) ho⟩
      refine cp_cast (inputReplaceStep (h := h₂) (h' := h₂) (Res := fun _ Γ ↦ CalcProves m Γ)
          (replCtx_cp m) (hasQProp_true m) {.form φ} Λ Δ.inputs Δ.output le_rfl trivial
        (fun k hk {v out'} _ d' ↦ cp_cast (hCut_h (h₁ + k) (by omega) φ Λ ⟨v, out'⟩ h₁ k hc rfl
          d₁ (cd_cast d' (Multiset.singleton_add (.form φ) v) rfl))
          (Sequent.prependInputs_inputs Λ ⟨v, out'⟩) rfl)
        (fun hm ↦ by obtain rfl := hf hm; cases hOutP)
        (fun p hm ho ↦ by
          obtain rfl := hf hm; cases hOutP with | var => exact cp_mk (cd_var p (by simp) ho))
        (fun {k _ ψ χ} _ hm hin hout hp ↦ by
          obtain ⟨rfl, rfl⟩ := hS hm hin hout; cases hOutP with
          | and _ _ _ _ hp₁ hp₂ =>
            obtain ⟨_, da⟩ := cp_un (hCut_lt ψ.complexity (by simp [← hc]; omega) _ ψ Λ
              (Δ.addInpForm χ) _ _ rfl rfl hp₁ (cd_cast hp (by simp [Multiset.cons_swap]) rfl))
            obtain ⟨_, db⟩ := cp_un (hCut_lt χ.complexity (by simp [← hc]; omega) _ χ Λ
              (Δ.prependInputs Λ) _ _ rfl rfl hp₂ (cd_cast da (by simp only
                [Sequent.prependInputs_inputs, Sequent.addInpForm_inputs, Multiset.add_cons]) rfl))
            exact (calcDerivLe_bctr_inputs m Λ Δ (dl_mk le_rfl db)).toProves)
        (fun {k₁ k₂ _ ψ χ} _ hm hin hout hp₁ hp₂ ↦ by
          obtain ⟨rfl, rfl⟩ := hS hm hin hout; cases hOutP with
          | or _ _ _ _ hdir =>
            rcases hdir with hp₀ | hp₀
            · exact hCut_lt ψ.complexity (by simp [← hc]; omega) _ ψ Λ Δ _ _ rfl rfl hp₀ hp₁
            · exact hCut_lt χ.complexity (by simp [← hc]; omega) _ χ Λ Δ _ _ rfl rfl hp₀ hp₂)
        (fun {k₁ k₂ _ ψ χ} hk12 hm hin hout hp₁ hp₂ ↦ by
          obtain ⟨rfl, rfl⟩ := hS hm hin hout; cases hOutP with
          | imp _ _ _ _ hp₀ =>
            exact cut_step_imp_principal hCut_lt hCut_h hc hsum rfl (by omega) d₁ hp₀ hp₂ hp₁)
        (fun {k _ ψ} _ hm hin hout hp ↦ by
          obtain ⟨rfl, rfl⟩ := hS hm hin hout; cases hOutP with
          | box _ B Ξ _ hp₀ =>
            obtain ⟨_, dsub⟩ := cp_un ((hSub_lt ψ.complexity (by simp [← hc])).1 ψ B Δ rfl
              (cp_mk hp₀) (cp_mk hp))
            exact cp_cast (cp_mk (calcDeriv_prependInputs m Ξ dsub)) (by simp) rfl)
        (by simp) (fun {k Γ₀ Ω ψ D} _ hm hin hout hAdd hp ↦ by
          obtain ⟨rfl, rfl⟩ := hS hm hin hout; cases hOutP with
          | diam _ _ _ hp₀ =>
            have hs {D' : Block P} {Ω' : Sequent P} (ha : AddBlock ⟨Λ, .none⟩ D' Ω')
                (hd : CalcDeriv m k (D'.innerSequent.addInpForm ψ)) : CalcProves m Ω' :=
              (hSub_lt ψ.complexity (by simp [← hc])).2 ψ Λ D' Ω' rfl ha (cp_mk hp₀) (cp_mk hd)
            cases hAdd with
            | inp _ B =>
              obtain ⟨_, dsub⟩ := cp_un (hs (.inp ⟨Λ, .none⟩ B) (cd_cast hp (by simp) rfl))
              exact cp_cast (calcDerivLe_prependInputs m Γ₀.inputs
                (calcDerivLe_wwk m Γ₀.output (dl_mk le_rfl dsub))).toProves
                (by simp [Multiset.add_comm]) rfl
            | out Λ₁ θ =>
              obtain ⟨_, dsub⟩ := cp_un (hs (.out Λ θ) (cd_cast hp (by simp) rfl))
              exact cp_mk (cd_cast (calcDeriv_prependInputs m Λ₁ dsub)
                (by simp [Multiset.add_comm]) rfl))
        (by simp) (cd_cast d₂ (by simp [Multiset.singleton_add]) rfl)) (by simp) rfl

private theorem cut_and_sub_all (m : CalcMode) :
    ∀ c : ℕ, SubAdmissibleAt.{u} m c ∧ ∀ h : ℕ, CutAdmissibleAt.{u} m c h := by
  intro c; induction c using Nat.strong_induction_on with
  | ind c ihc =>
    have hCut : ∀ k : ℕ, CutAdmissibleAt.{u} m c k := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        exact cutAdmissibleAt_step m
          (fun c' hc' ↦ (ihc c' hc').1) (fun c' hc' ↦ (ihc c' hc').2) ihk
    exact ⟨subAdmissibleAt_of_cut m hCut, hCut⟩

/-- Admissibility of `cut` in both $\mathcal{C}_{\mathsf{IM}}$ and $\mathcal{C}_{\mathsf{WM}}$. -/
theorem calcProves_cut (m : CalcMode) {φ : Formula P} {Λ : InputContext P} {Δ : Sequent P}
    (h₁ : CalcProves m ⟨Λ, .form φ⟩) (h₂ : CalcProves m (Δ.addInpForm φ)) :
    CalcProves m (Δ.prependInputs Λ) := by
  obtain ⟨k₁, d₁⟩ := cp_un h₁; obtain ⟨k₂, d₂⟩ := cp_un h₂
  exact (cut_and_sub_all m φ.complexity).2 (k₁ + k₂) φ Λ Δ k₁ k₂ rfl rfl d₁ d₂

/-- Admissibility of `bsub` in both $\mathcal{C}_{\mathsf{IM}}$ and $\mathcal{C}_{\mathsf{WM}}$. -/
theorem calcProves_bsub (m : CalcMode) {φ : Formula P} {B : InputBlock P} {Δ : Sequent P}
    (h₁ : CalcProves m ⟨B.toInputs, .form φ⟩) (h₂ : CalcProves m (Δ.addInpBlock (.inp φ))) :
    CalcProves m (Δ.addInpBlock B) := (cut_and_sub_all m φ.complexity).1.1 φ B Δ rfl h₁ h₂

/-- Admissibility of `wsub` in both $\mathcal{C}_{\mathsf{IM}}$ and $\mathcal{C}_{\mathsf{WM}}$. -/
theorem calcProves_wsub (m : CalcMode) {φ : Formula P} {Λ : InputContext P} {D : Block P}
    {Ω : Sequent P} (hAdd : AddBlock ⟨Λ, .none⟩ D Ω)
    (h₁ : CalcProves m ⟨Λ, .block φ⟩) (h₂ : CalcProves m (D.innerSequent.addInpForm φ)) :
    CalcProves m Ω := (cut_and_sub_all m φ.complexity).1.2 φ Λ D Ω rfl hAdd h₁ h₂

/-- Admissibility of `cut` in $\mathcal{C}_{\mathsf{IM}}$. -/
theorem cimProves_cut {φ : Formula P} {Λ : InputContext P} {Δ : Sequent P}
    (h₁ : CIMProves ⟨Λ, .form φ⟩) (h₂ : CIMProves (Δ.addInpForm φ)) :
    CIMProves (Δ.prependInputs Λ) := calcProves_cut .cim h₁ h₂
/-- Admissibility of `bsub` in $\mathcal{C}_{\mathsf{IM}}$. -/
theorem cimProves_bsub {φ : Formula P} {B : InputBlock P} {Δ : Sequent P}
    (h₁ : CIMProves ⟨B.toInputs, .form φ⟩) (h₂ : CIMProves (Δ.addInpBlock (.inp φ))) :
    CIMProves (Δ.addInpBlock B) := calcProves_bsub .cim h₁ h₂
/-- Admissibility of `wsub` in $\mathcal{C}_{\mathsf{IM}}$. -/
theorem cimProves_wsub {φ : Formula P} {Λ : InputContext P} {D : Block P} {Ω : Sequent P}
    (hAdd : AddBlock ⟨Λ, .none⟩ D Ω) (h₁ : CIMProves ⟨Λ, .block φ⟩)
    (h₂ : CIMProves (D.innerSequent.addInpForm φ)) : CIMProves Ω := calcProves_wsub .cim hAdd h₁ h₂
/-- Admissibility of `cut` in $\mathcal{C}_{\mathsf{WM}}$. -/
theorem cwmProves_cut {φ : Formula P} {Λ : InputContext P} {Δ : Sequent P}
    (h₁ : CWMProves ⟨Λ, .form φ⟩) (h₂ : CWMProves (Δ.addInpForm φ)) :
    CWMProves (Δ.prependInputs Λ) := calcProves_cut .cwm h₁ h₂
/-- Admissibility of `bsub` in $\mathcal{C}_{\mathsf{WM}}$. -/
theorem cwmProves_bsub {φ : Formula P} {B : InputBlock P} {Δ : Sequent P}
    (h₁ : CWMProves ⟨B.toInputs, .form φ⟩) (h₂ : CWMProves (Δ.addInpBlock (.inp φ))) :
    CWMProves (Δ.addInpBlock B) := calcProves_bsub .cwm h₁ h₂
/-- Admissibility of `wsub` in $\mathcal{C}_{\mathsf{WM}}$. -/
theorem cwmProves_wsub {φ : Formula P} {Λ : InputContext P} {D : Block P} {Ω : Sequent P}
    (hAdd : AddBlock ⟨Λ, .none⟩ D Ω) (h₁ : CWMProves ⟨Λ, .block φ⟩)
    (h₂ : CWMProves (D.innerSequent.addInpForm φ)) : CWMProves Ω := calcProves_wsub .cwm hAdd h₁ h₂

end CutElimination

/-! ### Substitution and Completeness (Theorem 3.13 and Section 3.3) -/

section Completeness
variable {P : Type u} {Q : Type v}

/-- Substitution on input blocks. -/
@[expose] def InputBlock.subst (σ : P → Formula Q) : InputBlock P → InputBlock Q
  | .empty => .empty | .inp φ => .inp (φ.subst σ)
@[simp] theorem InputBlock.subst_empty (σ : P → Formula Q) :
    (InputBlock.empty : InputBlock P).subst σ = .empty := by rfl
@[simp] theorem InputBlock.subst_inp (σ : P → Formula Q) (φ : Formula P) :
    (InputBlock.inp φ).subst σ = .inp (φ.subst σ) := by rfl

/-- Substitution on blocks. -/
@[expose] def Block.subst (σ : P → Formula Q) : Block P → Block Q
  | .empty => .empty | .inp φ => .inp (φ.subst σ) | .out φ => .out (φ.subst σ)
@[simp] theorem Block.subst_empty (σ : P → Formula Q) :
    (Block.empty : Block P).subst σ = .empty := by rfl
@[simp] theorem Block.subst_inp (σ : P → Formula Q) (φ : Formula P) :
    (Block.inp φ).subst σ = .inp (φ.subst σ) := by rfl
@[simp] theorem Block.subst_out (σ : P → Formula Q) (φ : Formula P) :
    (Block.out φ).subst σ = .out (φ.subst σ) := by rfl

/-- Converting a substituted `InputBlock` to `Block` commutes with substitution. -/
theorem InputBlock.toBlock_subst (σ : P → Formula Q) :
    ∀ B : InputBlock P, (B.subst σ).toBlock = B.toBlock.subst σ
  | .empty | .inp _ => by rfl

/-- Substitution on input elements. -/
@[expose] def InputElem.subst (σ : P → Formula Q) : InputElem P → InputElem Q
  | .form φ => .form (φ.subst σ) | .block B => .block (B.subst σ)
@[simp] theorem InputElem.subst_form (σ : P → Formula Q) (φ : Formula P) :
    (InputElem.form φ).subst σ = .form (φ.subst σ) := by rfl
@[simp] theorem InputElem.subst_block (σ : P → Formula Q) (B : InputBlock P) :
    (InputElem.block B).subst σ = .block (B.subst σ) := by rfl

/-- Substitution on output parts. -/
@[expose] def OutputPart.subst (σ : P → Formula Q) : OutputPart P → OutputPart Q
  | .none => .none | .form φ => .form (φ.subst σ) | .block φ => .block (φ.subst σ)
@[simp] theorem OutputPart.subst_none (σ : P → Formula Q) :
    (OutputPart.none : OutputPart P).subst σ = .none := by rfl
@[simp] theorem OutputPart.subst_form (σ : P → Formula Q) (φ : Formula P) :
    (OutputPart.form φ).subst σ = .form (φ.subst σ) := by rfl
@[simp] theorem OutputPart.subst_block (σ : P → Formula Q) (φ : Formula P) :
    (OutputPart.block φ).subst σ = .block (φ.subst σ) := by rfl

/-- Substitution on sequents. -/
@[expose] def Sequent.subst (σ : P → Formula Q) (Γ : Sequent P) : Sequent Q :=
  ⟨Γ.inputs.map (InputElem.subst σ), Γ.output.subst σ⟩
@[simp] theorem Sequent.subst_inputs (σ : P → Formula Q) (Γ : Sequent P) :
    (Γ.subst σ).inputs = Γ.inputs.map (InputElem.subst σ) := by rfl
@[simp] theorem Sequent.subst_output (σ : P → Formula Q) (Γ : Sequent P) :
    (Γ.subst σ).output = Γ.output.subst σ := by rfl
@[simp] theorem Sequent.subst_mk (σ : P → Formula Q) (Λ : InputContext P) (out : OutputPart P) :
    (⟨Λ, out⟩ : Sequent P).subst σ = ⟨Λ.map (InputElem.subst σ), out.subst σ⟩ := by rfl
/-- Definitional expansion of `Sequent.subst`. -/
theorem Sequent.subst_def (σ : P → Formula Q) (Γ : Sequent P) :
    Γ.subst σ = ⟨Γ.inputs.map (InputElem.subst σ), Γ.output.subst σ⟩ := by rfl
@[simp] theorem Sequent.ofOutForm_subst (σ : P → Formula Q) (φ : Formula P) :
    (Sequent.ofOutForm φ).subst σ = Sequent.ofOutForm (φ.subst σ) := by rfl

/-- Adding an input formula commutes with uniform substitution. -/
theorem Sequent.subst_addInpForm (σ : P → Formula Q) (φ : Formula P) (Γ : Sequent P) :
    (Γ.addInpForm φ).subst σ = (Γ.subst σ).addInpForm (φ.subst σ) := by
  ext1 <;> simp
/-- Adding an input block commutes with uniform substitution. -/
theorem Sequent.subst_addInpBlock (σ : P → Formula Q) (B : InputBlock P) (Γ : Sequent P) :
    (Γ.addInpBlock B).subst σ = (Γ.subst σ).addInpBlock (B.subst σ) := by
  ext1 <;> simp
/-- Converting an input block to input formulas commutes with substitution. -/
theorem InputBlock.toInputs_subst (σ : P → Formula Q) :
    ∀ B : InputBlock P, (B.subst σ).toInputs = B.toInputs.map (InputElem.subst σ)
  | .empty | .inp _ => by simp
/-- Unwrapping a block commutes with substitution. -/
theorem Block.innerSequent_subst (σ : P → Formula Q) :
    ∀ D : Block P, (D.subst σ).innerSequent = D.innerSequent.subst σ
  | .empty | .inp _ | .out _ => by ext1 <;> simp
/-- Context operation `ctxOp` inputs commute with uniform substitution. -/
theorem Sequent.subst_ctxOp_inputs (m : CalcMode) (σ : P → Formula Q) (Γ : Sequent P) :
    (Γ.ctxOp m).inputs.map (InputElem.subst σ) = ((Γ.subst σ).ctxOp m).inputs := by
  cases m <;> rcases Γ with ⟨Λ, _ | φ | φ⟩ <;> simp [Sequent.prune_mk_block]
private theorem addBlock_subst (σ : P → Formula Q) {Γ Ω : Sequent P} {D : Block P}
    (h : AddBlock Γ D Ω) : AddBlock (Γ.subst σ) (D.subst σ) (Ω.subst σ) := by cases h with
  | inp Γ B => exact (InputBlock.toBlock_subst σ B) ▸
      (Sequent.subst_addInpBlock σ B Γ).symm ▸ .inp (Γ.subst σ) (B.subst σ)
  | out Λ ψ => exact .out (Λ.map (InputElem.subst σ)) (ψ.subst σ)

/-- Uniform substitution preserves derivability in $\mathcal{C}_{\mathsf{IM}}$ and
$\mathcal{C}_{\mathsf{WM}}$. -/
theorem calcProves_subst {m : CalcMode} {h : ℕ} {Γ : Sequent P} (σ : P → Formula Q)
    (hd : CalcDeriv m h Γ) : CalcProves m (Γ.subst σ) := by
  induction hd with
  | bbot _ => rw [Sequent.subst_addInpForm, Formula.subst_bot]; exact cp_mk (.bbot _)
  | id Λ p => simpa [Sequent.subst, InputElem.subst, OutputPart.subst] using
      calcProves_gen_ax m (σ p) (Λ.map (InputElem.subst σ))
  | @bland _ Γ φ ψ _ ih =>
    rw [Sequent.subst_addInpForm, Sequent.subst_addInpForm] at ih
    rw [Sequent.subst_addInpForm, Formula.subst_and]; exact cp_bland (u := (Γ.subst σ).inputs) ih
  | wland _ _ ih₁ ih₂ => simpa [Sequent.subst, OutputPart.subst] using cp_wland ih₁ ih₂
  | @blor _ _ Γ φ ψ _ _ ih₁ ih₂ =>
    rw [Sequent.subst_addInpForm] at ih₁ ih₂ ⊢; rw [Formula.subst_or]
    exact cp_blor (u := (Γ.subst σ).inputs) (out := (Γ.subst σ).output) ih₁ ih₂
  | wlorL _ ih => simpa [Sequent.subst, OutputPart.subst] using cp_wlorL ih
  | wlorR _ ih => simpa [Sequent.subst, OutputPart.subst] using cp_wlorR ih
  | @bimp _ _ Γ φ ψ _ _ ih₁ ih₂ =>
    simp only [Sequent.subst, Multiset.map_cons, InputElem.subst, OutputPart.subst,
      Formula.subst_imp] at ih₁
    rw [Sequent.subst_addInpForm] at ih₂; rw [Sequent.subst_addInpForm, Formula.subst_imp]
    exact cp_bimp (cp_cast ih₁ (congrArg (Multiset.cons (.form ((φ.subst σ).imp (ψ.subst σ))))
      (Sequent.subst_ctxOp_inputs m σ Γ)) rfl) ih₂
  | @wimp _ Λ φ ψ _ ih =>
    simp only [Sequent.subst, Multiset.map_cons, InputElem.subst, OutputPart.subst] at ih ⊢
    rw [Formula.subst_imp]; exact cp_wimp ih
  | @bbox _ Γ φ _ ih =>
    rw [Sequent.subst_addInpBlock] at ih; rw [Sequent.subst_addInpForm, Formula.subst_box]
    exact cp_bbox (u := (Γ.subst σ).inputs) (out := (Γ.subst σ).output) ih
  | @wbox _ _ B _ _ ih =>
    simp only [Sequent.subst, Multiset.map_cons, InputElem.subst, OutputPart.subst,
      Formula.subst_box, ← InputBlock.toInputs_subst] at ih ⊢
    exact let ⟨_, d⟩ := cp_un ih; cp_mk (.wbox _ (B.subst σ) d)
  | @bdiam _ _ _ _ _ hAdd _ ih =>
    rw [Sequent.subst_addInpForm, ← Block.innerSequent_subst] at ih
    rw [Sequent.subst_addInpForm, Formula.subst_diam]
    exact let ⟨_, d⟩ := cp_un ih; cp_mk (.bdiam (addBlock_subst σ hAdd) d)
  | wdiam _ ih => simpa [Sequent.subst, OutputPart.subst] using cp_wdiam ih

private theorem calcProves_bimp_ax (m : CalcMode) (φ ψ : Formula P) (Λ : InputContext P) :
    CalcProves m ⟨(.form (φ.imp ψ)) ::ₘ (.form φ) ::ₘ Λ, .form ψ⟩ :=
  cp_bimp (cp_cast (calcProves_gen_ax m φ ((.form (φ.imp ψ)) ::ₘ Λ)) (by
    rw [show ((⟨(.form φ) ::ₘ Λ, .form ψ⟩ : Sequent P).ctxOp m).inputs = (.form φ) ::ₘ Λ by
      cases m <;> rfl]; exact Multiset.cons_swap _ _ _) rfl)
    (calcProves_gen_ax m ψ ((.form φ) ::ₘ Λ))
private theorem calcProves_mp_seq (m : CalcMode) {φ ψ : Formula P}
    (h : CalcProves m (Sequent.ofOutForm (φ.imp ψ))) : CalcProves m ⟨{.form φ}, .form ψ⟩ :=
  cp_cast (calcProves_cut m h (cp_cast (calcProves_bimp_ax m φ ψ 0)
    (by simp) rfl : CalcProves m ((⟨{.form φ}, .form ψ⟩ : Sequent P).addInpForm (φ.imp ψ))))
    (by simp) rfl
private theorem ms_rot3 {α : Type*} (a b c : α) :
    (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset α) = b ::ₘ c ::ₘ a ::ₘ 0 := by
  rw [Multiset.cons_swap a b, congrArg (Multiset.cons b) (Multiset.cons_swap a c 0)]
private theorem calcProves_hilbert_of_ax (m : CalcMode) {E : Set (Formula P)}
    (hAx : ∀ {χ : Formula P}, χ ∈ E → CalcProves m (Sequent.ofOutForm χ))
    {φ : Formula P} (h : HilbertProv E φ) : CalcProves m (Sequent.ofOutForm φ) := by
  let g := @calcProves_gen_ax P m; let sw := @Multiset.cons_swap (InputElem P)
  let bx := @calcProves_bimp_ax P m
  induction h with
  | axK_ipl φ ψ => exact cp_wimp (cp_wimp (cp_cast (g φ {.form ψ}) (sw _ _ 0) rfl))
  | axS_ipl φ ψ χ =>
    have hc (θ : Formula P) (Λ : InputContext P) :
        ((⟨Λ, .form θ⟩ : Sequent P).ctxOp m).inputs = Λ := by cases m <;> rfl
    have d1 := cp_bimp (u := (.form ψ) ::ₘ {.form φ}) (out := .form χ) (φ := φ) (ψ := ψ.imp χ)
      (cp_cast (g φ ((.form (φ.imp (ψ.imp χ))) ::ₘ {.form ψ}))
        (by rw [hc]; exact ms_rot3 _ _ _) rfl) (bx ψ χ {.form φ})
    have d2 := cp_bimp (u := (.form (φ.imp (ψ.imp χ))) ::ₘ {.form φ}) (out := .form χ)
      (φ := φ) (ψ := ψ) (cp_cast (g φ ((.form (φ.imp ψ)) ::ₘ {.form (φ.imp (ψ.imp χ))}))
        (by rw [hc]; exact ms_rot3 _ _ _) rfl) (cp_cast d1 (by dsimp only; exact sw _ _ _) rfl)
    exact cp_wimp (cp_wimp (cp_wimp (cp_cast d2 (by dsimp only; exact (ms_rot3 _ _ _).symm) rfl)))
  | axAndIntro φ ψ =>
    exact cp_wimp (cp_wimp (cp_wland (cp_cast (g φ {.form ψ}) (sw _ _ 0) rfl) (g ψ {.form φ})))
  | axAndElimL φ ψ => exact cp_wimp (cp_bland (cp_cast (g φ {.form ψ}) (sw _ _ 0) rfl))
  | axAndElimR φ ψ => exact cp_wimp (cp_bland (g ψ _))
  | axOrIntroL φ ψ => exact cp_wimp (cp_wlorL (g φ 0))
  | axOrIntroR φ ψ => exact cp_wimp (cp_wlorR (g ψ 0))
  | axOrElim φ ψ χ =>
    exact cp_wimp (cp_wimp (cp_wimp (cp_blor (u := (.form (ψ.imp χ)) ::ₘ {.form (φ.imp χ)})
      (out := .form χ) (φ := φ) (ψ := ψ)
      (cp_cast (bx φ χ {.form (ψ.imp χ)}) (ms_rot3 _ _ _) rfl)
      (cp_cast (bx ψ χ {.form (φ.imp χ)}) (by dsimp only; exact sw _ _ _) rfl))))
  | axEfq φ => exact cp_mk (.wimp (.bbot ⟨0, .form φ⟩))
  | ax hmem => exact hAx hmem
  | mp _ _ ih₁ ih₂ =>
    exact cp_cast (calcProves_cut m ih₂ (cp_cast (calcProves_mp_seq m ih₁) (by simp) rfl :
      CalcProves m ((Sequent.ofOutForm _).addInpForm _))) (by simp) rfl
  | subst _ σ ih => exact let ⟨_, d⟩ := cp_un ih; calcProves_subst σ d
  | @monBox φ _ _ ih =>
    let ⟨_, d⟩ := cp_un (calcProves_mp_seq m ih)
    exact cp_wimp (cp_bbox (cp_mk (.wbox 0 (.inp φ) d)))
  | @monDiam _ ψ _ ih =>
    let ⟨_, d⟩ := cp_un (calcProves_mp_seq m ih)
    exact cp_wimp (cp_wdiam (cp_mk (.bdiam (.out 0 ψ) d)))

/-- Completeness of $\mathcal{C}_{\mathsf{IM}}$ with respect to $\mathsf{IM}$. -/
theorem imProves_complete_cim {φ : Formula P} (h : IMProves φ) :
    CIMProves (Sequent.ofOutForm φ) :=
  calcProves_hilbert_of_ax .cim (fun {χ} hm ↦ by
    rw [imAxioms_def, wmAxioms_def] at hm
    rcases hm with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩ <;>
      [exact calcProves_axMnc .cim ψ; exact cimProves_axIDiam ψ]) ((imProves_def φ).mp h)

/-- Soundness and completeness of $\mathcal{C}_{\mathsf{IM}}$ for $\mathsf{IM}$-formulas. -/
theorem imProves_iff_cimProves (φ : Formula P) : IMProves φ ↔ CIMProves (Sequent.ofOutForm φ) :=
  ⟨imProves_complete_cim, cimProves_ofOutForm_sound⟩

/-- Completeness of $\mathcal{C}_{\mathsf{WM}}$ with respect to $\mathsf{WM}$. -/
theorem wmProves_complete_cwm {φ : Formula P} (h : WMProves φ) :
    CWMProves (Sequent.ofOutForm φ) :=
  calcProves_hilbert_of_ax .cwm (fun {χ} hm ↦ by
    rw [wmAxioms_def] at hm; obtain ⟨ψ, rfl⟩ := hm; exact calcProves_axMnc .cwm ψ)
    ((wmProves_def φ).mp h)

/-- Soundness and completeness of $\mathcal{C}_{\mathsf{WM}}$ for $\mathsf{WM}$-formulas. -/
theorem wmProves_iff_cwmProves (φ : Formula P) : WMProves φ ↔ CWMProves (Sequent.ofOutForm φ) :=
  ⟨wmProves_complete_cwm, cwmProves_ofOutForm_sound⟩

end Completeness

end Papers.arxiv_2606_31870

end
