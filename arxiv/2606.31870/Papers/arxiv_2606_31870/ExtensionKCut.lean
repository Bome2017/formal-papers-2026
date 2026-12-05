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

public import Papers.arxiv_2606_31870.ExtensionK

/-!
# Invertibility, Contraction, and Cut Elimination for $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$

Formalization of the structural and cut-elimination core of Section 4.2 of
Dalmonte and de Groot (`arXiv:2606.31870`): height-preserving invertibility in
$\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$, Proposition 4.12 (`\label{prop:ext-K-hp-adm}`: `elim`,
`fctr`, `bctr`, `nctr_inp`, `nctr_out`), and Theorem 4.13 (`\label{th:cut k}`: `cut`, `bsub`,
`wsub`). Uniform substitution and completeness (Theorem 4.14) live in `ExtensionKComplete.lean`.

## Main declarations

- `Papers.arxiv_2606_31870.cimkDerivLe_inv_bland`, `cimkDerivLe_inv_wland_left`,
  `cimkDerivLe_inv_wland_right`, `cimkDerivLe_inv_blor_left`, `cimkDerivLe_inv_blor_right`,
  `cimkDerivLe_inv_wimp`, `cimkDerivLe_inv_bbox`, `cimkDerivLe_inv_wdiam`,
  `cimkDerivLe_inv_bimp_right` (height-preserving invertibility, in `Papers.arxiv_2606_31870`).
- `Papers.arxiv_2606_31870.cimkDerivLe_elim`, `cimkDerivLe_fctr`, `cimkDerivLe_bctr`,
  `cimkDerivLe_nctr_inp`, `cimkDerivLe_nctr_out`, `cimkProves_bctr`, `cimkProves_nctr_inp`,
  `cimkProves_nctr_out`: Proposition 4.12 (`elim` and contraction).
- `Papers.arxiv_2606_31870.KCutAdmissibleAt`, `KSubAdmissibleAt`, `kCutAdmissibleAt_zero_right`,
  `kCutAdmissibleAt_complexity_zero`, `kSubAdmissibleAt_of_cut`, `kCutAdmissibleAt_step`,
  `cimkProves_cut`, `cimkProves_bsub`, `cimkProves_bsub_out`, `cimkProves_wsub_inp`,
  `cimkProves_wsub_out`: Theorem 4.13 (`cut`, `bsub`, `wsub`).

## Source correspondence

- `calculus_IM_revision.tex` (Section 4.2 `\label{subsec:CIMK}`, lines 2210--2306, and Claims
  (A)--(D) of
  Theorem 3.12 `\label{th:cut}`, lines 1353--1760): all declarations in this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31870

universe u v

/-! ### Multiset and Derivation Context Helpers -/

section Helpers
section Ms
variable {α : Type*}
private theorem ksa {a : α} {s} : ({a} : Multiset α) + s = a ::ₘ s := by simp
private theorem ksw (a b : α) (s) : a ::ₘ b ::ₘ s = b ::ₘ a ::ₘ s := Multiset.cons_swap _ _ _
private theorem kca (a : α) (s t) : (a ::ₘ s) + t = a ::ₘ (s + t) := Multiset.cons_add _ _ _
private theorem kadc (a : α) (s t) : s + (a ::ₘ t) = a ::ₘ (s + t) := Multiset.add_cons _ _ _
private theorem kac (a : α) (u v) : a ::ₘ (u + v) = u + a ::ₘ v := (kadc a u v).symm
private theorem kms_cancel {a : α} {s t : Multiset α} (h : a ::ₘ s = a ::ₘ t) : s = t :=
  (Multiset.cons_inj_right a).mp h
private theorem kms_sgl {a : α} {u v} (h : ({a} : Multiset α) + u = a ::ₘ v) : u = v :=
  kms_cancel (ksa.symm.trans h)
private theorem k_pair_add (a b : α) (u) : ({a, b} : Multiset α) + u = a ::ₘ b ::ₘ u := by
  simp only [Multiset.insert_eq_cons, kca, ksa]
private theorem kms_pair {a : α} {u v} (h : ({a, a} : Multiset α) + u = a ::ₘ v) : a ::ₘ u = v :=
  kms_cancel ((k_pair_add a a u).symm.trans h)
private theorem kms_ne_add {R u w : Multiset α} {e : α} (he : e ∉ R) (h : R + u = e ::ₘ w) :
    ∃ v, u = e ::ₘ v ∧ w = R + v := by
  obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem
    ((Multiset.mem_add.mp (h ▸ Multiset.mem_cons_self e w)).resolve_left he)
  exact ⟨v, rfl, (kms_cancel ((kac e R v).trans h)).symm⟩
private theorem kms_cons_ne {a b : α} {s t} (hne : a ≠ b) (h : a ::ₘ s = b ::ₘ t) :
    ∃ u, s = b ::ₘ u ∧ t = a ::ₘ u :=
  (Multiset.cons_eq_cons.mp h).elim (fun h1 ↦ absurd h1.1 hne) fun ⟨_, u, hs, ht⟩ ↦ ⟨u, hs, ht⟩
private theorem kms_cons2 {a b c : α} {s t} (h : a ::ₘ b ::ₘ s = c ::ₘ t) :
    (a = c ∧ t = b ::ₘ s) ∨ (b = c ∧ t = a ::ₘ s) ∨ ∃ u, s = c ::ₘ u ∧ t = a ::ₘ b ::ₘ u := by
  classical rcases Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self c t) with rfl | hm
  · exact .inl ⟨rfl, (kms_cancel h).symm⟩
  · rcases Multiset.mem_cons.mp hm with rfl | hm'
    · exact .inr (.inl ⟨rfl, (kms_cancel ((ksw a c s).symm.trans h)).symm⟩)
    · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hm'
      rw [ksw b c u, ksw a c (b ::ₘ u)] at h; exact .inr (.inr ⟨u, rfl, (kms_cancel h).symm⟩)
private theorem ksw_in2 (a b c : α) (s : Multiset α) :
    a ::ₘ b ::ₘ c ::ₘ s = b ::ₘ c ::ₘ a ::ₘ s := (ksw a b _).trans (congrArg _ (ksw a c s))
private theorem kms_rot3 (a b c : α) :
    (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset α) = b ::ₘ c ::ₘ a ::ₘ 0 := ksw_in2 a b c 0
end Ms

variable {P : Type u}
private theorem kai {φ} {Γ : KSequent P} : (Γ.addInpForm φ).inputs = (.form φ) ::ₘ Γ.inputs := rfl
private theorem kab {Δ} {Γ : KSequent P} : (Γ.addInpBlock Δ).inputs = (.block Δ) ::ₘ Γ.inputs := rfl
private theorem koba {Δ} {Γ : KSequent P} : (Γ.addInpBlock Δ).output = Γ.output := rfl
private theorem kpi {Λ} {Γ : KSequent P} : (Γ.prependInputs Λ).inputs = Λ + Γ.inputs := rfl
private theorem kain {x} {Γ : KSequent P} : (Γ.addInput x).inputs = x ::ₘ Γ.inputs := rfl
private theorem kic {φ : Formula P} {Δ : KInputBlock P} :
    KInputBlock.toInputs (φ ::ₘ Δ) = (.form φ) ::ₘ Δ.toInputs := by simp
private theorem kia {Δ Θ : KInputBlock P} : (Δ + Θ).toInputs = Δ.toInputs + Θ.toInputs := by simp
private theorem ki {Γ Ω : KSequent P} (h : Γ = Ω) : Γ.inputs = Ω.inputs := congrArg _ h
private theorem ko {Γ Ω : KSequent P} (h : Γ = Ω) : Γ.output = Ω.output := congrArg _ h
private theorem kof {φ ψ : Formula P} (h : (KOutputPart.form φ : KOutputPart P) = .form ψ) :
    φ = ψ := KOutputPart.form.inj h
private theorem kob {a b : KInputBlock P} {φ ψ : Formula P}
    (h : KOutputPart.block ⟨a, φ⟩ = .block ⟨b, ψ⟩) : a = b ∧ φ = ψ :=
  KOutBlock.mk.inj (KOutputPart.block.inj h)
private theorem kb_inj {a b : KInputBlock P}
    (h : (KInputElem.block a : KInputElem P) = .block b) : a = b := KInputElem.block.inj h
private theorem ksw_bb {a b : KInputBlock P} {s : KInputContext P} :
    (.block a) ::ₘ (.block b) ::ₘ s = (.block b) ::ₘ (.block a) ::ₘ s := ksw _ _ _
private theorem ksw_bf {a : KInputBlock P} {b : Formula P} {s : KInputContext P} :
    (.block a) ::ₘ (.form b) ::ₘ s = (.form b) ::ₘ (.block a) ::ₘ s := ksw _ _ _
private theorem kmem_f1 {a b : Formula P}
    (h : .form a ∈ ({.form b} : KInputContext P)) : a = b := by simpa using h
private theorem kmem_f2 {a b : Formula P}
    (h : .form a ∈ ({.form b, .form b} : KInputContext P)) : a = b := by simpa using h
private theorem kmem_b1 {Δ Θ : KInputBlock P}
    (h : .block Δ ∈ ({.block Θ} : KInputContext P)) : Δ = Θ := by simpa using h
private theorem kmem_b2 {Δ Θ : KInputBlock P}
    (h : .block Δ ∈ ({.block Θ, .block Θ} : KInputContext P)) : Δ = Θ := by simpa using h
private theorem kdc {h} {Γ Ω : KSequent P} (d : CIMKDeriv h Γ) (hi : Γ.inputs = Ω.inputs)
    (ho : Γ.output = Ω.output) : CIMKDeriv h Ω := KSequent.ext hi ho ▸ d
private theorem kdi {h} {Λ₁ Λ₂ : KInputContext P} {out} (d : CIMKDeriv h ⟨Λ₁, out⟩)
    (hin : Λ₁ = Λ₂) : CIMKDeriv h ⟨Λ₂, out⟩ := hin ▸ d
private theorem krc {Res : ℕ → KSequent P → Prop} {k} {Γ Ω : KSequent P} (d : Res k Γ)
    (hi : Γ.inputs = Ω.inputs) (ho : Γ.output = Ω.output) : Res k Ω := KSequent.ext hi ho ▸ d
private theorem kri {Res : ℕ → KSequent P → Prop} {k} {Λ₁ Λ₂ : KInputContext P} {out}
    (d : Res k ⟨Λ₁, out⟩) (hin : Λ₁ = Λ₂) : Res k ⟨Λ₂, out⟩ := hin ▸ d
private theorem klm {h k} {Γ : KSequent P} (hk : k ≤ h) (d : CIMKDeriv k Γ) : CIMKDerivLe h Γ :=
  (cimkDerivLe_def h Γ).mpr ⟨k, hk, d⟩
private theorem klu {h} {Γ : KSequent P} (hd : CIMKDerivLe h Γ) : ∃ h' ≤ h, CIMKDeriv h' Γ :=
  (cimkDerivLe_def h Γ).mp hd
private theorem klc {h k} {Γ Ω : KSequent P} (hk : k ≤ h) (d : CIMKDeriv k Γ)
    (hi : Γ.inputs = Ω.inputs) (ho : Γ.output = Ω.output) : CIMKDerivLe h Ω := klm hk (kdc d hi ho)
private theorem kdle {k} {Γ Ω : KSequent P} (d : CIMKDeriv k Γ) (hi : Γ.inputs = Ω.inputs)
    (ho : Γ.output = Ω.output) : CIMKDerivLe k Ω := (kdc d hi ho).toLe
private theorem kdl_1 {k} {Γ Ω : KSequent P} (d : CIMKDerivLe k Γ)
    (f : ∀ {j}, CIMKDeriv j Γ → CIMKDeriv (j + 1) Ω) : CIMKDerivLe (k + 1) Ω :=
  let ⟨_, h, d'⟩ := klu d; klm (Nat.succ_le_succ h) (f d')
private theorem kdl_2 {k₁ k₂} {Γ₁ Γ₂ Ω : KSequent P} (d₁ : CIMKDerivLe k₁ Γ₁)
    (d₂ : CIMKDerivLe k₂ Γ₂) (f : ∀ {j₁ j₂}, CIMKDeriv j₁ Γ₁ → CIMKDeriv j₂ Γ₂ →
      CIMKDeriv (max j₁ j₂ + 1) Ω) : CIMKDerivLe (max k₁ k₂ + 1) Ω :=
  let ⟨_, _, a⟩ := klu d₁; let ⟨_, _, b⟩ := klu d₂; klm (by omega) (f a b)
private theorem kpm {k} {Γ : KSequent P} (d : CIMKDeriv k Γ) : CIMKProves Γ :=
  (cimkProves_def Γ).mpr ⟨k, d⟩
private theorem kpu {Γ : KSequent P} (hp : CIMKProves Γ) : ∃ h : ℕ, CIMKDeriv h Γ :=
  (cimkProves_def Γ).mp hp
private theorem kpc {Γ Ω : KSequent P} (d : CIMKProves Γ) (hi : Γ.inputs = Ω.inputs)
    (ho : Γ.output = Ω.output) : CIMKProves Ω := KSequent.ext hi ho ▸ d
private theorem kpn {Λ₁ Λ₂ : KInputContext P} {out} (d : CIMKProves ⟨Λ₁, out⟩) (hin : Λ₁ = Λ₂) :
    CIMKProves ⟨Λ₂, out⟩ := hin ▸ d
private theorem kpmc {k} {Γ Ω : KSequent P} (d : CIMKDeriv k Γ) (hi : Γ.inputs = Ω.inputs)
    (ho : Γ.output = Ω.output) : CIMKProves Ω := kpm (kdc d hi ho)
private theorem kcp_1 {Γ Ω : KSequent P} (d : CIMKProves Γ)
    (f : ∀ {j}, CIMKDeriv j Γ → CIMKDeriv (j + 1) Ω) : CIMKProves Ω :=
  let ⟨_, d'⟩ := kpu d; kpm (f d')
private theorem kcp_2 {Γ₁ Γ₂ Ω : KSequent P} (d₁ : CIMKProves Γ₁) (d₂ : CIMKProves Γ₂)
    (f : ∀ {j₁ j₂}, CIMKDeriv j₁ Γ₁ → CIMKDeriv j₂ Γ₂ → CIMKDeriv (max j₁ j₂ + 1) Ω) :
    CIMKProves Ω := let ⟨_, a⟩ := kpu d₁; let ⟨_, b⟩ := kpu d₂; kpm (f a b)
private theorem kInps_toInputs (Δ : KInputBlock P) : Δ.toInputs = Δ.map .form := rfl
private theorem kBlk_inp_in (Δ : KInputBlock P) :
    (KBlock.inp Δ).innerSequent = ⟨Δ.toInputs, .none⟩ := rfl
private theorem kBlk_out_in (B : KOutBlock P) :
    (KBlock.out B).innerSequent = ⟨KInputBlock.toInputs B.inps, .form B.out⟩ := rfl
private theorem kSeq_prepend (Λ) (Γ : KSequent P) : Γ.prependInputs Λ = ⟨Λ + Γ.inputs, Γ.output⟩ :=
  rfl
private theorem kin_inpBlk (Δ : KInputBlock P) (φ : Formula P) :
    ((KBlock.inp Δ).innerSequent.addInpForm φ).inputs = (.form φ) ::ₘ Δ.toInputs := rfl
private theorem kin_outBlk (B : KOutBlock P) (φ : Formula P) :
    ((KBlock.out B).innerSequent.addInpForm φ).inputs = (.form φ) ::ₘ KInputBlock.toInputs B.inps :=
  rfl
private theorem k_rulek_out {h} (Λ : KInputContext P) (Δ : KInputBlock P) (B : KOutBlock P)
    (hp : CIMKDeriv h ⟨Λ, .block ⟨Δ + B.inps, B.out⟩⟩) :
    CIMKDeriv (h + 1) ⟨(.block Δ) ::ₘ Λ, .block B⟩ :=
  .rulek (.inp_out Δ B) (.out Λ ⟨Δ + B.inps, B.out⟩) (.inp ⟨Λ, .none⟩ Δ)
    (.out ((.block Δ) ::ₘ Λ) B) hp
private theorem kRulek_shape {Γ Γ₁ Γ₂ Γm : KSequent P} {B₁ B₂ Bm : KBlock P}
    (hM : KMergeBlocks B₁ B₂ Bm) (hP : KAddBlock Γ Bm Γm) (h₁ : KAddBlock Γ B₁ Γ₁)
    (h₂ : KAddBlock Γ₁ B₂ Γ₂) :
    (∃ (Γ₀ : KSequent P) (Δ₁ Δ₂ : KInputBlock P),
      Γ₂ = (Γ₀.addInpBlock Δ₁).addInpBlock Δ₂ ∧ Γm = Γ₀.addInpBlock (Δ₁ + Δ₂)) ∨
    (∃ (Λ : KInputContext P) (Δ Θ : KInputBlock P) (ψ : Formula P),
      Γ₂ = ⟨(.block Δ) ::ₘ Λ, .block ⟨Θ, ψ⟩⟩ ∧ Γm = ⟨Λ, .block ⟨Δ + Θ, ψ⟩⟩) := by
  rcases Γ with ⟨Λ, out⟩; cases hM with
  | inp_inp Δ₁ Δ₂ => cases hP; cases h₁; cases h₂; exact .inl ⟨⟨Λ, out⟩, Δ₁, Δ₂, rfl, rfl⟩
  | inp_out Δ B => cases hP; cases h₁; cases h₂; exact .inr ⟨Λ, Δ, B.inps, B.out, rfl, rfl⟩
  | out_inp B Θ =>
    cases hP; cases h₁; cases h₂
    exact .inr ⟨Λ, Θ, B.inps, B.out, rfl, by rw [Multiset.add_comm B.inps Θ]⟩
private theorem kobe {Θ₁ Θ₂ : KInputBlock P} {ψ : Formula P} (h : Θ₁ = Θ₂) :
    (KOutputPart.block ⟨Θ₁, ψ⟩ : KOutputPart P) = .block ⟨Θ₂, ψ⟩ := h ▸ rfl
private theorem kcd_bot {Γ : KSequent P} (h : .form .bot ∈ Γ.inputs) : CIMKDeriv 0 Γ :=
  let ⟨Λ', hEq⟩ := Multiset.exists_cons_of_mem h; kdc (.bbot ⟨Λ', Γ.output⟩) hEq.symm rfl
private theorem kcd_var {Γ : KSequent P} {p : P} (hi : .form (.var p) ∈ Γ.inputs)
    (ho : Γ.output = .form (.var p)) : CIMKDeriv 0 Γ :=
  let ⟨Λ', hEq⟩ := Multiset.exists_cons_of_mem hi; kdc (.id Λ' p) hEq.symm ho.symm
private theorem kPrune_add (a b : KInputContext P) (out : KOutputPart P) :
    (⟨a + b, out⟩ : KSequent P).prune.inputs = a + (⟨b, out⟩ : KSequent P).prune.inputs := by
  rcases out with _ | _ | _ <;> simp [Multiset.add_cons]
private theorem kHasBlock_cons {θ : Formula P} {Λ : KInputContext P} {out : KOutputPart P}
    (h : (⟨(.form θ) ::ₘ Λ, out⟩ : KSequent P).HasBlock) (y : KInputContext P) :
    (⟨y + Λ, out⟩ : KSequent P).HasBlock :=
  (KSequent.hasBlock_iff _).mpr (((KSequent.hasBlock_iff _).mp h).elim
    (fun ⟨Δ, hΔ⟩ ↦ .inl ⟨Δ, (Multiset.mem_cons.mp hΔ).elim (fun h ↦ by cases h)
      (fun hm ↦ Multiset.mem_add.mpr (.inr hm))⟩) .inr)
private theorem kcp_bland {u out} {φ ψ : Formula P}
    (d : CIMKProves ⟨(.form ψ) ::ₘ (.form φ) ::ₘ u, out⟩) :
    CIMKProves ⟨(.form (φ.and ψ)) ::ₘ u, out⟩ := kcp_1 d (fun h ↦ .bland (Γ := ⟨u, out⟩) h)
private theorem kcp_wland {Λ} {φ ψ : Formula P} (d₁ : CIMKProves ⟨Λ, .form φ⟩)
    (d₂ : CIMKProves ⟨Λ, .form ψ⟩) : CIMKProves ⟨Λ, .form (φ.and ψ)⟩ := kcp_2 d₁ d₂ (.wland · ·)
private theorem kcp_blor {u out} {φ ψ : Formula P} (d₁ : CIMKProves ⟨(.form φ) ::ₘ u, out⟩)
    (d₂ : CIMKProves ⟨(.form ψ) ::ₘ u, out⟩) : CIMKProves ⟨(.form (φ.or ψ)) ::ₘ u, out⟩ :=
  kcp_2 d₁ d₂ (fun a b ↦ .blor (Γ := ⟨u, out⟩) a b)
private theorem kcp_bimp {u out} {φ ψ : Formula P}
    (d₁ : CIMKProves ⟨(.form (φ.imp ψ)) ::ₘ (⟨u, out⟩ : KSequent P).prune.inputs, .form φ⟩)
    (d₂ : CIMKProves ⟨(.form ψ) ::ₘ u, out⟩) : CIMKProves ⟨(.form (φ.imp ψ)) ::ₘ u, out⟩ :=
  kcp_2 d₁ d₂ (fun a b ↦ .bimp (Γ := ⟨u, out⟩) a b)
private theorem kcp_wimp {Λ} {φ ψ : Formula P} (d : CIMKProves ⟨(.form φ) ::ₘ Λ, .form ψ⟩) :
    CIMKProves ⟨Λ, .form (φ.imp ψ)⟩ := kcp_1 d (.wimp ·)
private theorem kcp_bbox {u out} {φ : Formula P} (d : CIMKProves ⟨(.block {φ}) ::ₘ u, out⟩) :
    CIMKProves ⟨(.form φ.box) ::ₘ u, out⟩ := kcp_1 d (fun h ↦ .bbox (Γ := ⟨u, out⟩) h)
private theorem kcp_wdiam {Λ} {φ : Formula P} (d : CIMKProves ⟨Λ, .block ⟨0, φ⟩⟩) :
    CIMKProves ⟨Λ, .form φ.diam⟩ := kcp_1 d (.wdiam ·)
private theorem kcp_rulek_inp (Γ : KSequent P) (Δ₁ Δ₂ : KInputBlock P)
    (d : CIMKProves (Γ.addInpBlock (Δ₁ + Δ₂))) :
    CIMKProves ((Γ.addInpBlock Δ₁).addInpBlock Δ₂) :=
  kcp_1 d (.rulek (.inp_inp Δ₁ Δ₂) (.inp Γ (Δ₁ + Δ₂)) (.inp Γ Δ₁) (.inp (Γ.addInpBlock Δ₁) Δ₂))

private structure KReplCtx (Res : ℕ → KSequent P → Prop) : Prop where
  ofDeriv : ∀ {k} {Γ : KSequent P}, CIMKDeriv k Γ → Res k Γ
  mono : ∀ {k₁ k₂} {Γ : KSequent P}, k₁ ≤ k₂ → Res k₁ Γ → Res k₂ Γ
  bland : ∀ {k u out} {φ ψ}, Res k ⟨(.form ψ) ::ₘ (.form φ) ::ₘ u, out⟩ →
    Res (k + 1) ⟨(.form (φ.and ψ)) ::ₘ u, out⟩
  wland : ∀ {k₁ k₂ Λ} {φ ψ},
    Res k₁ ⟨Λ, .form φ⟩ → Res k₂ ⟨Λ, .form ψ⟩ → Res (max k₁ k₂ + 1) ⟨Λ, .form (φ.and ψ)⟩
  blor : ∀ {k₁ k₂ u out} {φ ψ}, Res k₁ ⟨(.form φ) ::ₘ u, out⟩ →
    Res k₂ ⟨(.form ψ) ::ₘ u, out⟩ → Res (max k₁ k₂ + 1) ⟨(.form (φ.or ψ)) ::ₘ u, out⟩
  wlorL : ∀ {k Λ} {φ ψ : Formula P}, Res k ⟨Λ, .form φ⟩ → Res (k + 1) ⟨Λ, .form (φ.or ψ)⟩
  wlorR : ∀ {k Λ} {φ ψ : Formula P}, Res k ⟨Λ, .form ψ⟩ → Res (k + 1) ⟨Λ, .form (φ.or ψ)⟩
  bimp : ∀ {k₁ k₂ u out} {φ ψ},
    Res k₁ ⟨(.form (φ.imp ψ)) ::ₘ ((⟨u, out⟩ : KSequent P).prune).inputs, .form φ⟩ →
    Res k₂ ⟨(.form ψ) ::ₘ u, out⟩ → Res (max k₁ k₂ + 1) ⟨(.form (φ.imp ψ)) ::ₘ u, out⟩
  wimp : ∀ {k Λ} {φ ψ}, Res k ⟨(.form φ) ::ₘ Λ, .form ψ⟩ → Res (k + 1) ⟨Λ, .form (φ.imp ψ)⟩
  bbox : ∀ {k u out} {φ}, Res k ⟨(.block {φ}) ::ₘ u, out⟩ → Res (k + 1) ⟨(.form φ.box) ::ₘ u, out⟩
  wdiam : ∀ {k Λ} {φ}, Res k ⟨Λ, .block ⟨0, φ⟩⟩ → Res (k + 1) ⟨Λ, .form φ.diam⟩
  rulek_inp : ∀ {k} (Γ : KSequent P) (Δ₁ Δ₂ : KInputBlock P),
    Res k (Γ.addInpBlock (Δ₁ + Δ₂)) → Res (k + 1) ((Γ.addInpBlock Δ₁).addInpBlock Δ₂)
  rulek_out : ∀ {k} (Λ : KInputContext P) (Δ : KInputBlock P) (B : KOutBlock P),
    Res k ⟨Λ, .block ⟨Δ + B.inps, B.out⟩⟩ → Res (k + 1) ⟨(.block Δ) ::ₘ Λ, .block B⟩
private theorem kdl : KReplCtx (CIMKDerivLe (P := P)) where
  ofDeriv d := klm le_rfl d; mono hle d := d.mono hle
  bland d := kdl_1 d (fun h ↦ .bland (Γ := ⟨_, _⟩) h); wland d₁ d₂ := kdl_2 d₁ d₂ (.wland · ·)
  blor d₁ d₂ := kdl_2 d₁ d₂ (fun a b ↦ .blor (Γ := ⟨_, _⟩) a b)
  wlorL d := kdl_1 d (.wlorL ·); wlorR d := kdl_1 d (.wlorR ·)
  bimp d₁ d₂ := kdl_2 d₁ d₂ (fun a b ↦ .bimp (Γ := ⟨_, _⟩) a b); wimp d := kdl_1 d (.wimp ·)
  bbox d := kdl_1 d (fun h ↦ .bbox (Γ := ⟨_, _⟩) h); wdiam d := kdl_1 d (.wdiam ·)
  rulek_inp _ Δ₁ Δ₂ d := kdl_1 d (.rulek (.inp_inp Δ₁ Δ₂) (.inp _ _) (.inp _ _) (.inp _ _))
  rulek_out _ _ _ d := kdl_1 d (k_rulek_out _ _ _)
private theorem kcp : KReplCtx (fun (_ : ℕ) (Γ : KSequent P) ↦ CIMKProves Γ) where
  ofDeriv := kpm; mono _ d := d; bland := kcp_bland; wland := kcp_wland; blor := kcp_blor
  wlorL d := kcp_1 d (.wlorL ·); wlorR d := kcp_1 d (.wlorR ·); bimp := kcp_bimp; wimp := kcp_wimp
  bbox := kcp_bbox; wdiam := kcp_wdiam; rulek_inp := kcp_rulek_inp
  rulek_out _ _ _ d := kcp_1 d (k_rulek_out _ _ _)
private structure KHasQProp (Q : KSequent P → Prop) : Prop where
  bland : ∀ {v out φ ψ}, Q ⟨(.form (φ.and ψ)) ::ₘ v, out⟩ → Q ⟨(.form ψ) ::ₘ (.form φ) ::ₘ v, out⟩
  wland : ∀ {u φ ψ}, Q ⟨u, .form (φ.and ψ)⟩ → Q ⟨u, .form φ⟩ ∧ Q ⟨u, .form ψ⟩
  blor : ∀ {v out φ ψ},
    Q ⟨(.form (φ.or ψ)) ::ₘ v, out⟩ → Q ⟨(.form φ) ::ₘ v, out⟩ ∧ Q ⟨(.form ψ) ::ₘ v, out⟩
  wlor : ∀ {u φ ψ}, Q ⟨u, .form (φ.or ψ)⟩ → Q ⟨u, .form φ⟩ ∧ Q ⟨u, .form ψ⟩
  bimp : ∀ {v out φ ψ}, Q ⟨(.form (φ.imp ψ)) ::ₘ v, out⟩ →
    Q ⟨(.form (φ.imp ψ)) ::ₘ ((⟨v, out⟩ : KSequent P).prune).inputs, .form φ⟩ ∧
      Q ⟨(.form ψ) ::ₘ v, out⟩
  wimp : ∀ {u φ ψ}, Q ⟨u, .form (φ.imp ψ)⟩ → Q ⟨(.form φ) ::ₘ u, .form ψ⟩
  bbox : ∀ {v out φ}, Q ⟨(.block {φ}) ::ₘ v, out⟩
  wdiam : ∀ {u φ}, Q ⟨u, .block ⟨0, φ⟩⟩
  rulek_inp : ∀ {v out} (Δ₁ Δ₂ : KInputBlock P), Q ((⟨v, out⟩ : KSequent P).addInpBlock (Δ₁ + Δ₂))
  rulek_out : ∀ {v} (Θ : KInputBlock P) (ψ : Formula P), Q ⟨v, .block ⟨Θ, ψ⟩⟩
private theorem khqT : KHasQProp (P := P) (fun _ ↦ True) where
  bland _ := trivial; wland _ := ⟨trivial, trivial⟩; blor _ := ⟨trivial, trivial⟩
  wlor _ := ⟨trivial, trivial⟩; bimp _ := ⟨trivial, trivial⟩; wimp _ := trivial
  bbox := trivial; wdiam := trivial; rulek_inp _ _ := trivial; rulek_out _ _ := trivial
private structure KInpH (h : ℕ) (Res : ℕ → KSequent P → Prop)
    (R A u : KInputContext P) (out : KOutputPart P) : Prop where
  bot : .form .bot ∈ R → Res h ⟨A + u, out⟩ := by intros; simp_all
  var : ∀ p, .form (.var p) ∈ R → out = .form (.var p) → Res h ⟨A + u, out⟩ := by intros; simp_all
  and : ∀ {k} {Γ₀ : KSequent P} {φ ψ}, k + 1 ≤ h → .form (φ.and ψ) ∈ R →
    R + u = (.form (φ.and ψ)) ::ₘ Γ₀.inputs → out = Γ₀.output →
    CIMKDeriv k ((Γ₀.addInpForm φ).addInpForm ψ) → Res h ⟨A + u, out⟩ := by intros; simp_all
  or : ∀ {k₁ k₂} {Γ₀ : KSequent P} {φ ψ}, max k₁ k₂ + 1 ≤ h → .form (φ.or ψ) ∈ R →
    R + u = (.form (φ.or ψ)) ::ₘ Γ₀.inputs → out = Γ₀.output → CIMKDeriv k₁ (Γ₀.addInpForm φ) →
    CIMKDeriv k₂ (Γ₀.addInpForm ψ) → Res h ⟨A + u, out⟩ := by intros; simp_all
  imp : ∀ {k₁ k₂} {Γ₀ : KSequent P} {φ ψ}, max k₁ k₂ + 1 ≤ h → .form (φ.imp ψ) ∈ R →
    R + u = (.form (φ.imp ψ)) ::ₘ Γ₀.inputs → out = Γ₀.output →
    CIMKDeriv k₁ ⟨(.form (φ.imp ψ)) ::ₘ Γ₀.prune.inputs, .form φ⟩ →
    CIMKDeriv k₂ (Γ₀.addInpForm ψ) → Res h ⟨A + u, out⟩ := by intros; simp_all
  box : ∀ {k} {Γ₀ : KSequent P} {φ}, k + 1 ≤ h → .form φ.box ∈ R →
    R + u = (.form φ.box) ::ₘ Γ₀.inputs → out = Γ₀.output → CIMKDeriv k (Γ₀.addInpBlock {φ}) →
    Res h ⟨A + u, out⟩ := by intros; simp_all
  wbox : ∀ {k Λ₀} {Δ : KInputBlock P} {φ}, k + 1 ≤ h → .block Δ ∈ R →
    R + u = (.block Δ) ::ₘ Λ₀ → out = .form φ.box → CIMKDeriv k ⟨Δ.toInputs, .form φ⟩ →
    Res h ⟨A + u, out⟩ := by intros; simp_all
  diam : ∀ {k} {Γ₀ Ω : KSequent P} {φ} {D}, k + 1 ≤ h → .form φ.diam ∈ R →
    R + u = (.form φ.diam) ::ₘ Ω.inputs → out = Ω.output → KAddBlock Γ₀ D Ω →
    CIMKDeriv k (D.innerSequent.addInpForm φ) → Res h ⟨A + u, out⟩ := by intros; simp_all
  diamBlk : ∀ {k} {Γ₀ : KSequent P} {Δ : KInputBlock P} {φ v}, k + 1 ≤ h → .form φ.diam ∉ R →
    u = (.form φ.diam) ::ₘ v → .block Δ ∈ R → R + v = (.block Δ) ::ₘ Γ₀.inputs → out = Γ₀.output →
    CIMKDeriv k ((KBlock.inp Δ).innerSequent.addInpForm φ) →
    Res h ⟨A + u, out⟩ := by intros; simp_all
  rulekInp : ∀ {k} {Γ₀ : KSequent P} {Δ₁ Δ₂ : KInputBlock P}, k + 1 ≤ h → .block Δ₁ ∈ R →
    R + u = (.block Δ₁) ::ₘ (.block Δ₂) ::ₘ Γ₀.inputs → out = Γ₀.output →
    CIMKDeriv k (Γ₀.addInpBlock (Δ₁ + Δ₂)) → Res h ⟨A + u, out⟩ := by intros; simp_all
  rulekOut : ∀ {k Λ₀} {Δ Θ : KInputBlock P} {ψ}, k + 1 ≤ h → .block Δ ∈ R →
    R + u = (.block Δ) ::ₘ Λ₀ → out = .block ⟨Θ, ψ⟩ →
    CIMKDeriv k ⟨Λ₀, .block ⟨Δ + Θ, ψ⟩⟩ → Res h ⟨A + u, out⟩ := by intros; simp_all

private theorem kInpRep {h h' : ℕ} {Res : ℕ → KSequent P → Prop}
    (rc : KReplCtx Res) {Q : KSequent P → Prop} (hQp : KHasQProp Q)
    (R A u : KInputContext P) (out : KOutputPart P) (hh' : h' ≤ h) (hQ : Q ⟨u, out⟩)
    (ih : ∀ k < h', ∀ {v out'}, Q ⟨v, out'⟩ → CIMKDeriv k ⟨R + v, out'⟩ → Res k ⟨A + v, out'⟩)
    (H : KInpH h Res R A u out) (d : CIMKDeriv h' ⟨R + u, out⟩) : Res h ⟨A + u, out⟩ := by
  generalize hS : (⟨R + u, out⟩ : KSequent P) = S at d
  rcases KSequent.ext_iff.mp hS with ⟨hin, hout⟩; dsimp only at hin hout
  let rwOut {out' k'} (hle : k' ≤ h) (r : Res k' ⟨A + u, out'⟩) (ho : out' = out) :
      Res h ⟨A + u, out⟩ := rc.mono hle (krc r rfl ho)
  let ih1 {k v out' e} (hk : k < h') (hq : Q ⟨e ::ₘ v, out'⟩) {Γ₀ : KSequent P}
      (d' : CIMKDeriv k Γ₀) (hi : Γ₀.inputs = e ::ₘ (R + v)) (ho : Γ₀.output = out') :
      Res k ⟨e ::ₘ (A + v), out'⟩ :=
    kri (ih k hk hq (kdc d' (hi.trans (kac e R v)) ho)) (kac e A v).symm
  cases d with
  | bbot _ =>
    if hm : .form .bot ∈ R then exact H.bot hm
    else
      obtain ⟨_, hu, _⟩ := kms_ne_add hm hin
      exact rc.mono (by omega) (rc.ofDeriv (kcd_bot (by simp [hu])))
  | id _ p =>
    if hm : .form (.var p) ∈ R then exact H.var p hm hout
    else
      obtain ⟨_, hu, _⟩ := kms_ne_add hm hin
      exact rc.mono (by omega) (rc.ofDeriv (kcd_var (by simp [hu]) hout))
  | @bland k _ φ ψ hp =>
    if hm : .form (φ.and ψ) ∈ R then exact H.and hh' hm hin hout hp
    else
      obtain ⟨v, hu, hΓ₀⟩ := kms_ne_add hm hin; rw [hu, kadc]
      exact rc.mono hh' (rc.bland (kri (ih k (by omega) (hQp.bland (hu ▸ hQ))
        (kdc hp (by rw [kai, kai, hΓ₀, kadc, kadc]) hout.symm)) (by rw [← kac, ← kac])))
  | @wland k₁ k₂ _ _ _ hp₁ hp₂ =>
    obtain ⟨hq₁, hq₂⟩ := hQp.wland (hout ▸ hQ)
    exact rwOut hh' (rc.wland (ih k₁ (by omega) hq₁ (kdc hp₁ hin.symm rfl))
      (ih k₂ (by omega) hq₂ (kdc hp₂ hin.symm rfl))) hout.symm
  | @blor k₁ k₂ _ φ ψ hp₁ hp₂ =>
    if hm : .form (φ.or ψ) ∈ R then exact H.or hh' hm hin hout hp₁ hp₂
    else
      obtain ⟨v, hu, hΓ₀⟩ := kms_ne_add hm hin; obtain ⟨hq₁, hq₂⟩ := hQp.blor (hu ▸ hQ)
      rw [hu, kadc]
      exact rc.mono hh' (rc.blor (ih1 (by omega) hq₁ hp₁ (by rw [kai, hΓ₀]) hout.symm)
        (ih1 (by omega) hq₂ hp₂ (by rw [kai, hΓ₀]) hout.symm))
  | @wlorL k _ _ _ hp =>
    exact rwOut hh'
      (rc.wlorL (ih k (by omega) (hQp.wlor (hout ▸ hQ)).1 (kdc hp hin.symm rfl))) hout.symm
  | @wlorR k _ _ _ hp =>
    exact rwOut hh'
      (rc.wlorR (ih k (by omega) (hQp.wlor (hout ▸ hQ)).2 (kdc hp hin.symm rfl))) hout.symm
  | @bimp k₁ k₂ Γ₀ φ ψ hp₁ hp₂ =>
    if hm : .form (φ.imp ψ) ∈ R then exact H.imp hh' hm hin hout hp₁ hp₂
    else
      obtain ⟨v, hu, hΓ₀⟩ := kms_ne_add hm hin; obtain ⟨hq₁, hq₂⟩ := hQp.bimp (hu ▸ hQ)
      have hΓeq : Γ₀ = ⟨R + v, out⟩ := KSequent.ext hΓ₀ hout.symm
      rw [hu, kadc]; exact rc.mono hh' (rc.bimp (kri (ih k₁ (by omega) hq₁
        (kdi hp₁ (by rw [hΓeq, kPrune_add, kac]))) (by rw [← kac, kPrune_add]))
        (ih1 (by omega) hq₂ hp₂ (by rw [kai, hΓ₀]) hout.symm))
  | @wimp k _ _ _ hp =>
    exact rwOut hh' (rc.wimp (ih1 (by omega)
      (hQp.wimp (by dsimp only at hout; exact hout ▸ hQ)) hp
      (by dsimp only at hin ⊢; rw [← hin]) rfl)) hout.symm
  | @bbox k _ φ hp =>
    if hm : .form φ.box ∈ R then exact H.box hh' hm hin hout hp
    else
      obtain ⟨v, hu, hΓ₀⟩ := kms_ne_add hm hin; rw [hu, kadc]
      exact rc.mono hh' (rc.bbox (ih1 (by omega) hQp.bbox hp (by rw [kab, hΓ₀]) hout.symm))
  | @wbox _ _ Δ _ hp =>
    if hm : .block Δ ∈ R then exact H.wbox hh' hm hin hout hp
    else
      obtain ⟨v, hu, _⟩ := kms_ne_add hm hin
      exact rc.mono hh' (rc.ofDeriv (kdc (.wbox (A + v) Δ hp) (by rw [hu, kac]) hout.symm))
  | @bdiam _ _ _ φ _ hAdd hp =>
    if hm : .form φ.diam ∈ R then exact H.diam hh' hm hin hout hAdd hp
    else
      obtain ⟨v, hu, hΩ⟩ := kms_ne_add hm hin; cases hAdd with
      | inp _ Δ =>
        rw [kab] at hΩ
        if hΔ : .block Δ ∈ R then exact H.diamBlk hh' hm hu hΔ hΩ.symm hout hp
        else
          obtain ⟨w, hv, _⟩ := kms_ne_add hΔ hΩ.symm
          exact rc.mono hh' (rc.ofDeriv
            (kdi (.bdiam (.inp ⟨A + w, out⟩ Δ) hp) (by rw [kab, hu, hv, ← kac, ← kac])))
      | out _ B =>
        exact rc.mono hh' (rc.ofDeriv
          (kdc (.bdiam (.out (A + v) B) hp) (by rw [kai, hu, ← kac]) hout.symm))
  | @wdiam k _ φ hp =>
    exact rwOut hh' (rc.wdiam (ih k (by omega) (v := u)
      (out' := .block ⟨0, φ⟩) hQp.wdiam (kdc hp hin.symm rfl))) hout.symm
  | @rulek k _ _ _ _ _ _ _ hM hP ha₁ ha₂ hp =>
    rcases kRulek_shape hM hP ha₁ ha₂ with ⟨Γ₀, Δ₁, Δ₂, hEq₂, hEqm⟩ | ⟨_, Δ, Θ, ψ, hEq₂, hEqm⟩
    · have hin' := hin.trans (ki hEq₂); have hout' := hout.trans (ko hEq₂)
      rw [kab, kab] at hin'; rw [koba, koba] at hout'
      if h1 : .block Δ₁ ∈ R then exact H.rulekInp hh' h1 (hin'.trans ksw_bb) hout' (hEqm ▸ hp) else
      if h2 : .block Δ₂ ∈ R then
        exact H.rulekInp hh' h2 hin' hout' ((add_comm Δ₁ Δ₂) ▸ hEqm ▸ hp)
      else
        obtain ⟨_, hu₁, hin1⟩ := kms_ne_add h2 hin'
        obtain ⟨v₂, hv₁, hΓ₀⟩ := kms_ne_add h1 hin1.symm
        rw [hu₁, hv₁, kadc, kadc]; exact rc.mono hh' (rc.rulek_inp ⟨A + v₂, out⟩ Δ₁ Δ₂
          (ih1 (by omega) (hQp.rulek_inp (v := v₂) (out := out) Δ₁ Δ₂) hp
            (by rw [hEqm, kab, hΓ₀]) (by rw [hEqm, koba, ← hout'])))
    · have hin' := hin.trans (ki hEq₂); have hout' := hout.trans (ko hEq₂); dsimp only at hin' hout'
      if hR : .block Δ ∈ R then exact H.rulekOut hh' hR hin' hout' (hEqm ▸ hp)
      else
        obtain ⟨v, hu, hΛ₀⟩ := kms_ne_add hR hin'; rw [hu, kadc]
        exact rc.mono hh' (krc (rc.rulek_out (A + v) Δ ⟨Θ, ψ⟩ (ih k (by omega)
          (hQp.rulek_out (v := v) (Δ + Θ) ψ) (kdc hp (by rw [hEqm]; exact hΛ₀) (by rw [hEqm]))))
          rfl hout'.symm)
private theorem kOutRep {h h' : ℕ} {Res : ℕ → KSequent P → Prop}
    (rc : KReplCtx Res) (A_old A_new Θ : KInputBlock P) (φ ψ : Formula P) (Λ : KInputContext P)
    (hh' : h' ≤ h) (ih : ∀ k < h', ∀ {Λ' Θ'},
      CIMKDeriv k ⟨Λ', .block ⟨A_old + Θ', φ⟩⟩ → Res k ⟨Λ', .block ⟨A_new + Θ', ψ⟩⟩)
    (hBdiamOut : ∀ {k Λ₀} {χ : Formula P}, k + 1 ≤ h → Λ = (.form χ.diam) ::ₘ Λ₀ →
      CIMKDeriv k ⟨(.form χ) ::ₘ (A_old + Θ).toInputs, .form φ⟩ →
      Res h ⟨(.form χ.diam) ::ₘ Λ₀, .block ⟨A_new + Θ, ψ⟩⟩)
    (d : CIMKDeriv h' ⟨Λ, .block ⟨A_old + Θ, φ⟩⟩) : Res h ⟨Λ, .block ⟨A_new + Θ, ψ⟩⟩ := by
  generalize hS : (⟨Λ, .block ⟨A_old + Θ, φ⟩⟩ : KSequent P) = S at d
  rcases KSequent.ext_iff.mp hS with ⟨hin, hout⟩; dsimp only at hin hout
  cases d with
  | bbot _ => exact rc.mono (Nat.zero_le h) (rc.ofDeriv (kcd_bot (by simp [hin])))
  | id _ _ | wland _ _ | wlorL _ | wlorR _ | wimp _ | wbox _ _ _ | wdiam _ => cases hout
  | @bland k Γ₀ _ _ hp =>
    rcases Γ₀ with ⟨u, _⟩; cases hout; rw [hin]; exact rc.mono hh' (rc.bland (ih k (by omega) hp))
  | @blor k₁ k₂ Γ₀ _ _ hp₁ hp₂ =>
    rcases Γ₀ with ⟨u, _⟩; cases hout; rw [hin]
    exact rc.mono hh' (rc.blor (ih k₁ (by omega) hp₁) (ih k₂ (by omega) hp₂))
  | @bimp _ k₂ Γ₀ _ _ hp₁ hp₂ =>
    rcases Γ₀ with ⟨u, _⟩; cases hout; rw [hin]
    exact rc.mono hh' (rc.bimp (rc.ofDeriv hp₁) (ih k₂ (by omega) hp₂))
  | @bbox k Γ₀ _ hp =>
    rcases Γ₀ with ⟨u, _⟩; cases hout; rw [hin]; exact rc.mono hh' (rc.bbox (ih k (by omega) hp))
  | @bdiam _ Γ₀ _ _ _ hAdd hp =>
    cases hAdd with
    | inp _ Δ =>
      rcases Γ₀ with ⟨u, _⟩; rw [KSequent.addInpForm_output, KSequent.addInpBlock_output] at hout
      subst hout; exact rc.mono hh' (rc.ofDeriv (kdi
        (.bdiam (.inp ⟨u, .block ⟨A_new + Θ, ψ⟩⟩ Δ) hp) (by simpa using hin.symm)))
    | out _ B =>
      obtain ⟨hB, rfl⟩ := kob hout
      exact kri (hBdiamOut hh' hin (kdc hp (by rw [kin_outBlk, ← hB]) rfl)) hin.symm
  | @rulek k _ _ _ _ _ _ _ hM hP ha₁ ha₂ hp =>
    rcases kRulek_shape hM hP ha₁ ha₂ with ⟨⟨u, _⟩, Δ₁, Δ₂, rfl, rfl⟩ | ⟨Λ₀, Δ, _, _, hEq₂, hEqm⟩
    · cases hout; rw [hin]
      exact rc.mono hh' (rc.rulek_inp ⟨u, .block ⟨A_new + Θ, ψ⟩⟩ Δ₁ Δ₂ (ih k (by omega) hp))
    · obtain ⟨hΘ', rfl⟩ := kob (hout.trans (ko hEq₂))
      have hr := ih k (by omega) (Λ' := Λ₀) (Θ' := Δ + Θ)
        (kdc hp (by rw [hEqm]) (by rw [hEqm, ← hΘ']; exact kobe (by ac_rfl)))
      exact rc.mono hh' (kri (rc.rulek_out Λ₀ Δ ⟨A_new + Θ, ψ⟩ (krc hr rfl
        (kobe (by dsimp only; ac_rfl)))) ((ki hEq₂).symm.trans hin.symm))
end Helpers

/-! ### Height-Preserving Invertibility in $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$ -/

section Invertibility
variable {P : Type u}
private theorem kInv_inpForm_aux (θ : Formula P) (A : KInputContext P) {h : ℕ}
    {Λ : KInputContext P} {out : KOutputPart P} (hd : CIMKDerivLe h ⟨(.form θ) ::ₘ Λ, out⟩)
    (hNB : θ ≠ .bot := by simp) (hNV : ∀ p, θ ≠ .var p := by intro _ h; cases h)
    (hND : ∀ φ : Formula P, θ ≠ φ.diam := by intro _ h; cases h)
    (hAnd : ∀ (Γ₀ : KSequent P) φ ψ k, θ = φ.and ψ →
      CIMKDeriv k ((Γ₀.addInpForm φ).addInpForm ψ) → CIMKDerivLe k ⟨A + Γ₀.inputs, Γ₀.output⟩ :=
      by intro _ _ _ _ h; cases h)
    (hOr : ∀ (Γ₀ : KSequent P) φ ψ k₁ k₂, θ = φ.or ψ → CIMKDeriv k₁ (Γ₀.addInpForm φ) →
      CIMKDeriv k₂ (Γ₀.addInpForm ψ) → CIMKDerivLe (max k₁ k₂) ⟨A + Γ₀.inputs, Γ₀.output⟩ :=
      by intro _ _ _ _ _ h; cases h)
    (hImp : ∀ (Γ₀ : KSequent P) φ ψ k₁ k₂, θ = φ.imp ψ →
      CIMKDeriv k₁ ⟨(.form (φ.imp ψ)) ::ₘ Γ₀.prune.inputs, .form φ⟩ →
      CIMKDeriv k₂ (Γ₀.addInpForm ψ) →
      CIMKDerivLe (max k₁ k₂ + 1) ⟨A + Γ₀.inputs, Γ₀.output⟩ := by intro _ _ _ _ _ h; cases h)
    (hBox : ∀ (Γ₀ : KSequent P) φ k, θ = φ.box → CIMKDeriv k (Γ₀.addInpBlock {φ}) →
      CIMKDerivLe k ⟨A + Γ₀.inputs, Γ₀.output⟩ := by intro _ _ _ h; cases h) :
    CIMKDerivLe h ⟨A + Λ, out⟩ := by
  induction h using Nat.strong_induction_on generalizing Λ out with
  | ind h ih =>
    obtain ⟨_, hh', d⟩ := klu hd
    let kc {k₀} {Γ₀ : KSequent P} {ψ : Formula P} (r : CIMKDerivLe k₀ ⟨A + Γ₀.inputs, Γ₀.output⟩)
        (hle : k₀ ≤ h) (hm : .form ψ ∈ ({.form θ} : KInputContext P))
        (hin : {.form θ} + Λ = (.form ψ) ::ₘ Γ₀.inputs) (ho : out = Γ₀.output) :
        CIMKDerivLe h ⟨A + Λ, out⟩ :=
      krc (r.mono hle) (congrArg (A + ·) (kms_sgl ((kmem_f1 hm).symm ▸ hin)).symm) ho.symm
    exact kInpRep kdl khqT {.form θ} A Λ out hh' trivial
      (fun k _ {_ _} _ d' ↦ ih k (by omega) (klm le_rfl (kdi d' ksa)))
      { bot := fun hm ↦ absurd (kmem_f1 hm).symm hNB
        var := fun p hm _ ↦ absurd (kmem_f1 hm).symm (hNV p)
        and := fun hle hm hin ho hp ↦ kc (hAnd _ _ _ _ (kmem_f1 hm).symm hp) (by omega) hm hin ho
        or := fun hle hm hin ho h₁ h₂ ↦
          kc (hOr _ _ _ _ _ (kmem_f1 hm).symm h₁ h₂) (by omega) hm hin ho
        imp := fun hle hm hin ho h₁ h₂ ↦
          kc (hImp _ _ _ _ _ (kmem_f1 hm).symm h₁ h₂) hle hm hin ho
        box := fun hle hm hin ho hp ↦ kc (hBox _ _ _ (kmem_f1 hm).symm hp) (by omega) hm hin ho
        diam := fun _ hm _ _ _ _ ↦ absurd (kmem_f1 hm).symm (hND _) } (kdi d ksa.symm)

/-- Height-preserving invertibility of $\land^\bullet$. -/
theorem cimkDerivLe_inv_bland {h : ℕ} {Γ : KSequent P} {φ ψ : Formula P}
    (hd : CIMKDerivLe h (Γ.addInpForm (φ.and ψ))) :
    CIMKDerivLe h ((Γ.addInpForm φ).addInpForm ψ) :=
  kri (kInv_inpForm_aux (φ.and ψ) {.form ψ, .form φ} hd (hAnd := fun _ _ _ _ hθ hp ↦ by
    rcases Formula.and.inj hθ.symm with ⟨rfl, rfl⟩
    exact klc le_rfl hp (by dsimp only; rw [kai, kai, k_pair_add]) rfl)) (by rw [k_pair_add, kai])
private theorem kInv_blor_aux {h : ℕ} {Γ : KSequent P} {φ ψ χ : Formula P}
    (hpick : ∀ {k₁ k₂ : ℕ} {Γ₀ : KSequent P}, CIMKDeriv k₁ (Γ₀.addInpForm φ) →
      CIMKDeriv k₂ (Γ₀.addInpForm ψ) → CIMKDerivLe (max k₁ k₂) (Γ₀.addInpForm χ))
    (hd : CIMKDerivLe h (Γ.addInpForm (φ.or ψ))) : CIMKDerivLe h (Γ.addInpForm χ) :=
  kri (kInv_inpForm_aux (φ.or ψ) {.form χ} hd (hOr := fun _ _ _ _ _ hθ hp₁ hp₂ ↦ by
    rcases Formula.or.inj hθ.symm with ⟨rfl, rfl⟩; exact kri (hpick hp₁ hp₂) ksa)) ksa
/-- Height-preserving invertibility of $\lor^\bullet$ (left premise). -/
theorem cimkDerivLe_inv_blor_left {h : ℕ} {Γ : KSequent P} {φ ψ : Formula P}
    (hd : CIMKDerivLe h (Γ.addInpForm (φ.or ψ))) : CIMKDerivLe h (Γ.addInpForm φ) :=
  kInv_blor_aux (fun {k₁ k₂ _} hp₁ _ ↦ klm (Nat.le_max_left k₁ k₂) hp₁) hd
/-- Height-preserving invertibility of $\lor^\bullet$ (right premise). -/
theorem cimkDerivLe_inv_blor_right {h : ℕ} {Γ : KSequent P} {φ ψ : Formula P}
    (hd : CIMKDerivLe h (Γ.addInpForm (φ.or ψ))) : CIMKDerivLe h (Γ.addInpForm ψ) :=
  kInv_blor_aux (fun {k₁ k₂ _} _ hp₂ ↦ klm (Nat.le_max_right k₁ k₂) hp₂) hd
/-- Height-preserving invertibility of $\Box^\bullet$. -/
theorem cimkDerivLe_inv_bbox {h : ℕ} {Γ : KSequent P} {φ : Formula P}
    (hd : CIMKDerivLe h (Γ.addInpForm φ.box)) : CIMKDerivLe h (Γ.addInpBlock {φ}) :=
  kri (kInv_inpForm_aux φ.box {.block {φ}} hd (hBox := fun _ _ _ hθ hp ↦ by
    rcases Formula.box.inj hθ.symm with rfl; exact klc le_rfl hp ksa rfl)) ksa
/-- Height-preserving invertibility of $\to^\bullet$ (right premise). -/
theorem cimkDerivLe_inv_bimp_right {h : ℕ} {Γ : KSequent P} {φ ψ : Formula P}
    (hd : CIMKDerivLe h (Γ.addInpForm (φ.imp ψ))) : CIMKDerivLe h (Γ.addInpForm ψ) :=
  kri (kInv_inpForm_aux (φ.imp ψ) {.form ψ} hd (hImp := fun _ _ _ h₁ h₂ hθ _ hp₂ ↦ by
    rcases Formula.imp.inj hθ.symm with ⟨rfl, rfl⟩
    exact klc ((Nat.le_max_right h₁ h₂).trans (Nat.le_succ _)) hp₂ ksa rfl)) ksa
private theorem kInv_outForm_aux (θ : Formula P) (A : KInputContext P) (out₁ : KOutputPart P)
    {h : ℕ} {Λ : KInputContext P} (hd : CIMKDerivLe h ⟨Λ, .form θ⟩)
    (hBimpCtx : ∀ Λ₀ k₁ (φ₀ ψ₀ : Formula P),
      CIMKDeriv k₁ ⟨(.form (φ₀.imp ψ₀)) ::ₘ Λ₀, .form φ₀⟩ → CIMKDerivLe k₁
        ⟨(.form (φ₀.imp ψ₀)) ::ₘ (⟨A + Λ₀, out₁⟩ : KSequent P).prune.inputs, .form φ₀⟩)
    (hWland : ∀ Λ₀ (φ₀ ψ₀ : Formula P) k₁ k₂, θ = φ₀.and ψ₀ → CIMKDeriv k₁ ⟨Λ₀, .form φ₀⟩ →
      CIMKDeriv k₂ ⟨Λ₀, .form ψ₀⟩ → CIMKDerivLe (max k₁ k₂) ⟨A + Λ₀, out₁⟩ :=
      by intro _ _ _ _ _ h; cases h)
    (hWimp : ∀ Λ₀ (φ₀ ψ₀ : Formula P) k, θ = φ₀.imp ψ₀ → CIMKDeriv k ⟨(.form φ₀) ::ₘ Λ₀, .form ψ₀⟩ →
      CIMKDerivLe k ⟨A + Λ₀, out₁⟩ := by intro _ _ _ _ h; cases h)
    (hWdiam : ∀ Λ₀ (φ₀ : Formula P) k, θ = φ₀.diam → CIMKDeriv k ⟨Λ₀, .block ⟨0, φ₀⟩⟩ →
      CIMKDerivLe k ⟨A + Λ₀, out₁⟩ := by intro _ _ _ h; cases h)
    (hNV : ∀ p, θ ≠ .var p := by intro _ h; cases h)
    (hNO : ∀ (φ₀ ψ₀ : Formula P), θ ≠ φ₀.or ψ₀ := by intro _ _ h; cases h)
    (hNB : ∀ (φ₀ : Formula P), θ ≠ φ₀.box := by intro _ h; cases h) :
    CIMKDerivLe h ⟨A + Λ, out₁⟩ := by
  induction h using Nat.strong_induction_on generalizing Λ with
  | ind h ih =>
    obtain ⟨_, hh', d⟩ := klu hd
    let ihk {k} (hk : k < h) {Γ₀ : KSequent P} (d' : CIMKDeriv k Γ₀) (ho : Γ₀.output = .form θ) :
        CIMKDerivLe k ⟨A + Γ₀.inputs, out₁⟩ := ih k hk (klm le_rfl (kdc d' rfl ho))
    generalize hS : (⟨Λ, .form θ⟩ : KSequent P) = S at d
    rcases KSequent.ext_iff.mp hS with ⟨hin, hout⟩; dsimp only at hin hout
    cases d with
    | bbot _ => exact klm (Nat.zero_le h) (kcd_bot (by simp [hin]))
    | id _ p => exact absurd (kof hout) (hNV p)
    | @bland k Γ₀ φ ψ hp =>
      rw [hin, kai, ← kac]
      exact kdl.mono hh' (kdl.bland
        (kri (ihk (by omega) hp hout.symm) (by rw [kai, kai, kadc, kadc])))
    | @wland k₁ k₂ Λ₀ φ ψ hp₁ hp₂ =>
      exact kri ((hWland Λ₀ φ ψ k₁ k₂ (kof hout) hp₁ hp₂).mono (by omega)) (by rw [hin])
    | @blor k₁ k₂ Γ₀ _ _ hp₁ hp₂ =>
      rw [hin, kai, ← kac]; exact kdl.mono hh' (kdl.blor (kri (ihk (by omega) hp₁ hout.symm)
        (kac _ _ _).symm) (kri (ihk (by omega) hp₂ hout.symm) (kac _ _ _).symm))
    | wlorL _ | wlorR _ => exact absurd (kof hout) (hNO _ _)
    | @bimp k₁ _ Γ₀ φ ψ hp₁ hp₂ =>
      have hpr : Γ₀.prune.inputs = Γ₀.inputs := by
        rcases Γ₀ with ⟨_, _ | _ | _⟩ <;> [rfl; rfl; cases hout]
      rw [hin, kai, ← kac]; exact kdl.mono hh' (kdl.bimp
        (hBimpCtx Γ₀.inputs k₁ φ ψ (kdi hp₁ (congrArg (Multiset.cons (.form (φ.imp ψ))) hpr)))
        (kri (ihk (by omega) hp₂ hout.symm) (kac _ _ _).symm))
    | @wimp k Λ₀ φ ψ hp => exact kri ((hWimp Λ₀ φ ψ k (kof hout) hp).mono (by omega)) (by rw [hin])
    | @bbox k Γ₀ _ hp =>
      rw [hin, kai, ← kac]
      exact kdl.mono hh' (kdl.bbox (kri (ihk (by omega) hp hout.symm) (kac _ _ _).symm))
    | wbox _ _ _ => exact absurd (kof hout) (hNB _)
    | @bdiam _ Γ₁ _ _ _ hAdd hp => cases hAdd with
      | inp _ Δ => exact klm hh' (kdi (.bdiam (.inp ⟨A + Γ₁.inputs, out₁⟩ Δ) hp)
          (by rw [hin, kai, kab, kab, ← kac, ← kac]))
      | out _ _ => cases hout
    | @wdiam k Λ₀ φ hp => exact kri ((hWdiam Λ₀ φ k (kof hout) hp).mono (by omega)) (by rw [hin])
    | @rulek k _ _ _ _ _ _ _ hM hP ha₁ ha₂ hp =>
      rcases kRulek_shape hM hP ha₁ ha₂ with ⟨Γ₀, Δ₁, Δ₂, hEq₂, hEqm⟩ | ⟨_, _, _, _, hEq₂, _⟩
      · have hin' := hin.trans (ki hEq₂); have hout' := hout.trans (ko hEq₂)
        rw [kab, kab] at hin'; rw [koba, koba] at hout'; rw [hin', ← kac, ← kac]
        exact kdl.mono hh' (kdl.rulek_inp ⟨A + Γ₀.inputs, out₁⟩ Δ₁ Δ₂
          (kri (ihk (by omega) hp (by rw [hEqm, koba, ← hout'])) (by rw [hEqm, kab, ← kac])))
      · cases hout.trans (ko hEq₂)
private theorem kInv_wland_aux {h : ℕ} {Λ : KInputContext P} {φ ψ χ : Formula P}
    (hpick : ∀ {k₁ k₂ Λ₀}, CIMKDeriv k₁ ⟨Λ₀, .form φ⟩ → CIMKDeriv k₂ ⟨Λ₀, .form ψ⟩ →
      CIMKDerivLe (max k₁ k₂) ⟨0 + Λ₀, .form χ⟩)
    (hd : CIMKDerivLe h ⟨Λ, .form (φ.and ψ)⟩) : CIMKDerivLe h ⟨Λ, .form χ⟩ :=
  kri (kInv_outForm_aux (φ.and ψ) 0 (.form χ) hd (fun _ _ _ _ d ↦ klm le_rfl (kdi d (by simp)))
    (hWland := fun _ _ _ _ _ hθ hp₁ hp₂ ↦ by
      rcases Formula.and.inj hθ.symm with ⟨rfl, rfl⟩; exact hpick hp₁ hp₂)) (zero_add _)

/-- Height-preserving invertibility of $\land^\circ$ (left premise). -/
theorem cimkDerivLe_inv_wland_left {h : ℕ} {Λ : KInputContext P} {φ ψ : Formula P}
    (hd : CIMKDerivLe h ⟨Λ, .form (φ.and ψ)⟩) : CIMKDerivLe h ⟨Λ, .form φ⟩ :=
  kInv_wland_aux (fun {k₁ k₂ _} hp₁ _ ↦ klm (Nat.le_max_left k₁ k₂) (kdi hp₁ (zero_add _).symm)) hd
/-- Height-preserving invertibility of $\land^\circ$ (right premise). -/
theorem cimkDerivLe_inv_wland_right {h : ℕ} {Λ : KInputContext P} {φ ψ : Formula P}
    (hd : CIMKDerivLe h ⟨Λ, .form (φ.and ψ)⟩) : CIMKDerivLe h ⟨Λ, .form ψ⟩ :=
  kInv_wland_aux (fun {k₁ k₂ _} _ hp₂ ↦ klm (Nat.le_max_right k₁ k₂) (kdi hp₂ (zero_add _).symm)) hd
/-- Height-preserving invertibility of $\to^\circ$. -/
theorem cimkDerivLe_inv_wimp {h : ℕ} {Λ : KInputContext P} {φ ψ : Formula P}
    (hd : CIMKDerivLe h ⟨Λ, .form (φ.imp ψ)⟩) : CIMKDerivLe h ⟨(.form φ) ::ₘ Λ, .form ψ⟩ :=
  kri (kInv_outForm_aux (φ.imp ψ) {.form φ} (.form ψ) hd
    (fun _ _ _ _ d ↦ klm le_rfl (kdi (cimkDeriv_bwk (.form φ) d)
      (by rw [KSequent.prune_mk_form, ksa, ksw]))) (hWimp := fun _ _ _ _ hθ hp ↦ by
      rcases Formula.imp.inj hθ.symm with ⟨rfl, rfl⟩; exact klm le_rfl (kdi hp ksa.symm))) ksa
/-- Height-preserving invertibility of $\Diamond^\circ$. -/
theorem cimkDerivLe_inv_wdiam {h : ℕ} {Λ : KInputContext P} {φ : Formula P}
    (hd : CIMKDerivLe h ⟨Λ, .form φ.diam⟩) : CIMKDerivLe h ⟨Λ, .block ⟨0, φ⟩⟩ :=
  kri (kInv_outForm_aux φ.diam 0 (.block ⟨0, φ⟩) hd
    (fun _ _ _ _ d ↦ klm le_rfl (kdi (cimkDeriv_bwk (.block 0) d) (by simp [ksw])))
    (hWdiam := fun _ _ _ hθ hp ↦ by
      rcases Formula.diam.inj hθ.symm with rfl; exact klm le_rfl (kdi hp (zero_add _).symm)))
    (zero_add _)
end Invertibility

/-! ### Empty-Block Elimination and Contraction (Proposition 4.12) -/

section ContractionAndElim
variable {P : Type u}
private theorem kHasBlock_mono {v : KInputContext P} {o₁ o₂ : KOutputPart P}
    (h : (⟨v, o₁⟩ : KSequent P).HasBlock) (ho : ∀ B, o₁ ≠ .block B) :
    (⟨v, o₂⟩ : KSequent P).HasBlock :=
  (KSequent.hasBlock_iff _).mpr (((KSequent.hasBlock_iff _).mp h).elim .inl
    fun ⟨B, hB⟩ ↦ absurd hB (ho B))
private theorem kHasQProp_hasBlock : KHasQProp (P := P) KSequent.HasBlock where
  bland h := by simpa [ksa] using kHasBlock_cons h {.form _, .form _}
  wland h := ⟨kHasBlock_mono h (by simp), kHasBlock_mono h (by simp)⟩
  blor h := ⟨by simpa [ksa] using kHasBlock_cons h {.form _},
    by simpa [ksa] using kHasBlock_cons h {.form _}⟩
  wlor h := ⟨kHasBlock_mono h (by simp), kHasBlock_mono h (by simp)⟩
  bimp {v out _ _} h := ⟨(KSequent.hasBlock_iff _).mpr (((KSequent.hasBlock_iff _).mp h).elim
    (fun ⟨Δ, hΔ⟩ ↦ .inl ⟨Δ, Multiset.mem_cons_of_mem (by
      have hm := (Multiset.mem_cons.mp hΔ).resolve_left (by simp)
      rcases out with _ | χ | B <;> simp [hm])⟩)
    fun ⟨_, ho⟩ ↦ .inl ⟨0, Multiset.mem_cons_of_mem (by dsimp only at ho; rw [ho]; simp)⟩),
    by simpa [ksa] using kHasBlock_cons h {.form _}⟩
  wimp h := (KSequent.hasBlock_iff _).mpr (((KSequent.hasBlock_iff _).mp h).elim
    (fun ⟨Δ, hΔ⟩ ↦ .inl ⟨Δ, Multiset.mem_cons_of_mem hΔ⟩) fun ⟨_, ho⟩ ↦ by cases ho)
  bbox := (KSequent.hasBlock_iff _).mpr (.inl ⟨_, Multiset.mem_cons_self _ _⟩)
  wdiam := (KSequent.hasBlock_iff _).mpr (.inr ⟨_, rfl⟩)
  rulek_inp _ _ := (KSequent.hasBlock_iff _).mpr (.inl ⟨_, Multiset.mem_cons_self _ _⟩)
  rulek_out _ _ := (KSequent.hasBlock_iff _).mpr (.inr ⟨_, rfl⟩)

/-- Height-preserving admissibility of empty-block elimination `elim` (Proposition 4.12). -/
theorem cimkDerivLe_elim :
    ∀ {h : ℕ} {Γ : KSequent P}, Γ.HasBlock → CIMKDerivLe h (Γ.addInpBlock 0) → CIMKDerivLe h Γ := by
  intro h; induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro Γ hBlk hd; obtain ⟨_, hh', d⟩ := klu hd
    refine kri (kInpRep kdl kHasQProp_hasBlock {.block 0} 0 Γ.inputs Γ.output hh' hBlk
      (fun k _ {v _} hQv d' ↦ kri (ih k (by omega) hQv (klm le_rfl (kdi d' ksa))) (zero_add _).symm)
      { wbox := fun {k _ _ _} _ hm _ hout hp ↦ by
          obtain rfl := kmem_b1 hm
          rcases (KSequent.hasBlock_iff _).mp hBlk with ⟨Δ₀, hΔ₀⟩ | ⟨_, hO⟩
          · obtain ⟨Ξ, hΞ⟩ := Multiset.exists_cons_of_mem hΔ₀
            exact klc (by omega) (.wbox Ξ Δ₀ (kdi (cimkDeriv_bwk_prepend Δ₀.toInputs
              (kdi hp KInputBlock.toInputs_zero)) (by simp))) (by rw [zero_add, ← hΞ]) hout.symm
          · cases hout.symm.trans hO
        diamBlk := fun {k _ _ φ v} _ _ hu hΔ _ _ hp ↦ by
          obtain rfl := kmem_b1 hΔ
          have hΓ : Γ = ⟨(.form φ.diam) ::ₘ v, Γ.output⟩ := KSequent.ext hu rfl
          have hp0 : CIMKDeriv k ⟨(.form φ) ::ₘ 0, .none⟩ := kdc hp (by simp [kBlk_inp_in]) rfl
          rcases (KSequent.hasBlock_iff _).mp (zero_add v ▸ kHasBlock_cons (hΓ ▸ hBlk) 0)
            with ⟨Δ₀, hΔ₀⟩ | ⟨B, hOut⟩
          · obtain ⟨Ξ, hΞ⟩ := Multiset.exists_cons_of_mem hΔ₀
            exact klc (by omega) (.bdiam (φ := φ) (.inp ⟨Ξ, Γ.output⟩ Δ₀)
              (kdc (cimkDeriv_bwk_prepend Δ₀.toInputs hp0)
                (by rw [kpi, kai, kBlk_inp_in, kadc, add_zero]) rfl))
              (by dsimp only at hΞ; rw [kai, kab, zero_add, hu, hΞ, ksw]) rfl
          · obtain ⟨_, _, d'⟩ := klu (cimkDerivLe_wwk (.form B.out) hp0.toLe)
            exact klc (by omega) (.bdiam (φ := φ) (.out v B) (kdc (cimkDeriv_bwk_prepend
              (KInputBlock.toInputs B.inps) d') (by rw [kpi, kai, kBlk_out_in, kadc, add_zero])
              rfl)) (by simp [hu]) hOut.symm
        rulekInp := fun _ hR hin hout hp ↦ by
          obtain rfl := kmem_b1 hR; exact klc (by omega) hp (by simp [← kms_sgl hin]) hout.symm
        rulekOut := fun _ hR hin hout hp ↦ by
          obtain rfl := kmem_b1 hR
          exact klc (by omega) hp (by simp [← kms_sgl hin]) (by rw [hout, zero_add]) }
      (kdi d ksa.symm)) (zero_add _)
private theorem kNctrOut_add {k : ℕ}
    (h_nctr : ∀ {Λ' : KInputContext P} {Θ' : KInputBlock P} {φ' ψ' : Formula P},
      CIMKDerivLe k ⟨Λ', .block ⟨φ' ::ₘ φ' ::ₘ Θ', ψ'⟩⟩ →
      CIMKDerivLe k ⟨Λ', .block ⟨φ' ::ₘ Θ', ψ'⟩⟩) :
    ∀ {Λ' : KInputContext P} (Δ Θ : KInputBlock P) {ψ' : Formula P},
      CIMKDerivLe k ⟨Λ', .block ⟨Δ + Δ + Θ, ψ'⟩⟩ → CIMKDerivLe k ⟨Λ', .block ⟨Δ + Θ, ψ'⟩⟩ := by
  intro Λ' Δ; induction Δ using Multiset.induction_on with
  | empty => intro _ _ hd; simpa using hd
  | cons φ Δ ih =>
    intro Θ ψ' hd
    exact krc (ih (φ ::ₘ Θ) (krc (h_nctr (krc hd rfl (kobe (by simp only [kca, kadc])))) rfl
      (kobe (kadc _ _ _).symm))) rfl (kobe (by simp only [kca, kadc]))
private theorem kNctrInp_add {k : ℕ}
    (h_nctr : ∀ {Γ' : KSequent P} {Θ' : KInputBlock P} {φ' : Formula P},
      CIMKDerivLe k (Γ'.addInpBlock (φ' ::ₘ φ' ::ₘ Θ')) →
      CIMKDerivLe k (Γ'.addInpBlock (φ' ::ₘ Θ'))) :
    ∀ {Γ' : KSequent P} (Δ Θ : KInputBlock P),
      CIMKDerivLe k (Γ'.addInpBlock (Δ + Δ + Θ)) → CIMKDerivLe k (Γ'.addInpBlock (Δ + Θ)) := by
  intro Γ' Δ; induction Δ using Multiset.induction_on with
  | empty => intro _ hd; simpa using hd
  | cons φ Δ ih =>
    intro Θ hd
    have h1 := h_nctr (φ' := φ) (Θ' := Δ + Δ + Θ) (krc hd (by simp only [kab, kca, kadc]) rfl)
    exact krc (ih (φ ::ₘ Θ) (krc h1 (by simp only [kab, kadc]) rfl))
      (by simp only [kab, kca, kadc]) rfl
private theorem cimkDeriv_rulek_out_bctr_aux (h₀ : ℕ) (Δ : KInputBlock P)
    (h_nctr : ∀ {k'} {Λ' : KInputContext P} {Θ' : KInputBlock P} {φ' ψ' : Formula P}, k' < h₀ →
      CIMKDerivLe k' ⟨Λ', .block ⟨φ' ::ₘ φ' ::ₘ Θ', ψ'⟩⟩ →
      CIMKDerivLe k' ⟨Λ', .block ⟨φ' ::ₘ Θ', ψ'⟩⟩) :
    ∀ {k : ℕ}, k ≤ h₀ → ∀ {Λ : KInputContext P} {Ξ Θ : KInputBlock P} {ψ : Formula P},
      CIMKDeriv k ⟨(.block (Δ + Ξ)) ::ₘ Λ, .block ⟨Δ + Θ, ψ⟩⟩ →
      CIMKDerivLe (k + 1) ⟨(.block (Δ + Ξ)) ::ₘ Λ, .block ⟨Θ, ψ⟩⟩ := by
  classical intro k hk Λ Ξ Θ ψ hd
  generalize hΩ : (⟨(.block (Δ + Ξ)) ::ₘ Λ, .block ⟨Δ + Θ, ψ⟩⟩ : KSequent P) = Ω at hd
  induction hd generalizing Λ Ξ Θ with
  | bbot _ =>
    obtain ⟨_, _, hm₁⟩ := kms_cons_ne (by simp) (ki hΩ).symm
    exact klm (Nat.zero_le _) (kcd_bot (by simp [hm₁]))
  | id _ _ | wland _ _ | wlorL _ | wlorR _ | wimp _ | wbox _ _ _ | wdiam _ => cases ko hΩ
  | @bland _ _ φ χ _ ih =>
    obtain ⟨m₀, hm₀, hm₁⟩ := kms_cons_ne (by simp) (ki hΩ).symm; rw [hm₁, ksw]
    exact kdl.bland (kri (ih (by omega) (Ξ := Ξ) (Θ := Θ) (KSequent.ext
      (by simp only [kai, hm₀, ← ksa]; ac_rfl)
      (by simpa only [KSequent.addInpForm_output] using ko hΩ))) (ksw_in2 _ _ _ _))
  | @blor _ _ _ φ χ _ _ ih₁ ih₂ =>
    obtain ⟨m₀, hm₀, hm₁⟩ := kms_cons_ne (by simp) (ki hΩ).symm; rw [hm₁, ksw]
    exact kdl.mono (by omega) (kdl.blor
      (kri (ih₁ (by omega) (Ξ := Ξ) (Θ := Θ) (KSequent.ext (by rw [kai, hm₀, ksw])
        (by simpa only [KSequent.addInpForm_output] using ko hΩ))) ksw_bf)
      (kri (ih₂ (by omega) (Ξ := Ξ) (Θ := Θ) (KSequent.ext (by rw [kai, hm₀, ksw])
        (by simpa only [KSequent.addInpForm_output] using ko hΩ))) ksw_bf))
  | @bimp _ _ Γ' φ χ hp₁ _ _ ih₂ =>
    have ho : (.block ⟨Δ + Θ, ψ⟩ : KOutputPart P) = _ := ko hΩ
    obtain ⟨m₀, hm₀, hm₁⟩ := kms_cons_ne (by simp) (ki hΩ).symm; rw [hm₁, ksw]
    have hpr : Γ'.prune.inputs = (.block 0) ::ₘ (.block (Δ + Ξ)) ::ₘ m₀ := by
      rcases Γ' with ⟨_, _⟩; cases ho; exact congrArg (Multiset.cons (.block 0)) hm₀
    exact kdl.mono (by omega) (kdl.bimp (klm le_rfl (kdi hp₁ (by rw [hpr]; rfl)))
      (kri (ih₂ (by omega) (Ξ := Ξ) (Θ := Θ) (KSequent.ext (by rw [kai, hm₀, ksw]) ho)) ksw_bf))
  | @bbox _ _ φ _ ih =>
    obtain ⟨m₀, hm₀, hm₁⟩ := kms_cons_ne (by simp) (ki hΩ).symm; rw [hm₁, ksw]
    exact kdl.bbox (kri (ih (by omega) (Ξ := Ξ) (Θ := Θ) (KSequent.ext (by rw [kab, hm₀, ksw])
      (by simpa only [KSequent.addInpForm_output, KSequent.addInpBlock_output] using ko hΩ)))
      ksw_bb)
  | @bdiam _ _ _ φ _ hAdd hp =>
    have hin := (ki hΩ).symm; have hout := (ko hΩ).symm; cases hAdd with
    | inp _ Δ' =>
      obtain ⟨m₀, hm₀, hm₁⟩ := kms_cons_ne (by simp) hin.symm; rw [kab] at hm₁
      if hEq : Δ' = Δ + Ξ then
        subst hEq; exact klc (Nat.le_succ _)
          (.bdiam (.inp ⟨m₀, .block ⟨Θ, ψ⟩⟩ (Δ + Ξ)) hp) (by rw [kai, kab, hm₀, ksw]) rfl
      else
        obtain ⟨m₁, _, hmr⟩ := kms_cons_ne (fun h ↦ hEq (kb_inj h)) hm₁
        exact klc (Nat.le_succ _) (.bdiam (.inp ⟨(.block (Δ + Ξ)) ::ₘ m₁, .block ⟨Θ, ψ⟩⟩ Δ') hp)
          (by rw [hm₀, hmr]; simp only [kai, kab, ← ksa]; ac_rfl) rfl
    | out _ _ =>
      obtain ⟨m₀, hm₀, _⟩ := kms_cons_ne (by simp) hin.symm; cases KOutputPart.block.inj hout
      exact kri (cimkDerivLe_iwk_inp Ξ Δ (Γ := ⟨(.form φ.diam) ::ₘ m₀, .block ⟨Θ, ψ⟩⟩)
        (k_rulek_out ((.form φ.diam) ::ₘ m₀) Δ ⟨Θ, ψ⟩ (.bdiam (.out m₀ ⟨Δ + Θ, ψ⟩) hp)).toLe)
        (by rw [hm₀, add_comm Ξ Δ])
  | @rulek k _ _ _ _ _ _ _ hM hP ha₁ ha₂ hp ih =>
    rcases kRulek_shape hM hP ha₁ ha₂ with ⟨Γ₀, Δ₁, Δ₂, hEq₂, hEqm⟩ | ⟨_, Δ', _, ψ', hEq₂, hEqm⟩
    · have hin := (ki hEq₂).symm.trans (ki hΩ).symm; have ho := (ko hEq₂).symm.trans (ko hΩ).symm
      rw [kab, kab] at hin; rw [koba, koba] at ho
      rcases kms_cons2 hin with ⟨h2, hΛ⟩ | ⟨h1, hΛ⟩ | ⟨r₀, hr₀, hm⟩
      · obtain rfl := kb_inj h2; exact kri (kdl.rulek_inp ⟨Γ₀.inputs, .block ⟨Θ, ψ⟩⟩ Δ₁ (Δ + Ξ)
          ((show Δ + (Δ₁ + Ξ) = Δ₁ + (Δ + Ξ) by ac_rfl) ▸ ih (by omega) (Λ := Γ₀.inputs)
            (Ξ := Δ₁ + Ξ) (Θ := Θ) (hEqm ▸ KSequent.ext (by rw [kab]; ac_rfl) ho.symm)))
          (by rw [kab, hΛ, ksw])
      · obtain rfl := kb_inj h1; exact kri (kdl.rulek_inp ⟨Γ₀.inputs, .block ⟨Θ, ψ⟩⟩ (Δ + Ξ) Δ₂
          ((add_assoc Δ Ξ Δ₂).symm ▸ ih (by omega) (Λ := Γ₀.inputs) (Ξ := Ξ + Δ₂) (Θ := Θ)
            (hEqm ▸ KSequent.ext (by rw [kab, ← add_assoc]) ho.symm))) (by rw [kab, hΛ, ksw])
      · exact kri (kdl.rulek_inp ⟨(.block (Δ + Ξ)) ::ₘ r₀, .block ⟨Θ, ψ⟩⟩ Δ₁ Δ₂ (kri (ih
          (by omega) (Λ := (.block (Δ₁ + Δ₂)) ::ₘ r₀) (Ξ := Ξ) (Θ := Θ)
          (hEqm ▸ KSequent.ext (by rw [kab, hr₀, ksw]) ho.symm)) ksw_bb))
          (by rw [hm, kab]; exact (ksw_in2 _ _ _ _).symm)
    · have hin := (ki hEq₂).symm.trans (ki hΩ).symm
      obtain ⟨hΘ', rfl⟩ := kob ((ko hEq₂).symm.trans (ko hΩ).symm)
      if hEq : Δ' = Δ + Ξ then
        subst hEq; have hΛ := kms_cancel hin; have hnc := kNctrOut_add (k := k) (Λ' := Λ)
          (fun hd' ↦ h_nctr (by omega) hd') Δ (Ξ + Θ) (kdle (Ω := ⟨Λ, .block ⟨Δ + Δ + (Ξ + Θ),
            ψ'⟩⟩) hp (by rw [hEqm, hΛ]) (by rw [hEqm]; exact kobe (by rw [hΘ']; ac_rfl)))
        exact kdl.mono (by omega) (kdl.rulek_out Λ (Δ + Ξ) ⟨Θ, ψ'⟩ (krc hnc rfl (kobe (by ac_rfl))))
      else
        obtain ⟨m₀, hm₀, hm₁⟩ := kms_cons_ne (fun h ↦ hEq (kb_inj h)) hin
        exact kri (kdl.rulek_out ((.block (Δ + Ξ)) ::ₘ m₀) Δ' ⟨Θ, ψ'⟩ (ih (by omega) (Λ := m₀)
          (Ξ := Ξ) (Θ := Δ' + Θ) (hEqm ▸ KSequent.ext hm₀.symm (kobe (by rw [hΘ']; ac_rfl)))))
          (by rw [hm₁, ksw])
private def KContractionAt (h : ℕ) : Prop :=
  (∀ {P : Type u} {Γ : KSequent P} (φ : Formula P),
    CIMKDerivLe h ((Γ.addInpForm φ).addInpForm φ) → CIMKDerivLe h (Γ.addInpForm φ)) ∧
  (∀ {P : Type u} {Γ : KSequent P} (Δ : KInputBlock P),
    CIMKDerivLe h ((Γ.addInpBlock Δ).addInpBlock Δ) → CIMKDerivLe h (Γ.addInpBlock Δ)) ∧
  (∀ {P : Type u} {Γ : KSequent P} (φ : Formula P) (Δ : KInputBlock P),
    CIMKDerivLe h (Γ.addInpBlock (φ ::ₘ φ ::ₘ Δ)) → CIMKDerivLe h (Γ.addInpBlock (φ ::ₘ Δ))) ∧
  (∀ {P : Type u} {Λ : KInputContext P} (φ : Formula P) (Θ : KInputBlock P) (ψ : Formula P),
    CIMKDerivLe h ⟨Λ, .block ⟨φ ::ₘ φ ::ₘ Θ, ψ⟩⟩ → CIMKDerivLe h ⟨Λ, .block ⟨φ ::ₘ Θ, ψ⟩⟩)
private theorem kContraction_fctr_step {h : ℕ} (ih : ∀ k < h, KContractionAt.{u} k) :
    ∀ {P : Type u} {Γ : KSequent P} (φ : Formula P),
      CIMKDerivLe h ((Γ.addInpForm φ).addInpForm φ) → CIMKDerivLe h (Γ.addInpForm φ) := by
  intro P Γ φ hd; obtain ⟨_, hh', d⟩ := klu hd
  have h1 : ({.form φ} : KInputContext P) + Γ.inputs = (Γ.addInpForm φ).inputs := ksa
  exact kri (kInpRep kdl khqT {.form φ, .form φ} {.form φ} Γ.inputs Γ.output hh' trivial
    (fun k _ {v out'} _ d' ↦ kri ((ih k (by omega)).1 φ (Γ := ⟨v, out'⟩)
      (kdi d' (k_pair_add (.form φ) (.form φ) v)).toLe) ksa.symm)
    { bot := fun hm ↦ by obtain rfl := kmem_f2 hm; exact klm (by omega) (kcd_bot (by simp [h1]))
      var := fun _ hm ho ↦ by
        obtain rfl := kmem_f2 hm; exact klm (by omega) (kcd_var (by simp [h1]) ho)
      and := fun {k _ ψ χ} hle hm hin hout hp ↦ by
        obtain rfl := kmem_f2 hm; have hΓ₀ := kms_pair hin; rw [h1, kai]
        have hc1 := (ih k (by omega)).1 ψ (Γ := (Γ.addInpForm χ).addInpForm χ) (kri
          (@cimkDerivLe_inv_bland _ k ((Γ.addInpForm ψ).addInpForm χ) ψ χ (kdle hp (by
            simp only [kai, ← hΓ₀, ← ksa]; ac_rfl) hout.symm)) (by simp only [kai, ← ksa]; ac_rfl))
        exact kdl.mono hle (kdl.bland ((ih k (by omega)).1 χ (Γ := Γ.addInpForm ψ)
          (kri hc1 (by simp only [kai, ← ksa]; ac_rfl))))
      or := fun {k₁ k₂ _ ψ χ} hle hm hin hout hp₁ hp₂ ↦ by
        obtain rfl := kmem_f2 hm; have hΓ₀ := kms_pair hin; rw [h1, kai]
        exact kdl.mono hle (kdl.blor
          ((ih k₁ (by omega)).1 ψ (cimkDerivLe_inv_blor_left (φ := ψ) (ψ := χ)
            (Γ := Γ.addInpForm ψ) (kdle hp₁ (by simp only [kai, ← hΓ₀, ksw]) hout.symm)))
          ((ih k₂ (by omega)).1 χ (cimkDerivLe_inv_blor_right (φ := ψ) (ψ := χ)
            (Γ := Γ.addInpForm χ) (kdle hp₂ (by simp only [kai, ← hΓ₀, ksw]) hout.symm))))
      imp := fun {k₁ k₂ Γ₀ ψ χ} hle hm hin hout hp₁ hp₂ ↦ by
        obtain rfl := kmem_f2 hm; rw [h1, kai]
        have hΓ₀ : Γ₀ = ⟨(.form (ψ.imp χ)) ::ₘ Γ.inputs, Γ.output⟩ :=
          KSequent.ext (kms_pair hin).symm hout.symm
        have hpr : Γ₀.prune.inputs = (.form (ψ.imp χ)) ::ₘ Γ.prune.inputs := by
          rw [hΓ₀, ← ksa (a := .form (ψ.imp χ)) (s := Γ.inputs), kPrune_add, ksa]
        exact kdl.mono hle (kdl.bimp ((ih k₁ (by omega)).1 (ψ.imp χ)
          (Γ := ⟨Γ.prune.inputs, .form ψ⟩) (kdi hp₁ (congrArg _ hpr)).toLe)
          ((ih k₂ (by omega)).1 χ (cimkDerivLe_inv_bimp_right (φ := ψ) (ψ := χ)
            (Γ := Γ.addInpForm χ) (kdle hp₂ (by simp only [kai, hΓ₀, ksw]) hout.symm))))
      box := fun {k _ ψ} hle hm hin hout hp ↦ by
        obtain rfl := kmem_f2 hm; have hΓ₀ := kms_pair hin; rw [h1, kai]
        exact kdl.mono hle (kdl.bbox ((ih k (by omega)).2.1 {ψ} (cimkDerivLe_inv_bbox (φ := ψ)
          (Γ := Γ.addInpBlock {ψ}) (kdle hp (by simp only [kab, kai, ← hΓ₀, ksw]) hout.symm))))
      diam := fun hle hm hin hout hAdd hp ↦ by
        have hφ := kmem_f2 hm; rw [hφ] at hin; have hΩ := (kms_pair hin).symm; cases hAdd with
        | inp _ Δ =>
          rw [kab] at hΩ; obtain ⟨u, hΓ, _⟩ := kms_cons_ne (by simp) hΩ.symm
          exact klc hle (.bdiam (.inp ⟨u, Γ.output⟩ Δ) hp) (by rw [kai, ← hφ, kab, hΓ, ksa]) rfl
        | out _ B =>
          exact klc hle (.bdiam (.out Γ.inputs B) hp) (by rw [kai, ← hφ, ksa]) hout.symm }
    (kdi d (k_pair_add (.form φ) (.form φ) Γ.inputs).symm)) h1
private theorem kContraction_bctr_step {h : ℕ} (ih : ∀ k < h, KContractionAt.{u} k) :
    ∀ {P : Type u} {Γ : KSequent P} (Δ : KInputBlock P),
      CIMKDerivLe h ((Γ.addInpBlock Δ).addInpBlock Δ) → CIMKDerivLe h (Γ.addInpBlock Δ) := by
  intro P Γ Δ hd; obtain ⟨_, hh', d⟩ := klu hd
  have h1 : ({.block Δ} : KInputContext P) + Γ.inputs = (Γ.addInpBlock Δ).inputs := ksa
  exact kri (kInpRep kdl khqT {.block Δ, .block Δ} {.block Δ} Γ.inputs Γ.output hh' trivial
    (fun k _ {v out'} _ d' ↦ kri ((ih k (by omega)).2.1 Δ (Γ := ⟨v, out'⟩)
      (kdi d' (k_pair_add (.block Δ) (.block Δ) v)).toLe) ksa.symm)
    { wbox := fun {k _ Δ' _} hle hm _ hout hp ↦ by
        obtain rfl := kmem_b2 hm; exact klc hle (.wbox Γ.inputs Δ' hp) ksa.symm hout.symm
      diamBlk := fun {k _ Δ' _ v} hle _ hu hB _ _ hp ↦ by
        obtain rfl := kmem_b2 hB; exact klc hle (.bdiam (.inp ⟨v, Γ.output⟩ Δ') hp)
          (by rw [kai, kab, ksw, ← hu, ksa]) rfl
      rulekInp := fun {k Γ₀ Δ₁ Δ₂} hle hR hin hout hp ↦ by
        have hΔ := kmem_b2 hR; rw [hΔ] at hin hp; have heq := kms_pair hin
        if hEq : Δ₂ = Δ then
          rw [hEq] at heq hp; have hΓ₀ := (kms_cancel heq).symm
          have hnc := kNctrInp_add (Γ' := Γ) (fun hd' ↦ (ih k (by omega)).2.2.1 _ _ hd') Δ 0
            (kdle hp (by simp only [kab, hΓ₀, add_zero]) hout.symm)
          exact kdl.mono (by omega) (krc hnc (by simp only [kab, add_zero, ksa]) rfl)
        else
          obtain ⟨u, hu, hΓ₀⟩ := kms_ne_add (R := ({.block Δ} : KInputContext P))
            (fun hm ↦ hEq (kmem_b1 hm)) (by simpa [ksa] using heq)
          have hinv := cimkDerivLe_inv_rulek_inp (kdle (Ω := (((⟨u, Γ.output⟩ :
            KSequent P).addInpBlock Δ).addInpBlock (Δ + Δ₂))) hp (by rw [kab, hΓ₀, ksa]; rfl)
            hout.symm)
          have hnc := kNctrInp_add (Γ' := ⟨u, Γ.output⟩)
            (fun hd' ↦ (ih k (by omega)).2.2.1 _ _ hd') Δ Δ₂ (krc hinv (by simp [add_assoc]) rfl)
          exact kdl.mono hle (krc (kdl.rulek_inp ⟨u, Γ.output⟩ Δ Δ₂ hnc)
            (by simp only [kab, hu, ksa]; exact ksw _ _ _) rfl)
      rulekOut := fun {k Λ₀ Δ' _ _} hle hR hin hout hp ↦ by
        obtain rfl := kmem_b2 hR; have hΛ₀ : Λ₀ = (.block Δ') ::ₘ Γ.inputs := (kms_pair hin).symm
        have haux := cimkDeriv_rulek_out_bctr_aux k Δ' (fun _ hd' ↦ (ih _ (by omega)).2.2.2 _ _ _
          hd') le_rfl (Ξ := 0) (kdi hp (by rw [hΛ₀, add_zero]))
        exact kdl.mono hle (krc haux (by rw [add_zero]; exact h1.symm) hout.symm) }
    (kdi d (k_pair_add (.block Δ) (.block Δ) Γ.inputs).symm)) h1
private theorem kContraction_nctr_inp_step {h : ℕ} (ih : ∀ k < h, KContractionAt.{u} k) :
    ∀ {P : Type u} {Γ : KSequent P} (φ : Formula P) (Δ : KInputBlock P),
      CIMKDerivLe h (Γ.addInpBlock (φ ::ₘ φ ::ₘ Δ)) → CIMKDerivLe h (Γ.addInpBlock (φ ::ₘ Δ)) := by
  intro P Γ φ Δ hd; obtain ⟨_, hh', d⟩ := klu hd
  have h1 : ({.block (φ ::ₘ Δ)} : KInputContext P) + Γ.inputs = (Γ.addInpBlock (φ ::ₘ Δ)).inputs :=
    ksa
  exact kri (kInpRep kdl khqT {.block (φ ::ₘ φ ::ₘ Δ)} {.block (φ ::ₘ Δ)} Γ.inputs Γ.output hh'
    trivial (fun k _ {v out'} _ d' ↦ kri ((ih k (by omega)).2.2.1 φ Δ (Γ := ⟨v, out'⟩) (kdc
      (Ω := (⟨v, out'⟩ : KSequent P).addInpBlock (φ ::ₘ φ ::ₘ Δ)) d' (by rw [kab, ksa]) rfl).toLe)
      ksa.symm)
    { wbox := fun {k _ _ ψ} _ hm _ hout hp ↦ by
        obtain rfl := kmem_b1 hm; obtain ⟨_, _, d'⟩ := klu ((ih k (by omega)).1 φ
          (Γ := ⟨Δ.toInputs, .form ψ⟩) (kdle hp (by rw [kai, kai, kic, kic]) rfl))
        exact klc (by omega) (.wbox Γ.inputs (φ ::ₘ Δ) (kdi d' (by rw [kic]))) h1.symm hout.symm
      diamBlk := fun {k _ _ ψ v} _ _ hu hB _ _ hp ↦ by
        obtain rfl := kmem_b1 hB; obtain ⟨_, _, d'⟩ := klu ((ih k (by omega)).1 φ
          (Γ := ⟨(.form ψ) ::ₘ Δ.toInputs, .none⟩)
          (kdle hp (by rw [kin_inpBlk, kic, kic, kai, kai]; exact ksw_in2 _ _ _ _) rfl))
        exact klc (by omega) (.bdiam (φ := ψ) (.inp ⟨v, Γ.output⟩ (φ ::ₘ Δ)) (kdc d'
          (by rw [kin_inpBlk, kic, ksw]; rfl) rfl)) (by simp only [kai, kab, ksw, ← hu, h1]) rfl
      rulekInp := fun {k Γ₀ Δ₁ Δ₂} hle hR hin hout hp ↦ by
        obtain rfl := kmem_b1 hR; have hΓ : Γ.inputs = (.block Δ₂) ::ₘ Γ₀.inputs := kms_sgl hin
        have hc := (ih k (by omega)).2.2.1 φ (Δ + Δ₂) (Γ := Γ₀)
          (kdle hp (by simp only [kab, kca]) rfl)
        exact kdl.mono hle (krc (kdl.rulek_inp Γ₀ (φ ::ₘ Δ) Δ₂ (krc hc (by simp only [kab, kca])
          rfl)) (by simp only [kab, hΓ, ksa]; exact ksw _ _ _) hout.symm)
      rulekOut := fun {k Λ₀ _ Θ ψ} hle hR hin hout hp ↦ by
        obtain rfl := kmem_b1 hR; have hΛ₀ : Λ₀ = Γ.inputs := (kms_sgl hin).symm
        have hc := (ih k (by omega)).2.2.2 φ (Δ + Θ) ψ
          (kdle hp (by rw [hΛ₀]) (kobe (by simp only [kca])))
        exact kdl.mono hle (krc (kdl.rulek_out Γ.inputs (φ ::ₘ Δ) ⟨Θ, ψ⟩
          (krc hc rfl (kobe (by simp only [kca])))) h1.symm hout.symm) } (kdi d ksa.symm)) h1
private theorem kContraction_nctr_out_step {h : ℕ} (ih : ∀ k < h, KContractionAt.{u} k) :
    ∀ {P : Type u} {Λ : KInputContext P} (φ : Formula P) (Θ : KInputBlock P) (ψ : Formula P),
      CIMKDerivLe h ⟨Λ, .block ⟨φ ::ₘ φ ::ₘ Θ, ψ⟩⟩ → CIMKDerivLe h ⟨Λ, .block ⟨φ ::ₘ Θ, ψ⟩⟩ := by
  intro P Λ φ Θ ψ hd; obtain ⟨_, hh', d⟩ := klu hd
  refine krc (kOutRep kdl ({φ, φ} : KInputBlock P) {φ} Θ ψ ψ Λ hh'
    (fun k _ {Λ' Θ'} d' ↦ krc ((ih k (by omega)).2.2.2 φ Θ' ψ
      (kdle d' rfl (kobe (k_pair_add φ φ Θ')))) rfl (kobe ksa))
    (fun {k Λ₀ χ} _ _ hp ↦ by
      obtain ⟨_, _, d'⟩ := klu ((ih k (by omega)).1 φ (Γ := ⟨(.form χ) ::ₘ Θ.toInputs, .form ψ⟩)
        (kdle hp (by dsimp only; rw [k_pair_add, kic, kic, kai, kai]; exact ksw_in2 _ _ _ _) rfl))
      exact klc (by omega) (.bdiam (φ := χ) (.out Λ₀ ⟨{φ} + Θ, ψ⟩)
        (kdc d' (by rw [kin_outBlk, ksa, kic, ksw]; rfl) rfl)) rfl rfl)
    (kdc d rfl (kobe (k_pair_add φ φ Θ).symm))) rfl (kobe ksa)
private theorem kContraction_all (h : ℕ) : KContractionAt.{u} h :=
  Nat.strong_induction_on (motive := KContractionAt.{u}) h fun _ ih ↦
    ⟨kContraction_fctr_step ih, kContraction_bctr_step ih,
      kContraction_nctr_inp_step ih, kContraction_nctr_out_step ih⟩

/-- Height-preserving input formula contraction `fctr` (Proposition 4.12). -/
theorem cimkDerivLe_fctr {h : ℕ} {Γ : KSequent P} (φ : Formula P)
    (hd : CIMKDerivLe h ((Γ.addInpForm φ).addInpForm φ)) : CIMKDerivLe h (Γ.addInpForm φ) :=
  (kContraction_all h).1 φ hd
/-- Height-preserving input block contraction `bctr` (Proposition 4.12). -/
theorem cimkDerivLe_bctr {h : ℕ} {Γ : KSequent P} (Δ : KInputBlock P)
    (hd : CIMKDerivLe h ((Γ.addInpBlock Δ).addInpBlock Δ)) : CIMKDerivLe h (Γ.addInpBlock Δ) :=
  (kContraction_all h).2.1 Δ hd
/-- Height-preserving intra-input-block contraction `nctr` (Proposition 4.12). -/
theorem cimkDerivLe_nctr_inp {h : ℕ} {Γ : KSequent P} (φ : Formula P) (Δ : KInputBlock P)
    (hd : CIMKDerivLe h (Γ.addInpBlock (φ ::ₘ φ ::ₘ Δ))) :
    CIMKDerivLe h (Γ.addInpBlock (φ ::ₘ Δ)) := (kContraction_all h).2.2.1 φ Δ hd
/-- Height-preserving intra-output-block contraction `nctr` (Proposition 4.12). -/
theorem cimkDerivLe_nctr_out {h : ℕ} {Λ : KInputContext P} (φ : Formula P)
    (Θ : KInputBlock P) (ψ : Formula P) (hd : CIMKDerivLe h ⟨Λ, .block ⟨φ ::ₘ φ ::ₘ Θ, ψ⟩⟩) :
    CIMKDerivLe h ⟨Λ, .block ⟨φ ::ₘ Θ, ψ⟩⟩ := (kContraction_all h).2.2.2 φ Θ ψ hd
/-- Height-preserving contraction of a duplicated input context `Λ`. -/
theorem cimkDerivLe_bctr_inputs {h : ℕ} (Λ : KInputContext P) : ∀ (Γ : KSequent P),
    CIMKDerivLe h ((Γ.prependInputs Λ).prependInputs Λ) → CIMKDerivLe h (Γ.prependInputs Λ) := by
  induction Λ using Multiset.induction_on with
  | empty => intro Γ hd; simpa using hd
  | cons x Λ ih =>
    intro Γ hd
    have hd' : CIMKDerivLe h (((⟨Λ + (Λ + Γ.inputs), Γ.output⟩ : KSequent P).addInput x).addInput
        x) := kri hd (by simp only [kpi, kain, ← ksa]; ac_rfl)
    have hc : CIMKDerivLe h ((⟨Λ + (Λ + Γ.inputs), Γ.output⟩ : KSequent P).addInput x) :=
      match x with | .form φ => cimkDerivLe_fctr φ hd' | .block Δ => cimkDerivLe_bctr Δ hd'
    exact kri (ih (Γ.addInput x) (kri hc (by simp only [kain, kpi, ← kac])))
      (by simp only [kain, kca, ← kac])

/-- Admissibility of `fctr`. -/
theorem cimkProves_fctr {Γ : KSequent P} (φ : Formula P)
    (hp : CIMKProves ((Γ.addInpForm φ).addInpForm φ)) : CIMKProves (Γ.addInpForm φ) :=
  let ⟨_, d⟩ := kpu hp; (cimkDerivLe_fctr φ d.toLe).toProves
/-- Admissibility of `bctr` (Proposition 4.12). -/
theorem cimkProves_bctr {Γ : KSequent P} (Δ : KInputBlock P)
    (hp : CIMKProves ((Γ.addInpBlock Δ).addInpBlock Δ)) : CIMKProves (Γ.addInpBlock Δ) :=
  let ⟨_, d⟩ := kpu hp; (cimkDerivLe_bctr Δ d.toLe).toProves
/-- Admissibility of `nctr` on input blocks (Proposition 4.12). -/
theorem cimkProves_nctr_inp {Γ : KSequent P} (φ : Formula P) (Δ : KInputBlock P)
    (hp : CIMKProves (Γ.addInpBlock (φ ::ₘ φ ::ₘ Δ))) : CIMKProves (Γ.addInpBlock (φ ::ₘ Δ)) :=
  let ⟨_, d⟩ := kpu hp; (cimkDerivLe_nctr_inp φ Δ d.toLe).toProves
/-- Admissibility of `nctr` on output blocks (Proposition 4.12). -/
theorem cimkProves_nctr_out {Λ : KInputContext P} (φ : Formula P) (Θ : KInputBlock P)
    (ψ : Formula P) (hp : CIMKProves ⟨Λ, .block ⟨φ ::ₘ φ ::ₘ Θ, ψ⟩⟩) :
    CIMKProves ⟨Λ, .block ⟨φ ::ₘ Θ, ψ⟩⟩ :=
  let ⟨_, d⟩ := kpu hp; (cimkDerivLe_nctr_out φ Θ ψ d.toLe).toProves
/-- Admissibility of contracting a duplicated input context `Λ`. -/
theorem cimkProves_bctr_inputs (Λ : KInputContext P) (Γ : KSequent P)
    (hp : CIMKProves ((Γ.prependInputs Λ).prependInputs Λ)) : CIMKProves (Γ.prependInputs Λ) :=
  let ⟨_, d⟩ := kpu hp; (cimkDerivLe_bctr_inputs Λ Γ d.toLe).toProves
end ContractionAndElim

/-! ### Cut Elimination (Theorem 4.13) -/

section CutElimination

/-- Admissibility of `cut` at complexity `c` and cut height `h`. -/
def KCutAdmissibleAt (c h : ℕ) : Prop :=
  ∀ {P : Type u} (φ : Formula P) (Λ : KInputContext P) (Δ : KSequent P) (h₁ h₂ : ℕ),
    φ.complexity = c → h₁ + h₂ = h →
    CIMKDeriv h₁ ⟨Λ, .form φ⟩ → CIMKDeriv h₂ (Δ.addInpForm φ) → CIMKProves (Δ.prependInputs Λ)

/-- Definitional expansion of `KCutAdmissibleAt`. -/
theorem kCutAdmissibleAt_def (c h : ℕ) : KCutAdmissibleAt.{u} c h ↔
    ∀ {P : Type u} (φ : Formula P) (Λ : KInputContext P) (Δ : KSequent P) (h₁ h₂ : ℕ),
      φ.complexity = c → h₁ + h₂ = h → CIMKDeriv h₁ ⟨Λ, .form φ⟩ →
      CIMKDeriv h₂ (Δ.addInpForm φ) → CIMKProves (Δ.prependInputs Λ) := by rfl

/-- Admissibility of `bsub` (input and output blocks) and `wsub` at complexity `c`. -/
def KSubAdmissibleAt (c : ℕ) : Prop :=
  (∀ {P : Type u} (φ : Formula P) (Λ Θ : KInputBlock P) (Ω : KSequent P), φ.complexity = c →
    CIMKProves ⟨Λ.toInputs, .form φ⟩ → CIMKProves (Ω.addInpBlock (φ ::ₘ Θ)) →
    CIMKProves (Ω.addInpBlock (Λ + Θ))) ∧
  (∀ {P : Type u} (φ : Formula P) (Λ Θ : KInputBlock P) (Λ' : KInputContext P) (ψ : Formula P),
    φ.complexity = c → CIMKProves ⟨Λ.toInputs, .form φ⟩ →
    CIMKProves ⟨Λ', .block ⟨φ ::ₘ Θ, ψ⟩⟩ → CIMKProves ⟨Λ', .block ⟨Λ + Θ, ψ⟩⟩) ∧
  (∀ {P : Type u} (φ : Formula P) (Λ' : KInputContext P) (Θ : KInputBlock P) (D Dm : KBlock P)
    (Ω : KSequent P), φ.complexity = c → KMergeBlocks (.inp Θ) D Dm →
    KAddBlock ⟨Λ', .none⟩ Dm Ω → CIMKProves ⟨Λ', .block ⟨Θ, φ⟩⟩ →
    CIMKProves (D.innerSequent.addInpForm φ) → CIMKProves Ω)

/-- Definitional expansion of `KSubAdmissibleAt`. -/
theorem kSubAdmissibleAt_def (c : ℕ) : KSubAdmissibleAt.{u} c ↔
    (∀ {P : Type u} (φ : Formula P) (Λ Θ : KInputBlock P) (Ω : KSequent P), φ.complexity = c →
      CIMKProves ⟨Λ.toInputs, .form φ⟩ → CIMKProves (Ω.addInpBlock (φ ::ₘ Θ)) →
      CIMKProves (Ω.addInpBlock (Λ + Θ))) ∧
    (∀ {P : Type u} (φ : Formula P) (Λ Θ : KInputBlock P) (Λ' : KInputContext P) (ψ : Formula P),
      φ.complexity = c → CIMKProves ⟨Λ.toInputs, .form φ⟩ →
      CIMKProves ⟨Λ', .block ⟨φ ::ₘ Θ, ψ⟩⟩ → CIMKProves ⟨Λ', .block ⟨Λ + Θ, ψ⟩⟩) ∧
    (∀ {P : Type u} (φ : Formula P) (Λ' : KInputContext P) (Θ : KInputBlock P) (D Dm : KBlock P)
      (Ω : KSequent P), φ.complexity = c → KMergeBlocks (.inp Θ) D Dm →
      KAddBlock ⟨Λ', .none⟩ Dm Ω → CIMKProves ⟨Λ', .block ⟨Θ, φ⟩⟩ →
      CIMKProves (D.innerSequent.addInpForm φ) → CIMKProves Ω) := by rfl

/-- Claim (A): `KCutAdmissibleAt c 0`. -/
theorem kCutAdmissibleAt_zero_right (c : ℕ) : KCutAdmissibleAt.{u} c 0 := by
  intro P φ Λ Δ h₁ h₂ _ _ d₁ d₂; obtain ⟨rfl, rfl⟩ : h₁ = 0 ∧ h₂ = 0 := by omega
  generalize hS₁ : (⟨Λ, .form φ⟩ : KSequent P) = S₁ at d₁
  generalize hS₂ : Δ.addInpForm φ = S₂ at d₂
  obtain ⟨hin₁, hout₁⟩ := KSequent.ext_iff.mp hS₁; obtain ⟨hin₂, hout₂⟩ := KSequent.ext_iff.mp hS₂
  dsimp only at hin₁ hout₁ hin₂ hout₂; rw [kai] at hin₂
  have houtΔ : Δ.output = S₂.output := (KSequent.addInpForm_output φ Δ).symm.trans hout₂
  cases d₂ with
  | bbot _ =>
    if hφ : φ = .bot then
      subst hφ; cases d₁ with
      | bbot _ => exact kpm (kcd_bot (by simp [hin₁])) | id _ _ => cases hout₁
    else obtain ⟨_, hΔ, _⟩ := kms_cons_ne (by simp [hφ]) hin₂; exact kpm (kcd_bot (by simp [hΔ]))
  | id _ p =>
    if hφ : φ = .var p then
      subst hφ; cases d₁ with
      | bbot _ => exact kpm (kcd_bot (by simp [hin₁]))
      | id _ _ => cases Formula.var.inj (kof hout₁); exact kpm (kcd_var (by simp [hin₁]) houtΔ)
    else
      obtain ⟨_, hΔ, _⟩ := kms_cons_ne (by simp [hφ]) hin₂
      exact kpm (kcd_var (by simp [hΔ]) houtΔ)

private inductive KLeftPrincipalForm {P : Type u} (h₁ : ℕ) : Formula P → KInputContext P → Prop
  | var (p : P) (Ξ) : h₁ = 0 → KLeftPrincipalForm h₁ (.var p) ((.form (.var p)) ::ₘ Ξ)
  | and {k₁ k₂} (ψ χ : Formula P) (Λ) : h₁ = max k₁ k₂ + 1 →
      CIMKDeriv k₁ ⟨Λ, .form ψ⟩ → CIMKDeriv k₂ ⟨Λ, .form χ⟩ → KLeftPrincipalForm h₁ (ψ.and χ) Λ
  | or {k} (ψ χ : Formula P) (Λ) : h₁ = k + 1 →
      (CIMKDeriv k ⟨Λ, .form ψ⟩ ∨ CIMKDeriv k ⟨Λ, .form χ⟩) → KLeftPrincipalForm h₁ (ψ.or χ) Λ
  | imp {k} (ψ χ : Formula P) (Λ) : h₁ = k + 1 →
      CIMKDeriv k ⟨(.form ψ) ::ₘ Λ, .form χ⟩ → KLeftPrincipalForm h₁ (ψ.imp χ) Λ
  | box {k} (ψ : Formula P) (B Ξ) : h₁ = k + 1 →
      CIMKDeriv k ⟨B.toInputs, .form ψ⟩ → KLeftPrincipalForm h₁ ψ.box ((.block B) ::ₘ Ξ)
  | diam {k} (ψ : Formula P) (Λ) : h₁ = k + 1 →
      CIMKDeriv k ⟨Λ, .block ⟨0, ψ⟩⟩ → KLeftPrincipalForm h₁ ψ.diam Λ
private theorem kCut_step_left {P : Type u} {φ : Formula P} {Λ : KInputContext P}
    {Δ : KSequent P} {h₁ h₂ : ℕ}
    (hcut_lt : ∀ {k₁ k₂} {Λ' : KInputContext P} {Δ' : KSequent P}, k₁ + k₂ < h₁ + h₂ →
      CIMKDeriv k₁ ⟨Λ', .form φ⟩ → CIMKDeriv k₂ (Δ'.addInpForm φ) →
      CIMKProves (Δ'.prependInputs Λ'))
    (d₁ : CIMKDeriv h₁ ⟨Λ, .form φ⟩) (d₂ : CIMKDeriv h₂ (Δ.addInpForm φ)) :
    CIMKProves (Δ.prependInputs Λ) ∨ KLeftPrincipalForm h₁ φ Λ := by
  generalize hS₁ : (⟨Λ, .form φ⟩ : KSequent P) = S₁ at d₁
  rcases KSequent.ext_iff.mp hS₁ with ⟨hin₁, hout₁⟩; dsimp only at hin₁ hout₁
  let cutL {k} {Γ₀ : KSequent P} (hk : k < h₁) (d : CIMKDeriv k Γ₀) (ho : Γ₀.output = .form φ) :
      CIMKProves ⟨Γ₀.inputs + Δ.inputs, Δ.output⟩ := kpn (hcut_lt (by omega) (kdc d rfl ho) d₂) kpi
  cases d₁ with
  | bbot _ => exact .inl (kpm (kcd_bot (by simp [hin₁])))
  | id Λ₀ p => obtain rfl := kof hout₁; exact .inr (hin₁ ▸ .var p Λ₀ rfl)
  | @bland _ _ ψ χ hp =>
    rw [kSeq_prepend, hin₁, kai, kca]
    exact .inl (kcp_bland (kpn (cutL (by omega) hp hout₁.symm) (by rw [kai, kai, kca, kca])))
  | @wland _ _ _ ψ χ hp₁ hp₂ =>
    obtain rfl := kof hout₁; exact .inr (.and ψ χ Λ rfl (hin₁.symm ▸ hp₁) (hin₁.symm ▸ hp₂))
  | @blor _ _ _ ψ χ hp₁ hp₂ =>
    rw [kSeq_prepend, hin₁, kai, kca]; exact .inl (kcp_blor
      (kpn (cutL (by omega) hp₁ hout₁.symm) (by rw [kai, kca]))
      (kpn (cutL (by omega) hp₂ hout₁.symm) (by rw [kai, kca])))
  | @wlorL _ _ ψ χ hp => obtain rfl := kof hout₁; exact .inr (.or ψ χ Λ rfl (.inl (hin₁.symm ▸ hp)))
  | @wlorR _ _ ψ χ hp => obtain rfl := kof hout₁; exact .inr (.or ψ χ Λ rfl (.inr (hin₁.symm ▸ hp)))
  | @bimp _ _ Γ₀ ψ χ hp₁ hp₂ =>
    have hpr : Γ₀.prune.inputs = Γ₀.inputs := by
      rcases Γ₀ with ⟨_, _ | _ | _⟩ <;> [rfl; rfl; cases hout₁]
    rw [kSeq_prepend, hin₁, kai, kca]; exact .inl (kcp_bimp (kpn (cimkDeriv_bwk_prepend
      Δ.prune.inputs (kdi hp₁ (by rw [hpr]))).toProves
      (by dsimp only; rw [← kac, kPrune_add, add_comm Δ.prune.inputs]))
      (kpn (cutL (by omega) hp₂ hout₁.symm) (by rw [kai, kca])))
  | @wimp _ _ ψ χ hp =>
    obtain rfl := kof hout₁; exact .inr (.imp ψ χ Λ rfl (kdi hp (congrArg _ hin₁.symm)))
  | @bbox _ _ ψ hp =>
    rw [kSeq_prepend, hin₁, kai, kca]
    exact .inl (kcp_bbox (kpn (cutL (by omega) hp hout₁.symm) (by rw [kab, kca])))
  | @wbox _ Λ₀ B ψ hp => obtain rfl := kof hout₁; exact .inr (hin₁ ▸ .box ψ B Λ₀ rfl hp)
  | @bdiam _ Γ₀ _ _ _ hAdd hp =>
    cases hAdd with
    | inp _ B =>
      exact .inl (kpmc (.bdiam (.inp ⟨Γ₀.inputs + Δ.inputs, Δ.output⟩ B) hp)
        (by rw [hin₁]; simp) rfl)
    | out _ _ => cases hout₁
  | @wdiam _ _ ψ hp => obtain rfl := kof hout₁; exact .inr (.diam ψ Λ rfl (hin₁.symm ▸ hp))
  | @rulek k _ _ _ _ _ _ _ hM hP ha₁ ha₂ hp =>
    rcases kRulek_shape hM hP ha₁ ha₂ with ⟨Γ₀, Δ₁, Δ₂, hEq₂, hEqm⟩ | ⟨_, _, _, _, hEq₂, _⟩
    · have hin := hin₁.trans (ki hEq₂); have hout := hout₁.trans (ko hEq₂)
      rw [kab, kab] at hin; rw [koba, koba] at hout; rw [kSeq_prepend, hin, kca, kca]
      exact .inl (kcp_rulek_inp ⟨Γ₀.inputs + Δ.inputs, Δ.output⟩ Δ₁ Δ₂ (kpc (cutL (by omega) hp
        (by rw [hEqm]; exact hout.symm)) (by rw [hEqm, kab, kca, kab]) rfl))
    · cases hout₁.trans (ko hEq₂)
private theorem kCut_step_of {P : Type u} {φ : Formula P} {Λ : KInputContext P} {Δ : KSequent P}
    {h₁ h₂ : ℕ} (hcut_lt : ∀ {k₁ k₂} {Λ' : KInputContext P} {Δ' : KSequent P},
      k₁ + k₂ < h₁ + h₂ → CIMKDeriv k₁ ⟨Λ', .form φ⟩ → CIMKDeriv k₂ (Δ'.addInpForm φ) →
      CIMKProves (Δ'.prependInputs Λ'))
    (hAnd : ∀ {k₁ k₂ k ψ χ}, φ = ψ.and χ → h₁ = max k₁ k₂ + 1 → k < h₂ → CIMKDeriv k₁ ⟨Λ, .form ψ⟩ →
      CIMKDeriv k₂ ⟨Λ, .form χ⟩ → CIMKDeriv k ((Δ.addInpForm ψ).addInpForm χ) →
      CIMKProves (Δ.prependInputs Λ))
    (hOr : ∀ {k₀ k₁ k₂ ψ χ}, φ = ψ.or χ → h₁ = k₀ + 1 →
      (CIMKDeriv k₀ ⟨Λ, .form ψ⟩ ∨ CIMKDeriv k₀ ⟨Λ, .form χ⟩) → CIMKDeriv k₁ (Δ.addInpForm ψ) →
      CIMKDeriv k₂ (Δ.addInpForm χ) → k₁ < h₂ → k₂ < h₂ → CIMKProves (Δ.prependInputs Λ))
    (hImp : ∀ {k₀ k₁ k₂ ψ χ}, φ = ψ.imp χ → h₁ = k₀ + 1 → CIMKDeriv k₀ ⟨(.form ψ) ::ₘ Λ, .form χ⟩ →
      CIMKDeriv k₁ ⟨(.form (ψ.imp χ)) ::ₘ Δ.prune.inputs, .form ψ⟩ → CIMKDeriv k₂ (Δ.addInpForm χ) →
      k₁ < h₂ → k₂ < h₂ → CIMKProves (Δ.prependInputs Λ))
    (hBox : ∀ {k₀ k₁ ψ B Ξ}, φ = ψ.box → h₁ = k₀ + 1 → Λ = (.block B) ::ₘ Ξ →
      CIMKDeriv k₀ ⟨B.toInputs, .form ψ⟩ → CIMKDeriv k₁ (Δ.addInpBlock {ψ}) → k₁ < h₂ →
      CIMKProves (Δ.prependInputs Λ))
    (hDiam : ∀ {k₀ k₁ ψ Γ₀ D}, φ = ψ.diam → h₁ = k₀ + 1 → CIMKDeriv k₀ ⟨Λ, .block ⟨0, ψ⟩⟩ →
      KAddBlock Γ₀ D Δ → CIMKDeriv k₁ (D.innerSequent.addInpForm ψ) → k₁ < h₂ →
      CIMKProves (Δ.prependInputs Λ))
    (d₁ : CIMKDeriv h₁ ⟨Λ, .form φ⟩) (d₂ : CIMKDeriv h₂ (Δ.addInpForm φ)) :
    CIMKProves (Δ.prependInputs Λ) := by
  refine (kCut_step_left hcut_lt d₁ d₂).elim id fun hOutP ↦ ?_
  refine kInpRep (h := h₂) (h' := h₂) (Res := fun _ Γ ↦ CIMKProves Γ) kcp khqT {.form φ} Λ
    Δ.inputs Δ.output le_rfl trivial (fun k hk {v out'} _ d' ↦
      kpc (hcut_lt (k₁ := h₁) (k₂ := k) (by omega) d₁ (kdi d' ksa)) (kpi (Γ := ⟨v, out'⟩)) rfl)
    { bot := fun hm' ↦ by obtain rfl := kmem_f1 hm'; cases hOutP
      var := fun _ hm' ho ↦ by
        obtain rfl := kmem_f1 hm'; cases hOutP with | var => exact kpm (kcd_var (by simp) ho)
      and := fun {k _ ψ χ} _ hm' hin hout hp ↦ by
        obtain rfl := kmem_f1 hm'; obtain rfl := KSequent.ext (kms_sgl hin) hout
        cases hOutP with | and _ _ _ hh hp₁ hp₂ => exact hAnd rfl hh (by omega) hp₁ hp₂ hp
      or := fun {k₁ k₂ _ ψ χ} _ hm' hin hout hp₁ hp₂ ↦ by
        obtain rfl := kmem_f1 hm'; obtain rfl := KSequent.ext (kms_sgl hin) hout
        cases hOutP with | or _ _ _ hh hd => exact hOr rfl hh hd hp₁ hp₂ (by omega) (by omega)
      imp := fun {k₁ k₂ _ ψ χ} _ hm' hin hout hp₁ hp₂ ↦ by
        obtain rfl := kmem_f1 hm'; obtain rfl := KSequent.ext (kms_sgl hin) hout
        cases hOutP with | imp _ _ _ hh hp₀ => exact hImp rfl hh hp₀ hp₁ hp₂ (by omega) (by omega)
      box := fun {k _ ψ} _ hm' hin hout hp ↦ by
        obtain rfl := kmem_f1 hm'; obtain rfl := KSequent.ext (kms_sgl hin) hout
        cases hOutP with | box _ B Ξ hh hp₀ => exact hBox rfl hh rfl hp₀ hp (by omega)
      diam := fun {k Γ₀ Ω ψ D} _ hm' hin hout hAdd hp ↦ by
        obtain rfl := kmem_f1 hm'; obtain rfl := KSequent.ext (kms_sgl hin) hout
        cases hOutP with | diam _ _ hh hp₀ => exact hDiam rfl hh hp₀ hAdd hp (by omega) }
    (kdi d₂ ksa.symm)

/-- Claim (B): `KCutAdmissibleAt 0 h` for all heights `h`. -/
theorem kCutAdmissibleAt_complexity_zero : ∀ h : ℕ, KCutAdmissibleAt.{u} 0 h := fun h ↦
  Nat.strong_induction_on (motive := fun h ↦ KCutAdmissibleAt.{u} 0 h) h fun h ih
      P φ Λ Δ h₁ h₂ hc hsum d₁ d₂ ↦
    kCut_step_of (fun hlt d₁' d₂' ↦ ih _ (hsum ▸ hlt) _ _ _ _ _ hc rfl d₁' d₂')
      (fun h ↦ by subst h; simp at hc) (fun h ↦ by subst h; simp at hc)
      (fun h ↦ by subst h; simp at hc) (fun h ↦ by subst h; simp at hc)
      (fun h ↦ by subst h; simp at hc) d₁ d₂
private theorem kBsub_out_of_cut {c : ℕ} (hCut : ∀ h : ℕ, KCutAdmissibleAt.{u} c h) :
    ∀ {P : Type u} (φ : Formula P) (Λ Θ : KInputBlock P) (Λ' : KInputContext P) (ψ : Formula P),
      φ.complexity = c → CIMKProves ⟨Λ.toInputs, .form φ⟩ →
      CIMKProves ⟨Λ', .block ⟨φ ::ₘ Θ, ψ⟩⟩ → CIMKProves ⟨Λ', .block ⟨Λ + Θ, ψ⟩⟩ := by
  intro P φ Λ Θ Λ' ψ hc h₁ h₂; obtain ⟨k₁, d₁⟩ := kpu h₁; obtain ⟨j, d₂⟩ := kpu h₂; clear h₂
  induction j using Nat.strong_induction_on generalizing Λ' Θ with
  | ind j ih =>
    exact kOutRep (h := j) (h' := j) (Res := fun _ Γ ↦ CIMKProves Γ) kcp {φ} Λ Θ ψ ψ Λ' le_rfl
      (fun k hk {Λ₀ Θ'} d' ↦ ih k hk (Λ' := Λ₀) (Θ := Θ') (kdc d' rfl (kobe ksa)))
      (fun {k Λ₀ χ} _ _ hp ↦ by
        obtain ⟨_, dk⟩ := kpu (hCut (k₁ + k) φ Λ.toInputs ⟨(.form χ) ::ₘ Θ.toInputs, .form ψ⟩
          k₁ k hc rfl d₁ (kdc hp (by dsimp only; rw [ksa, kic, ksw, kai]) rfl))
        exact kpm (.bdiam (.out Λ₀ ⟨Λ + Θ, ψ⟩) (kdc dk (by rw [kin_outBlk, kpi, kia, ← kac]) rfl)))
      (kdc d₂ rfl (kobe ksa.symm))
private theorem kBsub_inp_of_cut {c : ℕ} (hCut : ∀ h : ℕ, KCutAdmissibleAt.{u} c h) :
    ∀ {P : Type u} (φ : Formula P) (Λ Θ : KInputBlock P) (Ω : KSequent P), φ.complexity = c →
      CIMKProves ⟨Λ.toInputs, .form φ⟩ → CIMKProves (Ω.addInpBlock (φ ::ₘ Θ)) →
      CIMKProves (Ω.addInpBlock (Λ + Θ)) := by
  intro P φ Λ Θ Ω hc h₁ h₂; obtain ⟨k₁, d₁⟩ := kpu h₁; obtain ⟨j, d₂⟩ := kpu h₂; clear h₂
  induction j using Nat.strong_induction_on generalizing Θ Ω with
  | ind j ih =>
    let A : KInputContext P := {.block (Λ + Θ)}
    have hNew : A + Ω.inputs = (Ω.addInpBlock (Λ + Θ)).inputs := ksa
    refine kpc (kInpRep (h := j) (h' := j) (Res := fun _ Γ ↦ CIMKProves Γ) kcp khqT
      {.block (φ ::ₘ Θ)} A Ω.inputs Ω.output le_rfl trivial (fun k hk {v out'} _ d' ↦
        kpc (ih k hk Θ ⟨v, out'⟩ (kdc d' (by rw [kab, ksa]) rfl)) (by rw [kab, ksa]) rfl)
      { wbox := fun {k _ _ χ} _ hm _ hout hp ↦ by
          obtain rfl := kmem_b1 hm; obtain ⟨_, dk⟩ := kpu (hCut (k₁ + k) φ Λ.toInputs
            ⟨Θ.toInputs, .form χ⟩ k₁ k hc rfl d₁ (kdc hp (by rw [kai, kic]) rfl))
          exact kpmc (.wbox Ω.inputs (Λ + Θ) (kdc dk (by rw [kpi, kia]) rfl)) hNew.symm hout.symm
        diamBlk := fun {k _ _ χ v} _ _ hu hm _ _ hp ↦ by
          obtain rfl := kmem_b1 hm; obtain ⟨_, dk⟩ := kpu (hCut (k₁ + k) φ Λ.toInputs
            ⟨(.form χ) ::ₘ Θ.toInputs, .none⟩ k₁ k hc rfl d₁
            (kdc hp (by rw [kin_inpBlk, kai, kic, ksw]) rfl))
          exact kpmc (.bdiam (φ := χ) (.inp ⟨v, Ω.output⟩ (Λ + Θ))
            (kdc dk (by rw [kin_inpBlk, kpi, kia, kadc]) rfl))
            (by dsimp only [A]; rw [kai, kab, ksw, ← hu, hNew]; rfl) rfl
        rulekInp := fun {k Γ₀ Δ₁ Δ₂} _ hR hin hout hp ↦ by
          obtain rfl := kmem_b1 hR; have hΩ : Ω.inputs = (.block Δ₂) ::ₘ Γ₀.inputs := kms_sgl hin
          exact kpc (kcp_rulek_inp Γ₀ (Λ + Θ) Δ₂ (kpc (ih k (by omega) (Θ + Δ₂) Γ₀
            (kdc hp (by simp only [kab, kca]) rfl)) (by rw [kab, kab, add_assoc]) rfl))
            (by simp only [A, kab, hΩ, ← ksa]; ac_rfl) hout.symm
        rulekOut := fun {k Λ₀ _ Θ₀ ψ} _ hR hin hout hp ↦ by
          obtain rfl := kmem_b1 hR; have hΛ₀ : Λ₀ = Ω.inputs := (kms_sgl hin).symm
          obtain ⟨_, dk⟩ := kpu (kBsub_out_of_cut hCut φ Λ (Θ + Θ₀) Ω.inputs ψ hc (kpm d₁)
            (kpc (kpm hp) (by rw [hΛ₀]) (kobe (kca _ _ _))))
          exact kpmc (k_rulek_out Ω.inputs (Λ + Θ) ⟨Θ₀, ψ⟩
            (kdc dk rfl (kobe (add_assoc Λ Θ Θ₀).symm))) hNew.symm hout.symm }
      (kdi d₂ ksa.symm)) hNew rfl
private theorem kWsub_inp_of_cut {c : ℕ} (hCut : ∀ h : ℕ, KCutAdmissibleAt.{u} c h) :
    ∀ {P : Type u} (φ : Formula P) (Λ' : KInputContext P) (Θ Ξ : KInputBlock P),
      φ.complexity = c → CIMKProves ⟨Λ', .block ⟨Θ, φ⟩⟩ →
      CIMKProves ⟨(.form φ) ::ₘ Ξ.toInputs, .none⟩ →
      CIMKProves ⟨(.block (Θ + Ξ)) ::ₘ Λ', .none⟩ := by
  intro P φ Λ' Θ Ξ hc h₁ h₂; obtain ⟨j, d₁⟩ := kpu h₁; obtain ⟨k₂, d₂⟩ := kpu h₂; clear h₁
  induction j using Nat.strong_induction_on generalizing Λ' Θ with
  | ind j ih =>
    generalize hS : (⟨Λ', .block ⟨Θ, φ⟩⟩ : KSequent P) = S at d₁
    rcases KSequent.ext_iff.mp hS with ⟨hin, hout⟩; dsimp only at hin hout
    cases d₁ with
    | bbot _ => exact kpm (kcd_bot (by simp [hin]))
    | id _ _ | wland _ _ | wlorL _ | wlorR _ | wimp _ | wbox _ _ _ | wdiam _ => cases hout
    | @bland k Γ₀ _ _ hp =>
      rcases Γ₀ with ⟨u, _⟩; cases hout; rw [kai] at hin; rw [hin, ksw]
      exact kcp_bland (kpn (ih k (by omega) _ Θ hp) (ksw_in2 _ _ _ _))
    | @blor k₁ k₂' Γ₀ _ _ hp₁ hp₂ =>
      rcases Γ₀ with ⟨u, _⟩; cases hout; rw [kai] at hin; rw [hin, ksw]
      exact kcp_blor (kpn (ih k₁ (by omega) _ Θ hp₁) ksw_bf)
        (kpn (ih k₂' (by omega) _ Θ hp₂) ksw_bf)
    | @bimp k₁ k₂' Γ₀ α β hp₁ hp₂ =>
      rcases Γ₀ with ⟨u, _⟩; cases hout; rw [kai] at hin; rw [hin, ksw]
      have hr₁ := cimkDerivLe_iwk_inp (Θ + Ξ) 0 (kdi hp₁ (by simp [ksw]) :
        CIMKDeriv k₁ ((⟨(.form (α.imp β)) ::ₘ u, .form α⟩ : KSequent P).addInpBlock 0)).toLe
      exact kcp_bimp (kpn hr₁.toProves (by simp [ksw])) (kpn (ih k₂' (by omega) _ Θ hp₂) ksw_bf)
    | @bbox k Γ₀ _ hp =>
      rcases Γ₀ with ⟨u, _⟩; cases hout; rw [kai] at hin; rw [hin, ksw]
      exact kcp_bbox (kpn (ih k (by omega) _ Θ hp) ksw_bb)
    | @bdiam _ Γ₀ _ χ _ hAdd' hp =>
      cases hAdd' with
      | inp _ Δ =>
        rcases Γ₀ with ⟨u, _⟩; rw [KSequent.addInpForm_output, KSequent.addInpBlock_output] at hout
        subst hout; exact kpmc (.bdiam (.inp ⟨(.block (Θ + Ξ)) ::ₘ u, .none⟩ Δ) hp)
          (by rw [kai, kab, hin, kai, kab]; exact (congrArg _ ksw_bb).trans (ksw _ _ _)) rfl
      | out Λ₀ _ =>
        obtain ⟨hΘ, hφ⟩ := kob hout; obtain ⟨_, dk⟩ := kpu (hCut (_ + k₂) φ
          ((.form χ) ::ₘ Θ.toInputs) ⟨Ξ.toInputs, .none⟩ _ k₂ hc rfl
          (kdc hp (by rw [kin_outBlk, ← hΘ]) (congrArg KOutputPart.form hφ.symm)) d₂)
        exact kpmc (.bdiam (φ := χ) (.inp ⟨Λ₀, .none⟩ (Θ + Ξ))
          (kdc dk (by rw [kin_inpBlk, kpi, kia, kca]) rfl)) (by rw [kai, kab, hin, ksw _ _ _]; rfl)
          rfl
    | @rulek k _ _ _ _ _ _ _ hM hP ha₁ ha₂ hp =>
      rcases kRulek_shape hM hP ha₁ ha₂ with ⟨⟨u, _⟩, Δ₁, Δ₂, rfl, rfl⟩ | ⟨Λ₀, Δ, _, _, hEq₂, hEqm⟩
      · cases hout; rw [hin, kab, kab, ksw_in2]; exact kcp_rulek_inp
          ⟨(.block (Θ + Ξ)) ::ₘ u, .none⟩ Δ₁ Δ₂ (kpn (ih k (by omega) _ Θ hp) ksw_bb)
      · obtain ⟨hΘ', hφ'⟩ := kob (hout.trans (ko hEq₂))
        have hin' : (.block Δ) ::ₘ Λ₀ = Λ' := (ki hEq₂).symm.trans hin.symm
        have hr := ih k (by omega) Λ₀ (Δ + Θ) (kdc hp (by rw [hEqm]) (by rw [hEqm, ← hΘ', ← hφ']))
        exact kpc (kcp_rulek_inp ⟨Λ₀, .none⟩ Δ (Θ + Ξ) (kpc hr (by rw [kab, add_assoc]) rfl))
          (by rw [← hin', kab, kab, ksw_bb]) rfl
private theorem kWsub_out_of_cut {c : ℕ} (hCut : ∀ h : ℕ, KCutAdmissibleAt.{u} c h) :
    ∀ {P : Type u} (φ : Formula P) (Λ' : KInputContext P) (Θ Ξ : KInputBlock P) (ψ : Formula P),
      φ.complexity = c → CIMKProves ⟨Λ', .block ⟨Θ, φ⟩⟩ →
      CIMKProves ⟨(.form φ) ::ₘ Ξ.toInputs, .form ψ⟩ → CIMKProves ⟨Λ', .block ⟨Θ + Ξ, ψ⟩⟩ := by
  intro P φ Λ' Θ Ξ ψ hc h₁ h₂; obtain ⟨j, d₁⟩ := kpu h₁; obtain ⟨k₂, d₂⟩ := kpu h₂; clear h₁
  induction j using Nat.strong_induction_on generalizing Λ' Θ with
  | ind j ih =>
    exact kpc (kOutRep (h := j) (h' := j) (Res := fun _ Γ ↦ CIMKProves Γ) kcp 0 Ξ Θ φ ψ Λ'
      le_rfl (fun k hk {Λ₀ Θ'} d' ↦ kpc (ih k hk (Λ' := Λ₀) (Θ := Θ')
        (kdc d' rfl (kobe (zero_add _)))) rfl (kobe (add_comm Θ' Ξ)))
      (fun {k Λ₀ χ} _ _ hp ↦ by
        obtain ⟨_, dk⟩ := kpu (hCut (k + k₂) φ ((.form χ) ::ₘ Θ.toInputs) ⟨Ξ.toInputs, .form ψ⟩
          k k₂ hc rfl (kdi hp (by rw [zero_add])) d₂)
        exact kpm (.bdiam (.out Λ₀ ⟨Ξ + Θ, ψ⟩)
          (kdc dk (by rw [kin_outBlk, kpi, add_comm Ξ Θ, kia, kca]) rfl)))
      (kdc d₁ rfl (kobe (zero_add _).symm))) rfl (kobe (add_comm Ξ Θ))
private theorem kWsub_of_cut {c : ℕ} (hCut : ∀ h : ℕ, KCutAdmissibleAt.{u} c h) :
    ∀ {P : Type u} (φ : Formula P) (Λ' : KInputContext P) (Θ : KInputBlock P) (D Dm : KBlock P)
      (Ω : KSequent P), φ.complexity = c → KMergeBlocks (.inp Θ) D Dm →
      KAddBlock ⟨Λ', .none⟩ Dm Ω → CIMKProves ⟨Λ', .block ⟨Θ, φ⟩⟩ →
      CIMKProves (D.innerSequent.addInpForm φ) → CIMKProves Ω := by
  intro P φ Λ' Θ D Dm Ω hc hM hAdd h₁ h₂; cases hM with
  | inp_inp _ Ξ =>
    cases hAdd
    exact kpc (kWsub_inp_of_cut hCut φ Λ' Θ Ξ hc h₁ (kpc h₂ (by rw [kin_inpBlk]) rfl)) (by simp) rfl
  | inp_out _ B =>
    cases hAdd
    exact kWsub_out_of_cut hCut φ Λ' Θ B.inps B.out hc h₁ (kpc h₂ (by rw [kin_outBlk]) rfl)

/-- Claim (C): admissibility of `cut` at complexity `c` for all heights implies
`KSubAdmissibleAt c`. -/
theorem kSubAdmissibleAt_of_cut {c : ℕ} (hCut : ∀ h : ℕ, KCutAdmissibleAt.{u} c h) :
    KSubAdmissibleAt.{u} c := ⟨kBsub_inp_of_cut hCut, kBsub_out_of_cut hCut, kWsub_of_cut hCut⟩

private theorem kCut_step_imp_principal {c h : ℕ}
    (hCut_lt : ∀ c' < c, ∀ h' : ℕ, KCutAdmissibleAt.{u} c' h')
    (hCut_h : ∀ h'' < h, KCutAdmissibleAt.{u} c h'')
    {P : Type u} {φ : Formula P} {Λ : KInputContext P} {Δ : KSequent P} {h₁ h₂ k₀ k₁ k₂ : ℕ}
    (hc : φ.complexity = c) (hsum : h₁ + h₂ = h) {ψ χ : Formula P} (hφ : φ = ψ.imp χ)
    (hk1 : k₁ < h₂) (d₁ : CIMKDeriv h₁ ⟨Λ, .form φ⟩) (hp₀ : CIMKDeriv k₀ ⟨(.form ψ) ::ₘ Λ, .form χ⟩)
    (hp₁ : CIMKDeriv k₁ ⟨(.form (ψ.imp χ)) ::ₘ Δ.prune.inputs, .form ψ⟩)
    (hp₂ : CIMKDeriv k₂ (Δ.addInpForm χ)) : CIMKProves (Δ.prependInputs Λ) := by
  subst hφ; obtain ⟨_, da⟩ := kpu (hCut_h (h₁ + k₁) (by omega)
    (ψ.imp χ) Λ ⟨Δ.prune.inputs, .form ψ⟩ _ _ hc rfl d₁ hp₁)
  obtain ⟨_, db⟩ := kpu (hCut_lt ψ.complexity (by rw [← hc, Formula.complexity_imp]; omega) _ ψ
    (Λ + Δ.prune.inputs) ⟨Λ, .form χ⟩ _ _ rfl rfl (kdi da (by simp)) hp₀)
  obtain ⟨_, dc⟩ := kpu (hCut_lt χ.complexity (by rw [← hc, Formula.complexity_imp]; omega) _ χ
    ((Λ + Δ.prune.inputs) + Λ) Δ _ _ rfl rfl (kdi db (by simp [add_assoc])) hp₂)
  have hdd : CIMKProves ⟨(Λ + Δ.inputs) + (Λ + Δ.inputs), Δ.output⟩ := by
    rcases Δ with ⟨Ξ, _ | θ | B⟩ <;> try exact kpmc dc (by simp only [kpi]; ac_rfl) rfl
    exact (cimkDerivLe_elim (Γ := ⟨(Λ + Ξ) + (Λ + Ξ), .block B⟩)
      ((KSequent.hasBlock_iff _).mpr (.inr ⟨B, rfl⟩))
      (kdle dc (by simp only [kab, kpi, KSequent.prune_mk_block, ← ksa]; ac_rfl) rfl)).toProves
  exact kpc (cimkProves_bctr_inputs (Λ + Δ.inputs) ⟨0, Δ.output⟩ (kpn hdd (by simp))) (by simp) rfl

/-- Claim (D): inductive step on `(c, h)` for cut admissibility. -/
theorem kCutAdmissibleAt_step {c h : ℕ} (hSub_lt : ∀ c' < c, KSubAdmissibleAt.{u} c')
    (hCut_lt : ∀ c' < c, ∀ h' : ℕ, KCutAdmissibleAt.{u} c' h')
    (hCut_h : ∀ h'' < h, KCutAdmissibleAt.{u} c h'') : KCutAdmissibleAt.{u} c h := by
  intro P φ Λ Δ h₁ h₂ hc hsum d₁ d₂
  if hc0 : c = 0 then subst hc0; exact kCutAdmissibleAt_complexity_zero h φ Λ Δ h₁ h₂ hc hsum d₁ d₂
  else
    refine kCut_step_of (fun hlt d₁' d₂' ↦ hCut_h _ (hsum ▸ hlt) _ _ _ _ _ hc rfl d₁' d₂')
      (fun {k₁ k₂ k ψ χ} hφ _ _ hp₁ hp₂ hp ↦ by
        subst hφ; obtain ⟨_, da⟩ := kpu (hCut_lt ψ.complexity (by
          rw [← hc, Formula.complexity_and]; omega) _ ψ Λ (Δ.addInpForm χ) _ _ rfl rfl hp₁
          (kdi hp (by simp [ksw])))
        obtain ⟨_, db⟩ := kpu (hCut_lt χ.complexity (by rw [← hc, Formula.complexity_and]; omega)
          _ χ Λ (Δ.prependInputs Λ) _ _ rfl rfl hp₂ (kdi da (by rw [kai, kpi, ← kac])))
        exact cimkProves_bctr_inputs Λ Δ (kpm db))
      (fun {k₀ k₁ k₂ ψ χ} hφ _ hdir hp₁ hp₂ _ _ ↦ by
        subst hφ; rcases hdir with hp₀ | hp₀
        · exact hCut_lt ψ.complexity
            (by rw [← hc, Formula.complexity_or]; omega) _ ψ Λ Δ _ _ rfl rfl hp₀ hp₁
        · exact hCut_lt χ.complexity
            (by rw [← hc, Formula.complexity_or]; omega) _ χ Λ Δ _ _ rfl rfl hp₀ hp₂)
      (fun hφ _ hp₀ hp₁ hp₂ hk1 _ ↦
        kCut_step_imp_principal hCut_lt hCut_h hc hsum hφ hk1 d₁ hp₀ hp₁ hp₂)
      (fun {k₀ k₁ ψ B Ξ} hφ _ hΛ hp₀ hp₁ _ ↦ by
        subst hφ; obtain ⟨_, dsub⟩ := kpu ((hSub_lt ψ.complexity
          (by rw [← hc, Formula.complexity_box]; omega)).1 ψ B 0 Δ rfl (kpm hp₀)
          (kpm (kdi hp₁ (by simp))))
        exact kpmc (cimkDeriv_bwk_prepend Ξ dsub)
          (by simp only [kpi, kab, hΛ, add_zero, kca, kadc]) rfl)
      (fun {k₀ k₁ ψ Γ₀ D} hφ _ hp₀ hAdd hp₁ _ ↦ by
        subst hφ; let hs := (hSub_lt ψ.complexity
          (by rw [← hc, Formula.complexity_diam]; omega)).2.2 (P := P)
        cases hAdd with
        | inp _ Ξ =>
          obtain ⟨_, dsub⟩ := kpu (hs ψ Λ 0 (.inp Ξ) (.inp (0 + Ξ)) ⟨(.block (0 + Ξ)) ::ₘ Λ, .none⟩
            rfl (.inp_inp 0 Ξ) (.inp ⟨Λ, .none⟩ (0 + Ξ)) (kpm hp₀) (kpm hp₁))
          obtain ⟨_, _, dsub'⟩ := klu (cimkDerivLe_wwk Γ₀.output dsub.toLe)
          exact kpmc (cimkDeriv_bwk_prepend Γ₀.inputs dsub')
            (by rw [kpi, kpi, kab]; dsimp only; rw [zero_add, kadc, kadc, add_comm Γ₀.inputs Λ]) rfl
        | out Λ₁ B =>
          obtain ⟨_, dsub⟩ := kpu (hs ψ Λ 0 (.out B) (.out ⟨0 + B.inps, B.out⟩)
            ⟨Λ, .block ⟨0 + B.inps, B.out⟩⟩ rfl (.inp_out 0 B) (.out Λ ⟨0 + B.inps, B.out⟩)
            (kpm hp₀) (kpm hp₁))
          exact kpmc (cimkDeriv_bwk_prepend Λ₁ dsub) (by simp [add_comm]) (by simp)) d₁ d₂
private theorem kCut_and_sub_all :
    ∀ c : ℕ, KSubAdmissibleAt.{u} c ∧ ∀ h : ℕ, KCutAdmissibleAt.{u} c h := fun c ↦
  Nat.strong_induction_on (motive := fun c ↦ KSubAdmissibleAt.{u} c ∧ ∀ h : ℕ,
      KCutAdmissibleAt.{u} c h) c fun c ihc ↦
    have hCut : ∀ h : ℕ, KCutAdmissibleAt.{u} c h := fun h ↦
      Nat.strong_induction_on (motive := fun h ↦ KCutAdmissibleAt.{u} c h) h fun _ ihh ↦
        kCutAdmissibleAt_step (fun _ h' ↦ (ihc _ h').1) (fun _ h' ↦ (ihc _ h').2) ihh
    ⟨kSubAdmissibleAt_of_cut hCut, hCut⟩

section CutAPI
variable {P : Type u}
/-- Theorem 4.13, part 1: admissibility of `cut`. -/
theorem cimkProves_cut {φ : Formula P} {Λ : KInputContext P} {Δ : KSequent P}
    (h₁ : CIMKProves ⟨Λ, .form φ⟩) (h₂ : CIMKProves (Δ.addInpForm φ)) :
    CIMKProves (Δ.prependInputs Λ) := by
  obtain ⟨k₁, d₁⟩ := kpu h₁; obtain ⟨k₂, d₂⟩ := kpu h₂
  exact (kCut_and_sub_all φ.complexity).2 (k₁ + k₂) φ Λ Δ k₁ k₂ rfl rfl d₁ d₂
/-- Theorem 4.13, part 2: admissibility of `bsub` into input blocks. -/
theorem cimkProves_bsub {φ : Formula P} {Λ Θ : KInputBlock P} {Ω : KSequent P}
    (h₁ : CIMKProves ⟨Λ.toInputs, .form φ⟩) (h₂ : CIMKProves (Ω.addInpBlock (φ ::ₘ Θ))) :
    CIMKProves (Ω.addInpBlock (Λ + Θ)) := (kCut_and_sub_all φ.complexity).1.1 φ Λ Θ Ω rfl h₁ h₂
/-- Theorem 4.13, part 3: admissibility of `bsub` into output blocks. -/
theorem cimkProves_bsub_out {φ : Formula P} {Λ Θ : KInputBlock P} {Λ' : KInputContext P}
    {ψ : Formula P} (h₁ : CIMKProves ⟨Λ.toInputs, .form φ⟩)
    (h₂ : CIMKProves ⟨Λ', .block ⟨φ ::ₘ Θ, ψ⟩⟩) : CIMKProves ⟨Λ', .block ⟨Λ + Θ, ψ⟩⟩ :=
  (kCut_and_sub_all φ.complexity).1.2.1 φ Λ Θ Λ' ψ rfl h₁ h₂
/-- Theorem 4.13, part 4: admissibility of `wsub` into input blocks. -/
theorem cimkProves_wsub_inp {φ : Formula P} {Λ' : KInputContext P} {Θ Ξ : KInputBlock P}
    (h₁ : CIMKProves ⟨Λ', .block ⟨Θ, φ⟩⟩) (h₂ : CIMKProves ⟨(.form φ) ::ₘ Ξ.toInputs, .none⟩) :
    CIMKProves ⟨(.block (Θ + Ξ)) ::ₘ Λ', .none⟩ :=
  (kCut_and_sub_all φ.complexity).1.2.2 φ Λ' Θ (.inp Ξ) (.inp (Θ + Ξ))
    ⟨(.block (Θ + Ξ)) ::ₘ Λ', .none⟩ rfl (.inp_inp Θ Ξ) (.inp ⟨Λ', .none⟩ (Θ + Ξ)) h₁ h₂
/-- Theorem 4.13, part 5: admissibility of `wsub` into output blocks. -/
theorem cimkProves_wsub_out {φ : Formula P} {Λ' : KInputContext P} {Θ Ξ : KInputBlock P}
    {ψ : Formula P} (h₁ : CIMKProves ⟨Λ', .block ⟨Θ, φ⟩⟩)
    (h₂ : CIMKProves ⟨(.form φ) ::ₘ Ξ.toInputs, .form ψ⟩) : CIMKProves ⟨Λ', .block ⟨Θ + Ξ, ψ⟩⟩ :=
  (kCut_and_sub_all φ.complexity).1.2.2 φ Λ' Θ (.out ⟨Ξ, ψ⟩) (.out ⟨Θ + Ξ, ψ⟩)
    ⟨Λ', .block ⟨Θ + Ξ, ψ⟩⟩ rfl (.inp_out Θ ⟨Ξ, ψ⟩) (.out Λ' ⟨Θ + Ξ, ψ⟩) h₁ h₂
end CutAPI
end CutElimination

end Papers.arxiv_2606_31870

end
