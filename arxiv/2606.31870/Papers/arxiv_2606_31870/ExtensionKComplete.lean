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

public import Papers.arxiv_2606_31870.ExtensionKCut

/-!
# Uniform Substitution and Completeness for $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$

Formalizes Theorem 4.14 of Dalmonte and de Groot (`arXiv:2606.31870`): uniform substitution on
multiset blocks and sequents (`KInputBlock.subst`, `KOutBlock.subst`, `KBlock.subst`,
`KInputElem.subst`, `KOutputPart.subst`, `KSequent.subst`), substitution preservation
(`cimkProves_subst`), completeness (`imExtProves_K_complete_cimk`), and soundness-and-completeness
(`imExtProves_K_iff_cimkProves`) for $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$ with respect to
$\mathsf{IM} \oplus \mathsf{K}$.

## Main declarations

- `Papers.arxiv_2606_31870.KInputBlock.subst`, `Papers.arxiv_2606_31870.KOutBlock.subst`,
  `Papers.arxiv_2606_31870.KBlock.subst`, `Papers.arxiv_2606_31870.KInputElem.subst`,
  `Papers.arxiv_2606_31870.KOutputPart.subst`, `Papers.arxiv_2606_31870.KSequent.subst`.
- `Papers.arxiv_2606_31870.cimkProves_subst`,
  `Papers.arxiv_2606_31870.imExtProves_K_complete_cimk`,
  `Papers.arxiv_2606_31870.imExtProves_K_iff_cimkProves`: Theorem 4.14.

## Source correspondence

- `calculus_IM_revision.tex` (Section 4.2, Theorem 4.14,
  lines 2299--2306).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31870

universe u v

/-! ### Uniform Substitution and Completeness (Theorem 4.14) -/

section Completeness
variable {P : Type u} {Q : Type v}

private theorem ksa {α : Type*} {a : α} {s : Multiset α} : ({a} : Multiset α) + s = a ::ₘ s := by
  simp
private theorem ksw {α : Type*} (a b : α) (s : Multiset α) :
    a ::ₘ b ::ₘ s = b ::ₘ a ::ₘ s := Multiset.cons_swap _ _ _
private theorem ksw_in2 {α : Type*} (a b c : α) (s : Multiset α) :
    a ::ₘ b ::ₘ c ::ₘ s = b ::ₘ c ::ₘ a ::ₘ s := (ksw a b _).trans (congrArg _ (ksw a c s))
private theorem kms_rot3 {α : Type*} (a b c : α) :
    (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset α) = b ::ₘ c ::ₘ a ::ₘ 0 := ksw_in2 a b c 0
private theorem kai {φ} {Γ : KSequent P} : (Γ.addInpForm φ).inputs = (.form φ) ::ₘ Γ.inputs := rfl
private theorem kdc {h} {Γ Ω : KSequent P} (d : CIMKDeriv h Γ) (hi : Γ.inputs = Ω.inputs)
    (ho : Γ.output = Ω.output) : CIMKDeriv h Ω := KSequent.ext hi ho ▸ d
private theorem kdi {h} {Λ₁ Λ₂ : KInputContext P} {out} (d : CIMKDeriv h ⟨Λ₁, out⟩)
    (hin : Λ₁ = Λ₂) : CIMKDeriv h ⟨Λ₂, out⟩ := hin ▸ d
private theorem kpm {k} {Γ : KSequent P} (d : CIMKDeriv k Γ) : CIMKProves Γ :=
  (cimkProves_def Γ).mpr ⟨k, d⟩
private theorem kpu {Γ : KSequent P} (hp : CIMKProves Γ) : ∃ h : ℕ, CIMKDeriv h Γ :=
  (cimkProves_def Γ).mp hp
private theorem kpc {Γ Ω : KSequent P} (d : CIMKProves Γ) (hi : Γ.inputs = Ω.inputs)
    (ho : Γ.output = Ω.output) : CIMKProves Ω := KSequent.ext hi ho ▸ d
private theorem kpn {Λ₁ Λ₂ : KInputContext P} {out} (d : CIMKProves ⟨Λ₁, out⟩) (hin : Λ₁ = Λ₂) :
    CIMKProves ⟨Λ₂, out⟩ := hin ▸ d
private theorem kcp_1 {Γ Ω : KSequent P} (d : CIMKProves Γ)
    (f : ∀ {j}, CIMKDeriv j Γ → CIMKDeriv (j + 1) Ω) : CIMKProves Ω :=
  let ⟨_, d'⟩ := kpu d; kpm (f d')
private theorem kcp_2 {Γ₁ Γ₂ Ω : KSequent P} (d₁ : CIMKProves Γ₁) (d₂ : CIMKProves Γ₂)
    (f : ∀ {j₁ j₂}, CIMKDeriv j₁ Γ₁ → CIMKDeriv j₂ Γ₂ → CIMKDeriv (max j₁ j₂ + 1) Ω) :
    CIMKProves Ω := let ⟨_, a⟩ := kpu d₁; let ⟨_, b⟩ := kpu d₂; kpm (f a b)
private theorem kcp_bland {u out} {φ ψ : Formula P}
    (d : CIMKProves ⟨(.form ψ) ::ₘ (.form φ) ::ₘ u, out⟩) :
    CIMKProves ⟨(.form (φ.and ψ)) ::ₘ u, out⟩ := kcp_1 d (fun h ↦ .bland (Γ := ⟨u, out⟩) h)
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
private theorem kInps_toInputs (Δ : KInputBlock P) : Δ.toInputs = Δ.map .form := rfl
private theorem kBlk_out_in (B : KOutBlock P) :
    (KBlock.out B).innerSequent = ⟨KInputBlock.toInputs B.inps, .form B.out⟩ := rfl

/-- Substitution on multiset input blocks. -/
def KInputBlock.subst (σ : P → Formula Q) (Δ : KInputBlock P) : KInputBlock Q := Δ.map (.subst σ)
/-- Substitution on multiset output blocks. -/
def KOutBlock.subst (σ : P → Formula Q) (B : KOutBlock P) : KOutBlock Q :=
  ⟨KInputBlock.subst σ B.inps, B.out.subst σ⟩
/-- Substitution on general multiset blocks. -/
def KBlock.subst (σ : P → Formula Q) : KBlock P → KBlock Q
  | .inp Δ => .inp (KInputBlock.subst σ Δ) | .out B => .out (B.subst σ)
/-- Substitution on input elements. -/
def KInputElem.subst (σ : P → Formula Q) : KInputElem P → KInputElem Q
  | .form φ => .form (φ.subst σ) | .block Δ => .block (KInputBlock.subst σ Δ)
/-- Substitution on output parts. -/
def KOutputPart.subst (σ : P → Formula Q) : KOutputPart P → KOutputPart Q
  | .none => .none | .form φ => .form (φ.subst σ) | .block B => .block (B.subst σ)
/-- Substitution on multiset-block sequents. -/
def KSequent.subst (σ : P → Formula Q) (Γ : KSequent P) : KSequent Q :=
  ⟨Γ.inputs.map (KInputElem.subst σ), Γ.output.subst σ⟩
@[simp] theorem KInputBlock.subst_zero (σ : P → Formula Q) :
    KInputBlock.subst σ (0 : KInputBlock P) = 0 := by rfl
@[simp] theorem KInputBlock.subst_singleton (σ : P → Formula Q) (φ : Formula P) :
    KInputBlock.subst σ ({φ} : KInputBlock P) = {φ.subst σ} := by simp [KInputBlock.subst]
@[simp] theorem KInputBlock.subst_add (σ : P → Formula Q) (Δ₁ Δ₂ : KInputBlock P) :
    KInputBlock.subst σ (Δ₁ + Δ₂) = KInputBlock.subst σ Δ₁ + KInputBlock.subst σ Δ₂ := by
  simp [KInputBlock.subst]
@[simp] theorem KInputBlock.toInputs_subst (σ : P → Formula Q) (Δ : KInputBlock P) :
    (KInputBlock.subst σ Δ).toInputs = Δ.toInputs.map (KInputElem.subst σ) := by
  simp only [KInputBlock.subst, kInps_toInputs, Multiset.map_map, Function.comp_def,
    KInputElem.subst]
@[simp] theorem KOutBlock.subst_mk (σ : P → Formula Q) (inps : KInputBlock P) (out : Formula P) :
    (⟨inps, out⟩ : KOutBlock P).subst σ = ⟨KInputBlock.subst σ inps, out.subst σ⟩ := by rfl
@[simp] theorem KBlock.subst_inp (σ : P → Formula Q) (Δ : KInputBlock P) :
    (KBlock.inp Δ).subst σ = .inp (KInputBlock.subst σ Δ) := by rfl
@[simp] theorem KBlock.subst_out (σ : P → Formula Q) (B : KOutBlock P) :
    (KBlock.out B).subst σ = .out (B.subst σ) := by rfl
@[simp] theorem KInputElem.subst_form (σ : P → Formula Q) (φ : Formula P) :
    (KInputElem.form φ).subst σ = .form (φ.subst σ) := by rfl
@[simp] theorem KInputElem.subst_block (σ : P → Formula Q) (Δ : KInputBlock P) :
    (KInputElem.block Δ).subst σ = .block (KInputBlock.subst σ Δ) := by rfl
@[simp] theorem KOutputPart.subst_none (σ : P → Formula Q) :
    (KOutputPart.none : KOutputPart P).subst σ = .none := by rfl
@[simp] theorem KOutputPart.subst_form (σ : P → Formula Q) (φ : Formula P) :
    (KOutputPart.form φ).subst σ = .form (φ.subst σ) := by rfl
@[simp] theorem KOutputPart.subst_block (σ : P → Formula Q) (B : KOutBlock P) :
    (KOutputPart.block B).subst σ = .block (B.subst σ) := by rfl
@[simp] theorem KSequent.subst_inputs (σ : P → Formula Q) (Γ : KSequent P) :
    (Γ.subst σ).inputs = Γ.inputs.map (KInputElem.subst σ) := by rfl
@[simp] theorem KSequent.subst_output (σ : P → Formula Q) (Γ : KSequent P) :
    (Γ.subst σ).output = Γ.output.subst σ := by rfl
/-- Definitional expansion of `KSequent.subst`. -/
theorem KSequent.subst_def (σ : P → Formula Q) (Γ : KSequent P) :
    Γ.subst σ = ⟨Γ.inputs.map (KInputElem.subst σ), Γ.output.subst σ⟩ := by rfl
@[simp] theorem KSequent.ofOutForm_subst (σ : P → Formula Q) (φ : Formula P) :
    (KSequent.ofOutForm φ).subst σ = KSequent.ofOutForm (φ.subst σ) := by rfl
private theorem kBlock_inner_subst (σ : P → Formula Q) :
    ∀ D : KBlock P, (D.subst σ).innerSequent = D.innerSequent.subst σ
  | .inp _ | .out _ => by
    simp only [KBlock.subst, KOutBlock.subst, KBlock.innerSequent, KOutBlock.toSequent,
      kInps_toInputs, KSequent.subst, KInputBlock.subst, KOutputPart.subst, Multiset.map_map,
      Function.comp_def, KInputElem.subst]
private theorem kSubst_addInpForm (σ : P → Formula Q) (φ) (Γ : KSequent P) :
    (Γ.addInpForm φ).subst σ = (Γ.subst σ).addInpForm (φ.subst σ) := by
  ext1 <;> simp [KSequent.subst, KInputElem.subst]
private theorem kSubst_addInpBlock (σ : P → Formula Q) (Δ) (Γ : KSequent P) :
    (Γ.addInpBlock Δ).subst σ = (Γ.subst σ).addInpBlock (KInputBlock.subst σ Δ) := by
  ext1 <;> simp [KSequent.subst, KInputElem.subst]
private theorem kSubst_prune (σ : P → Formula Q) (Γ : KSequent P) :
    Γ.prune.inputs.map (KInputElem.subst σ) = (Γ.subst σ).prune.inputs := by
  rcases Γ with ⟨_, _ | _ | _⟩ <;> simp [KSequent.subst, KOutputPart.subst, KInputElem.subst]
private theorem kAddBlock_subst (σ : P → Formula Q) {Γ Ω : KSequent P} {D : KBlock P} :
    KAddBlock Γ D Ω → KAddBlock (Γ.subst σ) (D.subst σ) (Ω.subst σ)
  | .inp Γ Δ => kSubst_addInpBlock σ Δ Γ ▸ .inp (Γ.subst σ) (KInputBlock.subst σ Δ)
  | .out Λ B => .out (Λ.map (KInputElem.subst σ)) (B.subst σ)
private theorem kMergeBlocks_subst (σ : P → Formula Q) {B₁ B₂ Bm : KBlock P}
    (h : KMergeBlocks B₁ B₂ Bm) : KMergeBlocks (B₁.subst σ) (B₂.subst σ) (Bm.subst σ) := by
  cases h <;> simp only [KBlock.subst, KOutBlock.subst, KInputBlock.subst_add] <;> constructor

/-- Uniform substitution preserves derivability in $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$. -/
theorem cimkProves_subst {h : ℕ} {Γ : KSequent P} (σ : P → Formula Q) (hd : CIMKDeriv h Γ) :
    CIMKProves (Γ.subst σ) := by
  induction hd with
  | bbot _ => rw [kSubst_addInpForm, Formula.subst_bot]; exact kpm (.bbot _)
  | id Λ p => simpa [KSequent.subst, KInputElem.subst, KOutputPart.subst] using
      cimkProves_gen_ax (σ p) (Λ.map (KInputElem.subst σ))
  | @bland _ _ _ _ _ ih =>
    rw [kSubst_addInpForm, kSubst_addInpForm] at ih; rw [kSubst_addInpForm, Formula.subst_and]
    exact kcp_bland ih
  | @wland _ _ _ _ _ _ _ i₁ i₂ =>
    simpa only [KSequent.subst, KOutputPart.subst, Formula.subst_and] using kcp_2 i₁ i₂ (.wland · ·)
  | @blor _ _ _ _ _ _ _ i₁ i₂ =>
    rw [kSubst_addInpForm] at i₁ i₂; rw [kSubst_addInpForm, Formula.subst_or]; exact kcp_blor i₁ i₂
  | @wlorL _ _ _ _ _ ih =>
    simpa only [KSequent.subst, KOutputPart.subst, Formula.subst_or] using kcp_1 ih .wlorL
  | @wlorR _ _ _ _ _ ih =>
    simpa only [KSequent.subst, KOutputPart.subst, Formula.subst_or] using kcp_1 ih .wlorR
  | @bimp _ _ Γ φ ψ _ _ i₁ i₂ =>
    simp only [KSequent.subst, Multiset.map_cons, KInputElem.subst,
      KOutputPart.subst, Formula.subst_imp] at i₁
    rw [kSubst_addInpForm] at i₂; rw [kSubst_addInpForm, Formula.subst_imp]
    exact kcp_bimp (kpc i₁ (congrArg (Multiset.cons _) (kSubst_prune σ Γ)) rfl) i₂
  | @wimp _ _ _ _ _ ih =>
    rw [KSequent.subst, Multiset.map_cons, KInputElem.subst, KOutputPart.subst] at ih
    rw [KSequent.subst, KOutputPart.subst, Formula.subst_imp]; exact kcp_wimp ih
  | @bbox _ _ _ _ ih =>
    rw [kSubst_addInpBlock, KInputBlock.subst_singleton] at ih
    rw [kSubst_addInpForm, Formula.subst_box]; exact kcp_bbox ih
  | @wbox _ _ Δ _ _ ih =>
    rw [KSequent.subst, KOutputPart.subst, ← KInputBlock.toInputs_subst] at ih
    rw [KSequent.subst, Multiset.map_cons, KInputElem.subst, KOutputPart.subst, Formula.subst_box]
    exact kcp_1 ih (.wbox _ (KInputBlock.subst σ Δ) ·)
  | @bdiam _ _ _ _ _ hAdd _ ih =>
    rw [kSubst_addInpForm, ← kBlock_inner_subst] at ih; rw [kSubst_addInpForm, Formula.subst_diam]
    exact kcp_1 ih (.bdiam (kAddBlock_subst σ hAdd) ·)
  | @wdiam _ _ _ _ ih => simpa only [KSequent.subst, KOutputPart.subst, Formula.subst_diam,
      KOutBlock.subst, KInputBlock.subst_zero] using kcp_1 ih (.wdiam ·)
  | rulek hM hP h₁ h₂ _ ih => exact kcp_1 ih (.rulek (kMergeBlocks_subst σ hM)
      (kAddBlock_subst σ hP) (kAddBlock_subst σ h₁) (kAddBlock_subst σ h₂) ·)

private theorem cimkProves_bimp_ax (φ ψ : Formula P) (Λ : KInputContext P) :
    CIMKProves ⟨(.form (φ.imp ψ)) ::ₘ (.form φ) ::ₘ Λ, .form ψ⟩ :=
  kcp_bimp (kpc (cimkProves_gen_ax φ ((.form (φ.imp ψ)) ::ₘ Λ)) (ksw _ _ _) rfl)
    (cimkProves_gen_ax ψ ((.form φ) ::ₘ Λ))
private theorem cimkProves_mp_seq {φ ψ : Formula P}
    (h : CIMKProves (KSequent.ofOutForm (φ.imp ψ))) : CIMKProves ⟨{.form φ}, .form ψ⟩ :=
  kpc (cimkProves_cut h (kpc (cimkProves_bimp_ax φ ψ 0) (by simp) rfl :
    CIMKProves ((⟨{.form φ}, .form ψ⟩ : KSequent P).addInpForm (φ.imp ψ)))) (by simp) rfl
private theorem cimkProves_mp {φ ψ : Formula P}
    (h₁ : CIMKProves (KSequent.ofOutForm (φ.imp ψ))) (h₂ : CIMKProves (KSequent.ofOutForm φ)) :
    CIMKProves (KSequent.ofOutForm ψ) :=
  kpc (cimkProves_cut h₂ (kpc (cimkProves_mp_seq h₁) (Ω := (KSequent.ofOutForm ψ).addInpForm φ)
    (by rw [kai]; exact (add_zero _).symm.trans ksa) rfl)) (by rw [KSequent.prependInputs_zero]) rfl
private theorem cimkProves_axMnc (φ : Formula P) : CIMKProves (KSequent.ofOutForm (axMnc φ)) := by
  rw [axMnc_def]; obtain ⟨k, dφ⟩ := kpu (cimkProves_gen_ax φ {.form φ.neg})
  have dneg : CIMKDeriv (max k 0 + 1) ⟨(.form φ.neg) ::ₘ {.form φ}, .none⟩ := by
    rw [Formula.neg_def] at dφ ⊢
    exact .bimp (Γ := ⟨{.form φ}, .none⟩) (kdi dφ (ksw _ _ 0)) (.bbot _)
  have db : CIMKDeriv _ ⟨(.form φ.neg.diam) ::ₘ {.block {φ}}, .form .bot⟩ :=
    .bdiam (φ := φ.neg) (.inp ⟨0, .form .bot⟩ {φ}) dneg
  exact kpm (.wimp (.bland (Γ := ⟨0, .form .bot⟩)
    (kdi (.bbox (Γ := ⟨{.form φ.neg.diam}, .form .bot⟩) (kdi db (ksw _ _ 0))) (ksw _ _ 0))))
private theorem cimkProves_axIDiam (φ : Formula P) :
    CIMKProves (KSequent.ofOutForm (axIDiam φ)) := by
  rw [axIDiam_def]; have dtop : CIMKDeriv 1 (KSequent.ofOutForm (.top : Formula P)) := by
    rw [Formula.top_def, Formula.neg_def]; exact .wimp (.bbot ⟨0, .form .bot⟩)
  have dwbox : CIMKDeriv 2 ⟨(.form (Formula.top.box.imp φ.diam)) ::ₘ {.block (0 : KInputBlock P)},
      .form Formula.top.box⟩ :=
    kdi (.wbox {.form (Formula.top.box.imp φ.diam)} (0 : KInputBlock P) dtop) (ksw _ _ 0)
  obtain ⟨_, dφ⟩ := kpu (cimkProves_gen_ax φ 0)
  exact kpm (.wimp (.wdiam (.bimp (Γ := ⟨0, .block ⟨0, φ⟩⟩) dwbox
    (.bdiam (.out 0 ⟨0, φ⟩) (kdc dφ (by simp [kBlk_out_in]) rfl)))))

/-- Theorem 4.14 (completeness): every theorem of $\mathsf{IM} \oplus \mathsf{K}$ is derivable
in $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$. -/
theorem imExtProves_K_complete_cimk {φ : Formula P} (h : IMExtProves {.K} φ) :
    CIMKProves (KSequent.ofOutForm φ) := by
  rw [imExtProves_def] at h; induction h with
  | axK_ipl φ ψ => exact kcp_wimp (kcp_wimp (kpc (cimkProves_gen_ax φ {.form ψ}) (ksw _ _ 0) rfl))
  | axS_ipl φ ψ χ =>
    have d1 := kcp_bimp (u := (.form ψ) ::ₘ {.form φ}) (out := .form χ) (φ := φ) (ψ := ψ.imp χ)
      (kpc (cimkProves_gen_ax φ ((.form (φ.imp (ψ.imp χ))) ::ₘ {.form ψ})) (kms_rot3 _ _ _) rfl)
      (cimkProves_bimp_ax ψ χ {.form φ})
    have d2 := kcp_bimp (u := (.form (φ.imp (ψ.imp χ))) ::ₘ {.form φ}) (out := .form χ) (φ := φ)
      (ψ := ψ) (kpc (cimkProves_gen_ax φ ((.form (φ.imp ψ)) ::ₘ {.form (φ.imp (ψ.imp χ))}))
        (kms_rot3 _ _ _) rfl) (kpn d1 (ksw _ _ ({.form φ} : KInputContext P)))
    exact kcp_wimp (kcp_wimp (kcp_wimp (kpc d2
      (kms_rot3 (KInputElem.form φ) (.form (φ.imp ψ)) (.form (φ.imp (ψ.imp χ)))).symm rfl)))
  | axAndIntro φ ψ => exact kcp_wimp (kcp_wimp (kcp_2
      (kpn (cimkProves_gen_ax φ {.form ψ}) (ksw _ _ 0))
      (cimkProves_gen_ax ψ {.form φ}) (.wland · ·)))
  | axAndElimL φ ψ => exact kcp_wimp (kcp_bland
      (kpn (cimkProves_gen_ax φ {.form ψ}) (ksw _ _ 0)))
  | axAndElimR φ ψ => exact kcp_wimp (kcp_bland (cimkProves_gen_ax ψ {.form φ}))
  | axOrIntroL φ _ => exact kcp_wimp (kcp_1 (cimkProves_gen_ax φ 0) .wlorL)
  | axOrIntroR _ ψ => exact kcp_wimp (kcp_1 (cimkProves_gen_ax ψ 0) .wlorR)
  | axOrElim φ ψ χ =>
    exact kcp_wimp (kcp_wimp (kcp_wimp (kcp_blor (u := (.form (ψ.imp χ)) ::ₘ {.form (φ.imp χ)})
      (out := .form χ) (φ := φ) (ψ := ψ) (kpc (cimkProves_bimp_ax φ χ {.form (ψ.imp χ)})
        (kms_rot3 (KInputElem.form (φ.imp χ)) (.form φ) (.form (ψ.imp χ))) rfl)
      (kpn (cimkProves_bimp_ax ψ χ {.form (φ.imp χ)}) (ksw _ _ _)))))
  | axEfq φ => exact kpm (.wimp (.bbot ⟨0, .form φ⟩))
  | ax hmem =>
    rw [imExtAxioms_def, imAxioms_def, wmAxioms_def] at hmem
    rcases hmem with (⟨ψ, rfl⟩ | ⟨ψ, rfl⟩) | hext
    · exact cimkProves_axMnc ψ
    · exact cimkProves_axIDiam ψ
    · rcases mem_extAxiomSet_iff.mp hext with ⟨a, ha, hm⟩; obtain rfl : a = .K := ha
      rw [extAxiomInstances_K] at hm; rcases hm with ⟨α, β, rfl⟩; exact cimkProves_axK α β
  | mp _ _ ih₁ ih₂ => exact cimkProves_mp ih₁ ih₂
  | subst _ σ ih => obtain ⟨_, d⟩ := kpu ih; exact cimkProves_subst σ d
  | @monBox φ _ _ ih => exact kcp_wimp (kcp_bbox (kcp_1 (cimkProves_mp_seq ih) (.wbox 0 {φ} ·)))
  | @monDiam _ ψ _ ih => exact kcp_wimp (kcp_1 (kcp_1 (cimkProves_mp_seq ih)
      (.bdiam (.out 0 ⟨0, ψ⟩) ·)) (.wdiam ·))

/-- Theorem 4.14 (Soundness and completeness of $\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}$):
$\vdash_{\mathsf{IM}\oplus\mathsf{K}} \varphi$ iff
$\vdash_{\mathcal{C}_{\mathsf{IM}\oplus\mathsf{K}}} \varphi^\circ$. -/
theorem imExtProves_K_iff_cimkProves (φ : Formula P) :
    IMExtProves {.K} φ ↔ CIMKProves (KSequent.ofOutForm φ) :=
  ⟨imExtProves_K_complete_cimk, cimkProves_ofOutForm_sound⟩

end Completeness
end Papers.arxiv_2606_31870
end
