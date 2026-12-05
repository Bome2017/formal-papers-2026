module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herman Geuvers, "Non-Derivability Results
   in Polymorphic Dependent Type Theory", arXiv:2603.04014 (v1), https://arxiv.org/abs/2603.04014,
   DOI: https://doi.org/10.4204/EPTCS.441.9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04014.ExtTyping

/-!
# Inversion, Subject Reduction, and Syntactic Classification for Extensions of $\lambda P2$

This module establishes generation (inversion) lemmas, type correctness, context conversion,
subject reduction, structural kind characterization, and syntactic classification into kinds,
constructors, and terms for $\lambda P2$ extended with identity types, $\mathsf{UIP}$, and
$\Sigma$-types under standard Lean axioms, following Herman Geuvers, *Non-Derivability Results in
Polymorphic Dependent Type Theory* (`arXiv:2603.04014`, v1; EPTCS 441, 2026, pp. 148–165,
Section 2.1 `\label{def.extensions}` and Section 5 `\label{sec.extensions}`).

All declarations reside in `namespace Papers.arxiv_2603_04014.LambdaP2Ext`.

## Main declarations

* `LambdaP2Ext.not_hasType_box`, `LambdaP2Ext.gen_pi_term`, `LambdaP2Ext.gen_pi_ctor`,
  `LambdaP2Ext.gen_lam_term`, `LambdaP2Ext.gen_lam_ctor`, `LambdaP2Ext.gen_app`,
  `LambdaP2Ext.gen_idTy`, `LambdaP2Ext.gen_refl`, `LambdaP2Ext.gen_jElim`,
  `LambdaP2Ext.gen_sigma`, `LambdaP2Ext.gen_pair`, `LambdaP2Ext.gen_fst`, `LambdaP2Ext.gen_snd`:
  generation (inversion) lemmas for every syntactic form.
* `LambdaP2Ext.HasType.substJ`, `LambdaP2Ext.HasType.type_correct`, `LambdaP2Ext.HasType.ctx_conv`,
  `LambdaP2Ext.HasType.subject_reduction`, `LambdaP2Ext.HasType.subject_reduction_rtc`:
  three-variable $\mathsf{J}$-substitution, type correctness, context conversion, and subject
  reduction.
* `LambdaP2Ext.HasType.kind_shape`, `LambdaP2Ext.not_extConv_of_hasType_box_star`,
  `LambdaP2Ext.headClass_kind`, `LambdaP2Ext.headClass_ctor`, `LambdaP2Ext.headClass_term`:
  structural kind shape, sort disjointness modulo conversion, and syntactic classification.

## Source correspondence

* `arXiv:2603.04014` (v1), Section 2.1 and Section 5: `LambdaP2Ext.HasType.subject_reduction`,
  `LambdaP2Ext.HasType.kind_shape`, `LambdaP2Ext.headClass_kind`, `LambdaP2Ext.headClass_ctor`,
  `LambdaP2Ext.headClass_term`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_04014

namespace LambdaP2Ext

section Metatheory

private def GenSpec (cfg : ExtConfig) (Γ : ExtCtx) (M T : ExtTerm) : Prop :=
  match M with
  | .box => False | .star => ExtConv .box T
  | .pi .term U B => HasType cfg false Γ U .star ∧
      ((HasType cfg false ((.term, U) :: Γ) B .star ∧ ExtConv .star T) ∨
       (HasType cfg false ((.term, U) :: Γ) B .box ∧ ExtConv .box T))
  | .pi .ctor K B => HasType cfg false Γ K .box ∧
      HasType cfg false ((.ctor, K) :: Γ) B .star ∧ ExtConv .star T
  | .lam .term U b => ∃ B s', (s' = .star ∨ s' = .box) ∧
      HasType cfg false Γ (.pi .term U B) s' ∧
      HasType cfg false ((.term, U) :: Γ) b B ∧ ExtConv (.pi .term U B) T
  | .lam .ctor K b => ∃ B, HasType cfg false Γ (.pi .ctor K B) .star ∧
      HasType cfg false ((.ctor, K) :: Γ) b B ∧ ExtConv (.pi .ctor K B) T
  | .app f a =>
      (∃ U B, HasType cfg false Γ f (.pi .term U B) ∧ HasType cfg false Γ a U ∧
        ExtConv (substT0 a B) T) ∨
      (∃ K B, HasType cfg false Γ f (.pi .ctor K B) ∧ HasType cfg false Γ a K ∧
        ExtConv (substC0 a B) T)
  | .idTy σ a b => cfg.hasId = true ∧ HasType cfg false Γ σ .star ∧
      HasType cfg false Γ a σ ∧ HasType cfg false Γ b σ ∧ ExtConv .star T
  | .refl => ∃ σ a, cfg.hasId = true ∧ HasType cfg false Γ σ .star ∧
      HasType cfg false Γ a σ ∧ ExtConv (.idTy σ a a) T
  | .jElim c a b q => ∃ σ τ, cfg.hasId = true ∧ HasType cfg false Γ σ .star ∧
      HasType cfg false Γ a σ ∧ HasType cfg false Γ b σ ∧
      HasType cfg false Γ q (.idTy σ a b) ∧
      HasType cfg false
        ((.term, .idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) ::
          (.term, shiftT1 σ) :: (.term, σ) :: Γ) τ .star ∧
      HasType cfg false Γ c (.pi .term σ (substJRefl τ)) ∧ ExtConv (substJ a b q τ) T
  | .sigma σ τ => cfg.hasSigma = true ∧ HasType cfg false Γ σ .star ∧
      HasType cfg false ((.term, σ) :: Γ) τ .star ∧ ExtConv .star T
  | .pair a b => ∃ σ τ, cfg.hasSigma = true ∧ HasType cfg false Γ (.sigma σ τ) .star ∧
      HasType cfg false Γ a σ ∧ HasType cfg false Γ b (substT0 a τ) ∧ ExtConv (.sigma σ τ) T
  | .fst p => ∃ σ τ, cfg.hasSigma = true ∧ HasType cfg false Γ p (.sigma σ τ) ∧ ExtConv σ T
  | .snd p => ∃ σ τ, cfg.hasSigma = true ∧ HasType cfg false Γ p (.sigma σ τ) ∧
      ExtConv (substT0 (.fst p) τ) T
  | .tvar _ | .cvar _ | .uipAx => True

private theorem gen_spec_of_hasType {cfg : ExtConfig} {Γ : ExtCtx} {M T : ExtTerm}
    (h : HasType cfg false Γ M T) : GenSpec cfg Γ M T := by
  refine @HasType.rec cfg false (fun _ _ ↦ True) (fun Γ M T _ ↦ GenSpec cfg Γ M T)
    trivial (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ ↦ .refl _) (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
    (fun hU hB _ _ ↦ ⟨hU, .inl ⟨hB, .refl _⟩⟩) (fun hU hB _ _ ↦ ⟨hU, .inr ⟨hB, .refl _⟩⟩)
    (fun hK hB _ _ ↦ ⟨hK, hB, .refl _⟩)
    (fun hs hPi hb _ _ ↦ ⟨_, _, hs, hPi, hb, .refl _⟩) (fun hPi hb _ _ ↦ ⟨_, hPi, hb, .refl _⟩)
    (fun hf ha _ _ ↦ .inl ⟨_, _, hf, ha, .refl _⟩)
    (fun hf hP _ _ ↦ .inr ⟨_, _, hf, hP, .refl _⟩)
    (fun {Γ M T U s} _ _ _ hc ih _ ↦ by
      match M with
      | .box => exact ih | .star => exact ih.trans hc
      | .pi .term _ _ =>
        rcases ih with ⟨hU, ⟨hB, hc'⟩ | ⟨hB, hc'⟩⟩
        · exact ⟨hU, .inl ⟨hB, hc'.trans hc⟩⟩
        · exact ⟨hU, .inr ⟨hB, hc'.trans hc⟩⟩
      | .pi .ctor _ _ => rcases ih with ⟨hK, hB, hc'⟩; exact ⟨hK, hB, hc'.trans hc⟩
      | .lam .term _ _ =>
        rcases ih with ⟨B, s', hs', hPi, hb, hc'⟩; exact ⟨B, s', hs', hPi, hb, hc'.trans hc⟩
      | .lam .ctor _ _ => rcases ih with ⟨B, hPi, hb, hc'⟩; exact ⟨B, hPi, hb, hc'.trans hc⟩
      | .app _ _ =>
        rcases ih with ⟨U₀, B₀, hf, ha, hc'⟩ | ⟨K₀, B₀, hf, hP, hc'⟩
        · exact .inl ⟨U₀, B₀, hf, ha, hc'.trans hc⟩
        · exact .inr ⟨K₀, B₀, hf, hP, hc'.trans hc⟩
      | .idTy _ _ _ => rcases ih with ⟨hid, hσ, ha, hb, hc'⟩; exact ⟨hid, hσ, ha, hb, hc'.trans hc⟩
      | .refl => rcases ih with ⟨σ, a, hid, hσ, ha, hc'⟩; exact ⟨σ, a, hid, hσ, ha, hc'.trans hc⟩
      | .jElim _ _ _ _ =>
        rcases ih with ⟨σ, τ, hid, hσ, ha, hb, hq, hτ, hcf, hc'⟩
        exact ⟨σ, τ, hid, hσ, ha, hb, hq, hτ, hcf, hc'.trans hc⟩
      | .sigma _ _ => rcases ih with ⟨hsig, hσ, hτ, hc'⟩; exact ⟨hsig, hσ, hτ, hc'.trans hc⟩
      | .pair _ _ =>
        rcases ih with ⟨σ, τ, hsig, hST, ha, hb, hc'⟩
        exact ⟨σ, τ, hsig, hST, ha, hb, hc'.trans hc⟩
      | .fst _ => rcases ih with ⟨σ, τ, hsig, hp, hc'⟩; exact ⟨σ, τ, hsig, hp, hc'.trans hc⟩
      | .snd _ => rcases ih with ⟨σ, τ, hsig, hp, hc'⟩; exact ⟨σ, τ, hsig, hp, hc'.trans hc⟩
      | .tvar _ | .cvar _ | .uipAx => trivial)
    (fun hid hσ ha hb _ _ _ ↦ ⟨hid, hσ, ha, hb, .refl _⟩)
    (fun hid hσ ha _ _ ↦ ⟨_, _, hid, hσ, ha, .refl _⟩)
    (fun hid hσ ha hb hq hτ hcf _ _ _ _ _ _ ↦
      ⟨_, _, hid, hσ, ha, hb, hq, hτ, hcf, .refl _⟩)
    (fun _ _ _ _ ↦ trivial)
    (fun hsig hσ hτ _ _ ↦ ⟨hsig, hσ, hτ, .refl _⟩)
    (fun hsig hST ha hb _ _ _ ↦ ⟨_, _, hsig, hST, ha, hb, .refl _⟩)
    (fun hsig hp _ ↦ ⟨_, _, hsig, hp, .refl _⟩)
    (fun hsig hp _ ↦ ⟨_, _, hsig, hp, .refl _⟩) _ _ _ h

/-- `.box` is never typable. -/
theorem not_hasType_box {cfg : ExtConfig} {Γ : ExtCtx} {T : ExtTerm} :
    ¬ HasType cfg false Γ .box T := gen_spec_of_hasType

/-- Generation for `.pi .term U B`. -/
theorem gen_pi_term {cfg : ExtConfig} {Γ : ExtCtx} {U B T : ExtTerm}
    (h : HasType cfg false Γ (.pi .term U B) T) :
    HasType cfg false Γ U .star ∧
      ((HasType cfg false ((.term, U) :: Γ) B .star ∧ ExtConv .star T) ∨
       (HasType cfg false ((.term, U) :: Γ) B .box ∧ ExtConv .box T)) := gen_spec_of_hasType h

/-- Generation for `.pi .ctor K B`. -/
theorem gen_pi_ctor {cfg : ExtConfig} {Γ : ExtCtx} {K B T : ExtTerm}
    (h : HasType cfg false Γ (.pi .ctor K B) T) :
    HasType cfg false Γ K .box ∧ HasType cfg false ((.ctor, K) :: Γ) B .star ∧ ExtConv .star T :=
  gen_spec_of_hasType h

/-- Generation for `.lam .term U b`. -/
theorem gen_lam_term {cfg : ExtConfig} {Γ : ExtCtx} {U b T : ExtTerm}
    (h : HasType cfg false Γ (.lam .term U b) T) :
    ∃ B s', (s' = .star ∨ s' = .box) ∧ HasType cfg false Γ (.pi .term U B) s' ∧
      HasType cfg false ((.term, U) :: Γ) b B ∧ ExtConv (.pi .term U B) T := gen_spec_of_hasType h

/-- Generation for `.lam .ctor K b`. -/
theorem gen_lam_ctor {cfg : ExtConfig} {Γ : ExtCtx} {K b T : ExtTerm}
    (h : HasType cfg false Γ (.lam .ctor K b) T) :
    ∃ B, HasType cfg false Γ (.pi .ctor K B) .star ∧
      HasType cfg false ((.ctor, K) :: Γ) b B ∧ ExtConv (.pi .ctor K B) T := gen_spec_of_hasType h

/-- Generation for `.app f a`. -/
theorem gen_app {cfg : ExtConfig} {Γ : ExtCtx} {f a T : ExtTerm}
    (h : HasType cfg false Γ (.app f a) T) :
    (∃ U B, HasType cfg false Γ f (.pi .term U B) ∧ HasType cfg false Γ a U ∧
      ExtConv (substT0 a B) T) ∨
    (∃ K B, HasType cfg false Γ f (.pi .ctor K B) ∧ HasType cfg false Γ a K ∧
      ExtConv (substC0 a B) T) := gen_spec_of_hasType h

/-- Generation for `.idTy σ a b`. -/
theorem gen_idTy {cfg : ExtConfig} {Γ : ExtCtx} {σ a b T : ExtTerm}
    (h : HasType cfg false Γ (.idTy σ a b) T) :
    cfg.hasId = true ∧ HasType cfg false Γ σ .star ∧ HasType cfg false Γ a σ ∧
      HasType cfg false Γ b σ ∧ ExtConv .star T := gen_spec_of_hasType h

/-- Generation for `.refl`. -/
theorem gen_refl {cfg : ExtConfig} {Γ : ExtCtx} {T : ExtTerm}
    (h : HasType cfg false Γ .refl T) :
    ∃ σ a, cfg.hasId = true ∧ HasType cfg false Γ σ .star ∧
      HasType cfg false Γ a σ ∧ ExtConv (.idTy σ a a) T := gen_spec_of_hasType h

/-- Generation for `.jElim c a b q`. -/
theorem gen_jElim {cfg : ExtConfig} {Γ : ExtCtx} {c a b q T : ExtTerm}
    (h : HasType cfg false Γ (.jElim c a b q) T) :
    ∃ σ τ, cfg.hasId = true ∧ HasType cfg false Γ σ .star ∧
      HasType cfg false Γ a σ ∧ HasType cfg false Γ b σ ∧
      HasType cfg false Γ q (.idTy σ a b) ∧
      HasType cfg false
        ((.term, .idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) ::
          (.term, shiftT1 σ) :: (.term, σ) :: Γ) τ .star ∧
      HasType cfg false Γ c (.pi .term σ (substJRefl τ)) ∧
      ExtConv (substJ a b q τ) T := gen_spec_of_hasType h

/-- Generation for `.sigma σ τ`. -/
theorem gen_sigma {cfg : ExtConfig} {Γ : ExtCtx} {σ τ T : ExtTerm}
    (h : HasType cfg false Γ (.sigma σ τ) T) :
    cfg.hasSigma = true ∧ HasType cfg false Γ σ .star ∧
      HasType cfg false ((.term, σ) :: Γ) τ .star ∧ ExtConv .star T := gen_spec_of_hasType h

/-- Generation for `.pair a b`. -/
theorem gen_pair {cfg : ExtConfig} {Γ : ExtCtx} {a b T : ExtTerm}
    (h : HasType cfg false Γ (.pair a b) T) :
    ∃ σ τ, cfg.hasSigma = true ∧ HasType cfg false Γ (.sigma σ τ) .star ∧
      HasType cfg false Γ a σ ∧ HasType cfg false Γ b (substT0 a τ) ∧ ExtConv (.sigma σ τ) T :=
  gen_spec_of_hasType h

/-- Generation for `.fst p`. -/
theorem gen_fst {cfg : ExtConfig} {Γ : ExtCtx} {p T : ExtTerm}
    (h : HasType cfg false Γ (.fst p) T) :
    ∃ σ τ, cfg.hasSigma = true ∧ HasType cfg false Γ p (.sigma σ τ) ∧ ExtConv σ T :=
  gen_spec_of_hasType h

/-- Generation for `.snd p`. -/
theorem gen_snd {cfg : ExtConfig} {Γ : ExtCtx} {p T : ExtTerm}
    (h : HasType cfg false Γ (.snd p) T) :
    ∃ σ τ, cfg.hasSigma = true ∧ HasType cfg false Γ p (.sigma σ τ) ∧
      ExtConv (substT0 (.fst p) τ) T := gen_spec_of_hasType h

/-- Three-variable substitution lemma for `substJ` on `HasType`. -/
theorem HasType.substJ {cfg : ExtConfig} {Γ : ExtCtx} {σ a b q τ : ExtTerm}
    (hσ : HasType cfg false Γ σ .star)
    (ha : HasType cfg false Γ a σ) (hb : HasType cfg false Γ b σ)
    (hq : HasType cfg false Γ q (.idTy σ a b))
    (hτ : HasType cfg false
      ((.term, .idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0)) ::
        (.term, shiftT1 σ) :: (.term, σ) :: Γ) τ .star) :
    HasType cfg false Γ (LambdaP2Ext.substJ a b q τ) .star := by
  have hsh3 (X : ExtTerm) :
      LambdaP2Ext.substJ a b q (shiftT1 (shiftT1 (shiftT1 X))) = X := by
    rw [substJ_def]; simp only [shiftT1_def, subst_ren]
    exact (subst_ext (fun _ ↦ rfl) (fun _ ↦ rfl) X).trans (subst_id X)
  refine hτ.subst hσ.wfCtx ⟨fun n A hn ↦ ?_, fun n K hn ↦ ?_⟩
  · match n with
    | 0 =>
      simp only [lookupVar_term_cons_term_zero, Option.some.injEq] at hn; subst hn
      change HasType cfg false Γ q
        (LambdaP2Ext.substJ a b q (shiftT1 (.idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))))
      have hEq : LambdaP2Ext.substJ a b q
          (shiftT1 (.idTy (shiftT1 (shiftT1 σ)) (.tvar 1) (.tvar 0))) = .idTy σ a b := by
        rw [substJ_def]; simp only [shiftT1_def, ren_idTy, ren_tvar, subst_idTy, subst_tvar]
        rw [← shiftT1_def, ← shiftT1_def, ← shiftT1_def, ← substJ_def, hsh3 σ]
      rw [hEq]; exact hq
    | 1 =>
      simp only [lookupVar_term_cons_term_succ, lookupVar_term_cons_term_zero, Option.map_some,
        Option.some.injEq] at hn
      subst hn
      change HasType cfg false Γ b (LambdaP2Ext.substJ a b q (shiftT1 (shiftT1 (shiftT1 σ))))
      rwa [hsh3 σ]
    | 2 =>
      simp only [lookupVar_term_cons_term_succ, lookupVar_term_cons_term_zero, Option.map_some,
        Option.some.injEq] at hn
      subst hn
      change HasType cfg false Γ a (LambdaP2Ext.substJ a b q (shiftT1 (shiftT1 (shiftT1 σ))))
      rwa [hsh3 σ]
    | k + 3 =>
      simp only [lookupVar_term_cons_term_succ, Option.map_eq_some_iff] at hn
      rcases hn with ⟨_, ⟨_, ⟨A₀, hk, rfl⟩, rfl⟩, rfl⟩
      change HasType cfg false Γ (.tvar k)
        (LambdaP2Ext.substJ a b q (shiftT1 (shiftT1 (shiftT1 A₀))))
      rw [hsh3 A₀]; exact .varTerm hσ.wfCtx hk
  · simp only [lookupVar_ctor_cons_term, Option.map_eq_some_iff] at hn
    rcases hn with ⟨_, ⟨_, ⟨K₀, hk, rfl⟩, rfl⟩, rfl⟩
    change HasType cfg false Γ (.cvar n)
      (LambdaP2Ext.substJ a b q (shiftT1 (shiftT1 (shiftT1 K₀))))
    rw [hsh3 K₀]; exact .varCtor hσ.wfCtx hk

/-- **Type Correctness** (`exactConv = false`): if $\Gamma \vdash M : T$, then either $T = \Box$
or $\Gamma \vdash T : s$ for $s \in \{\star, \Box\}$. -/
theorem HasType.type_correct {cfg : ExtConfig} {Γ : ExtCtx} {M T : ExtTerm}
    (h : HasType cfg false Γ M T) :
    T = .box ∨ ∃ s, (s = .star ∨ s = .box) ∧ HasType cfg false Γ T s := by
  refine @HasType.rec cfg false (fun _ _ ↦ True)
    (fun Γ _ T _ ↦ T = .box ∨ ∃ s, (s = .star ∨ s = .box) ∧ HasType cfg false Γ T s)
    trivial (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ ↦ .inl rfl)
    (fun hwf hl _ ↦ .inr ⟨.star, .inl rfl, hwf.lookup_term hl⟩)
    (fun hwf hl _ ↦ .inr ⟨.box, .inr rfl, hwf.lookup_ctor hl⟩)
    (fun hU _ _ _ ↦ .inr ⟨.box, .inr rfl, .ax hU.wfCtx⟩)
    (fun _ _ _ _ ↦ .inl rfl)
    (fun hK _ _ _ ↦ .inr ⟨.box, .inr rfl, .ax hK.wfCtx⟩)
    (fun hs hPi _ _ _ ↦ .inr ⟨_, hs, hPi⟩)
    (fun hPi _ _ _ ↦ .inr ⟨.star, .inl rfl, hPi⟩)
    (fun _ ha ihf _ ↦ by
      rcases ihf with hbox | ⟨_, _, hPi⟩
      · cases hbox
      · rcases gen_pi_term hPi with ⟨_, ⟨hB, _⟩ | ⟨hB, _⟩⟩
        · exact .inr ⟨.star, .inl rfl, hB.substT0 ha⟩
        · exact .inr ⟨.box, .inr rfl, hB.substT0 ha⟩)
    (fun _ hP ihf _ ↦ by
      rcases ihf with hbox | ⟨_, _, hPi⟩
      · cases hbox
      · exact .inr ⟨.star, .inl rfl, (gen_pi_ctor hPi).2.1.substC0 hP⟩)
    (fun hs _ hU _ _ _ ↦ .inr ⟨_, hs, hU⟩)
    (fun _ hσ _ _ _ _ _ ↦ .inr ⟨.box, .inr rfl, .ax hσ.wfCtx⟩)
    (fun hid hσ ha _ _ ↦ .inr ⟨.star, .inl rfl, .idForm hid hσ ha ha⟩)
    (fun _ hσ ha hb hq hτ _ _ _ _ _ _ _ ↦
      .inr ⟨.star, .inl rfl, HasType.substJ hσ ha hb hq hτ⟩)
    (fun hid _ hwf _ ↦ .inr ⟨.star, .inl rfl, hasType_uipType hid hwf⟩)
    (fun _ hσ _ _ _ ↦ .inr ⟨.box, .inr rfl, .ax hσ.wfCtx⟩)
    (fun _ hST _ _ _ _ _ ↦ .inr ⟨.star, .inl rfl, hST⟩)
    (fun _ _ ihp ↦ by
      rcases ihp with hbox | ⟨_, _, hSig⟩
      · cases hbox
      · exact .inr ⟨.star, .inl rfl, (gen_sigma hSig).2.1⟩)
    (fun hsig hp ihp ↦ by
      rcases ihp with hbox | ⟨_, _, hSig⟩
      · cases hbox
      · exact .inr ⟨.star, .inl rfl, (gen_sigma hSig).2.2.1.substT0 (.fstElim hsig hp)⟩)
    _ _ _ h

/-- Elementwise conversion of typing contexts with identical binder sorts. -/
inductive CtxConv : ExtCtx → ExtCtx → Prop where
  | nil : CtxConv [] []
  | cons (s : VarSort) {U U' : ExtTerm} {Γ Δ : ExtCtx} :
      ExtConv U U' → CtxConv Γ Δ → CtxConv ((s, U) :: Γ) ((s, U') :: Δ)

private theorem CtxConv.refl (Γ : ExtCtx) : CtxConv Γ Γ := by
  induction Γ with | nil => exact .nil | cons hd _ ih => exact .cons hd.1 (.refl _) ih

private theorem ctx_conv_aux {cfg : ExtConfig} :
    ∀ n {Γ Δ : ExtCtx}, Γ.length = n → WfCtx cfg false Γ → WfCtx cfg false Δ →
      CtxConv Γ Δ → SubstTyped cfg .tvar .cvar Γ Δ
  | 0, [], [], _, _, _, _ => ⟨by simp, by simp⟩
  | n + 1, (_, U) :: _, (_, _) :: Δ₀, hlen, .consTerm hwfΓ hU, .consTerm hΔ hU',
      .cons .term hUU' hc => by
    have hSub0 := ctx_conv_aux n (Nat.succ.inj hlen) hwfΓ hΔ hc
    have hU_Δ : HasType cfg false Δ₀ U .star := by simpa [subst_id] using hU.subst hΔ hSub0
    refine ⟨fun k A hl ↦ ?_, fun k K hl ↦ ?_⟩
    · rw [subst_id]; cases k with
      | zero =>
        simp only [lookupVar_term_cons_term_zero, Option.some.injEq] at hl; subst hl
        exact .conv (.inl rfl) (.varTerm (.consTerm hΔ hU') rfl)
          (hU_Δ.weakenTerm hU') (hUU'.symm.ren _ _)
      | succ m =>
        simp only [lookupVar_term_cons_term_succ, Option.map_eq_some_iff] at hl
        rcases hl with ⟨A₀, hm, rfl⟩
        have h1 := hSub0.1 m A₀ hm; rw [subst_id] at h1; exact h1.weakenTerm hU'
    · rw [subst_id]; simp only [lookupVar_ctor_cons_term, Option.map_eq_some_iff] at hl
      rcases hl with ⟨K₀, hm, rfl⟩
      have h2 := hSub0.2 k K₀ hm; rw [subst_id] at h2; exact h2.weakenTerm hU'
  | n + 1, (_, K₀') :: _, (_, _) :: Δ₀, hlen, .consCtor hwfΓ hK, .consCtor hΔ hK',
      .cons .ctor hKK' hc => by
    have hSub0 := ctx_conv_aux n (Nat.succ.inj hlen) hwfΓ hΔ hc
    have hK_Δ : HasType cfg false Δ₀ K₀' .box := by simpa [subst_id] using hK.subst hΔ hSub0
    refine ⟨fun k A hl ↦ ?_, fun k K hl ↦ ?_⟩
    · rw [subst_id]; simp only [lookupVar_term_cons_ctor, Option.map_eq_some_iff] at hl
      rcases hl with ⟨A₀, hm, rfl⟩
      have h1 := hSub0.1 k A₀ hm; rw [subst_id] at h1; exact h1.weakenCtor hK'
    · rw [subst_id]; cases k with
      | zero =>
        simp only [lookupVar_ctor_cons_ctor_zero, Option.some.injEq] at hl; subst hl
        exact .conv (.inr rfl) (.varCtor (.consCtor hΔ hK') rfl)
          (hK_Δ.weakenCtor hK') (hKK'.symm.ren _ _)
      | succ m =>
        simp only [lookupVar_ctor_cons_ctor_succ, Option.map_eq_some_iff] at hl
        rcases hl with ⟨K₀, hm, rfl⟩
        have h2 := hSub0.2 m K₀ hm; rw [subst_id] at h2; exact h2.weakenCtor hK'

/-- Context conversion preserves typing (`exactConv = false`) when the target context is
well-formed. -/
theorem HasType.ctx_conv {cfg : ExtConfig} {Γ Δ : ExtCtx} {M T : ExtTerm}
    (h : HasType cfg false Γ M T) (hΔ : WfCtx cfg false Δ) (hc : CtxConv Γ Δ) :
    HasType cfg false Δ M T := by
  simpa [subst_id] using h.subst hΔ (ctx_conv_aux Γ.length rfl h.wfCtx hΔ hc)

/-- **Subject Reduction** (`exactConv = false`): typing is preserved under one-step reduction
`ExtStep`. -/
theorem HasType.subject_reduction {cfg : ExtConfig} {Γ : ExtCtx} {M M' T : ExtTerm}
    (h : HasType cfg false Γ M T) (hstep : ExtStep M M') :
    HasType cfg false Γ M' T := by
  refine @HasType.rec cfg false (fun _ _ ↦ True)
    (fun Γ M T _ ↦ ∀ {M'}, ExtStep M M' → HasType cfg false Γ M' T)
    trivial (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ hs ↦ by cases hs)
    (fun _ _ _ _ hs ↦ by cases hs)
    (fun _ _ _ _ hs ↦ by cases hs)
    (fun hU hB ihU ihB _ hs ↦ by
      cases hs with
      | piDom _ hsU =>
        have hU' := ihU hsU
        exact .piTT hU' (hB.ctx_conv (.consTerm hU.wfCtx hU')
          (.cons .term (.rel _ _ hsU) (.refl _)))
      | piBody _ _ hsB => exact .piTT hU (ihB hsB))
    (fun hU hB ihU ihB _ hs ↦ by
      cases hs with
      | piDom _ hsU =>
        have hU' := ihU hsU
        exact .piTK hU' (hB.ctx_conv (.consTerm hU.wfCtx hU')
          (.cons .term (.rel _ _ hsU) (.refl _)))
      | piBody _ _ hsB => exact .piTK hU (ihB hsB))
    (fun hK hB ihK ihB _ hs ↦ by
      cases hs with
      | piDom _ hsK =>
        have hK' := ihK hsK
        exact .piCT hK' (hB.ctx_conv (.consCtor hK.wfCtx hK')
          (.cons .ctor (.rel _ _ hsK) (.refl _)))
      | piBody _ _ hsB => exact .piCT hK (ihB hsB))
    (fun hs0 hPi hb ihPi ihb _ hs ↦ by
      cases hs with
      | lamDom _ hsU =>
        rcases gen_pi_term hPi with ⟨hU, ⟨hT, _⟩ | ⟨hT, _⟩⟩
        · have hU' := (gen_pi_term (ihPi (.piDom _ hsU))).1
          have hT' := hT.ctx_conv (.consTerm hU.wfCtx hU') (.cons .term (.rel _ _ hsU) (.refl _))
          have hb' := hb.ctx_conv (.consTerm hU.wfCtx hU') (.cons .term (.rel _ _ hsU) (.refl _))
          exact .conv hs0 (.lamTerm (.inl rfl) (.piTT hU' hT') hb') hPi
            (.pi (.symm (.rel _ _ hsU)) (.refl _))
        · have hU' := (gen_pi_term (ihPi (.piDom _ hsU))).1
          have hT' := hT.ctx_conv (.consTerm hU.wfCtx hU') (.cons .term (.rel _ _ hsU) (.refl _))
          have hb' := hb.ctx_conv (.consTerm hU.wfCtx hU') (.cons .term (.rel _ _ hsU) (.refl _))
          exact .conv hs0 (.lamTerm (.inr rfl) (.piTK hU' hT') hb') hPi
            (.pi (.symm (.rel _ _ hsU)) (.refl _))
      | lamBody _ _ hsb => exact .lamTerm hs0 hPi (ihb hsb))
    (fun hPi hb ihPi ihb _ hs ↦ by
      cases hs with
      | lamDom _ hsK =>
        rcases gen_pi_ctor hPi with ⟨hK, hT, _⟩
        have hK' := (gen_pi_ctor (ihPi (.piDom _ hsK))).1
        have hT' := hT.ctx_conv (.consCtor hK.wfCtx hK') (.cons .ctor (.rel _ _ hsK) (.refl _))
        have hb' := hb.ctx_conv (.consCtor hK.wfCtx hK') (.cons .ctor (.rel _ _ hsK) (.refl _))
        exact .conv (.inl rfl) (.lamCtor (.piCT hK' hT') hb') hPi
          (.pi (.symm (.rel _ _ hsK)) (.refl _))
      | lamBody _ _ hsb => exact .lamCtor hPi (ihb hsb))
    (fun hf ha ihf iha _ hs ↦ by
      cases hs with
      | betaTerm U₀ b₀ _ =>
        rcases gen_lam_term hf with ⟨B, _, _, hPi₀, hb, hconv⟩
        rcases extConv_pi_inj hconv with ⟨_, hUU, hBT⟩
        rcases hf.type_correct with hbox | ⟨_, _, hPi⟩
        · cases hbox
        · rcases gen_pi_term hPi with ⟨_, ⟨hT, _⟩ | ⟨hT, _⟩⟩
          · exact .conv (.inl rfl) (hb.substT0 (.conv (.inl rfl) ha (gen_pi_term hPi₀).1 hUU.symm))
              (hT.substT0 ha) (.substT0 (.refl _) hBT)
          · exact .conv (.inr rfl) (hb.substT0 (.conv (.inl rfl) ha (gen_pi_term hPi₀).1 hUU.symm))
              (hT.substT0 ha) (.substT0 (.refl _) hBT)
      | betaCtor _ _ _ =>
        rcases gen_lam_ctor hf with ⟨_, _, _, hconv⟩
        cases (extConv_pi_inj hconv).1
      | appLeft _ hsf => exact .appTerm (ihf hsf) ha
      | appRight _ hsa =>
        rcases hf.type_correct with hbox | ⟨_, _, hPi⟩
        · cases hbox
        · rcases gen_pi_term hPi with ⟨_, ⟨hT, _⟩ | ⟨hT, _⟩⟩
          · exact .conv (.inl rfl) (.appTerm hf (iha hsa)) (hT.substT0 ha)
              (.substT0 (.symm (.rel _ _ hsa)) (.refl _))
          · exact .conv (.inr rfl) (.appTerm hf (iha hsa)) (hT.substT0 ha)
              (.substT0 (.symm (.rel _ _ hsa)) (.refl _)))
    (fun hf hP ihf ihP _ hs ↦ by
      cases hs with
      | betaTerm _ _ _ =>
        rcases gen_lam_term hf with ⟨_, _, _, _, _, hconv⟩
        cases (extConv_pi_inj hconv).1
      | betaCtor K₀ b₀ _ =>
        rcases gen_lam_ctor hf with ⟨B, hPi₀, hb, hconv⟩
        rcases extConv_pi_inj hconv with ⟨_, hKK, hBT⟩
        rcases hf.type_correct with hbox | ⟨_, _, hPi⟩
        · cases hbox
        · have hP' : HasType cfg false _ _ K₀ :=
            .conv (.inr rfl) hP (gen_pi_ctor hPi₀).1 hKK.symm
          exact .conv (.inl rfl) (hb.substC0 hP') ((gen_pi_ctor hPi).2.1.substC0 hP)
            (.substC0 (.refl _) hBT)
      | appLeft _ hsf => exact .appCtor (ihf hsf) hP
      | appRight _ hsP =>
        rcases hf.type_correct with hbox | ⟨_, _, hPi⟩
        · cases hbox
        · exact .conv (.inl rfl) (.appCtor hf (ihP hsP)) ((gen_pi_ctor hPi).2.1.substC0 hP)
            (.substC0 (.symm (.rel _ _ hsP)) (.refl _)))
    (fun hs0 _ hU hc ihM _ _ hs ↦ .conv hs0 (ihM hs) hU hc)
    (fun hid hσ ha hb ihσ iha ihb _ hs ↦ by
      cases hs with
      | idTyTy _ _ hsσ =>
        have hσ' := ihσ hsσ
        exact .idForm hid hσ' (.conv (.inl rfl) ha hσ' (.rel _ _ hsσ))
          (.conv (.inl rfl) hb hσ' (.rel _ _ hsσ))
      | idTyLeft _ _ hsa => exact .idForm hid hσ (iha hsa) hb
      | idTyRight _ _ hsb => exact .idForm hid hσ ha (ihb hsb))
    (fun _ _ _ _ _ _ hs ↦ by cases hs)
    (fun {Γ₀ σ a b q τ c} hid hσ ha hb hq hτ hc _ iha ihb ihq _ ihc _ hs ↦ by
      have hDest := HasType.substJ hσ ha hb hq hτ
      cases hs with
      | jReflLin _ _ _ =>
        rcases gen_refl hq with ⟨_, d, _, _, _, hIdConv⟩
        rcases extConv_idTy_inj hIdConv with ⟨_, hda, hdb⟩
        have hab : ExtConv a b := hda.symm.trans hdb
        have happ : HasType cfg false Γ₀ (.app c a) (LambdaP2Ext.substJ a a .refl τ) := by
          rw [← substT0_substJRefl]; exact .appTerm hc ha
        exact .conv (.inl rfl) happ hDest (.substJ (.refl _) hab (.refl _) (.refl _))
      | jElimC _ _ _ hsc => exact .jRule hid hσ ha hb hq hτ (ihc hsc)
      | jElimA _ _ _ hsa =>
        have ha' := iha hsa
        have hq' : HasType cfg false Γ₀ q (.idTy σ _ b) :=
          .conv (.inl rfl) hq (.idForm hid hσ ha' hb) (.idTy (.refl _) (.rel _ _ hsa) (.refl _))
        exact .conv (.inl rfl) (.jRule hid hσ ha' hb hq' hτ hc) hDest
          (.substJ (.symm (.rel _ _ hsa)) (.refl _) (.refl _) (.refl _))
      | jElimB _ _ _ hsb =>
        have hb' := ihb hsb
        have hq' : HasType cfg false Γ₀ q (.idTy σ a _) :=
          .conv (.inl rfl) hq (.idForm hid hσ ha hb') (.idTy (.refl _) (.refl _) (.rel _ _ hsb))
        exact .conv (.inl rfl) (.jRule hid hσ ha hb' hq' hτ hc) hDest
          (.substJ (.refl _) (.symm (.rel _ _ hsb)) (.refl _) (.refl _))
      | jElimQ _ _ _ hsq =>
        exact .conv (.inl rfl) (.jRule hid hσ ha hb (ihq hsq) hτ hc) hDest
          (.substJ (.refl _) (.refl _) (.symm (.rel _ _ hsq)) (.refl _)))
    (fun _ _ _ _ _ hs ↦ by cases hs)
    (fun hsig hσ hτ ihσ ihτ _ hs ↦ by
      cases hs with
      | sigmaDom _ hsσ =>
        have hσ' := ihσ hsσ
        exact .sigmaForm hsig hσ' (hτ.ctx_conv (.consTerm hσ.wfCtx hσ')
          (.cons .term (.rel _ _ hsσ) (.refl _)))
      | sigmaBody _ hsτ => exact .sigmaForm hsig hσ (ihτ hsτ))
    (fun hsig hST ha hb _ iha ihb _ hs ↦ by
      cases hs with
      | pairFst _ hsa =>
        have ha' := iha hsa
        have hτ := (gen_sigma hST).2.2.1
        have hb' := HasType.conv (.inl rfl) hb (hτ.substT0 ha')
          (.substT0 (.rel _ _ hsa) (.refl _))
        exact .pairIntro hsig hST ha' hb'
      | pairSnd _ hsb => exact .pairIntro hsig hST ha (ihb hsb))
    (fun hsig hp ihp _ hs ↦ by
      cases hs with
      | fstPair a₀ b₀ =>
        rcases gen_pair hp with ⟨σ₀, τ₀, _, _, ha₀, _, hSigConv⟩
        rcases extConv_sigma_inj hSigConv with ⟨hσσ, _⟩
        rcases hp.type_correct with hbox | ⟨_, _, hSig⟩
        · cases hbox
        · exact .conv (.inl rfl) ha₀ (gen_sigma hSig).2.1 hσσ
      | fstArg hsp => exact .fstElim hsig (ihp hsp))
    (fun hsig hp ihp _ hs ↦ by
      cases hs with
      | sndPair a₀ _ =>
        rcases gen_pair hp with ⟨σ₀, τ₀, _, _, _, hb₀, hSigConv⟩
        rcases extConv_sigma_inj hSigConv with ⟨_, hττ⟩
        rcases hp.type_correct with hbox | ⟨_, _, hSig⟩
        · cases hbox
        · exact .conv (.inl rfl) hb₀ ((gen_sigma hSig).2.2.1.substT0 (.fstElim hsig hp))
            (.substT0 (.symm (.rel _ _ (.fstPair a₀ _))) hττ)
      | sndArg hsp =>
        rcases hp.type_correct with hbox | ⟨_, _, hSig⟩
        · cases hbox
        · exact .conv (.inl rfl) (.sndElim hsig (ihp hsp))
            ((gen_sigma hSig).2.2.1.substT0 (.fstElim hsig hp))
            (.substT0 (.symm (.fst (.rel _ _ hsp))) (.refl _)))
    _ _ _ h M' hstep

/-- Multi-step reduction `ExtRed` preserves typing (`exactConv = false`). -/
theorem HasType.subject_reduction_rtc {cfg : ExtConfig} {Γ : ExtCtx} {M N T : ExtTerm}
    (h : HasType cfg false Γ M T) (hred : ExtRed M N) : HasType cfg false Γ N T := by
  induction hred with | refl => exact h | tail _ hs ih => exact ih.subject_reduction hs

private theorem not_hasType_of_conv_box {cfg : ExtConfig} {Γ : ExtCtx} {T S : ExtTerm}
    (hc : ExtConv .box T) (hT : HasType cfg false Γ T S) : False := by
  rcases isChurchRosser_extStep _ _ hc with ⟨D, h1, h2⟩
  rw [extRed_box_inv h1] at h2
  exact not_hasType_box (hT.subject_reduction_rtc h2)

/-- Every well-typed kind ($\Gamma \vdash A : \Box$) has `headClass A = .kind`. -/
theorem headClass_kind {cfg : ExtConfig} {Γ : ExtCtx} {A : ExtTerm}
    (h : HasType cfg false Γ A .box) : headClass A = .kind := by
  suffices ∀ {Γ₀ A₀ T₀}, HasType cfg false Γ₀ A₀ T₀ → ExtConv .box T₀ → headClass A₀ = .kind from
    this h (.refl _)
  intro Γ₀ A₀ T₀ h0
  refine @HasType.rec cfg false (fun _ _ ↦ True)
    (fun _ A₀ T₀ _ ↦ ExtConv .box T₀ → headClass A₀ = .kind)
    trivial (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ ↦ rfl)
    (fun hwf hl _ hc ↦ absurd (hwf.lookup_term hl) (not_hasType_of_conv_box hc))
    (fun hwf hl _ hc ↦ absurd (hwf.lookup_ctor hl) (not_hasType_of_conv_box hc))
    (fun _ _ _ _ hc ↦ absurd hc.symm not_extConv_star_box)
    (fun _ _ _ ihB _ ↦ by simp [ihB (.refl _)])
    (fun _ _ _ _ hc ↦ absurd hc.symm not_extConv_star_box)
    (fun _ _ _ _ _ hc ↦ absurd hc not_extConv_box_pi)
    (fun _ _ _ _ hc ↦ absurd hc not_extConv_box_pi)
    (fun hf ha _ _ hc ↦ by
      rcases hf.type_correct with hbox | ⟨_, _, hPi⟩
      · cases hbox
      · rcases gen_pi_term hPi with ⟨_, ⟨hB, _⟩ | ⟨hB, _⟩⟩ <;>
          exact absurd (hB.substT0 ha) (not_hasType_of_conv_box hc))
    (fun hf hP _ _ hc ↦ by
      rcases hf.type_correct with hbox | ⟨_, _, hPi⟩
      · cases hbox
      · exact absurd ((gen_pi_ctor hPi).2.1.substC0 hP) (not_hasType_of_conv_box hc))
    (fun _ _ _ hc ihM _ hc' ↦ ihM (hc'.trans hc.symm))
    (fun _ _ _ _ _ _ _ hc ↦ absurd hc.symm not_extConv_star_box)
    (fun _ _ _ _ _ hc ↦ absurd hc not_extConv_box_idTy)
    (fun _ hσ ha hb hq hτ _ _ _ _ _ _ _ hc ↦
      absurd (HasType.substJ hσ ha hb hq hτ) (not_hasType_of_conv_box hc))
    (fun _ _ _ _ hc ↦ absurd hc not_extConv_box_pi)
    (fun _ _ _ _ _ hc ↦ absurd hc.symm not_extConv_star_box)
    (fun _ _ _ _ _ _ _ hc ↦ absurd hc not_extConv_box_sigma)
    (fun _ hp _ hc ↦ by
      rcases hp.type_correct with hbox | ⟨_, _, hSig⟩
      · cases hbox
      · exact absurd (gen_sigma hSig).2.1 (not_hasType_of_conv_box hc))
    (fun hsig hp _ hc ↦ by
      rcases hp.type_correct with hbox | ⟨_, _, hSig⟩
      · cases hbox
      · exact absurd ((gen_sigma hSig).2.2.1.substT0 (.fstElim hsig hp))
          (not_hasType_of_conv_box hc))
    _ _ _ h0


/-- **Kind-shape characterization**: every well-typed kind ($\Gamma \vdash A : \Box$) is either
`.star` or `.pi .term U B` with $U : \star$ and $B : \Box$. -/
theorem HasType.kind_shape {cfg : ExtConfig} {Γ : ExtCtx} {A : ExtTerm}
    (h : HasType cfg false Γ A .box) :
    A = .star ∨
      ∃ U B, A = .pi .term U B ∧ HasType cfg false Γ U .star ∧
        HasType cfg false ((.term, U) :: Γ) B .box := by
  suffices ∀ {Γ₀ A₀ T₀}, HasType cfg false Γ₀ A₀ T₀ → T₀ = .box →
      A₀ = .star ∨ ∃ U B, A₀ = .pi .term U B ∧ HasType cfg false Γ₀ U .star ∧
        HasType cfg false ((.term, U) :: Γ₀) B .box from this h rfl
  intro Γ₀ A₀ T₀ h0
  refine @HasType.rec cfg false (fun _ _ ↦ True)
    (fun Γ₀ A₀ T₀ _ ↦ T₀ = .box → A₀ = .star ∨
      ∃ U B, A₀ = .pi .term U B ∧ HasType cfg false Γ₀ U .star ∧
        HasType cfg false ((.term, U) :: Γ₀) B .box)
    trivial (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ ↦ .inl rfl)
    (fun hwf hl _ hT ↦ by subst hT; exact absurd (hwf.lookup_term hl) not_hasType_box)
    (fun hwf hl _ hT ↦ by subst hT; exact absurd (hwf.lookup_ctor hl) not_hasType_box)
    (fun _ _ _ _ hT ↦ by cases hT)
    (fun hU hB _ _ _ ↦ .inr ⟨_, _, rfl, hU, hB⟩)
    (fun _ _ _ _ hT ↦ by cases hT)
    (fun _ _ _ _ _ hT ↦ by cases hT)
    (fun _ _ _ _ hT ↦ by cases hT)
    (fun hf ha _ _ hT ↦ by
      rcases hf.type_correct with h | ⟨_, _, hPi⟩
      · cases h
      · rcases gen_pi_term hPi with ⟨_, ⟨hB, _⟩ | ⟨hB, _⟩⟩
        · have hsub := hB.substT0 ha; rw [hT] at hsub; exact absurd hsub not_hasType_box
        · have hsub := hB.substT0 ha; rw [hT] at hsub; exact absurd hsub not_hasType_box)
    (fun hf hP _ _ hT ↦ by
      rcases hf.type_correct with h | ⟨_, _, hPi⟩
      · cases h
      · have hsub := (gen_pi_ctor hPi).2.1.substC0 hP
        rw [hT] at hsub; exact absurd hsub not_hasType_box)
    (fun _ _ hU _ _ _ hT ↦ by subst hT; exact absurd hU not_hasType_box)
    (fun _ _ _ _ _ _ _ hT ↦ by cases hT)
    (fun _ _ _ _ _ hT ↦ by cases hT)
    (fun _ hσ ha hb hq hτ _ _ _ _ _ _ _ hT ↦ by
      have hsub := HasType.substJ hσ ha hb hq hτ
      rw [hT] at hsub; exact absurd hsub not_hasType_box)
    (fun _ _ _ _ hT ↦ by cases hT)
    (fun _ _ _ _ _ hT ↦ by cases hT)
    (fun _ _ _ _ _ _ _ hT ↦ by cases hT)
    (fun _ hp _ hT ↦ by
      subst hT; rcases hp.type_correct with h | ⟨_, _, hSig⟩
      · cases h
      · exact absurd (gen_sigma hSig).2.1 not_hasType_box)
    (fun hsig hp _ hT ↦ by
      rcases hp.type_correct with h | ⟨_, _, hSig⟩
      · cases h
      · have hsub := (gen_sigma hSig).2.2.1.substT0 (.fstElim hsig hp)
        rw [hT] at hsub; exact absurd hsub not_hasType_box)
    _ _ _ h0

private theorem not_hasType_star_of_hasType_box {cfg : ExtConfig} :
    ∀ {D : ExtTerm} {Γ : ExtCtx},
      HasType cfg false Γ D .box → ¬ HasType cfg false Γ D .star := by
  intro D
  induction D with
  | star =>
    intro Γ _ hstar
    exact not_extConv_star_box (gen_spec_of_hasType hstar).symm
  | pi s U B _ ihB =>
    intro Γ hbox hstar
    rcases hbox.kind_shape with h | ⟨_, _, heq, _, hBbox⟩
    · cases h
    · injection heq with hs hUU hBB; subst hs hUU hBB
      rcases (gen_pi_term hstar).2 with ⟨hBstar, _⟩ | ⟨_, hc⟩
      · exact ihB hBbox hBstar
      · exact not_extConv_star_box hc.symm
  | _ =>
    intro Γ hbox _
    rcases hbox.kind_shape with h | ⟨_, _, h, _, _⟩ <;> cases h

/-- No kind ($\Gamma \vdash A : \Box$) is convertible under `ExtConv` to a type
($\Gamma \vdash \sigma : \star$). -/
theorem not_extConv_of_hasType_box_star {cfg : ExtConfig} {Γ : ExtCtx} {A σ : ExtTerm}
    (hA : HasType cfg false Γ A .box) (hσ : HasType cfg false Γ σ .star) :
    ¬ ExtConv A σ := by
  intro hc
  rcases isChurchRosser_extStep _ _ hc with ⟨D, h1, h2⟩
  exact not_hasType_star_of_hasType_box
    (hA.subject_reduction_rtc h1) (hσ.subject_reduction_rtc h2)

private theorem headClass_ctor_and_term {cfg : ExtConfig} {Γ : ExtCtx} {M T : ExtTerm}
    (h : HasType cfg false Γ M T) :
    (HasType cfg false Γ T .box → headClass M = .ctor) ∧
      (HasType cfg false Γ T .star → headClass M = .term) := by
  refine @HasType.rec cfg false (fun _ _ ↦ True)
    (fun Γ M T _ ↦ (HasType cfg false Γ T .box → headClass M = .ctor) ∧
      (HasType cfg false Γ T .star → headClass M = .term))
    trivial (fun _ _ _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
    (fun _ _ ↦ ⟨fun hbox ↦ absurd hbox not_hasType_box,
      fun hstar ↦ absurd hstar not_hasType_box⟩)
    (fun hwf hl _ ↦ ⟨fun hbox ↦ absurd (.refl _)
      (not_extConv_of_hasType_box_star hbox (hwf.lookup_term hl)), fun _ ↦ rfl⟩)
    (fun hwf hl _ ↦ ⟨fun _ ↦ rfl, fun hstar ↦ absurd (.refl _)
      (not_extConv_of_hasType_box_star (hwf.lookup_ctor hl) hstar)⟩)
    (fun _ hB _ ihB ↦ ⟨fun _ ↦ by
      have hBctor := ihB.1 (.ax hB.wfCtx)
      simp [headClass_pi, hBctor],
      fun hstar ↦ absurd (gen_spec_of_hasType hstar).symm not_extConv_star_box⟩)
    (fun _ _ _ _ ↦ ⟨fun hbox ↦ absurd hbox not_hasType_box,
      fun hstar ↦ absurd hstar not_hasType_box⟩)
    (fun _ hB _ ihB ↦ ⟨fun _ ↦ by
      have hBctor := ihB.1 (.ax hB.wfCtx)
      simp [headClass_pi, hBctor],
      fun hstar ↦ absurd (gen_spec_of_hasType hstar).symm not_extConv_star_box⟩)
    (fun _ _ _ _ ihb ↦ ⟨by
      intro hbox
      rcases hbox.kind_shape with h | ⟨_, _, heq, _, hBbox⟩
      · cases h
      · injection heq with _ hUU hBB; subst hUU hBB; exact ihb.1 hBbox,
      by
        intro hstar
        rcases (gen_pi_term hstar).2 with ⟨hB, _⟩ | ⟨_, hc⟩
        · exact ihb.2 hB
        · exact absurd hc.symm not_extConv_star_box⟩)
    (fun _ _ _ ihb ↦ ⟨(by
      intro hbox
      rcases hbox.kind_shape with h | ⟨_, _, heq, _, _⟩
      · cases h
      · injection heq with hs; cases hs),
      fun hstar ↦ ihb.2 (gen_pi_ctor hstar).2.1⟩)
    (fun hf ha ihf _ ↦ ⟨(by
      intro hbox
      rcases hf.type_correct with h | ⟨_, hs, hPi⟩
      · cases h
      · rcases hs with rfl | rfl
        · rcases (gen_pi_term hPi).2 with ⟨hB, _⟩ | ⟨_, hc⟩
          · exact absurd (.refl _) (not_extConv_of_hasType_box_star hbox (hB.substT0 ha))
          · exact absurd hc.symm not_extConv_star_box
        · exact ihf.1 hPi),
      (by
        intro hstar
        rcases hf.type_correct with h | ⟨_, hs, hPi⟩
        · cases h
        · rcases hs with rfl | rfl
          · exact ihf.2 hPi
          · rcases hPi.kind_shape with h | ⟨_, _, heq, _, hB⟩
            · cases h
            · injection heq with _ hUU hBB; subst hUU hBB
              exact absurd (.refl _) (not_extConv_of_hasType_box_star (hB.substT0 ha) hstar))⟩)
    (fun hf hP ihf _ ↦ ⟨(by
      intro hbox
      rcases hf.type_correct with h | ⟨_, hs, hPi⟩
      · cases h
      · rcases hs with rfl | rfl
        · exact absurd (.refl _)
            (not_extConv_of_hasType_box_star hbox ((gen_pi_ctor hPi).2.1.substC0 hP))
        · rcases hPi.kind_shape with h | ⟨_, _, heq, _, _⟩
          · cases h
          · injection heq with hs; cases hs),
      (by
        intro hstar
        rcases hf.type_correct with h | ⟨_, hs, hPi⟩
        · cases h
        · rcases hs with rfl | rfl
          · exact ihf.2 hPi
          · rcases hPi.kind_shape with h | ⟨_, _, heq, _, _⟩
            · cases h
            · injection heq with hs; cases hs)⟩)
    (fun _ hM _ hc ihM _ ↦ ⟨by
      intro hUbox
      rcases hM.type_correct with h | ⟨_, hs, hT⟩
      · subst h; exact absurd hUbox (not_hasType_of_conv_box hc)
      · rcases hs with rfl | rfl
        · exact absurd hc.symm (not_extConv_of_hasType_box_star hUbox hT)
        · exact ihM.1 hT,
      by
        intro hUstar
        rcases hM.type_correct with h | ⟨_, hs, hT⟩
        · subst h; exact absurd hUstar (not_hasType_of_conv_box hc)
        · rcases hs with rfl | rfl
          · exact ihM.2 hT
          · exact absurd hc (not_extConv_of_hasType_box_star hT hUstar)⟩)
    (fun _ _ _ _ _ _ _ ↦ ⟨fun _ ↦ rfl,
      fun hstar ↦ absurd (gen_spec_of_hasType hstar).symm not_extConv_star_box⟩)
    (fun hid hσ ha _ _ ↦ ⟨fun hbox ↦
      absurd (.refl _) (not_extConv_of_hasType_box_star hbox (.idForm hid hσ ha ha)),
      fun _ ↦ rfl⟩)
    (fun _ hσ ha hb hq hτ _ _ _ _ _ _ _ ↦ ⟨fun hbox ↦
      absurd (.refl _) (not_extConv_of_hasType_box_star hbox (HasType.substJ hσ ha hb hq hτ)),
      fun _ ↦ rfl⟩)
    (fun hid _ hwf _ ↦ ⟨fun hbox ↦
      absurd (.refl _) (not_extConv_of_hasType_box_star hbox (hasType_uipType hid hwf)),
      fun _ ↦ rfl⟩)
    (fun _ _ _ _ _ ↦ ⟨fun _ ↦ rfl,
      fun hstar ↦ absurd (gen_spec_of_hasType hstar).symm not_extConv_star_box⟩)
    (fun _ hST _ _ _ _ _ ↦ ⟨fun hbox ↦
      absurd (.refl _) (not_extConv_of_hasType_box_star hbox hST),
      fun _ ↦ rfl⟩)
    (fun _ hp _ ↦ ⟨by
      intro hbox
      rcases hp.type_correct with h | ⟨_, _, hSig⟩
      · cases h
      · exact absurd (.refl _) (not_extConv_of_hasType_box_star hbox (gen_sigma hSig).2.1),
      fun _ ↦ rfl⟩)
    (fun hsig hp _ ↦ ⟨by
      intro hbox
      rcases hp.type_correct with h | ⟨_, _, hSig⟩
      · cases h
      · exact absurd (.refl _) (not_extConv_of_hasType_box_star hbox
          ((gen_sigma hSig).2.2.1.substT0 (.fstElim hsig hp))),
      fun _ ↦ rfl⟩)
    _ _ _ h

/-- Every well-typed constructor ($\Gamma \vdash P : K$ with $\Gamma \vdash K : \Box$) has
`headClass P = .ctor`. -/
theorem headClass_ctor {cfg : ExtConfig} {Γ : ExtCtx} {P K : ExtTerm}
    (hP : HasType cfg false Γ P K) (hK : HasType cfg false Γ K .box) :
    headClass P = .ctor :=
  (headClass_ctor_and_term hP).1 hK

/-- Every well-typed term ($\Gamma \vdash t : \sigma$ with $\Gamma \vdash \sigma : \star$) has
`headClass t = .term`. -/
theorem headClass_term {cfg : ExtConfig} {Γ : ExtCtx} {t σ : ExtTerm}
    (ht : HasType cfg false Γ t σ) (hσ : HasType cfg false Γ σ .star) :
    headClass t = .term :=
  (headClass_ctor_and_term ht).2 hσ

end Metatheory

end LambdaP2Ext

end Papers.arxiv_2603_04014

