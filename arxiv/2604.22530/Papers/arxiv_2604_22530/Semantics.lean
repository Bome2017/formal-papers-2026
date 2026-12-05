module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Peng, "DEKL 2.0: Trace-Indexed
   Knowledge Evolution in Dependent Type Theory", arXiv:2604.22530,
   https://arxiv.org/abs/2604.22530. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22530.Soundness

/-!
# CwF Model, Substitution Compatibility, and Restriction Coherence for DEKL 2.0

Constructs the Category with Families (CwF) model `setCwF` interpreting DEKL 2.0 contexts,
types, terms, and substitutions, and proves Theorem 7.1 (`semantic_soundness`), Lemma B.1
(`interp_subst`), Lemma B.2 (`restrict_coherence`), and Corollary B.4 (`adequacy_bridge`) from
Chen Peng, *DEKL 2.0: Trace-Indexed Knowledge Evolution in Dependent Type Theory*
(`arXiv:2604.22530`), Sections 6, 7, and Appendix B.

## Main definitions

- `DEKLCwF`, `SetCtx`, `setCwF`: category with families structure and its Set/PER-quotient
  instantiation.
- `PERQuot`, `SemCtxObj`: PER quotient fibers and semantic context objects in `setCwF`.
- `semTyOfDeriv`, `semTmOfDeriv`, `semSubstPair`: CwF interpretation of derivable DEKL 2.0
  types, terms, and single-variable substitutions.

## Main results

- `interp_subst` (Lemma B.1, `lem:interp-subst`): CwF interpretation commutes with syntactic
  substitution `⟦t[s/x]⟧ = ⟦t⟧[⟦s⟧/x]`.
- `restrict_coherence` (Lemma B.2, `lem:restrict-coherence`): semantic interpretation of
  syntactic restriction composition agrees with composition in `T_fᵒᵖ`.
- `semantic_soundness` (Theorem 7.1, `thm:soundness`): every derivable judgment `Γ ⊢ t : A`
  has a valid CwF/presheaf interpretation preserving substitution and computation.
- `adequacy_bridge` (Corollary B.4): combines trace adequacy, reachability correspondence, and
  round-trip representation equations.
-/

public section

namespace Papers.arxiv_2604_22530

open CategoryTheory Opposite

universe u v w

/-! ### Category with Families (CwF) Structure and Set Instantiation -/

/-- A Category with Families (CwF) following Dybjer (1996) (`main.tex` Section 6.1 and 7.1):
a category of contexts with terminal empty context, presheaf of types, dependent family of
terms, and context comprehension. -/
structure DEKLCwF where
  /-- Category of semantic contexts. -/
  Ctx : Type v
  /-- Category instance on semantic contexts. -/
  [instCat : Category.{w} Ctx]
  /-- Terminal (empty) context. -/
  empty : Ctx
  /-- Unique morphism into the empty context. -/
  toEmpty : ∀ Γ : Ctx, Γ ⟶ empty
  /-- Uniqueness of morphisms into the empty context. -/
  toEmpty_unique : ∀ {Γ : Ctx} (σ : Γ ⟶ empty), σ = toEmpty Γ
  /-- Family of semantic types over a context. -/
  Ty : Ctx → Type (w + 1)
  /-- Family of semantic terms of a type over a context. -/
  Tm : ∀ Γ : Ctx, Ty Γ → Type w
  /-- Contravariant reindexing (substitution) of types along context morphisms. -/
  tySub : ∀ {Γ Δ : Ctx}, Ty Δ → (Γ ⟶ Δ) → Ty Γ
  /-- Identity law for type substitution. -/
  tySub_id : ∀ {Γ : Ctx} (A : Ty Γ), tySub A (𝟙 Γ) = A
  /-- Composition law for type substitution. -/
  tySub_comp : ∀ {Γ Δ Θ : Ctx} (A : Ty Θ) (σ : Γ ⟶ Δ) (τ : Δ ⟶ Θ),
    tySub A (σ ≫ τ) = tySub (tySub A τ) σ
  /-- Contravariant reindexing (substitution) of terms along context morphisms. -/
  tmSub : ∀ {Γ Δ : Ctx} {A : Ty Δ}, Tm Δ A → (σ : Γ ⟶ Δ) → Tm Γ (tySub A σ)
  /-- Identity law for term substitution. -/
  tmSub_id : ∀ {Γ : Ctx} {A : Ty Γ} (t : Tm Γ A), HEq (tmSub t (𝟙 Γ)) t
  /-- Composition law for term substitution. -/
  tmSub_comp : ∀ {Γ Δ Θ : Ctx} {A : Ty Θ} (t : Tm Θ A) (σ : Γ ⟶ Δ) (τ : Δ ⟶ Θ),
    HEq (tmSub t (σ ≫ τ)) (tmSub (tmSub t τ) σ)
  /-- Context comprehension `Γ.A`. -/
  ext : ∀ Γ : Ctx, Ty Γ → Ctx
  /-- Display projection `p : Γ.A ⟶ Γ`. -/
  proj : ∀ (Γ : Ctx) (A : Ty Γ), ext Γ A ⟶ Γ
  /-- Generic variable (last variable) `q : Tm (Γ.A) (A[p])`. -/
  lastVar : ∀ (Γ : Ctx) (A : Ty Γ), Tm (ext Γ A) (tySub A (proj Γ A))
  /-- Substitution extension `⟨σ, a⟩ : Γ ⟶ Δ.A`. -/
  pair : ∀ {Γ Δ : Ctx} {A : Ty Δ} (σ : Γ ⟶ Δ), Tm Γ (tySub A σ) → (Γ ⟶ ext Δ A)
  /-- First projection law `⟨σ, a⟩ ≫ p = σ`. -/
  pair_proj : ∀ {Γ Δ : Ctx} {A : Ty Δ} (σ : Γ ⟶ Δ) (a : Tm Γ (tySub A σ)),
    pair σ a ≫ proj Δ A = σ
  /-- Second projection law `q[⟨σ, a⟩] = a`. -/
  lastVar_pair : ∀ {Γ Δ : Ctx} {A : Ty Δ} (σ : Γ ⟶ Δ) (a : Tm Γ (tySub A σ)),
    HEq (tmSub (lastVar Δ A) (pair σ a)) a
  /-- Eta (uniqueness) law for substitution extension. -/
  pair_ext : ∀ {Γ Δ : Ctx} {A : Ty Δ} (f : Γ ⟶ ext Δ A),
    pair (f ≫ proj Δ A) (cast (congrArg (Tm Γ) (tySub_comp A f (proj Δ A)).symm)
      (tmSub (lastVar Δ A) f)) = f

/-- Semantic context wrapper in `Type u` for the Set/PER-quotient CwF model. -/
@[ext]
structure SetCtx : Type (u + 1) where
  /-- Underlying carrier type of semantic environments. -/
  carrier : Type u

/-- Category of semantic contexts `SetCtx` with functions as context morphisms. -/
instance instCategorySetCtx : Category.{u} SetCtx.{u} where
  Hom Γ Δ := Γ.carrier → Δ.carrier
  id _ := id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The standard Set CwF in `Type u`, in which PER-quotient semantics of DEKL 2.0 is
interpreted. -/
@[expose] def setCwF : DEKLCwF.{u + 1, u} where
  Ctx := SetCtx.{u}
  empty := ⟨PUnit.{u + 1}⟩
  toEmpty _ _ := PUnit.unit
  toEmpty_unique _ := funext fun _ ↦ rfl
  Ty Γ := Γ.carrier → Type u
  Tm Γ A := ∀ γ : Γ.carrier, A γ
  tySub A σ γ := A (σ γ)
  tySub_id _ := rfl
  tySub_comp _ _ _ := rfl
  tmSub t σ γ := t (σ γ)
  tmSub_id _ := HEq.rfl
  tmSub_comp _ _ _ := HEq.rfl
  ext Γ A := ⟨Σ γ : Γ.carrier, A γ⟩
  proj _ _ := Sigma.fst
  lastVar _ _ := Sigma.snd
  pair σ a γ := ⟨σ γ, a γ⟩
  pair_proj _ _ := rfl
  lastVar_pair _ _ := HEq.rfl
  pair_ext _ := rfl

/-! ### PER Quotients and CwF Interpretation of Derivations -/

section CwFSemantics

variable {ts : TransitionSystem.{u}} {Kf : KnowledgePresheaf.{u, u} ts}

/-- Domain subtype of a conversion-invariant PER `R`. -/
abbrev PERDom (R : Term ts Kf → Term ts Kf → Prop) : Type u :=
  { t : Term ts Kf // R t t }

/-- Setoid induced on `PERDom R` by a conversion-invariant PER `R`. -/
@[expose] def perSetoid (R : Term ts Kf → Term ts Kf → Prop) (hR : IsConvPER R) :
    Setoid (PERDom R) where
  r x y := R x.1 y.1
  iseqv := ⟨fun x ↦ x.2, fun h ↦ hR.symm h, fun h1 h2 ↦ hR.trans h1 h2⟩

/-- Semantic type fiber `PERQuot R hR : Type u` obtained by quotienting `PERDom R` by `R`. -/
@[expose] def PERQuot (R : Term ts Kf → Term ts Kf → Prop) (hR : IsConvPER R) : Type u :=
  Quotient (perSetoid R hR)

/-- The semantic interpretation of `⊥` (`botPER`) is empty (`main.tex` Section 7.2 checklist). -/
theorem perQuot_bot_isEmpty :
    IsEmpty (PERQuot (botPER (ts := ts) (Kf := Kf)) isConvPER_botPER) :=
  ⟨fun q ↦ Quotient.inductionOn q fun x ↦ let ⟨e, _⟩ := x.2; e.elim⟩

/-- Domain subtype of self-related semantic environments for context `Γ`. -/
abbrev EnvDom (Γ : Ctx ts Kf) : Type u :=
  { γ : ℕ → Term ts Kf // EnvRel Γ γ γ }

/-- Setoid of semantically equal environments realizing `Γ`. -/
@[expose] def envSetoid (Γ : Ctx ts Kf) : Setoid (EnvDom Γ) where
  r x y := EnvRel Γ x.1 y.1
  iseqv := ⟨fun x ↦ x.2, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- Semantic context object `⟦Γ⟧ : setCwF.Ctx` in the PER-quotient CwF model. -/
@[expose] def SemCtxObj (Γ : Ctx ts Kf) : SetCtx.{u} :=
  ⟨Quotient (envSetoid Γ)⟩

/-- Canonical equivalence `⟦·⟧ ≃ PUnit` identifying the empty context with the terminal object
of `setCwF`. -/
def semCtxObj_nil_equiv :
    (SemCtxObj (ts := ts) (Kf := Kf) []).carrier ≃ (setCwF.empty).carrier where
  toFun _ := PUnit.unit
  invFun _ := Quotient.mk (envSetoid []) ⟨Term.idSubst, .nil _ _⟩
  left_inv q := Quotient.inductionOn q fun _ ↦ Quotient.sound (.nil _ _)
  right_inv _ := rfl

/-- The unique semantic PER denoted by `A` under environment `γ` given `Γ ⊢ t : A`. -/
noncomputable def semPEROfDeriv {Γ : Ctx ts Kf} {t A : Term ts Kf} (h : HasType Γ t A)
    (γ : EnvDom Γ) : Term ts Kf → Term ts Kf → Prop :=
  Classical.choose (Classical.choose_spec (deriv_sound h γ.2))

private theorem semPEROfDeriv_spec {Γ : Ctx ts Kf} {t A : Term ts Kf} (h : HasType Γ t A)
    (γ : EnvDom Γ) :
    ∃ s, SemTy s (Term.subst γ.1 A) (Term.subst γ.1 A) (semPEROfDeriv h γ) ∧
      semPEROfDeriv h γ (Term.subst γ.1 t) (Term.subst γ.1 t) :=
  ⟨Classical.choose (deriv_sound h γ.2),
    Classical.choose_spec (Classical.choose_spec (deriv_sound h γ.2))⟩

private theorem semPEROfDeriv_eq_of_rel {Γ : Ctx ts Kf} {t A : Term ts Kf} (h : HasType Γ t A)
    {γ₁ γ₂ : EnvDom Γ} (hrel : EnvRel Γ γ₁.1 γ₂.1) :
    semPEROfDeriv h γ₁ = semPEROfDeriv h γ₂ := by
  rcases semPEROfDeriv_spec h γ₁ with ⟨_, h1, _⟩
  rcases semPEROfDeriv_spec h γ₂ with ⟨_, h2, _⟩
  rcases deriv_sound h hrel with ⟨_, _, h12, _⟩
  exact (semTy_functional h1 h12 (.refl _)).trans (semTy_functional h12 h2 (.refl _))

private theorem semPEROfDeriv_isConvPER {Γ : Ctx ts Kf} {t A : Term ts Kf} (h : HasType Γ t A)
    (γ : EnvDom Γ) : IsConvPER (semPEROfDeriv h γ) :=
  (semPEROfDeriv_spec h γ).choose_spec.1.isConvPER

private theorem perQuot_eq_of_per_eq {R₁ R₂ : Term ts Kf → Term ts Kf → Prop} (hR : R₁ = R₂)
    (h1 : IsConvPER R₁) (h2 : IsConvPER R₂) : PERQuot R₁ h1 = PERQuot R₂ h2 := by
  subst hR; rfl

private theorem perQuot_mk_heq {R₁ R₂ : Term ts Kf → Term ts Kf → Prop} (hR : R₁ = R₂)
    (h1 : IsConvPER R₁) (h2 : IsConvPER R₂)
    (x : PERDom R₁) (y : PERDom R₂) (hxy : R₁ x.1 y.1) :
    HEq (Quotient.mk (perSetoid R₁ h1) x) (Quotient.mk (perSetoid R₂ h2) y) := by
  subst hR
  exact heq_of_eq (Quotient.sound hxy)

/-- Semantic type family `⟦A⟧ : setCwF.Ty ⟦Γ⟧` determined by a typing derivation `Γ ⊢ t : A`. -/
noncomputable def semTyOfDeriv {Γ : Ctx ts Kf} {t A : Term ts Kf} (h : HasType Γ t A) :
    setCwF.Ty (SemCtxObj Γ) :=
  Quotient.lift (fun γ : EnvDom Γ ↦ PERQuot (semPEROfDeriv h γ) (semPEROfDeriv_isConvPER h γ))
    (fun _ _ hrel ↦ perQuot_eq_of_per_eq
      (semPEROfDeriv_eq_of_rel h (show EnvRel Γ _ _ from hrel)) _ _)

/-- Semantic term section `⟦t⟧ : setCwF.Tm ⟦Γ⟧ ⟦A⟧` in `setCwF` for any derivation `Γ ⊢ t : A`. -/
noncomputable def semTmOfDeriv {Γ : Ctx ts Kf} {t A : Term ts Kf} (h : HasType Γ t A) :
    setCwF.Tm (SemCtxObj Γ) (semTyOfDeriv h) :=
  fun q ↦ Quotient.hrecOn (motive := fun q ↦ semTyOfDeriv h q) q
    (fun γ : EnvDom Γ ↦
      Quotient.mk (perSetoid (semPEROfDeriv h γ) (semPEROfDeriv_isConvPER h γ))
        ⟨Term.subst γ.1 t, (semPEROfDeriv_spec h γ).choose_spec.2⟩)
    (fun γ₁ γ₂ hrel ↦ by
      have hr : EnvRel Γ γ₁.1 γ₂.1 := hrel
      have heq := semPEROfDeriv_eq_of_rel h hr
      rcases deriv_sound h hr with ⟨_, _, h12, htv⟩
      rcases semPEROfDeriv_spec h γ₁ with ⟨_, h1, _⟩
      have htv1 : semPEROfDeriv h γ₁ (Term.subst γ₁.1 t) (Term.subst γ₂.1 t) := by
        rwa [semTy_functional h1 h12 (.refl _)]
      exact perQuot_mk_heq heq _ _ _ _ htv1)

/-- Semantic context morphism `⟦⟨id, s⟩⟧ : ⟦Γ⟧ ⟶ ⟦Γ, x : A⟧` induced by `Γ ⊢ s : A`. -/
noncomputable def semSubstPair {Γ : Ctx ts Kf} {s A : Term ts Kf} (hs : HasType Γ s A) :
    SemCtxObj Γ ⟶ SemCtxObj (A :: Γ) :=
  Quotient.lift
    (fun γ : EnvDom Γ ↦
      Quotient.mk (envSetoid (A :: Γ))
        ⟨Term.consSubst (Term.subst γ.1 s) γ.1, by
          rcases deriv_sound hs γ.2 with ⟨_, _, hA, hsv⟩
          exact .cons γ.2 hA hsv⟩)
    (fun _ _ hrel ↦ Quotient.sound (by
      have hr : EnvRel Γ _ _ := hrel
      rcases deriv_sound hs hr with ⟨_, _, hA, hsv⟩
      exact .cons hr hA hsv))

/-- **Lemma B.1 (Interpretation respects substitution, `lem:interp-subst`)**:
For any derivable `Γ, x : A ⊢ t : B` and `Γ ⊢ s : A`, the CwF interpretation of `t[s/x]`
coincides with substituting `⟦s⟧` into `⟦t⟧` in `setCwF` (`⟦t[s/x]⟧ = ⟦t⟧[⟦s⟧/x]`). -/
theorem interp_subst {Γ : Ctx ts Kf} {A B t s : Term ts Kf}
    (ht : HasType (A :: Γ) t B) (hs : HasType Γ s A) :
    (setCwF.tySub (semTyOfDeriv ht) (semSubstPair hs) = semTyOfDeriv (substitution ht hs)) ∧
    HEq (setCwF.tmSub (semTmOfDeriv ht) (semSubstPair hs)) (semTmOfDeriv (substitution ht hs)) := by
  have hPER_eq : ∀ γ : EnvDom Γ,
      semPEROfDeriv ht ⟨Term.consSubst (Term.subst γ.1 s) γ.1, by
        rcases deriv_sound hs γ.2 with ⟨_, _, hA, hsv⟩
        exact .cons γ.2 hA hsv⟩ =
      semPEROfDeriv (substitution ht hs) γ := by
    intro γ
    let γs : EnvDom (A :: Γ) := ⟨Term.consSubst (Term.subst γ.1 s) γ.1, by
      rcases deriv_sound hs γ.2 with ⟨_, _, hA, hsv⟩
      exact .cons γ.2 hA hsv⟩
    rcases semPEROfDeriv_spec ht γs with ⟨_, h1, _⟩
    rcases semPEROfDeriv_spec (substitution ht hs) γ with ⟨_, h2, _⟩
    rw [Term.subst_subst0_env] at h2
    exact semTy_functional h1 h2 (.refl _)
  have hTyEq : setCwF.tySub (semTyOfDeriv ht) (semSubstPair hs) =
      semTyOfDeriv (substitution ht hs) := by
    funext q
    refine Quotient.inductionOn q fun γ ↦ perQuot_eq_of_per_eq (hPER_eq γ) _ _
  refine ⟨hTyEq, ?_⟩
  refine Function.hfunext rfl fun q₁ q₂ hq ↦ ?_
  cases hq
  refine Quotient.inductionOn q₁ fun γ ↦ ?_
  change HEq (Quotient.mk _ _) (Quotient.mk _ _)
  have ht_eq : Term.subst (Term.consSubst (Term.subst γ.1 s) γ.1) t =
      Term.subst γ.1 (Term.subst0 t s) := (Term.subst_subst0_env γ.1 t s).symm
  refine perQuot_mk_heq (hPER_eq γ) _ _ _ _ ?_
  dsimp only
  rw [← ht_eq]
  exact (semPEROfDeriv_spec ht _).choose_spec.2

private theorem uc0_ne_prop' : UniverseSort.uc 0 ≠ .prop := fun h ↦ by cases h
private theorem typeL0_ne_prop' : UniverseSort.typeL 0 ≠ .prop := fun h ↦ by cases h
private theorem typeL0_ne_uc' (i : ℕ) : UniverseSort.typeL 0 ≠ .uc i := fun h ↦ by cases h

/-- **Lemma B.2 (Functorial coherence of restrictions, `lem:restrict-coherence`)**:
The semantic interpretation of syntactic restriction composition agrees with composition
in `T_fᵒᵖ`: both `restrict (compExt ε₁ ε₂) k` and `restrict ε₁ (restrict ε₂ k)` evaluate to
the identical semantic element `Kf.map (ε₁ ≫ ε₂).op k = Kf.map ε₁.op (Kf.map ε₂.op k)`
and denote equal sections in `setCwF`. -/
theorem restrict_coherence {Γ : Ctx ts Kf} {σ₀ σ₁ σ₂ σ₃ τ₁ τ₂ τ₃ ε₁ ε₂ k : Term ts Kf}
    (h0 : HasType Γ σ₀ .stateTy) (h1 : HasType Γ σ₁ .stateTy)
    (h2 : HasType Γ σ₂ .stateTy) (h3 : HasType Γ σ₃ .stateTy)
    (hτ1 : HasType Γ τ₁ (.finTraceTy σ₀ σ₁))
    (hτ2 : HasType Γ τ₂ (.finTraceTy σ₀ σ₂))
    (hτ3 : HasType Γ τ₃ (.finTraceTy σ₀ σ₃))
    (hε1 : HasType Γ ε₁ (.extTy τ₁ τ₂)) (hε2 : HasType Γ ε₂ (.extTy τ₂ τ₃))
    (hk : HasType Γ k (.knowTy τ₃)) :
    let hComp : HasType Γ (.restrict (.compExt ε₁ ε₂) k) (.knowTy τ₁) :=
      .restrict h0 h1 h3 hτ1 hτ3 (.compExt h0 h1 h2 h3 hτ1 hτ2 hτ3 hε1 hε2) hk
    let hIter : HasType Γ (.restrict ε₁ (.restrict ε₂ k)) (.knowTy τ₁) :=
      .restrict h0 h1 h2 hτ1 hτ2 hε1 (.restrict h0 h2 h3 hτ2 hτ3 hε2 hk)
    (∀ (γ : EnvDom Γ),
      ∃ (o₁ o₂ o₃ : FiniteTraceCat ts) (e₁ : o₁ ⟶ o₂) (e₂ : o₂ ⟶ o₃) (kv : Kf.obj (op o₃)),
        ExtEval (Term.subst γ.1 ε₁) e₁ ∧ ExtEval (Term.subst γ.1 ε₂) e₂ ∧
        KnowEval (Term.subst γ.1 k) kv ∧
        KnowEval (Term.subst γ.1 (.restrict (.compExt ε₁ ε₂) k)) (Kf.map (e₁ ≫ e₂).op kv) ∧
        KnowEval (Term.subst γ.1 (.restrict ε₁ (.restrict ε₂ k)))
          (Kf.map e₁.op (Kf.map e₂.op kv)) ∧
        Kf.map (e₁ ≫ e₂).op kv = Kf.map e₁.op (Kf.map e₂.op kv)) ∧
    HEq (semTmOfDeriv hComp) (semTmOfDeriv hIter) := by
  intro hComp hIter
  constructor
  · intro γ
    have hSt : SemTy (ts := ts) (Kf := Kf) (.uc 0) .stateTy .stateTy statePER :=
      semTy_iff_layer.mpr (.stateTy uc0_ne_prop' (.refl _) (.refl _))
    rcases deriv_sound h0 γ.2 with ⟨_, _, hR0, hv0⟩
    rw [semTy_functional hR0 hSt (.refl _)] at hv0; rcases hv0 with ⟨s₀, _, hs0⟩
    rcases deriv_sound h1 γ.2 with ⟨_, _, hR1, hv1⟩
    rw [semTy_functional hR1 hSt (.refl _)] at hv1; rcases hv1 with ⟨s₁, _, hs1⟩
    rcases deriv_sound h2 γ.2 with ⟨_, _, hR2, hv2⟩
    rw [semTy_functional hR2 hSt (.refl _)] at hv2; rcases hv2 with ⟨s₂, _, hs2⟩
    rcases deriv_sound h3 γ.2 with ⟨_, _, hR3, hv3⟩
    rw [semTy_functional hR3 hSt (.refl _)] at hv3; rcases hv3 with ⟨s₃, _, hs3⟩
    rcases deriv_sound hτ1 γ.2 with ⟨_, _, hRt1, hvt1⟩
    rw [semTy_functional hRt1 (semTy_iff_layer.mpr (.finTraceTy (s := .uc 0) uc0_ne_prop'
      (conv_finTraceTy hs0 hs1) (conv_finTraceTy hs0 hs1))) (.refl _)] at hvt1
    rcases hvt1 with ⟨t₁, _, ht1⟩
    rcases deriv_sound hτ2 γ.2 with ⟨_, _, hRt2, hvt2⟩
    rw [semTy_functional hRt2 (semTy_iff_layer.mpr (.finTraceTy (s := .uc 0) uc0_ne_prop'
      (conv_finTraceTy hs0 hs2) (conv_finTraceTy hs0 hs2))) (.refl _)] at hvt2
    rcases hvt2 with ⟨t₂, _, ht2⟩
    rcases deriv_sound hτ3 γ.2 with ⟨_, _, hRt3, hvt3⟩
    rw [semTy_functional hRt3 (semTy_iff_layer.mpr (.finTraceTy (s := .uc 0) uc0_ne_prop'
      (conv_finTraceTy hs0 hs3) (conv_finTraceTy hs0 hs3))) (.refl _)] at hvt3
    rcases hvt3 with ⟨t₃, _, ht3⟩
    let o₁ : FiniteTraceCat ts := ⟨s₀, s₁, t₁⟩
    let o₂ : FiniteTraceCat ts := ⟨s₀, s₂, t₂⟩
    let o₃ : FiniteTraceCat ts := ⟨s₀, s₃, t₃⟩
    rcases deriv_sound hε1 γ.2 with ⟨_, _, hRe1, hve1⟩
    rw [semTy_functional hRe1 (semTy_iff_layer.mpr (.extTy (s := .uc 0) (τ₁ := o₁) (τ₂ := o₂)
      uc0_ne_prop' (conv_extTy ht1 ht2) (conv_extTy ht1 ht2))) (.refl _)] at hve1
    rcases hve1 with ⟨e₁, ⟨n₁, he1⟩, _⟩
    rcases deriv_sound hε2 γ.2 with ⟨_, _, hRe2, hve2⟩
    rw [semTy_functional hRe2 (semTy_iff_layer.mpr (.extTy (s := .uc 0) (τ₁ := o₂) (τ₂ := o₃)
      uc0_ne_prop' (conv_extTy ht2 ht3) (conv_extTy ht2 ht3))) (.refl _)] at hve2
    rcases hve2 with ⟨e₂, ⟨n₂, he2⟩, _⟩
    rcases deriv_sound hk γ.2 with ⟨_, _, hRk, hvk⟩
    rw [semTy_functional hRk (semTy_iff_layer.mpr (.knowTy (s := .typeL 0) (τ := o₃) typeL0_ne_uc'
      typeL0_ne_prop' (conv_knowTy ht3) (conv_knowTy ht3))) (.refl _)] at hvk
    rcases hvk with ⟨kv, ⟨mk, hkv⟩, _⟩
    refine ⟨o₁, o₂, o₃, e₁, e₂, kv, ⟨n₁, he1⟩, ⟨n₂, he2⟩, ⟨mk, hkv⟩,
      ⟨1 + (2 + n₁ + n₂) + mk, .restrict .refl (.comp .refl he1 he2) hkv⟩,
      ⟨1 + n₁ + (1 + n₂ + mk), .restrict .refl he1 (.restrict .refl he2 hkv)⟩,
      restrict_comp Kf e₁ e₂ kv⟩
  · have hPER_eq : ∀ γ : EnvDom Γ, semPEROfDeriv hComp γ = semPEROfDeriv hIter γ := fun γ ↦ by
      rcases semPEROfDeriv_spec hComp γ with ⟨_, h1, _⟩
      rcases semPEROfDeriv_spec hIter γ with ⟨_, h2, _⟩
      exact semTy_functional h1 h2 (.refl _)
    refine Function.hfunext rfl fun q₁ q₂ hq ↦ ?_
    cases hq
    refine Quotient.inductionOn q₁ fun γ ↦ ?_
    change HEq (Quotient.mk _ _) (Quotient.mk _ _)
    have hred : Conv (Term.subst γ.1 (.restrict (.compExt ε₁ ε₂) k))
        (Term.subst γ.1 (.restrict ε₁ (.restrict ε₂ k))) :=
      .rel _ _ (.restrict_comp _ _ _)
    exact perQuot_mk_heq (hPER_eq γ) _ _ _ _
      ((semPEROfDeriv_isConvPER hComp γ).conv_right hred
        (semPEROfDeriv_spec hComp γ).choose_spec.2)

/-- Computational preservation in `setCwF`: one-step operational reduction `t → t'`
preserves the semantic denotation `semTmOfDeriv` in `setCwF`. -/
theorem semTm_preserves_red {Γ : Ctx ts Kf} {t t' A : Term ts Kf}
    (ht : HasType Γ t A) (hred : Red t t') :
    HEq (semTmOfDeriv ht) (semTmOfDeriv (subject_reduction ht hred)) := by
  have ht' := subject_reduction ht hred
  have hPER_eq : ∀ γ : EnvDom Γ, semPEROfDeriv ht γ = semPEROfDeriv ht' γ := fun γ ↦ by
    rcases semPEROfDeriv_spec ht γ with ⟨_, h1, _⟩
    rcases semPEROfDeriv_spec ht' γ with ⟨_, h2, _⟩
    exact semTy_functional h1 h2 (.refl _)
  refine Function.hfunext rfl fun q₁ q₂ hq ↦ ?_
  cases hq
  refine Quotient.inductionOn q₁ fun γ ↦ ?_
  change HEq (Quotient.mk _ _) (Quotient.mk _ _)
  have hconv : Conv (Term.subst γ.1 t) (Term.subst γ.1 t') :=
    conv_subst (fun _ ↦ .refl _) (.rel _ _ hred)
  exact perQuot_mk_heq (hPER_eq γ) _ _ _ _
    ((semPEROfDeriv_isConvPER ht γ).conv_right hconv (semPEROfDeriv_spec ht γ).choose_spec.2)

/-- **Theorem 7.1 (Semantic Soundness, `thm:soundness`)**:
For any judgment `Γ ⊢ t : A` derivable in DEKL 2.0, its interpretation is valid in the
CwF/presheaf model `setCwF`, respects substitution (`interp_subst`), and preserves computation
(`semTm_preserves_red`). -/
theorem semantic_soundness {Γ : Ctx ts Kf} {t A : Term ts Kf} (h : HasType Γ t A) :
    (∀ {γ₁ γ₂ : ℕ → Term ts Kf}, EnvRel Γ γ₁ γ₂ →
      ∃ (s : UniverseSort) (R : Term ts Kf → Term ts Kf → Prop),
        SemTy s (Term.subst γ₁ A) (Term.subst γ₂ A) R ∧
        R (Term.subst γ₁ t) (Term.subst γ₂ t)) ∧
    Nonempty (setCwF.Tm (SemCtxObj Γ) (semTyOfDeriv h)) ∧
    (∀ {t' : Term ts Kf} (hred : Red t t'),
      HEq (semTmOfDeriv h) (semTmOfDeriv (subject_reduction h hred))) :=
  ⟨fun hγ ↦ deriv_sound h hγ, ⟨semTmOfDeriv h⟩, fun hred ↦ semTm_preserves_red h hred⟩

/-- **Corollary B.4 (Adequacy bridge)**:
Syntactic closed trace witnesses `⊢ t : FinTrace(σ₀, σₙ)` and semantic morphisms
`⟨σ₀⟩ ⟶ ⟨σₙ⟩` in `FreeTraceCat ts` are mutually representable modulo conversion, compatible
with trace constructors (`trace_constructor_adequacy`), and coincide with state reachability
`ts.Reachable σ₀ σₙ`. -/
theorem adequacy_bridge (σ₀ σₙ : ts.State) :
    ((∃ t : Term ts Kf, HasType [] t (.finTraceTy (.stateConst σ₀) (.stateConst σₙ))) ↔
      ts.Reachable σ₀ σₙ) ∧
    (∀ m : (⟨σ₀⟩ : FreeTraceCat ts) ⟶ ⟨σₙ⟩,
      traceAdequacyEquiv (Kf := Kf) σ₀ σₙ
        ((traceAdequacyEquiv (Kf := Kf) σ₀ σₙ).symm m) = m) ∧
    (∀ q : ClosedFinTraceQuot ts Kf σ₀ σₙ,
      (traceAdequacyEquiv (Kf := Kf) σ₀ σₙ).symm
        (traceAdequacyEquiv (Kf := Kf) σ₀ σₙ q) = q) := by
  refine ⟨⟨?_, ?_⟩, (traceAdequacyEquiv σ₀ σₙ).apply_symm_apply,
    (traceAdequacyEquiv σ₀ σₙ).symm_apply_apply⟩
  · rintro ⟨t, ht⟩
    exact trace_proof_correspondence (interpTrace ht)
  · intro hreach
    rcases trace_completeness hreach with ⟨τ⟩
    exact ⟨Term.quoteTrace τ, hasType_quoteTrace .ctxNil τ⟩

end CwFSemantics

end Papers.arxiv_2604_22530
